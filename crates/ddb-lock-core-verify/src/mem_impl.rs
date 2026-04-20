//! Proven `VerifiedLockStorage` impl backed by `ddb_lock_memory::MemStorage`.
//!
//! Closes Phase 1.7 C1 in bridge-plan.md §12. Unlike the C2 DynamoDB wrapper
//! — which is `external_body` throughout and trusts AWS's documented
//! conditional-write semantics — this wrapper's trait methods have PROVEN
//! bodies. The proofs are possible because `MemStorage` is a simple
//! `Arc<Mutex<HashMap>>` whose semantics we can audit by eye.
//!
//! # Architecture
//!
//! `VerifiedMemStorage { inner: MemStorage, items: Ghost<Map<LockKey, StoredLock>> }`.
//!
//! The `inner` field holds the real HashMap-backed store. The `items` ghost
//! field holds the authoritative abstract view. `ghost_items()` returns
//! `self.items@` (open spec, so Verus can unfold it at use sites).
//!
//! The trait-impl methods call plain-Rust action helpers (`do_get`,
//! `do_put_if_absent`, `do_update_if`, `do_delete_if`) defined outside the
//! `verus! { }` block. Those helpers are ordinary Rust functions with ordinary
//! bodies that delegate one call each to `MemStorage::*`. Each helper carries
//! a Verus spec via `assume_specification` (not `external_body` wrappers) —
//! the spec's ensures relate the Result to `vms.items@`. The trait-impl
//! methods compose these ensures with ghost-state updates in a `proof {}`
//! block to discharge the full trait ensures.
//!
//! # Trust boundary
//!
//! The four `assume_specification` ensures-blocks on `do_*` are the trust
//! surface. Each helper's body is a ~3-line delegation to the corresponding
//! `MemStorage` method. Reviewers audit:
//!   - `do_get` ↔ `MemStorage::get` — plain HashMap lookup.
//!   - `do_put_if_absent` ↔ `MemStorage::put_if_absent` — checks `contains_key`
//!     then `insert` under a single `Mutex` guard.
//!   - `do_update_if` ↔ `MemStorage::update_if` — checks RVN+owner then inserts.
//!   - `do_delete_if` ↔ `MemStorage::delete_if` — checks RVN+owner then removes.
//! The ensures clauses accurately mirror those bodies. This is substantially
//! less trust than C2's whole-trait axiom.
//!
//! # What's proven vs axiomatized
//!
//! Axiomatized:
//!   - `MemStorage::new` lifted via `assume_specification` (no postcondition;
//!     the constructed `MemStorage` is opaque, all reasoning flows through
//!     the ghost `items` field).
//!   - `do_get`, `do_put_if_absent`, `do_update_if`, `do_delete_if` lifted
//!     via `assume_specification` with ensures that describe HashMap behavior
//!     w.r.t. our ghost map.
//!
//! Proven (no `external_body` anywhere on `VerifiedMemStorage`):
//!   - `VerifiedMemStorage::new` — struct constructor with trivial ensures.
//!   - `VerifiedLockStorage::{get, put_if_absent, update_if, delete_if}` —
//!     trait impl bodies. Verus discharges the trait ensures (including the
//!     forall-k unchanged-entries clause) from the `do_*` ensures plus
//!     `Map::insert` / `Map::remove` axioms.

use vstd::prelude::*;

#[allow(unused_imports)]
use crate::real_types::*;

use crate::storage::*;

use ddb_lock_core as real;
use ddb_lock_core::LockStorage as RealLockStorage;
use ddb_lock_memory::MemStorage;

// ----- Conversions (plain Rust; Verus never reads these bodies) -----
//
// These mirror the converters in `dynamodb_impl.rs`. Verus sees the function
// signatures but never the bodies (they live outside `verus! { }`).

fn verify_lock_key_to_real(k: &LockKey) -> real::LockKey {
    real::LockKey {
        partition: k.partition.clone(),
        sort: k.sort.clone(),
    }
}

fn real_lock_key_to_verify(k: &real::LockKey) -> LockKey {
    LockKey {
        partition: k.partition.clone(),
        sort: k.sort.clone(),
    }
}

fn verify_stored_to_real(s: &StoredLock) -> real::StoredLock {
    real::StoredLock {
        key: verify_lock_key_to_real(&s.key),
        owner: real::OwnerName(s.owner.clone()),
        rvn: real::Rvn(s.rvn),
        lease_duration: s.lease_duration,
        data: s.data.clone(),
        is_released: s.is_released,
    }
}

// `lease_token` is `Ghost<nat>`, which has no runtime representation.
// Real-side `StoredLock` doesn't carry it; conversion to verify-side
// uses `Ghost::assume_new` (the erased-ghost constructor available in
// non-`verus!` code) that the caller overwrites under `proof {}` where
// the actual stamp is known.
fn real_stored_to_verify(s: &real::StoredLock) -> StoredLock {
    StoredLock {
        key: real_lock_key_to_verify(&s.key),
        owner: s.owner.0.clone(),
        rvn: s.rvn.0,
        lease_duration: s.lease_duration,
        data: s.data.clone(),
        is_released: s.is_released,
        // Ghost field — compiles to nothing at runtime. Default ghost
        // token; the verify-side consumers that need the exact value
        // overwrite it via ghost updates.
        lease_token: Ghost::assume_new(),
    }
}

fn real_err_to_verify(e: real::StorageError) -> StorageError {
    match e {
        real::StorageError::ConditionalCheckFailed => StorageError::ConditionalCheckFailed,
        real::StorageError::Unavailable(_) => StorageError::Unavailable,
        real::StorageError::Backend(_) => StorageError::Backend,
    }
}

// Plain-Rust action helpers called from the `VerifiedLockStorage` trait impl
// below. These run only under `cargo build` / `cargo test`; the verifier sees
// them via `assume_specification` (further down in the `verus! { }` block)
// and takes those ensures as axioms. Bodies are short and straight-line:
// a call to one `MemStorage::*` method plus the type conversions on either
// side. This is the trusted surface for C1; ~20 lines of audit-by-eye code.

fn do_get(vms: &VerifiedMemStorage, key: &LockKey) -> Result<Option<StoredLock>, StorageError> {
    let real_key = verify_lock_key_to_real(key);
    match vms.inner.get(&real_key) {
        Ok(Some(real_stored)) => Ok(Some(real_stored_to_verify(&real_stored))),
        Ok(None) => Ok(None),
        Err(e) => Err(real_err_to_verify(e)),
    }
}

// Note: `item.lease_token` is `Ghost<nat>` — compiles away. The real
// `MemStorage` never sees the ghost stamp; it is only visible to Verus
// via the ghost map `vms.items@`.
fn do_put_if_absent(vms: &VerifiedMemStorage, item: &StoredLock) -> Result<(), StorageError> {
    let real_item = verify_stored_to_real(item);
    vms.inner.put_if_absent(&real_item).map_err(real_err_to_verify)
}

fn do_update_if(
    vms: &VerifiedMemStorage,
    expect_rvn: &uuid::Uuid,
    expect_owner: &String,
    expect_is_released: bool,
    new: &StoredLock,
) -> Result<(), StorageError> {
    let real_rvn = real::Rvn(*expect_rvn);
    let real_owner = real::OwnerName(expect_owner.clone());
    let real_new = verify_stored_to_real(new);
    vms.inner
        .update_if(&real_rvn, &real_owner, expect_is_released, &real_new)
        .map_err(real_err_to_verify)
}

fn do_delete_if(
    vms: &VerifiedMemStorage,
    key: &LockKey,
    expect_rvn: &uuid::Uuid,
    expect_owner: &String,
) -> Result<(), StorageError> {
    let real_key = verify_lock_key_to_real(key);
    let real_rvn = real::Rvn(*expect_rvn);
    let real_owner = real::OwnerName(expect_owner.clone());
    vms.inner
        .delete_if(&real_key, &real_rvn, &real_owner)
        .map_err(real_err_to_verify)
}

verus! {

/// Declare `MemStorage` opaque to Verus. Verus never inspects its fields;
/// all interaction goes through the `assume_specification` ensures below.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMemStorage(MemStorage);

/// Attach a trivial Verus spec to `MemStorage::new()` so `VerifiedMemStorage::new`
/// can call it without needing its own external_body. No postcondition — the
/// constructed `MemStorage` is fully opaque to Verus; all reasoning about its
/// contents flows through the ghost `items@` field of `VerifiedMemStorage`.
pub assume_specification [MemStorage::new]() -> MemStorage;

/// Verus-proven wrapper around the real `MemStorage`.
///
/// `items: Ghost<Map<LockKey, StoredLock>>` is the authoritative abstract
/// view that `ghost_items()` returns. The real HashMap inside `inner` is
/// required (by audit of the shim bodies) to agree with this ghost view.
///
/// `next_lease_token: Ghost<Map<LockKey, nat>>` is the per-key monotonic
/// lease-token counter exposed via `ghost_next_lease_token_at(k)` (Phase 3
/// soundness fix + multi-key lift). Each successful `put_if_absent` or
/// takeover `update_if` bumps the counter at the target key only; all
/// other keys' counters are preserved. Keys not present in the map
/// default to `0` via `get_or_default`.
pub struct VerifiedMemStorage {
    pub inner: MemStorage,
    pub items: Ghost<Map<LockKey, StoredLock>>,
    pub next_lease_token: Ghost<Map<LockKey, nat>>,
}

impl VerifiedMemStorage {
    /// Constructs an empty `VerifiedMemStorage`. This is NOT `external_body`:
    /// the body is a plain struct constructor plus two primitive calls:
    /// `MemStorage::new()` (whose spec is via `assume_specification` below)
    /// and `Ghost(Map::empty())` (ghost-level; no axiom needed).
    pub fn new() -> (r: Self)
        ensures
            r.ghost_items() == Map::<LockKey, StoredLock>::empty(),
            forall |k: LockKey| #[trigger] r.ghost_next_lease_token_at(k) == 0nat,
    {
        Self {
            inner: MemStorage::new(),
            items: Ghost(Map::empty()),
            next_lease_token: Ghost(Map::empty()),
        }
    }

}

// ---------- Trusted specs on the plain-Rust `do_*` helpers ----------
//
// Each `assume_specification` attaches an ensures clause to the plain-Rust
// helper. The helpers' BODIES are never inspected by Verus — we trust them
// because each is a ~3-line delegation to `MemStorage::*`. The ensures
// clauses describe the post-state in terms of `vms.items@`, our ghost view.
//
// This is the final trust surface for C1. It is ~4 ensures blocks, each
// auditable against the corresponding `MemStorage` method in
// `ddb-lock-memory/src/storage.rs`:
//   - `do_get` ↔ `MemStorage::get` (plain HashMap lookup).
//   - `do_put_if_absent` ↔ `MemStorage::put_if_absent` (checks contains, inserts).
//   - `do_update_if` ↔ `MemStorage::update_if` (checks RVN+owner, inserts).
//   - `do_delete_if` ↔ `MemStorage::delete_if` (checks RVN+owner, removes).
//
// Using `assume_specification` (rather than `external_body` wrapper methods)
// means the `VerifiedMemStorage` type has ZERO `external_body` methods of
// its own. All four trait-impl methods and `new()` have verified bodies.

pub assume_specification [do_get](
    vms: &VerifiedMemStorage,
    key: &LockKey,
) -> (r: Result<Option<StoredLock>, StorageError>)
    ensures match r {
        Ok(Some(item)) => vms.items@.dom().contains(*key)
                       && stored_lock_eq(item, vms.items@[*key]),
        Ok(None) => !vms.items@.dom().contains(*key),
        Err(StorageError::ConditionalCheckFailed) => false,
        Err(_) => true,
    };

pub assume_specification [do_put_if_absent](
    vms: &VerifiedMemStorage,
    item: &StoredLock,
) -> (r: Result<(), StorageError>)
    ensures match r {
        Ok(()) => !vms.items@.dom().contains(item.key),
        Err(StorageError::ConditionalCheckFailed) =>
            vms.items@.dom().contains(item.key),
        Err(_) => true,
    };

pub assume_specification [do_update_if](
    vms: &VerifiedMemStorage,
    expect_rvn: &uuid::Uuid,
    expect_owner: &String,
    expect_is_released: bool,
    new: &StoredLock,
) -> (r: Result<(), StorageError>)
    // E1 fix: `Ok(())` now additionally witnesses
    // `vms.items@[new.key].is_released == expect_is_released` — the
    // strengthened `MemStorage::update_if` CAS in
    // `ddb-lock-memory/src/storage.rs` rejects on mismatch. Reviewers
    // audit this ensures against the 3-line helper body plus the
    // strengthened real impl.
    ensures match r {
        Ok(()) => vms.items@.dom().contains(new.key)
               && vms.items@[new.key].rvn == *expect_rvn
               && vms.items@[new.key].owner == *expect_owner
               && vms.items@[new.key].is_released == expect_is_released,
        Err(StorageError::ConditionalCheckFailed) =>
            !vms.items@.dom().contains(new.key)
            || vms.items@[new.key].rvn != *expect_rvn
            || vms.items@[new.key].owner != *expect_owner
            || vms.items@[new.key].is_released != expect_is_released,
        Err(_) => true,
    };

pub assume_specification [do_delete_if](
    vms: &VerifiedMemStorage,
    key: &LockKey,
    expect_rvn: &uuid::Uuid,
    expect_owner: &String,
) -> (r: Result<(), StorageError>)
    ensures match r {
        Ok(()) => vms.items@.dom().contains(*key)
               && vms.items@[*key].rvn == *expect_rvn
               && vms.items@[*key].owner == *expect_owner,
        Err(StorageError::ConditionalCheckFailed) =>
            !vms.items@.dom().contains(*key)
            || vms.items@[*key].rvn != *expect_rvn
            || vms.items@[*key].owner != *expect_owner,
        Err(_) => true,
    };

impl VerifiedLockStorage for VerifiedMemStorage {
    open spec fn ghost_items(&self) -> Map<LockKey, StoredLock> {
        self.items@
    }

    open spec fn ghost_next_lease_token_at(&self, k: LockKey) -> nat {
        if self.next_lease_token@.dom().contains(k) {
            self.next_lease_token@[k]
        } else {
            0nat
        }
    }

    fn get(&self, key: &LockKey) -> (r: Result<Option<StoredLock>, StorageError>) {
        do_get(self, key)
    }

    fn put_if_absent(&mut self, item: &StoredLock) -> (r: Result<(), StorageError>) {
        // Trait `requires`:
        //   `item.lease_token@ == self.ghost_next_lease_token_at(item.key)`.
        // This lets us step the per-key counter at `item.key` by one on
        // success and know the inserted row's stamp equals the pre-counter.
        match do_put_if_absent(self, item) {
            Ok(()) => {
                proof {
                    self.items@ = self.items@.insert(item.key, *item);
                    let new_val = self.ghost_next_lease_token_at(item.key) + 1;
                    self.next_lease_token@ = self.next_lease_token@.insert(item.key, new_val);
                }
                Ok(())
            }
            Err(e) => Err(e),
        }
    }

    fn update_if(
        &mut self,
        expect_rvn: &uuid::Uuid,
        expect_owner: &String,
        expect_is_released: bool,
        new: &StoredLock,
    ) -> (r: Result<(), StorageError>) {
        // Trait `requires` encodes the takeover-vs-preserve dichotomy:
        //   expect_is_released=true  ⇒ new.lease_token@ == old(self).counter_at(new.key) (acquire)
        //   expect_is_released=false ⇒ new.lease_token@ == old(self).items[new.key].lease_token@
        //                              whenever the key is present & CAS would succeed
        //                              (heartbeat / soft-release)
        //
        // The E1 fix: `do_update_if`'s strengthened ensures now also
        // witnesses `vms.items@[new.key].is_released == expect_is_released`
        // on `Ok`, so the post-state invariant required by the trait is
        // immediate.
        match do_update_if(self, expect_rvn, expect_owner, expect_is_released, new) {
            Ok(()) => {
                proof {
                    self.items@ = self.items@.insert(new.key, *new);
                    if expect_is_released {
                        let new_val = self.ghost_next_lease_token_at(new.key) + 1;
                        self.next_lease_token@ = self.next_lease_token@.insert(new.key, new_val);
                    }
                }
                Ok(())
            }
            Err(e) => Err(e),
        }
    }

    fn delete_if(
        &mut self,
        key: &LockKey,
        expect_rvn: &uuid::Uuid,
        expect_owner: &String,
    ) -> (r: Result<(), StorageError>) {
        match do_delete_if(self, key, expect_rvn, expect_owner) {
            Ok(()) => {
                proof {
                    self.items@ = self.items@.remove(*key);
                }
                Ok(())
            }
            Err(e) => Err(e),
        }
    }
}

/// Smoke test that a generic caller bound over `VerifiedLockStorage` can be
/// monomorphized with `VerifiedMemStorage`. Mirrors the C2 smoke test and
/// confirms the trait impl wires up correctly — protocol bodies (acquire /
/// heartbeat / release) can be instantiated against the in-memory backend.
pub fn smoke_put_through_trait<S: VerifiedLockStorage>(
    storage: &mut S,
    item: &StoredLock,
) -> (r: Result<(), StorageError>)
    requires
        item.lease_token@ == old(storage).ghost_next_lease_token_at(item.key),
    ensures match r {
        Ok(()) => storage.ghost_items().dom().contains(item.key)
               && stored_lock_eq(storage.ghost_items()[item.key], *item),
        Err(_) => true,
    },
{
    storage.put_if_absent(item)
}

} // verus!
