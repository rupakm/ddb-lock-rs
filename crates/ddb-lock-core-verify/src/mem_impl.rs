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
//! Methods do NOT call `MemStorage` directly from verified bodies. Instead
//! each method calls a thin `#[verifier::external_body]` shim
//! (`inner_get`, `inner_put_if_absent`, `inner_update_if`, `inner_delete_if`)
//! whose ensures clauses relate the Result to the current ghost `items@`.
//! The outer trait-impl methods — which ARE proven — compose these shims
//! with ghost-state updates to discharge the full trait ensures.
//!
//! # Trust boundary
//!
//! The four `inner_*` shims are the trust surface. Each has a short body that
//! calls exactly one `MemStorage::*` method. Reviewers audit:
//!   - `inner_get`'s body is `self.inner.get(real_key).map(...)` — matches
//!     the HashMap lookup.
//!   - `inner_put_if_absent`'s body is `self.inner.put_if_absent(real_item)`
//!     — MemStorage's own body checks `contains_key` then `insert`.
//!   - Analogously for `update_if`/`delete_if`.
//! The shim ensures accurately mirror those bodies. This is substantially
//! less trust than C2's whole-trait axiom.
//!
//! # What's proven vs axiomatized
//!
//! Axiomatized (external_body with ensures):
//!   - `new` — constructs a `VerifiedMemStorage` with empty ghost map; body
//!     calls `MemStorage::new()`.
//!   - `inner_get`, `inner_put_if_absent`, `inner_update_if`,
//!     `inner_delete_if` — one-line delegations to `MemStorage` with
//!     ensures that describe HashMap behavior w.r.t. our ghost map.
//!
//! Proven:
//!   - `VerifiedLockStorage::{get, put_if_absent, update_if, delete_if}` —
//!     outer trait impl bodies. Verus discharges the trait ensures from the
//!     shim ensures plus Map::insert / Map::remove axioms.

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

fn real_stored_to_verify(s: &real::StoredLock) -> StoredLock {
    StoredLock {
        key: real_lock_key_to_verify(&s.key),
        owner: s.owner.0.clone(),
        rvn: s.rvn.0,
        lease_duration: s.lease_duration,
        data: s.data.clone(),
        is_released: s.is_released,
    }
}

fn real_err_to_verify(e: real::StorageError) -> StorageError {
    match e {
        real::StorageError::ConditionalCheckFailed => StorageError::ConditionalCheckFailed,
        real::StorageError::Unavailable(_) => StorageError::Unavailable,
        real::StorageError::Backend(_) => StorageError::Backend,
    }
}

verus! {

/// Declare `MemStorage` opaque to Verus. Verus never inspects its fields;
/// all interaction goes through the external_body shims below.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMemStorage(MemStorage);

/// Verus-proven wrapper around the real `MemStorage`.
///
/// `items: Ghost<Map<LockKey, StoredLock>>` is the authoritative abstract
/// view that `ghost_items()` returns. The real HashMap inside `inner` is
/// required (by audit of the shim bodies) to agree with this ghost view.
pub struct VerifiedMemStorage {
    pub inner: MemStorage,
    pub items: Ghost<Map<LockKey, StoredLock>>,
}

impl VerifiedMemStorage {
    #[verifier::external_body]
    pub fn new() -> (r: Self)
        ensures r.ghost_items() == Map::<LockKey, StoredLock>::empty(),
    {
        Self {
            inner: MemStorage::new(),
            items: Ghost(Map::empty()),
        }
    }

    // ---------- Trusted shims around MemStorage ----------
    //
    // Each shim is `external_body` with an ensures clause that captures
    // what the underlying `MemStorage` method guarantees, expressed in
    // terms of our ghost `items@` view. The outer trait impl below uses
    // these ensures to discharge the trait ensures.

    #[verifier::external_body]
    fn inner_get(&self, key: &LockKey) -> (r: Result<Option<StoredLock>, StorageError>)
        ensures match r {
            Ok(Some(item)) => self.items@.dom().contains(*key)
                           && stored_lock_eq(item, self.items@[*key]),
            Ok(None) => !self.items@.dom().contains(*key),
            Err(StorageError::ConditionalCheckFailed) => false,
            Err(_) => true,
        },
    {
        let real_key = verify_lock_key_to_real(key);
        match self.inner.get(&real_key) {
            Ok(Some(real_stored)) => Ok(Some(real_stored_to_verify(&real_stored))),
            Ok(None) => Ok(None),
            Err(e) => Err(real_err_to_verify(e)),
        }
    }

    /// Shim for `MemStorage::put_if_absent`. The ensures clause describes
    /// how the post-state of `items@` relates to the pre-state — but since
    /// this method is `&self` on the wrapper (the real `MemStorage` uses
    /// interior mutability), we instead return a flag indicating the
    /// outcome, and have the caller update `items@` explicitly. See the
    /// outer `put_if_absent` for the composition.
    ///
    /// NOTE: the wrapper's trait `put_if_absent` takes `&mut self`, so the
    /// caller ghost-updates `self.items` after this call. The shim itself
    /// doesn't mutate `items` (it's `&self`).
    #[verifier::external_body]
    fn inner_put_if_absent(&self, item: &StoredLock) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => !self.items@.dom().contains(item.key),
            Err(StorageError::ConditionalCheckFailed) =>
                self.items@.dom().contains(item.key),
            Err(_) => true,
        },
    {
        let real_item = verify_stored_to_real(item);
        self.inner.put_if_absent(&real_item).map_err(real_err_to_verify)
    }

    #[verifier::external_body]
    fn inner_update_if(
        &self,
        expect_rvn: &uuid::Uuid,
        expect_owner: &String,
        new: &StoredLock,
    ) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => self.items@.dom().contains(new.key)
                   && self.items@[new.key].rvn == *expect_rvn
                   && self.items@[new.key].owner == *expect_owner,
            Err(StorageError::ConditionalCheckFailed) =>
                !self.items@.dom().contains(new.key)
                || self.items@[new.key].rvn != *expect_rvn
                || self.items@[new.key].owner != *expect_owner,
            Err(_) => true,
        },
    {
        let real_rvn = real::Rvn(*expect_rvn);
        let real_owner = real::OwnerName(expect_owner.clone());
        let real_new = verify_stored_to_real(new);
        self.inner
            .update_if(&real_rvn, &real_owner, &real_new)
            .map_err(real_err_to_verify)
    }

    #[verifier::external_body]
    fn inner_delete_if(
        &self,
        key: &LockKey,
        expect_rvn: &uuid::Uuid,
        expect_owner: &String,
    ) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => self.items@.dom().contains(*key)
                   && self.items@[*key].rvn == *expect_rvn
                   && self.items@[*key].owner == *expect_owner,
            Err(StorageError::ConditionalCheckFailed) =>
                !self.items@.dom().contains(*key)
                || self.items@[*key].rvn != *expect_rvn
                || self.items@[*key].owner != *expect_owner,
            Err(_) => true,
        },
    {
        let real_key = verify_lock_key_to_real(key);
        let real_rvn = real::Rvn(*expect_rvn);
        let real_owner = real::OwnerName(expect_owner.clone());
        self.inner
            .delete_if(&real_key, &real_rvn, &real_owner)
            .map_err(real_err_to_verify)
    }
}

impl VerifiedLockStorage for VerifiedMemStorage {
    open spec fn ghost_items(&self) -> Map<LockKey, StoredLock> {
        self.items@
    }

    fn get(&self, key: &LockKey) -> (r: Result<Option<StoredLock>, StorageError>) {
        self.inner_get(key)
    }

    fn put_if_absent(&mut self, item: &StoredLock) -> (r: Result<(), StorageError>) {
        match self.inner_put_if_absent(item) {
            Ok(()) => {
                proof {
                    self.items@ = self.items@.insert(item.key, *item);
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
        new: &StoredLock,
    ) -> (r: Result<(), StorageError>) {
        match self.inner_update_if(expect_rvn, expect_owner, new) {
            Ok(()) => {
                proof {
                    self.items@ = self.items@.insert(new.key, *new);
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
        match self.inner_delete_if(key, expect_rvn, expect_owner) {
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
    ensures match r {
        Ok(()) => storage.ghost_items().dom().contains(item.key)
               && stored_lock_eq(storage.ghost_items()[item.key], *item),
        Err(_) => true,
    },
{
    storage.put_if_absent(item)
}

} // verus!
