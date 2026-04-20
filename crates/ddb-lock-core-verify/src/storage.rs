//! Verus-annotated shadow of `ddb_lock_core::storage::LockStorage` and the
//! ambient types the protocol bodies reason over.
//!
//! This file is the ghost-state layer for the verify crate. It mirrors
//! `LockStorage` from `ddb-lock-core::storage`, adding spec functions and
//! ensures clauses that Verus reads. The real `LockStorage` in
//! `ddb-lock-core/src/storage.rs` is unchanged. Concrete impls
//! (`MemStorage`, `DynamoDbStorage`) will get paired `VerifiedLockStorage`
//! impls in Phase 1.7 (bridge-plan.md §12 C1/C2).
//!
//! # Type fidelity — Phase 1.5 (COMPLETE)
//!
//! All fields now use real types from `ddb-lock-core::types`:
//! - `LockKey.partition: String`, `sort: Option<String>`
//! - `StoredLock.owner: String` (represents `OwnerName(pub String)`)
//! - `StoredLock.rvn: Uuid`
//! - `StoredLock.lease_duration: Duration`
//! - `StoredLock.data: Option<Vec<u8>>`
//! - `LockItem.acquired_at: Instant`
//!
//! Because `String` and `Vec<u8>` are not `Copy`, `StoredLock`/`LockKey`/
//! `LockItem` are `Clone`-only. `Clone` is hand-rolled inside `verus! { }`
//! with explicit ensures (the plan's Blocker 1 idiom). Trait signatures
//! pass `&T` (Blocker 3). Struct equality uses the custom
//! `stored_lock_eq` predicate rather than `==` (Blocker 2 Approach B)
//! because `Option<Vec<u8>>::clone` doesn't give us structural `==`.

use vstd::prelude::*;

#[allow(unused_imports)]
use crate::real_types::*;

use std::time::{Duration, Instant};
use uuid::Uuid;

verus! {

/// Shadow of `ddb_lock_core::storage::StorageError`.
pub enum StorageError {
    ConditionalCheckFailed,
    Unavailable,
    Backend,
}

/// Composite key. Mirrors `ddb_lock_core::types::LockKey`.
#[derive(Debug, PartialEq, Eq)]
pub struct LockKey {
    pub partition: String,
    pub sort: Option<String>,
}

impl Clone for LockKey {
    fn clone(&self) -> (res: Self)
        ensures res == *self,
    {
        LockKey {
            partition: self.partition.clone(),
            sort: self.sort.clone(),
        }
    }
}

/// Persisted lock record. Mirrors `ddb_lock_core::types::StoredLock`.
///
/// The `lease_token` ghost field is verify-crate-only — it compiles away
/// under `cargo build` because `Ghost<_>` has no runtime representation.
/// It is the stamp used to bridge to Leslie's `nextToken` counter: every
/// successful `acquire` writes a row whose `lease_token` equals the
/// pre-acquire value of `VerifiedLockStorage::ghost_next_lease_token`;
/// every successful `heartbeat` preserves the pre-lock row's
/// `lease_token` under rotation. This lets the Lean refinement layer
/// define `leaseToken : StoredLock → Nat` as a field projection rather
/// than axiomatizing `rvnToNat : Rvn → Nat`.
///
/// No `#[derive(Debug)]` because `Ghost<nat>` does not implement
/// `Debug` (it has no runtime representation). Debug is not load-bearing
/// anywhere in the verify crate.
pub struct StoredLock {
    pub key: LockKey,
    pub owner: String,
    pub rvn: Uuid,
    pub lease_duration: Duration,
    pub data: Option<Vec<u8>>,
    pub is_released: bool,
    pub lease_token: Ghost<nat>,
}

/// Spec-level equality for `Option<Vec<u8>>`. Needed because `Vec<u8>::clone`
/// gives `c@ == v@` (view equality) but not structural `==`, and
/// `Option<Vec<u8>>::clone` doesn't lift that through to structural `==`.
pub open spec fn option_vec_u8_eq(a: Option<Vec<u8>>, b: Option<Vec<u8>>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x@ == y@,
        _ => false,
    }
}

/// Spec-level equality for `StoredLock`. Composes field-level equalities,
/// routing `data: Option<Vec<u8>>` through `option_vec_u8_eq`. Used in
/// trait ensures where `==` on `StoredLock` would otherwise require proof
/// obligations that `Option<Vec<u8>>::clone` can't discharge.
pub open spec fn stored_lock_eq(a: StoredLock, b: StoredLock) -> bool {
    &&& a.key == b.key
    &&& a.owner == b.owner
    &&& a.rvn == b.rvn
    &&& a.lease_duration == b.lease_duration
    &&& option_vec_u8_eq(a.data, b.data)
    &&& a.is_released == b.is_released
    &&& a.lease_token == b.lease_token
}

impl Clone for StoredLock {
    fn clone(&self) -> (res: Self)
        ensures stored_lock_eq(res, *self),
    {
        StoredLock {
            key: self.key.clone(),
            owner: self.owner.clone(),
            rvn: self.rvn,
            lease_duration: self.lease_duration,
            data: self.data.clone(),
            is_released: self.is_released,
            lease_token: self.lease_token,
        }
    }
}

/// Client-side lock handle. Mirrors `ddb_lock_core::types::LockItem`.
/// No `#[derive(Debug)]` — `StoredLock` no longer implements `Debug`
/// because its `lease_token: Ghost<nat>` field has no runtime representation.
pub struct LockItem {
    pub stored: StoredLock,
    pub acquired_at: Instant,
}

impl Clone for LockItem {
    fn clone(&self) -> (res: Self)
        ensures
            stored_lock_eq(res.stored, self.stored),
            res.acquired_at == self.acquired_at,
    {
        LockItem {
            stored: self.stored.clone(),
            acquired_at: self.acquired_at,
        }
    }
}

impl LockItem {
    /// Spec-level expiration predicate. Real code:
    /// `now.saturating_duration_since(acquired_at) > lease_duration`.
    /// Instant/Duration arithmetic is opaque; axiomatized.
    pub uninterp spec fn is_expired_spec(&self, now: Instant) -> bool;

    /// Executable expiration check.
    #[verifier::external_body]
    pub fn is_expired(&self, now: Instant) -> (r: bool)
        ensures r == self.is_expired_spec(now),
    {
        now.saturating_duration_since(self.acquired_at) > self.stored.lease_duration
    }
}

/// Verus shadow trait for `LockStorage`. Uses `&T` parameters to match
/// `ddb_lock_core::storage::LockStorage`. Ensures use `stored_lock_eq`
/// where structural `==` on `StoredLock` would fail (see plan Blocker 2).
///
/// # Ghost lease-token counter (Phase 3 soundness fix, multi-key lift)
///
/// The `ghost_next_lease_token_at(k)` spec fn reports the current value
/// of a monotonic counter *per lock key*. Every `put_if_absent` and every
/// takeover `update_if` bumps the counter at the target key and leaves
/// all other keys' counters untouched. It is a pure ghost — it has no
/// runtime representation and is not observable from production code.
///
/// The counter serves as the bridge to Leslie's `nextToken`: the Lean
/// refinement layer defines `StoredLock.leaseToken = sl.lease_token@`
/// as a field projection and proves `SimRelV2.nextToken_coherence` as
/// a provable theorem rather than an axiom. Every successful acquire at
/// key `k` stamps its new `StoredLock` with `lease_token = old_counter_at_k`,
/// and every successful heartbeat preserves the incoming lock's
/// `lease_token` under rotation.
///
/// Heartbeat's `update_if` must NOT bump the counter (so
/// `nextToken` is preserved under Leslie's `processHeartbeat`), while
/// acquire's takeover `update_if` MUST bump it at its target key. We
/// distinguish the two with the `takeover: Ghost<bool>` flag — spec-only;
/// the runtime path is identical for both callers.
///
/// # Multi-key lift (2026-04-19)
///
/// The counter was previously a single `nat` shared across all keys.
/// This worked for the single-key refinement but forced a `primaryKey`
/// axiom on the Lean side. With the per-key counter the Lean refinement
/// generalises to `∀ k, ddb_lock_rs_writes_serialized_at k` — each key
/// carries its own independent Leslie-state image.
pub trait VerifiedLockStorage {
    spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;

    /// Per-key monotonic ghost counter used to stamp fresh
    /// `StoredLock.lease_token` values. Incremented by one on every
    /// successful `put_if_absent` and every successful `update_if` with
    /// `takeover = true` at the target key (i.e. acquire's takeover
    /// path). All non-target keys' counters are preserved. Preserved
    /// by `update_if` with `takeover = false` (heartbeat) and by
    /// `delete_if` / `get` at every key.
    spec fn ghost_next_lease_token_at(&self, k: LockKey) -> nat;

    fn get(&self, key: &LockKey) -> (r: Result<Option<StoredLock>, StorageError>)
        ensures match r {
            Ok(Some(item)) => self.ghost_items().dom().contains(*key)
                           && stored_lock_eq(item, self.ghost_items()[*key]),
            Ok(None) => !self.ghost_items().dom().contains(*key),
            Err(StorageError::ConditionalCheckFailed) => false,
            Err(_) => true,
        };

    fn put_if_absent(&mut self, item: &StoredLock) -> (r: Result<(), StorageError>)
        // The caller must stamp `item` with the current counter value
        // at its key; this binds the ghost invariant that a row's
        // `lease_token` equals the value of the per-key counter at the
        // time the row was installed.
        requires
            item.lease_token@ == old(self).ghost_next_lease_token_at(item.key),
        ensures match r {
            Ok(()) => !old(self).ghost_items().dom().contains(item.key)
                   && self.ghost_items().dom().contains(item.key)
                   && stored_lock_eq(self.ghost_items()[item.key], *item)
                   && (forall |k: LockKey| #[trigger] self.ghost_items().dom().contains(k)
                        ==> k == item.key
                         || (old(self).ghost_items().dom().contains(k)
                          && self.ghost_items()[k] == old(self).ghost_items()[k]))
                   // Per-key counter: bump at item.key, preserve elsewhere.
                   && self.ghost_next_lease_token_at(item.key)
                      == old(self).ghost_next_lease_token_at(item.key) + 1
                   && (forall |k: LockKey| k != item.key
                        ==> #[trigger] self.ghost_next_lease_token_at(k)
                            == old(self).ghost_next_lease_token_at(k)),
            Err(StorageError::ConditionalCheckFailed) =>
                old(self).ghost_items().dom().contains(item.key)
             && self.ghost_items() == old(self).ghost_items()
             && (forall |k: LockKey| #[trigger] self.ghost_next_lease_token_at(k)
                    == old(self).ghost_next_lease_token_at(k)),
            Err(_) => self.ghost_items() == old(self).ghost_items()
                   && (forall |k: LockKey| #[trigger] self.ghost_next_lease_token_at(k)
                        == old(self).ghost_next_lease_token_at(k)),
        };

    fn update_if(
        &mut self,
        expect_rvn: &Uuid,
        expect_owner: &String,
        expect_is_released: bool,
        new: &StoredLock,
    ) -> (r: Result<(), StorageError>)
        // `expect_is_released` (added 2026-04-19) drives both the runtime
        // CAS — see `ddb_lock_core::LockStorage::update_if`'s docstring
        // for the E1 fix — and the ghost counter semantics here:
        //
        //   * expect_is_released = true  ⇒ acquire's takeover path:
        //     pre-state row has `is_released = true`; we bump the
        //     counter *at new.key* by one (and preserve elsewhere) and
        //     require `new.lease_token == old.counter_at_new.key`.
        //
        //   * expect_is_released = false ⇒ heartbeat / soft-release path:
        //     pre-state row has `is_released = false`; we preserve all
        //     counters and require the stamp to equal the pre-row's
        //     (when the CAS would succeed, i.e. rvn + owner + released
        //     all match).
        //
        // Both the strengthened runtime CAS and the existing ghost
        // invariants converge on the same bool — making the Lean
        // refinement's "heartbeat can't race with soft-release" claim
        // (E1) provable from the contract alone.
        requires
            if expect_is_released {
                new.lease_token@ == old(self).ghost_next_lease_token_at(new.key)
            } else {
                old(self).ghost_items().dom().contains(new.key)
                 && old(self).ghost_items()[new.key].rvn == *expect_rvn
                 && old(self).ghost_items()[new.key].owner == *expect_owner
                 && old(self).ghost_items()[new.key].is_released == false
                ==> new.lease_token@ == old(self).ghost_items()[new.key].lease_token@
            },
        ensures match r {
            Ok(()) => old(self).ghost_items().dom().contains(new.key)
                  && old(self).ghost_items()[new.key].rvn == *expect_rvn
                  && old(self).ghost_items()[new.key].owner == *expect_owner
                  // E1 fix: CAS witness also pins the pre-state's
                  // `is_released` flag to the caller's expectation.
                  && old(self).ghost_items()[new.key].is_released == expect_is_released
                  && self.ghost_items().dom().contains(new.key)
                  && stored_lock_eq(self.ghost_items()[new.key], *new)
                  && (forall |k: LockKey| #[trigger] self.ghost_items().dom().contains(k)
                        ==> k == new.key
                         || (old(self).ghost_items().dom().contains(k)
                          && self.ghost_items()[k] == old(self).ghost_items()[k]))
                  // Per-key counter behavior depends on expect_is_released:
                  //   true  ⇒ acquire takeover path: bump at new.key,
                  //           preserve elsewhere.
                  //   false ⇒ heartbeat / soft-release preserve path:
                  //           all counters unchanged.
                  && (if expect_is_released {
                        self.ghost_next_lease_token_at(new.key)
                           == old(self).ghost_next_lease_token_at(new.key) + 1
                      } else {
                        self.ghost_next_lease_token_at(new.key)
                           == old(self).ghost_next_lease_token_at(new.key)
                      })
                  && (forall |k: LockKey| k != new.key
                        ==> #[trigger] self.ghost_next_lease_token_at(k)
                            == old(self).ghost_next_lease_token_at(k)),
            Err(StorageError::ConditionalCheckFailed) =>
                self.ghost_items() == old(self).ghost_items()
             && (forall |k: LockKey| #[trigger] self.ghost_next_lease_token_at(k)
                    == old(self).ghost_next_lease_token_at(k)),
            Err(_) => self.ghost_items() == old(self).ghost_items()
                   && (forall |k: LockKey| #[trigger] self.ghost_next_lease_token_at(k)
                        == old(self).ghost_next_lease_token_at(k)),
        };

    fn delete_if(
        &mut self,
        key: &LockKey,
        expect_rvn: &Uuid,
        expect_owner: &String,
    ) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => old(self).ghost_items().dom().contains(*key)
                  && old(self).ghost_items()[*key].rvn == *expect_rvn
                  && old(self).ghost_items()[*key].owner == *expect_owner
                  && !self.ghost_items().dom().contains(*key)
                  && (forall |k: LockKey| #[trigger] self.ghost_items().dom().contains(k)
                        ==> k != *key
                         && old(self).ghost_items().dom().contains(k)
                         && self.ghost_items()[k] == old(self).ghost_items()[k])
                  && (forall |k: LockKey| #[trigger] self.ghost_next_lease_token_at(k)
                        == old(self).ghost_next_lease_token_at(k)),
            Err(StorageError::ConditionalCheckFailed) =>
                self.ghost_items() == old(self).ghost_items()
             && (forall |k: LockKey| #[trigger] self.ghost_next_lease_token_at(k)
                    == old(self).ghost_next_lease_token_at(k)),
            Err(_) => self.ghost_items() == old(self).ghost_items()
                   && (forall |k: LockKey| #[trigger] self.ghost_next_lease_token_at(k)
                        == old(self).ghost_next_lease_token_at(k)),
        };
}

} // verus!
