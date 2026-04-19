//! Verus-annotated shadow of `ddb_lock_core::storage::LockStorage` and the
//! ambient types the protocol bodies reason over.
//!
//! This file is the ghost-state layer for the verify crate. It mirrors
//! `LockStorage` from `ddb-lock-core::storage`, adding spec functions and
//! ensures clauses that Verus reads. It is NOT what downstream crates call
//! into — the real `LockStorage` in `ddb-lock-core/src/storage.rs` is
//! unchanged. Concrete impls (`MemStorage`, `DynamoDbStorage`) will get
//! paired `VerifiedLockStorage` impls in Phase 1.7 (bridge-plan.md §12 C1/C2).
//!
//! # Type fidelity
//!
//! Types here use `u64` stand-ins for `Uuid`/`String`/`Instant`. Phase 1.5
//! (bridge-plan.md §12 A) replaces them with real types from
//! `ddb-lock-core::types`. Protocol bodies below parameterize over these
//! ghost types, so the migration is additive — not a rewrite.

use vstd::prelude::*;

verus! {

/// Shadow of `ddb_lock_core::storage::StorageError`. Kept separate from the
/// real error to avoid depending on `thiserror`'s `Box<dyn Error>` inside
/// verified code. Mapping to the real error happens at protocol-layer
/// wrappers when Phase 1.5 lands.
pub enum StorageError {
    ConditionalCheckFailed,
    Unavailable,
    Backend,
}

/// Composite key. Mirrors `LockKey { partition: String, sort: Option<String> }`
/// in `ddb-lock-core::types` with `u64` stand-ins (Phase 1.5 migrates).
#[derive(Copy, Clone)]
pub struct LockKey {
    pub partition: u64,
    pub sort: Option<u64>,
}

/// Persisted lock record. Mirrors `ddb_lock_core::types::StoredLock`. Missing
/// fields vs. real type (pending Phase 1.5): `data: Option<Vec<u8>>`,
/// `lease_duration: Duration` (here `lease_ms: u64`).
#[derive(Copy, Clone)]
pub struct StoredLock {
    pub key: LockKey,
    pub owner: u64,
    pub rvn: u64,
    pub lease_ms: u64,
    pub is_released: bool,
}

/// Client-side lock handle. Mirrors `ddb_lock_core::types::LockItem`.
/// `acquired_at: u64` stands in for `Instant` (Phase 1.5 migrates).
#[derive(Copy, Clone)]
pub struct LockItem {
    pub stored: StoredLock,
    pub acquired_at: u64,
}

/// Verus shadow trait for `LockStorage`. The four ensures families here are
/// the single source of truth that every subsequent protocol function
/// (acquire/heartbeat/release) consumes. Any backend (`MemStorage`,
/// `DynamoDbStorage`, or a test mock) that claims to implement this must
/// discharge these ensures — see Phase 1.7 for concrete impl proofs.
pub trait VerifiedLockStorage {
    /// Abstract view of storage contents. Every trait method's ensures is
    /// expressed as a transformation on this map.
    spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;

    /// Read. Returns the stored item at `key` if present. Cannot fail with
    /// `ConditionalCheckFailed` (there's no conditional on read).
    fn get(&self, key: LockKey) -> (r: Result<Option<StoredLock>, StorageError>)
        ensures match r {
            Ok(opt) => opt == (if self.ghost_items().dom().contains(key) {
                Some(self.ghost_items()[key])
            } else {
                None::<StoredLock>
            }),
            Err(StorageError::ConditionalCheckFailed) => false,
            Err(_) => true,
        };

    /// Conditional insert. Succeeds iff no item exists at `item.key`.
    fn put_if_absent(&mut self, item: StoredLock) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => !old(self).ghost_items().dom().contains(item.key)
                   && self.ghost_items() == old(self).ghost_items().insert(item.key, item),
            Err(StorageError::ConditionalCheckFailed) =>
                old(self).ghost_items().dom().contains(item.key)
             && self.ghost_items() == old(self).ghost_items(),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };

    /// Conditional replace. Succeeds iff the existing item's rvn + owner
    /// match the expectations. This is the fence-enforcing method —
    /// heartbeat rotates the RVN through it, release (soft) marks
    /// is_released through it, acquire's Case-2 takeover uses it.
    fn update_if(
        &mut self,
        expect_rvn: u64,
        expect_owner: u64,
        new: StoredLock,
    ) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => old(self).ghost_items().dom().contains(new.key)
                  && old(self).ghost_items()[new.key].rvn == expect_rvn
                  && old(self).ghost_items()[new.key].owner == expect_owner
                  && self.ghost_items() == old(self).ghost_items().insert(new.key, new),
            Err(StorageError::ConditionalCheckFailed) =>
                self.ghost_items() == old(self).ghost_items(),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };

    /// Conditional delete. Succeeds iff the existing item's rvn + owner
    /// match.  Used by hard-release (delete_on_release=true).
    fn delete_if(
        &mut self,
        key: LockKey,
        expect_rvn: u64,
        expect_owner: u64,
    ) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => old(self).ghost_items().dom().contains(key)
                  && old(self).ghost_items()[key].rvn == expect_rvn
                  && old(self).ghost_items()[key].owner == expect_owner
                  && self.ghost_items() == old(self).ghost_items().remove(key),
            Err(StorageError::ConditionalCheckFailed) =>
                self.ghost_items() == old(self).ghost_items(),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };
}

/// Smoke-test function that exercises a real VC (ensures the generic
/// caller is actually verified). Retained from the Phase 1.8 skeleton; the
/// protocol modules (`acquire`, `heartbeat`, `release`) are the full
/// exercise.
pub fn smoke_get<S: VerifiedLockStorage>(
    storage: &S,
    key: LockKey,
) -> (r: Result<bool, StorageError>)
    ensures match r {
        Ok(present) => present == storage.ghost_items().dom().contains(key),
        Err(_) => true,
    },
{
    match storage.get(key) {
        Ok(Some(_)) => Ok(true),
        Ok(None) => Ok(false),
        Err(e) => Err(e),
    }
}

} // verus!
