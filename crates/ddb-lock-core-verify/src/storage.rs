//! Verus-annotated shadow of `ddb_lock_core::storage::LockStorage`.
//!
//! This file mirrors the `LockStorage` trait from `ddb-lock-core`, adding
//! spec functions and ensures clauses that the verus verifier reads. It is
//! NOT what downstream crates call into — the real `LockStorage` is
//! unchanged in `ddb-lock-core/src/storage.rs`. Concrete impls
//! (`MemStorage`, `DynamoDbStorage`) will get paired `VerifiedLockStorage`
//! impls in later sub-phases; see bridge-plan.md §12 Phase 1.7.
//!
//! Current scope (Phase 1.8 validation): minimal skeleton to prove
//! end-to-end that (a) `cargo build` passes this crate as plain Rust, and
//! (b) `cargo verus verify` finds and verifies it.

use vstd::prelude::*;

verus! {

/// Shadow of `ddb_lock_core::storage::StorageError` in the Verus universe.
/// Kept separate from the real error to avoid depending on `thiserror`'s
/// `Box<dyn Error>` inside verified code. Mapping to the real error happens
/// at protocol-layer wrappers (Phase 1.6).
pub enum StorageError {
    ConditionalCheckFailed,
    Unavailable,
    Backend,
}

/// Ghost-state abstraction for a lock entry. Mirrors `StoredLock` in
/// `ddb-lock-core::types` but uses `u64` stand-ins for `Uuid`/`String`/
/// `Instant` pending real-type migration (bridge-plan.md §12 Phase 1.5).
pub struct StoredLock {
    pub key: u64,
    pub owner: u64,
    pub rvn: u64,
    pub lease_ms: u64,
    pub is_released: bool,
}

/// Verus shadow trait for `LockStorage`. Protocol bodies (acquire /
/// heartbeat / release) will parameterize over this in follow-up work.
pub trait VerifiedLockStorage {
    spec fn ghost_items(&self) -> Map<u64, StoredLock>;

    fn get(&self, key: u64) -> (r: Result<Option<StoredLock>, StorageError>)
        ensures match r {
            Ok(opt) => opt == (if self.ghost_items().dom().contains(key) {
                Some(self.ghost_items()[key])
            } else {
                None::<StoredLock>
            }),
            Err(StorageError::ConditionalCheckFailed) => false,
            Err(_) => true,
        };

    fn put_if_absent(&mut self, item: StoredLock) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => !old(self).ghost_items().dom().contains(item.key)
                   && self.ghost_items() == old(self).ghost_items().insert(item.key, item),
            Err(StorageError::ConditionalCheckFailed) =>
                old(self).ghost_items().dom().contains(item.key)
             && self.ghost_items() == old(self).ghost_items(),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };
}

/// Smoke-test function that exercises a real VC (ensures the generic
/// caller is actually verified). If this compiles with 0 errors and at
/// least 1 verified, the end-to-end verify workflow is real.
///
/// Returns `Ok(true)` if `key` is present in the ghost map, `Ok(false)` if
/// absent, `Err(_)` on storage failure. Because `VerifiedLockStorage::get`
/// cannot fail with `ConditionalCheckFailed`, the `Err` branch only covers
/// transient/backend errors and we pass those through.
pub fn smoke_get<S: VerifiedLockStorage>(
    storage: &S,
    key: u64,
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
