// Prototype 13: Verus-annotated release.
//
// Mirrors ddb-lock-core::protocol::release. Encodes §3/V5:
//   - delete_on_release=true + Ok(true): post-storage has no entry at lock.key.
//   - delete_on_release=false + Ok(true): post-storage has entry at lock.key
//     with is_released=true, same owner, same RVN (soft-release keeps RVN for
//     hot-reconnect semantics — see acquire_refines obligation in the bridge plan).
//   - CCF + best_effort: return Ok(false), storage unchanged.
//   - CCF + !best_effort: return Err(OwnershipLost), storage unchanged.
//   - Other storage error: propagate, storage unchanged.

use vstd::prelude::*;

verus! {

#[derive(Copy, Clone)]
pub struct LockKey {
    pub partition: u64,
    pub sort: Option<u64>,
}

#[derive(Copy, Clone)]
pub struct StoredLock {
    pub key: LockKey,
    pub owner: u64,
    pub rvn: u64,
    pub lease_ms: u64,
    pub is_released: bool,
}

#[derive(Copy, Clone)]
pub struct LockItem {
    pub stored: StoredLock,
    pub acquired_at: u64,
}

pub enum StorageError {
    ConditionalCheckFailed,
    Unavailable,
    Backend,
}

pub enum ReleaseError {
    OwnershipLost,
    Storage(StorageError),
}

pub trait VerifiedLockStorage {
    spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;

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

// Release: if delete=true, remove entry. If delete=false, soft-release
// (mark is_released=true, keep RVN for hot-reconnect).
// best_effort: on CCF, return Ok(false) instead of Err(OwnershipLost).
pub fn release<S: VerifiedLockStorage>(
    storage: &mut S,
    lock: &LockItem,
    delete_on_release: bool,
    best_effort: bool,
) -> (r: Result<bool, ReleaseError>)
    ensures
        // On Err, storage unchanged.
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items(),
            Ok(_) => true,
        },

        // V5 hard-delete: Ok(true) + delete=true → entry removed.
        match r {
            Ok(true) if delete_on_release => !storage.ghost_items().dom().contains(lock.stored.key),
            _ => true,
        },

        // V5 soft-release: Ok(true) + delete=false → entry marked is_released.
        match r {
            Ok(true) if !delete_on_release =>
                storage.ghost_items().dom().contains(lock.stored.key)
             && storage.ghost_items()[lock.stored.key].is_released == true
             && storage.ghost_items()[lock.stored.key].owner == lock.stored.owner
             && storage.ghost_items()[lock.stored.key].rvn == lock.stored.rvn,
            _ => true,
        },

        // Ok(false) is reachable only when best_effort=true (CCF swallowed);
        // storage in that case is unchanged.
        match r {
            Ok(false) => best_effort && storage.ghost_items() == old(storage).ghost_items(),
            _ => true,
        },
{
    let outcome = if delete_on_release {
        storage.delete_if(lock.stored.key, lock.stored.rvn, lock.stored.owner)
    } else {
        let new_stored = StoredLock {
            is_released: true,
            rvn: lock.stored.rvn, // soft-release keeps RVN
            ..lock.stored
        };
        storage.update_if(lock.stored.rvn, lock.stored.owner, new_stored)
    };

    match outcome {
        Ok(()) => Ok(true),
        Err(StorageError::ConditionalCheckFailed) => {
            if best_effort {
                Ok(false)
            } else {
                Err(ReleaseError::OwnershipLost)
            }
        }
        Err(e) => Err(ReleaseError::Storage(e)),
    }
}

} // verus!

fn main() {}
