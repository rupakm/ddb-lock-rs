//! Verus-annotated shadow of `ddb_lock_core::protocol::release`.
//!
//! Discharges ensures V5 (release clears or marks) from bridge-plan.md §3.
//! Four cases:
//!
//! - `delete_on_release=true` + `Ok(true)`: entry removed.
//! - `delete_on_release=false` + `Ok(true)`: entry marked `is_released=true`
//!   with the same owner/RVN (soft-release keeps RVN so hot-reconnect in
//!   `acquire_refines` can succeed).
//! - CCF + `best_effort=true`: `Ok(false)`, storage unchanged.
//! - CCF + `best_effort=false`: `Err(OwnershipLost)`, storage unchanged.
//! - Other storage error: propagate, storage unchanged.
//!
//! Ported from `verus-prototype/13_release.rs` with shared types
//! consolidated into `crate::storage`.

use vstd::prelude::*;

use crate::storage::{LockItem, StoredLock, StorageError, VerifiedLockStorage};

verus! {

/// Protocol-layer error surface for release. Mirrors
/// `ddb_lock_core::errors::ReleaseError`.
pub enum ReleaseError {
    OwnershipLost,
    Storage(StorageError),
}

/// Release a held lock. Two modes:
///
/// - **Hard release** (`delete_on_release=true`): delete the entry via
///   `delete_if`. The next acquirer of this key goes through Case 1.
/// - **Soft release** (`delete_on_release=false`): mark `is_released=true`
///   while preserving the RVN (update via `update_if`). Hot-reconnect from
///   the same owner is possible via acquire Case-2.
///
/// `best_effort=true` swallows CCF as `Ok(false)` (the lock was already
/// gone or stolen before this call — not usually a caller error). `false`
/// surfaces CCF as `Err(OwnershipLost)`.
pub fn release<S: VerifiedLockStorage>(
    storage: &mut S,
    lock: &LockItem,
    delete_on_release: bool,
    best_effort: bool,
) -> (r: Result<bool, ReleaseError>)
    ensures
        // On Err, storage is unchanged.
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items(),
            Ok(_) => true,
        },

        // V5 hard-delete: Ok(true) + delete=true → entry removed.
        match r {
            Ok(true) if delete_on_release =>
                !storage.ghost_items().dom().contains(lock.stored.key),
            _ => true,
        },

        // V5 soft-release: Ok(true) + delete=false → entry marked
        // is_released, owner + rvn preserved.
        match r {
            Ok(true) if !delete_on_release =>
                storage.ghost_items().dom().contains(lock.stored.key)
             && storage.ghost_items()[lock.stored.key].is_released == true
             && storage.ghost_items()[lock.stored.key].owner == lock.stored.owner
             && storage.ghost_items()[lock.stored.key].rvn == lock.stored.rvn,
            _ => true,
        },

        // Ok(false) only reachable when best_effort=true (CCF swallowed);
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
            rvn: lock.stored.rvn, // soft-release keeps RVN for hot-reconnect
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
