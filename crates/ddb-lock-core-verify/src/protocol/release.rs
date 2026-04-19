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

#[allow(unused_imports)]
use crate::real_types::*;

use crate::storage::{LockItem, StoredLock, StorageError, VerifiedLockStorage};

verus! {

/// Protocol-layer error surface for release. Mirrors
/// `ddb_lock_core::errors::ReleaseError`.
pub enum ReleaseError {
    OwnershipLost,
    Storage(StorageError),
}

/// Mirrors `ddb_lock_core::options::ReleaseOptions`. `new_data` is the same
/// tri-state as `HeartbeatOptions::new_data` — soft-release can leave a
/// "final state" payload in the is_released record so that hot-reconnect
/// or observers can read it.
pub struct ReleaseOptions {
    pub new_data: Option<Option<u64>>,
    pub best_effort: bool,
    pub delete_on_release: bool,
}

/// Pure spec helper: apply the tri-state `new_data` operator.
pub open spec fn apply_new_data(existing: Option<u64>, new_data: Option<Option<u64>>) -> Option<u64> {
    match new_data {
        None => existing,
        Some(v) => v,
    }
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
    opts: &ReleaseOptions,
) -> (r: Result<bool, ReleaseError>)
    ensures
        // On Err, storage is unchanged.
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items(),
            Ok(_) => true,
        },

        // V5 hard-delete: Ok(true) + delete=true → entry removed.
        match r {
            Ok(true) if opts.delete_on_release =>
                !storage.ghost_items().dom().contains(lock.stored.key),
            _ => true,
        },

        // V5 soft-release: Ok(true) + delete=false → entry marked
        // is_released, owner + rvn preserved, data updated per tri-state opts.
        match r {
            Ok(true) if !opts.delete_on_release =>
                storage.ghost_items().dom().contains(lock.stored.key)
             && storage.ghost_items()[lock.stored.key].is_released == true
             && storage.ghost_items()[lock.stored.key].owner == lock.stored.owner
             && storage.ghost_items()[lock.stored.key].rvn == lock.stored.rvn
             && storage.ghost_items()[lock.stored.key].data
                    == apply_new_data(lock.stored.data, opts.new_data),
            _ => true,
        },

        // Ok(false) only reachable when best_effort=true (CCF swallowed);
        // storage in that case is unchanged.
        match r {
            Ok(false) => opts.best_effort && storage.ghost_items() == old(storage).ghost_items(),
            _ => true,
        },
{
    let outcome = if opts.delete_on_release {
        storage.delete_if(lock.stored.key, lock.stored.rvn, lock.stored.owner)
    } else {
        let new_data = match opts.new_data {
            None => lock.stored.data,
            Some(v) => v,
        };
        let new_stored = StoredLock {
            is_released: true,
            rvn: lock.stored.rvn, // soft-release keeps RVN for hot-reconnect
            data: new_data,
            ..lock.stored
        };
        storage.update_if(lock.stored.rvn, lock.stored.owner, new_stored)
    };

    match outcome {
        Ok(()) => Ok(true),
        Err(StorageError::ConditionalCheckFailed) => {
            if opts.best_effort {
                Ok(false)
            } else {
                Err(ReleaseError::OwnershipLost)
            }
        }
        Err(e) => Err(ReleaseError::Storage(e)),
    }
}

} // verus!
