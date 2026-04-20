//! Verus-annotated shadow of `ddb_lock_core::protocol::release`.
//!
//! Phase 1.5 migrated. Discharges V5 (release clears or marks).

use vstd::prelude::*;

#[allow(unused_imports)]
use crate::real_types::*;

use crate::storage::*;

verus! {

pub enum ReleaseError {
    OwnershipLost,
    Storage(StorageError),
}

/// Mirrors `ddb_lock_core::options::ReleaseOptions`.
pub struct ReleaseOptions {
    pub new_data: Option<Option<Vec<u8>>>,
    pub best_effort: bool,
    pub delete_on_release: bool,
}

pub open spec fn apply_new_data_choice(
    existing: Option<Vec<u8>>,
    new_data: Option<Option<Vec<u8>>>,
) -> Option<Vec<u8>> {
    match new_data {
        None => existing,
        Some(v) => v,
    }
}

pub fn release<S: VerifiedLockStorage>(
    storage: &mut S,
    lock: &LockItem,
    opts: &ReleaseOptions,
) -> (r: Result<bool, ReleaseError>)
    // Protocol-level precondition (same as heartbeat): the lock handle's
    // `lease_token` stamp agrees with the storage row's stamp whenever
    // the CAS would succeed. Maintained ambiently by the client layer
    // (any `LockItem` returned by `acquire` or `heartbeat` on this
    // storage carries a matching stamp by construction).
    requires
        old(storage).ghost_items().dom().contains(lock.stored.key)
          && old(storage).ghost_items()[lock.stored.key].rvn == lock.stored.rvn
          && old(storage).ghost_items()[lock.stored.key].owner == lock.stored.owner
        ==> old(storage).ghost_items()[lock.stored.key].lease_token
            == lock.stored.lease_token,
    ensures
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items()
                   && (forall |k: LockKey| #[trigger] storage.ghost_next_lease_token_at(k)
                        == old(storage).ghost_next_lease_token_at(k)),
            Ok(_) => forall |k: LockKey| #[trigger] storage.ghost_next_lease_token_at(k)
                        == old(storage).ghost_next_lease_token_at(k),
        },

        // V5 hard-delete: Ok(true) + delete=true → entry removed.
        match r {
            Ok(true) if opts.delete_on_release =>
                !storage.ghost_items().dom().contains(lock.stored.key),
            _ => true,
        },

        // V5 soft-release.
        match r {
            Ok(true) if !opts.delete_on_release =>
                storage.ghost_items().dom().contains(lock.stored.key)
             && storage.ghost_items()[lock.stored.key].is_released == true
             && storage.ghost_items()[lock.stored.key].owner == lock.stored.owner
             && storage.ghost_items()[lock.stored.key].rvn == lock.stored.rvn
             && option_vec_u8_eq(
                    storage.ghost_items()[lock.stored.key].data,
                    apply_new_data_choice(lock.stored.data, opts.new_data)),
            _ => true,
        },

        match r {
            Ok(false) => opts.best_effort && storage.ghost_items() == old(storage).ghost_items(),
            _ => true,
        },
{
    let outcome = if opts.delete_on_release {
        storage.delete_if(&lock.stored.key, &lock.stored.rvn, &lock.stored.owner)
    } else {
        let new_data = match &opts.new_data {
            None => lock.stored.data.clone(),
            Some(v) => v.clone(),
        };
        let new_stored = StoredLock {
            key: lock.stored.key.clone(),
            owner: lock.stored.owner.clone(),
            rvn: lock.stored.rvn,
            lease_duration: lock.stored.lease_duration,
            data: new_data,
            is_released: true,
            // Soft-release preserves the incoming lease_token stamp; the
            // ghost counter is unchanged (update_if with takeover=false).
            lease_token: lock.stored.lease_token,
        };
        storage.update_if(
            &lock.stored.rvn,
            &lock.stored.owner,
            false,
            &new_stored,
        )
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
