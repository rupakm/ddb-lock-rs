//! Release protocol.
//!
//! ```text
//!     release = send_release_request
//!             ; process_release (conditional delete OR conditional soft-release update)
//!             ; recv_release_response (drop LockItem)
//! ```

use crate::errors::ReleaseError;
use crate::options::ReleaseOptions;
use crate::storage::{LockStorage, StorageError};
use crate::types::{LockItem, StoredLock};

/// Returns `Ok(true)` if the release was accepted by storage, `Ok(false)` if
/// `best_effort=true` swallowed an OwnershipLost condition.
pub fn release<S: LockStorage>(
    storage: &S,
    lock: &LockItem,
    delete_on_release: bool,
    opts: &ReleaseOptions,
) -> Result<bool, ReleaseError> {
    let outcome = if delete_on_release {
        storage.delete_if(&lock.stored.key, &lock.stored.rvn, &lock.stored.owner)
    } else {
        let new = StoredLock {
            is_released: true,
            data: match &opts.new_data {
                None => lock.stored.data.clone(),
                Some(v) => v.clone(),
            },
            rvn: lock.stored.rvn, // soft-release keeps RVN; item stays claimable by re-acquire
            ..lock.stored.clone()
        };
        // `expect_is_released=false`: soft-release transitions a live row.
        // If the row is already soft-released (e.g. a concurrent release won
        // the race), the CAS rejects here and `best_effort` handling below
        // decides whether the error is swallowed.
        storage.update_if(&lock.stored.rvn, &lock.stored.owner, false, &new)
    };

    match outcome {
        Ok(()) => Ok(true),
        Err(StorageError::ConditionalCheckFailed) if opts.best_effort => Ok(false),
        Err(StorageError::ConditionalCheckFailed) => Err(ReleaseError::OwnershipLost),
        Err(e) => Err(e.into()),
    }
}
