//! Heartbeat protocol.
//!
//! ```text
//!     heartbeat = send_heartbeat_request
//!               ; process_heartbeat (conditional update of RVN)
//!               ; recv_heartbeat_response (LockItem RVN + acquired_at refreshed)
//! ```

use crate::clock::Clock;
use crate::errors::HeartbeatError;
use crate::options::HeartbeatOptions;
use crate::storage::{LockStorage, StorageError};
use crate::types::{LockItem, Rvn, StoredLock};

pub fn heartbeat<S: LockStorage, C: Clock>(
    storage: &S,
    clock: &C,
    lock: &mut LockItem,
    opts: &HeartbeatOptions,
) -> Result<(), HeartbeatError> {
    let now = clock.now();
    if lock.is_expired(now) {
        return Err(HeartbeatError::LeaseExpired);
    }

    let new = StoredLock {
        rvn: Rvn::new(),
        data: match &opts.new_data {
            None => lock.stored.data.clone(),
            Some(v) => v.clone(),
        },
        ..lock.stored.clone()
    };

    match storage.update_if(&lock.stored.rvn, &lock.stored.owner, &new) {
        Ok(()) => {
            lock.stored = new;
            lock.acquired_at = now;
            Ok(())
        }
        Err(StorageError::ConditionalCheckFailed) => Err(HeartbeatError::OwnershipLost),
        Err(e) => Err(e.into()),
    }
}
