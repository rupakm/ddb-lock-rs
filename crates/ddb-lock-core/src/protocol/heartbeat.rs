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
    // Local short-circuit: reject obviously-stale handles before touching
    // storage. The storage-level CAS (update_if with expect_is_released=false)
    // now also enforces `is_released=false` at the row level, which is the
    // authoritative E1 fix — even if this local check were bypassed (e.g., a
    // clone of the pre-release handle), the storage write still rejects.
    if lock.stored.is_released {
        return Err(HeartbeatError::OwnershipLost);
    }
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

    // `expect_is_released=false`: heartbeat operates on a live row. If a
    // concurrent soft-release already flipped the row, the CAS rejects
    // (rather than silently resurrecting).
    match storage.update_if(&lock.stored.rvn, &lock.stored.owner, false, &new) {
        Ok(()) => {
            lock.stored = new;
            lock.acquired_at = now;
            Ok(())
        }
        Err(StorageError::ConditionalCheckFailed) => Err(HeartbeatError::OwnershipLost),
        Err(e) => Err(e.into()),
    }
}
