// ddb-lock-core/src/protocol/heartbeat.rs
//! Heartbeat protocol — filled in Task A10.

use crate::clock::Clock;
use crate::errors::HeartbeatError;
use crate::options::HeartbeatOptions;
use crate::storage::LockStorage;
use crate::types::LockItem;

/// Stub — will be replaced in Task A10.
#[allow(dead_code, unused_variables)]
pub fn heartbeat<S: LockStorage, C: Clock>(
    storage: &S,
    clock: &C,
    lock: &mut LockItem,
    opts: &HeartbeatOptions,
) -> Result<(), HeartbeatError> {
    unimplemented!("heartbeat lands in Task A10")
}
