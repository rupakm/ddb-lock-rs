// ddb-lock-client/src/tracking.rs
use ddb_lock_core::{
    protocol, Clock, HeartbeatError, HeartbeatOptions, LockItem, LockKey, LockStorage,
};
use parking_lot::Mutex;
use std::collections::HashMap;
use std::sync::Arc;

/// Shared map of locks currently owned by this client.
#[derive(Debug, Clone, Default)]
pub struct HeldLocks {
    inner: Arc<Mutex<HashMap<LockKey, LockItem>>>,
}

impl HeldLocks {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&self, item: LockItem) {
        self.inner.lock().insert(item.stored.key.clone(), item);
    }

    pub fn remove(&self, key: &LockKey) -> Option<LockItem> {
        self.inner.lock().remove(key)
    }

    pub fn contains(&self, key: &LockKey) -> bool {
        self.inner.lock().contains_key(key)
    }

    pub fn keys(&self) -> Vec<LockKey> {
        self.inner.lock().keys().cloned().collect()
    }

    /// Heartbeat a held lock under the held-locks lock, so the tracked
    /// `LockItem` gets updated in place. Returns the protocol result.
    pub fn heartbeat_in_place<S: LockStorage, C: Clock>(
        &self,
        key: &LockKey,
        storage: &S,
        clock: &C,
        opts: &HeartbeatOptions,
    ) -> Result<(), HeartbeatError> {
        let mut guard = self.inner.lock();
        match guard.get_mut(key) {
            Some(item) => protocol::heartbeat(storage, clock, item, opts),
            None => Err(HeartbeatError::OwnershipLost),
        }
    }
}
