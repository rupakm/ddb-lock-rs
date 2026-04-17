// ddb-lock-client/src/tracking.rs
use ddb_lock_core::{
    protocol, Clock, HeartbeatError, HeartbeatOptions, LockItem, LockKey, LockStorage,
};
use parking_lot::Mutex;
use std::collections::HashMap;
use std::sync::Arc;
use std::time::Duration;

/// Shared map of locks currently owned by this client.
///
/// Each key maps to a `(LockItem, refcount)` pair. `insert_new` creates an
/// entry with refcount=1; `bump_if_held` increments an existing one;
/// `release_one` decrements and returns the item iff the refcount hit zero,
/// signalling to the caller that a storage release is now appropriate.
#[derive(Debug, Clone, Default)]
pub struct HeldLocks {
    inner: Arc<Mutex<HashMap<LockKey, (LockItem, u32)>>>,
}

impl HeldLocks {
    pub fn new() -> Self {
        Self::default()
    }

    /// Insert a newly acquired lock with refcount=1.
    pub fn insert_new(&self, item: LockItem) {
        self.inner.lock().insert(item.stored.key.clone(), (item, 1));
    }

    /// If the key is already held, bump the refcount and return a clone of
    /// the current `LockItem`. Returns `None` if the key isn't held.
    pub fn bump_if_held(&self, key: &LockKey) -> Option<LockItem> {
        let mut guard = self.inner.lock();
        guard.get_mut(key).map(|(item, rc)| {
            *rc += 1;
            item.clone()
        })
    }

    /// Decrement the refcount. If it hits zero, remove the entry and return
    /// the `LockItem` so the caller can storage-release it. Returns `None` if
    /// the refcount is still positive (reentrant handle released but outer
    /// handle still alive) or if the key isn't held at all.
    pub fn release_one(&self, key: &LockKey) -> Option<LockItem> {
        let mut guard = self.inner.lock();
        let (_, rc) = guard.get_mut(key)?;
        *rc -= 1;
        if *rc == 0 {
            guard.remove(key).map(|(item, _)| item)
        } else {
            None
        }
    }

    /// Unconditionally remove the entry (used by `Drop` / shutdown paths).
    /// Returns the `LockItem` if it was present.
    pub fn remove(&self, key: &LockKey) -> Option<LockItem> {
        self.inner.lock().remove(key).map(|(item, _)| item)
    }

    pub fn contains(&self, key: &LockKey) -> bool {
        self.inner.lock().contains_key(key)
    }

    pub fn keys(&self) -> Vec<LockKey> {
        self.inner.lock().keys().cloned().collect()
    }

    /// Return the per-lock `lease_duration` tracked at acquire time, if the
    /// key is held. Used by `OwnedLock::on_danger` so the session monitor
    /// times the danger zone against the lock's own lease rather than the
    /// client-wide default.
    pub fn lease_duration_of(&self, key: &LockKey) -> Option<Duration> {
        self.inner
            .lock()
            .get(key)
            .map(|(item, _)| item.stored.lease_duration)
    }

    /// Heartbeat a held lock under the held-locks lock, so the tracked
    /// `LockItem` gets updated in place. Returns the protocol result.
    ///
    /// # Known performance gap
    ///
    /// This method holds the map mutex across the `protocol::heartbeat`
    /// call — which under `DynamoDbStorage` is a network round-trip.
    /// During that time, all other operations on this client's held-locks
    /// map are blocked. This is safe but suboptimal for high-throughput
    /// workloads against real DynamoDB. A per-key locking scheme is
    /// planned for a future release.
    pub fn heartbeat_in_place<S: LockStorage, C: Clock>(
        &self,
        key: &LockKey,
        storage: &S,
        clock: &C,
        opts: &HeartbeatOptions,
    ) -> Result<(), HeartbeatError> {
        let mut guard = self.inner.lock();
        match guard.get_mut(key) {
            Some((item, _rc)) => protocol::heartbeat(storage, clock, item, opts),
            None => Err(HeartbeatError::OwnershipLost),
        }
    }
}
