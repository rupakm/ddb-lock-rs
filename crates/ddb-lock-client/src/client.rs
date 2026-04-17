// ddb-lock-client/src/client.rs
use crate::heartbeat_thread::HeartbeatHandle;
use crate::tracking::HeldLocks;
use ddb_lock_core::{
    protocol, AcquireError, AcquireOptions, Clock, HeartbeatError, HeartbeatOptions, LockKey,
    LockStorage, OwnerName, ReleaseError, ReleaseOptions,
};
use parking_lot::Mutex;
use std::sync::Arc;
use std::time::Duration;

/// Configuration for a `LockClient`.
#[derive(Debug, Clone)]
pub struct ClientOptions {
    pub owner: OwnerName,
    pub lease_duration: Duration,
    pub heartbeat_period: Duration,
    /// If true, `new()` spawns a background thread that heartbeats held locks
    /// every `heartbeat_period`. If false, the caller drives heartbeats manually.
    pub background_heartbeat: bool,
    /// If DynamoDB returns a transient 5xx during heartbeat, keep the lock
    /// locally rather than treating it as lost. Default: false.
    pub hold_lock_on_service_unavailable: bool,
}

impl ClientOptions {
    pub fn new(owner: OwnerName) -> Self {
        Self {
            owner,
            lease_duration: Duration::from_secs(20),
            heartbeat_period: Duration::from_secs(5),
            background_heartbeat: true,
            hold_lock_on_service_unavailable: false,
        }
    }
}

/// Threaded lock client. Construct via `LockClient::new(...)`, which returns
/// `Arc<LockClient<S, C>>`. Handles returned from `acquire` hold an `Arc` clone
/// so the client stays alive as long as any lock is outstanding.
pub struct LockClient<S: LockStorage + 'static, C: Clock + 'static> {
    pub(crate) storage: Arc<S>,
    pub(crate) clock: Arc<C>,
    pub(crate) options: ClientOptions,
    pub(crate) held: HeldLocks,
    pub(crate) heartbeat_handle: Mutex<Option<HeartbeatHandle>>,
}

impl<S: LockStorage + 'static, C: Clock + 'static> LockClient<S, C> {
    pub fn new(storage: S, clock: C, options: ClientOptions) -> Arc<Self> {
        let storage = Arc::new(storage);
        let clock = Arc::new(clock);
        let held = HeldLocks::new();
        let heartbeat_handle = if options.background_heartbeat {
            Some(crate::heartbeat_thread::spawn(
                Arc::clone(&storage),
                Arc::clone(&clock),
                held.clone(),
                options.clone(),
            ))
        } else {
            None
        };
        Arc::new(Self {
            storage,
            clock,
            options,
            held,
            heartbeat_handle: Mutex::new(heartbeat_handle),
        })
    }

    /// Read-only view of this client's configuration. Useful when callers
    /// want to explicitly sync an `AcquireOptions::lease_duration` with the
    /// client-level default — see the module-level doc for the pattern.
    pub fn options(&self) -> &ClientOptions {
        &self.options
    }

    pub fn acquire(
        self: &Arc<Self>,
        opts: AcquireOptions,
    ) -> Result<OwnedLock<S, C>, AcquireError> {
        let item = protocol::acquire(&*self.storage, &*self.clock, &self.options.owner, &opts)?;
        let key = item.stored.key.clone();
        self.held.insert(item);
        Ok(OwnedLock {
            client: Arc::clone(self),
            key,
            released: false,
        })
    }

    pub fn heartbeat(&self, key: &LockKey, opts: &HeartbeatOptions) -> Result<(), HeartbeatError> {
        self.held
            .heartbeat_in_place(key, &*self.storage, &*self.clock, opts)
    }

    pub fn release(
        &self,
        key: &LockKey,
        delete_on_release: bool,
        opts: &ReleaseOptions,
    ) -> Result<bool, ReleaseError> {
        let item = match self.held.remove(key) {
            Some(i) => i,
            None => return Err(ReleaseError::OwnershipLost),
        };
        protocol::release(&*self.storage, &item, delete_on_release, opts)
    }

    /// Read the current state of a lock from storage without acquiring.
    pub fn get_lock(
        &self,
        key: &LockKey,
    ) -> Result<Option<ddb_lock_core::StoredLock>, ddb_lock_core::StorageError> {
        self.storage.get(key)
    }

    /// Explicitly release all held locks and stop the heartbeat thread.
    /// Equivalent to dropping the last `Arc<LockClient>`, but synchronous.
    pub fn close(self: Arc<Self>) {
        // Release everything we hold.
        for key in self.held.keys() {
            let _ = self.release(
                &key,
                true,
                &ReleaseOptions {
                    best_effort: true,
                    new_data: None,
                },
            );
        }
        // Shutdown heartbeat thread if present.
        if let Some(h) = self.heartbeat_handle.lock().take() {
            h.shutdown();
        }
        // Drop our Arc; if it was the last reference, the LockClient is freed here.
    }
}

impl<S: LockStorage + 'static, C: Clock + 'static> Drop for LockClient<S, C> {
    fn drop(&mut self) {
        // Best-effort cleanup when the last Arc is released. Iterate keys,
        // then release each via the protocol directly (we can't call &self
        // methods that consume Arc<Self> here).
        for key in self.held.keys() {
            if let Some(item) = self.held.remove(&key) {
                let _ = protocol::release(
                    &*self.storage,
                    &item,
                    true,
                    &ReleaseOptions {
                        best_effort: true,
                        new_data: None,
                    },
                );
            }
        }
        if let Some(h) = self.heartbeat_handle.lock().take() {
            h.shutdown();
        }
    }
}

/// Owning handle to an acquired lock. Drops via best-effort release.
pub struct OwnedLock<S: LockStorage + 'static, C: Clock + 'static> {
    client: Arc<LockClient<S, C>>,
    key: LockKey,
    released: bool,
}

impl<S: LockStorage + 'static, C: Clock + 'static> OwnedLock<S, C> {
    pub fn key(&self) -> &LockKey {
        &self.key
    }

    pub fn heartbeat(&self, opts: &HeartbeatOptions) -> Result<(), HeartbeatError> {
        self.client.heartbeat(&self.key, opts)
    }

    pub fn release(mut self, delete: bool, opts: &ReleaseOptions) -> Result<bool, ReleaseError> {
        self.released = true;
        self.client.release(&self.key, delete, opts)
    }
}

impl<S: LockStorage + 'static, C: Clock + 'static> Drop for OwnedLock<S, C> {
    fn drop(&mut self) {
        if self.released {
            return;
        }
        let _ = self.client.release(
            &self.key,
            true,
            &ReleaseOptions {
                best_effort: true,
                new_data: None,
            },
        );
    }
}
