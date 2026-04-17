// ddb-lock-client/src/client.rs
use crate::heartbeat_thread::HeartbeatHandle;
use crate::session_monitor::{SessionMonitor, SessionMonitorRegistry};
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
    pub(crate) session_monitors: SessionMonitorRegistry,
}

impl<S: LockStorage + 'static, C: Clock + 'static> LockClient<S, C> {
    pub fn new(storage: S, clock: C, options: ClientOptions) -> Arc<Self> {
        let storage = Arc::new(storage);
        let clock = Arc::new(clock);
        let held = HeldLocks::new();
        let session_monitors = SessionMonitorRegistry::new();
        let heartbeat_handle = if options.background_heartbeat {
            Some(crate::heartbeat_thread::spawn(
                Arc::clone(&storage),
                Arc::clone(&clock),
                held.clone(),
                session_monitors.clone(),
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
            session_monitors,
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
        let delete_on_release = opts.delete_on_release;
        // Reentrant path: if we already hold this key, bump refcount without
        // touching storage. Callers use this when they want nested critical
        // sections on the same resource (e.g. outer fn acquires, inner fn
        // re-acquires, both drop OwnedLocks; only the last drop
        // storage-releases).
        if opts.reentrant && self.held.bump_if_held(&opts.key).is_some() {
            return Ok(OwnedLock {
                client: Arc::clone(self),
                key: opts.key,
                released: false,
                delete_on_release,
            });
        }
        let item = protocol::acquire(&*self.storage, &*self.clock, &self.options.owner, &opts)?;
        let key = item.stored.key.clone();
        self.held.insert_new(item);
        Ok(OwnedLock {
            client: Arc::clone(self),
            key,
            released: false,
            delete_on_release,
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
        // `release_one` decrements the refcount; it returns `Some(item)` only
        // when the refcount reaches zero, at which point we actually
        // storage-release. `None` means either (a) the key is still held by
        // an outer handle (reentrant inner-release, no-op) or (b) the key
        // isn't held at all (lenient no-op — the primary caller is
        // `OwnedLock::Drop`, which must never panic/error).
        let item = match self.held.release_one(key) {
            Some(i) => i,
            None => return Ok(true),
        };
        // Lock fully released (refcount → 0). Shut down any session monitor
        // for this key BEFORE the storage release so the monitor cannot fire
        // spuriously in the brief window before the storage call completes.
        // `shutdown()` just joins a condvar-waiting thread, so it returns
        // quickly in the common case.
        if let Some(monitor) = self.session_monitors.remove(key) {
            monitor.shutdown();
        }
        protocol::release(&*self.storage, &item, delete_on_release, opts)
    }

    /// Read the current state of a lock from storage without acquiring.
    pub fn get_lock(
        &self,
        key: &LockKey,
    ) -> Result<Option<ddb_lock_core::StoredLock>, ddb_lock_core::StorageError> {
        self.storage.get(key)
    }

    /// Explicitly release all currently-held locks and stop the heartbeat
    /// thread. Equivalent to dropping the last `Arc<LockClient>`, but
    /// synchronous.
    ///
    /// # Caution
    ///
    /// `close()` consumes the caller's `Arc<Self>`, but outstanding
    /// `OwnedLock` handles hold their own `Arc` clones and keep the client
    /// alive. After `close()` returns:
    /// - Their tracked state is gone from `HeldLocks`.
    /// - Their storage rows have been deleted.
    /// - The `OwnedLock`s are silently dead: subsequent `heartbeat` calls
    ///   return `HeartbeatError::OwnershipLost`, and subsequent
    ///   `Drop`/`release` calls return `Ok(true)` via the lenient-release
    ///   path (the key is no longer in `HeldLocks`).
    ///
    /// In practice: only call `close()` when you're certain no outstanding
    /// `OwnedLock`s exist, or when you explicitly want to revoke them. If
    /// you need per-handle coordination, release each `OwnedLock` manually
    /// instead.
    pub fn close(self: Arc<Self>) {
        // Shut down the heartbeat thread FIRST so it can't tick during
        // cleanup (e.g. observe a half-released key and retry the storage
        // call).
        if let Some(h) = self.heartbeat_handle.lock().take() {
            h.shutdown();
        }
        // Release everything we hold. Forcibly drop each entry regardless of
        // refcount: `close` is a full shutdown, so reentrant refcounts on
        // still-live `OwnedLock`s are intentionally bypassed.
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
        // Shutdown all session monitors.
        for m in self.session_monitors.drain_all() {
            m.shutdown();
        }
        // Drop our Arc; if it was the last reference, the LockClient is freed here.
    }
}

impl<S: LockStorage + 'static, C: Clock + 'static> Drop for LockClient<S, C> {
    fn drop(&mut self) {
        // Shut down the heartbeat thread FIRST so it can't tick during
        // cleanup. Otherwise a tick could race the release loop below,
        // observe a key we just removed, and log spurious errors.
        if let Some(h) = self.heartbeat_handle.lock().take() {
            h.shutdown();
        }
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
        for m in self.session_monitors.drain_all() {
            m.shutdown();
        }
    }
}

/// Owning handle to an acquired lock. Drops via best-effort release.
pub struct OwnedLock<S: LockStorage + 'static, C: Clock + 'static> {
    client: Arc<LockClient<S, C>>,
    key: LockKey,
    released: bool,
    /// Captured from `AcquireOptions::delete_on_release` at acquire time.
    /// Used by `Drop` so best-effort release honors the caller's policy
    /// (hard-delete vs soft-release) instead of always hard-deleting.
    delete_on_release: bool,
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

    /// Register a callback that fires if this lock's lease enters the
    /// "danger zone" — i.e., more than `lease_duration - safe_time` has
    /// elapsed since the last successful heartbeat (or since acquire, if no
    /// heartbeat has happened yet). The callback runs on a dedicated daemon
    /// thread.
    ///
    /// Only one monitor per key is permitted; calling `on_danger` again on
    /// the same key shuts down the previous monitor (without firing it) and
    /// replaces it. Monitor is automatically shut down on
    /// [`release`](Self::release), on drop of the owning `LockClient`, or
    /// via [`LockClient::close`].
    ///
    /// # Arc cycle warning
    ///
    /// The callback is boxed into a registry owned by `LockClient`. **Do
    /// not capture a strong `Arc<LockClient>` (or any `Arc` that
    /// transitively holds the `LockClient`, including another `OwnedLock`)
    /// in the callback** — doing so creates a reference cycle that
    /// prevents `LockClient`'s Drop from ever running, which leaks the
    /// background heartbeat thread.
    ///
    /// Safe patterns:
    /// - Capture a `Weak<T>` to the state the callback needs and upgrade
    ///   inside the callback.
    /// - Capture cheaply-clonable leaf state (channels, atomics,
    ///   `Arc<AtomicBool>`).
    ///
    /// Unsafe pattern (leaks):
    /// ```no_run
    /// # use std::sync::Arc;
    /// # use ddb_lock_client::{LockClient, ClientOptions};
    /// # use ddb_lock_core::{AcquireOptions, LockKey, OwnerName};
    /// # use ddb_lock_memory::{MemStorage, MockClock};
    /// # let client = LockClient::new(
    /// #     MemStorage::new(), MockClock::new(),
    /// #     ClientOptions::new(OwnerName::new("o")),
    /// # );
    /// # let lock = client.acquire(AcquireOptions::new(LockKey::new("k"))).unwrap();
    /// let c = Arc::clone(&client);  // captures Arc<LockClient>
    /// lock.on_danger(std::time::Duration::from_millis(50), move || {
    ///     // This closure owns `c: Arc<LockClient>`.
    ///     // The closure lives in client.session_monitors => cycle.
    ///     let _ = c.get_lock(&LockKey::new("k"));
    /// });
    /// ```
    ///
    /// # Panics
    /// Panics if `safe_time >= client.options().lease_duration`.
    pub fn on_danger(&self, safe_time: Duration, cb: impl FnOnce() + Send + 'static) {
        // Use this specific lock's lease_duration (from AcquireOptions at
        // acquire time), falling back to the client-wide default only if the
        // key has somehow been removed from HeldLocks between the caller
        // obtaining `self` and now (shouldn't happen in practice).
        let lease_duration = self
            .client
            .held
            .lease_duration_of(&self.key)
            .unwrap_or(self.client.options.lease_duration);
        let monitor = SessionMonitor::start(lease_duration, safe_time, cb);
        if let Some(prev) = self
            .client
            .session_monitors
            .insert(self.key.clone(), monitor)
        {
            // Shutdown the previous monitor off-lock; `insert` has already
            // released its internal mutex by the time it returns the prior
            // value.
            prev.shutdown();
        }
    }
}

impl<S: LockStorage + 'static, C: Clock + 'static> Drop for OwnedLock<S, C> {
    fn drop(&mut self) {
        if self.released {
            return;
        }
        let _ = self.client.release(
            &self.key,
            self.delete_on_release,
            &ReleaseOptions {
                best_effort: true,
                new_data: None,
            },
        );
    }
}
