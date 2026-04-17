// ddb-lock-client/src/session_monitor.rs
//! Per-lock danger-zone callback.
//!
//! A [`SessionMonitor`] spawns a daemon thread that fires a callback if the
//! lock's lease is about to expire without a successful heartbeat. "About to
//! expire" means: more than `lease_duration - safe_time` has passed since the
//! last heartbeat (or since acquire, if no heartbeat has happened).
//!
//! The monitor uses real wall-clock time (`std::time::Instant::now()`) rather
//! than the [`Clock`](ddb_lock_core::Clock) abstraction: the danger-zone
//! callback is a liveness mechanism triggered from a real thread's sleep, not
//! a testable safety property. `MockClock` users who want to exercise monitor
//! timing need real-time sleeps (the same pattern used by the heartbeat
//! thread tests).

use ddb_lock_core::LockKey;
use parking_lot::{Condvar, Mutex};
use std::collections::HashMap;
use std::sync::Arc;
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

type Callback = Box<dyn FnOnce() + Send + 'static>;

/// A running session monitor for a single lock.
pub struct SessionMonitor {
    state: Arc<MonitorState>,
    join: Option<JoinHandle<()>>,
}

struct MonitorState {
    safe_time: Duration,
    last_heartbeat: Mutex<Instant>,
    callback: Mutex<Option<Callback>>,
    fired: Mutex<bool>,
    shutdown: Mutex<bool>,
    cv: Condvar,
}

impl SessionMonitor {
    /// Start a monitor. `safe_time < lease_duration` is an invariant; violated
    /// values panic. The callback runs on the monitor's own daemon thread.
    pub fn start(
        lease_duration: Duration,
        safe_time: Duration,
        callback: impl FnOnce() + Send + 'static,
    ) -> Self {
        assert!(
            safe_time < lease_duration,
            "session-monitor safe_time must be < lease_duration"
        );
        let state = Arc::new(MonitorState {
            safe_time,
            last_heartbeat: Mutex::new(Instant::now()),
            callback: Mutex::new(Some(Box::new(callback))),
            fired: Mutex::new(false),
            shutdown: Mutex::new(false),
            cv: Condvar::new(),
        });
        let s = Arc::clone(&state);
        let join = std::thread::Builder::new()
            .name("ddb-lock-session".into())
            .spawn(move || run(s, lease_duration))
            .expect("spawn session monitor thread");
        Self {
            state,
            join: Some(join),
        }
    }

    /// Called after every successful heartbeat. Resets the monitor's
    /// last-heartbeat clock so it will wait another `lease_duration - safe_time`
    /// before firing.
    pub fn record_heartbeat(&self) {
        *self.state.last_heartbeat.lock() = Instant::now();
        // Wake the sleeper so it recomputes how long to wait.
        self.state.cv.notify_all();
    }

    /// Signal the monitor thread to exit without firing. Joins the thread.
    pub fn shutdown(mut self) {
        {
            let mut g = self.state.shutdown.lock();
            *g = true;
            self.state.cv.notify_all();
        }
        if let Some(j) = self.join.take() {
            let _ = j.join();
        }
    }
}

fn run(state: Arc<MonitorState>, lease_duration: Duration) {
    let danger_at = lease_duration.saturating_sub(state.safe_time);
    loop {
        if *state.shutdown.lock() {
            return;
        }
        let last = *state.last_heartbeat.lock();
        let elapsed = Instant::now().saturating_duration_since(last);
        if elapsed >= danger_at {
            // Fire once (we're the only thread that fires, but guard anyway).
            let mut fired = state.fired.lock();
            if !*fired {
                if let Some(cb) = state.callback.lock().take() {
                    *fired = true;
                    drop(fired);
                    cb();
                }
            }
            return;
        }
        // Wait for either shutdown or a heartbeat notification, up to the
        // remaining time until danger.
        let remaining = danger_at - elapsed;
        let mut g = state.shutdown.lock();
        if *g {
            return;
        }
        state.cv.wait_for(&mut g, remaining);
        // Loop to re-check whether we should fire or continue.
    }
}

/// Shared registry of per-key session monitors.
///
/// Mirrors the shape of [`crate::tracking::HeldLocks`]: an `Arc<Mutex<_>>`
/// that both the `LockClient` and the background heartbeat thread can hold
/// clones of. The heartbeat thread uses [`record_heartbeat`] after every
/// successful storage-heartbeat to tell the corresponding monitor its lease
/// has been refreshed.
///
/// [`record_heartbeat`]: SessionMonitorRegistry::record_heartbeat
#[derive(Clone, Default)]
pub struct SessionMonitorRegistry {
    inner: Arc<Mutex<HashMap<LockKey, SessionMonitor>>>,
}

impl SessionMonitorRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Insert a new monitor for `key`, returning any previous monitor so the
    /// caller can `.shutdown()` it off-lock.
    pub fn insert(&self, key: LockKey, monitor: SessionMonitor) -> Option<SessionMonitor> {
        self.inner.lock().insert(key, monitor)
    }

    /// Remove and return the monitor for `key`, if any.
    pub fn remove(&self, key: &LockKey) -> Option<SessionMonitor> {
        self.inner.lock().remove(key)
    }

    /// If a monitor exists for `key`, record a heartbeat on it. No-op if
    /// absent.
    pub fn record_heartbeat(&self, key: &LockKey) {
        if let Some(m) = self.inner.lock().get(key) {
            m.record_heartbeat();
        }
    }

    /// Remove and return every monitor currently in the registry. Used by the
    /// `LockClient` shutdown paths to drain monitors before joining them
    /// off-lock.
    pub fn drain_all(&self) -> Vec<SessionMonitor> {
        let mut g = self.inner.lock();
        g.drain().map(|(_, m)| m).collect()
    }
}
