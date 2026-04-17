// crates/ddb-lock-client/tests/session_monitor.rs
//! Integration tests for `OwnedLock::on_danger` — the per-lock danger-zone
//! callback. Uses real time (`SystemClock` + `thread::sleep`) because
//! `SessionMonitor` timing is intentionally wall-clock, not virtual.

use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::clock::SystemClock;
use ddb_lock_core::{AcquireOptions, LockKey, OwnerName, ReleaseOptions};
use ddb_lock_memory::MemStorage;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::Duration;

fn client_opts() -> ClientOptions {
    let mut o = ClientOptions::new(OwnerName::new("alice"));
    o.background_heartbeat = false; // we control heartbeats (or lack thereof)
    o.lease_duration = Duration::from_millis(200);
    o
}

#[test]
fn monitor_fires_when_no_heartbeat() {
    let storage = MemStorage::new();
    let client = LockClient::new(storage, SystemClock, client_opts());
    let mut a = AcquireOptions::new(LockKey::new("k"));
    a.lease_duration = Duration::from_millis(200);
    a.acquire_timeout = Duration::from_millis(0);
    let lock = client.acquire(a).unwrap();

    let fired = Arc::new(AtomicBool::new(false));
    let f = Arc::clone(&fired);
    lock.on_danger(Duration::from_millis(50), move || {
        f.store(true, Ordering::SeqCst);
    });
    // safe_time=50ms, lease=200ms -> danger at 150ms after acquire.
    // Sleep 250ms (100ms of slack over the fire point) to accommodate
    // thread-scheduling jitter on loaded CI.
    std::thread::sleep(Duration::from_millis(250));
    assert!(fired.load(Ordering::SeqCst), "monitor should have fired");
    // Release without triggering best-effort warning on Drop.
    let _ = lock.release(true, &ReleaseOptions::default());
}

#[test]
fn monitor_shuts_down_cleanly_on_release() {
    let storage = MemStorage::new();
    let client = LockClient::new(storage, SystemClock, client_opts());
    let mut a = AcquireOptions::new(LockKey::new("k"));
    a.lease_duration = Duration::from_millis(200);
    a.acquire_timeout = Duration::from_millis(0);
    let lock = client.acquire(a).unwrap();

    let fired = Arc::new(AtomicBool::new(false));
    let f = Arc::clone(&fired);
    lock.on_danger(Duration::from_millis(50), move || {
        f.store(true, Ordering::SeqCst);
    });
    // Release well before the danger point (150ms).
    std::thread::sleep(Duration::from_millis(50));
    let _ = lock.release(true, &ReleaseOptions::default());
    // Wait past what would have been the firing point plus slack.
    std::thread::sleep(Duration::from_millis(250));
    assert!(
        !fired.load(Ordering::SeqCst),
        "monitor should NOT have fired after release"
    );
}
