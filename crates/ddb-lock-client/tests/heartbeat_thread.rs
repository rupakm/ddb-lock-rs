// crates/ddb-lock-client/tests/heartbeat_thread.rs
//! Integration test: background heartbeat thread keeps a lock alive past
//! its lease by rotating the RVN every heartbeat_period.

use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::{AcquireOptions, LockKey, LockStorage, OwnerName};
use ddb_lock_memory::{MemStorage, MockClock};
use std::time::Duration;

#[test]
fn background_heartbeat_rotates_rvn_past_lease() {
    let storage = MemStorage::new();
    let clock = MockClock::new();
    let mut co = ClientOptions::new(OwnerName::new("alice"));
    co.background_heartbeat = true;
    co.lease_duration = Duration::from_secs(10);
    co.heartbeat_period = Duration::from_millis(50);
    let client = LockClient::new(storage.clone(), clock.clone(), co);

    let mut ao = AcquireOptions::new(LockKey::new("k"));
    ao.lease_duration = Duration::from_secs(10);
    ao.acquire_timeout = Duration::from_millis(0);
    let _lock = client.acquire(ao).unwrap();

    let rvn_before = storage.get(&LockKey::new("k")).unwrap().unwrap().rvn;

    // Let the heartbeat thread tick at least a few times, advancing virtual
    // time past the lease on each tick. The heartbeat thread's wait uses real
    // time (50ms) — sleep a bit and advance.
    for _ in 0..5 {
        std::thread::sleep(Duration::from_millis(80));
        clock.advance(Duration::from_secs(1));
    }

    let rvn_after = storage.get(&LockKey::new("k")).unwrap().unwrap().rvn;
    assert_ne!(
        rvn_before, rvn_after,
        "background heartbeat should have rotated RVN"
    );
}

#[test]
fn client_drop_shuts_down_heartbeat_thread() {
    // Primary goal: verify no hang / panic when the client is dropped with
    // an active heartbeat thread.
    let storage = MemStorage::new();
    let clock = MockClock::new();
    let mut co = ClientOptions::new(OwnerName::new("alice"));
    co.background_heartbeat = true;
    co.heartbeat_period = Duration::from_millis(50);
    let client = LockClient::new(storage, clock, co);
    std::thread::sleep(Duration::from_millis(30));
    drop(client);
    // If we reach here, shutdown worked (no deadlock, no panic).
}
