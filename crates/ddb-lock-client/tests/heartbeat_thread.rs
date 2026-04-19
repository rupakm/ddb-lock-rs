// crates/ddb-lock-client/tests/heartbeat_thread.rs
//! Integration test: background heartbeat thread keeps a lock alive past
//! its lease by rotating the RVN every heartbeat_period.

use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::{
    AcquireOptions, HeartbeatError, HeartbeatOptions, LockKey, LockStorage, OwnerName, Rvn,
    StorageError, StoredLock,
};
use ddb_lock_memory::{MemStorage, MockClock};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc as StdArc;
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

/// Wrapping storage that routes reads/writes to an inner `MemStorage`, but can
/// be toggled to fail `update_if` with `StorageError::Unavailable`. Used to
/// exercise the heartbeat thread's response to transient storage errors.
#[derive(Clone)]
struct FailingStorage {
    inner: MemStorage,
    fail_updates: StdArc<AtomicBool>,
}

impl ddb_lock_core::LockStorage for FailingStorage {
    fn get(&self, k: &LockKey) -> Result<Option<StoredLock>, StorageError> {
        self.inner.get(k)
    }
    fn put_if_absent(&self, i: &StoredLock) -> Result<(), StorageError> {
        self.inner.put_if_absent(i)
    }
    fn update_if(
        &self,
        rvn: &Rvn,
        owner: &OwnerName,
        expect_is_released: bool,
        new: &StoredLock,
    ) -> Result<(), StorageError> {
        if self.fail_updates.load(Ordering::SeqCst) {
            Err(StorageError::Unavailable("test".into()))
        } else {
            self.inner.update_if(rvn, owner, expect_is_released, new)
        }
    }
    fn delete_if(&self, k: &LockKey, rvn: &Rvn, owner: &OwnerName) -> Result<(), StorageError> {
        self.inner.delete_if(k, rvn, owner)
    }
}

#[test]
fn unavailable_drops_lock_when_hold_flag_is_false() {
    let mem = MemStorage::new();
    let fail = StdArc::new(AtomicBool::new(false));
    let storage = FailingStorage {
        inner: mem.clone(),
        fail_updates: StdArc::clone(&fail),
    };

    let clock = MockClock::new();
    let mut co = ClientOptions::new(OwnerName::new("alice"));
    co.background_heartbeat = true;
    co.lease_duration = Duration::from_secs(10);
    co.heartbeat_period = Duration::from_millis(50);
    co.hold_lock_on_service_unavailable = false;

    let client = LockClient::new(storage, clock, co);
    let mut ao = AcquireOptions::new(LockKey::new("k"));
    ao.lease_duration = Duration::from_secs(10);
    ao.acquire_timeout = Duration::from_millis(0);
    let lock = client.acquire(ao).unwrap();
    assert!(mem.get(&LockKey::new("k")).unwrap().is_some());

    // Start failing updates and wait for several heartbeat periods to elapse
    // so the background thread observes the Unavailable error.
    fail.store(true, Ordering::SeqCst);
    std::thread::sleep(Duration::from_millis(300));

    // `lock` is still in scope. With hold_lock_on_service_unavailable=false,
    // the heartbeat thread should have dropped the key from `held`, so the
    // OwnedLock's heartbeat now returns OwnershipLost (the tracked entry is
    // gone from HeldLocks).
    let h_err = lock.heartbeat(&HeartbeatOptions::default()).unwrap_err();
    assert!(
        matches!(h_err, HeartbeatError::OwnershipLost),
        "expected OwnershipLost, got {h_err:?}"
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
