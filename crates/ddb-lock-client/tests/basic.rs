// crates/ddb-lock-client/tests/basic.rs
use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::{AcquireOptions, LockKey, LockStorage, OwnerName, ReleaseOptions};
use ddb_lock_memory::{MemStorage, MockClock};
use std::time::Duration;

fn opts() -> ClientOptions {
    let mut o = ClientOptions::new(OwnerName::new("alice"));
    o.background_heartbeat = false; // A12 has no real heartbeat thread
    o
}

#[test]
fn acquire_and_release_round_trip() {
    let storage = MemStorage::new();
    let c = LockClient::new(storage.clone(), MockClock::new(), opts());
    let mut aopts = AcquireOptions::new(LockKey::new("k"));
    aopts.acquire_timeout = Duration::from_millis(0);
    let lock = c.acquire(aopts).unwrap();
    assert_eq!(lock.key(), &LockKey::new("k"));
    let released = lock.release(true, &ReleaseOptions::default()).unwrap();
    assert!(released);
    assert!(storage.get(&LockKey::new("k")).unwrap().is_none());
}

#[test]
fn owned_lock_drop_releases_best_effort() {
    // With delete_on_release=true, Drop's best-effort release hard-deletes
    // the row.
    let storage = MemStorage::new();
    let c = LockClient::new(storage.clone(), MockClock::new(), opts());
    let mut aopts = AcquireOptions::new(LockKey::new("k"));
    aopts.delete_on_release = true;
    aopts.acquire_timeout = Duration::from_millis(0);
    {
        let _lock = c.acquire(aopts).unwrap();
        assert!(storage.get(&LockKey::new("k")).unwrap().is_some());
    } // Drop fires, best-effort release deletes the row.
    assert!(storage.get(&LockKey::new("k")).unwrap().is_none());
}

#[test]
fn client_outlives_last_owned_lock_via_arc() {
    // An OwnedLock keeps the client alive via Arc clone.
    let storage = MemStorage::new();
    let client = LockClient::new(storage.clone(), MockClock::new(), opts());
    let mut aopts = AcquireOptions::new(LockKey::new("k"));
    aopts.acquire_timeout = Duration::from_millis(0);
    let lock = client.acquire(aopts).unwrap();
    // Drop the caller's client Arc; the lock still holds one.
    drop(client);
    // Heartbeat and release still work.
    let released = lock.release(true, &ReleaseOptions::default()).unwrap();
    assert!(released);
    assert!(storage.get(&LockKey::new("k")).unwrap().is_none());
}

#[test]
fn get_lock_reads_without_acquiring() {
    let storage = MemStorage::new();
    let client = LockClient::new(storage.clone(), MockClock::new(), opts());
    let key = LockKey::new("k");

    // Empty storage: get_lock returns None.
    assert!(client.get_lock(&key).unwrap().is_none());

    // Acquire, then get_lock reflects the real row.
    let mut aopts = AcquireOptions::new(key.clone());
    aopts.acquire_timeout = Duration::from_millis(0);
    let _lock = client.acquire(aopts).unwrap();

    let got = client.get_lock(&key).unwrap().expect("lock row present");
    assert_eq!(got.owner, OwnerName::new("alice"));
    assert!(!got.is_released);
}

#[test]
fn drop_with_delete_on_release_false_leaves_soft_released_row() {
    // When the caller explicitly requested soft-release semantics at
    // acquire time, OwnedLock::Drop must honor that rather than
    // unconditionally hard-deleting the row.
    let storage = MemStorage::new();
    let client = LockClient::new(storage.clone(), MockClock::new(), opts());
    let mut aopts = AcquireOptions::new(LockKey::new("k"));
    aopts.delete_on_release = false;
    aopts.acquire_timeout = Duration::from_millis(0);
    {
        let _lock = client.acquire(aopts).unwrap();
    } // Drop fires soft-release.
    let stored = storage
        .get(&LockKey::new("k"))
        .unwrap()
        .expect("row still present after soft-release");
    assert!(stored.is_released);
}

#[test]
fn close_releases_all_held_locks() {
    let storage = MemStorage::new();
    let client = LockClient::new(storage.clone(), MockClock::new(), opts());

    let mut a1 = AcquireOptions::new(LockKey::new("k1"));
    a1.acquire_timeout = Duration::from_millis(0);
    let _l1 = client.acquire(a1).unwrap();
    let mut a2 = AcquireOptions::new(LockKey::new("k2"));
    a2.acquire_timeout = Duration::from_millis(0);
    let _l2 = client.acquire(a2).unwrap();

    assert_eq!(storage.len(), 2);

    // close() consumes the user's Arc. OwnedLocks _l1/_l2 hold their own Arcs
    // and keep the client alive after close returns.
    client.close();

    // close() should have released both locks synchronously.
    assert_eq!(storage.len(), 0);

    // _l1/_l2 drop at scope exit. Their best-effort release on already-gone
    // keys is a no-op (leniency from A14).
}
