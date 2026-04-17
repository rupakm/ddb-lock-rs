// crates/ddb-lock-client/tests/reentrant.rs
//! Integration test: reentrant acquire bumps refcount without a storage
//! roundtrip; only the outermost handle's drop performs the storage release.

use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::{AcquireOptions, LockKey, LockStorage, OwnerName, ReleaseOptions};
use ddb_lock_memory::{MemStorage, MockClock};
use std::time::Duration;

fn opts() -> ClientOptions {
    let mut o = ClientOptions::new(OwnerName::new("alice"));
    o.background_heartbeat = false;
    o
}

#[test]
fn reentrant_acquire_does_not_roundtrip_to_storage() {
    let storage = MemStorage::new();
    let c = LockClient::new(storage.clone(), MockClock::new(), opts());

    let mut aopts = AcquireOptions::new(LockKey::new("k"));
    aopts.reentrant = true;
    aopts.delete_on_release = true;
    aopts.acquire_timeout = Duration::from_millis(0);

    let outer = c.acquire(aopts.clone()).unwrap();
    let rvn_before = storage.get(&LockKey::new("k")).unwrap().unwrap().rvn;
    let inner = c.acquire(aopts).unwrap();
    let rvn_after = storage.get(&LockKey::new("k")).unwrap().unwrap().rvn;
    assert_eq!(
        rvn_before, rvn_after,
        "reentrant acquire must not storage-write"
    );

    // Dropping `inner` first must NOT delete the row — outer is still alive.
    drop(inner);
    assert!(
        storage.get(&LockKey::new("k")).unwrap().is_some(),
        "inner-handle drop must not storage-release while outer handle lives"
    );

    // Dropping the outer handle finally releases.
    drop(outer);
    assert!(
        storage.get(&LockKey::new("k")).unwrap().is_none(),
        "outer-handle drop releases"
    );
}

#[test]
fn non_reentrant_acquire_of_already_held_key_returns_error() {
    // If `reentrant=false`, a second acquire of an already-held key goes
    // through the full protocol::acquire, which sees our own held row
    // (with our own owner+rvn) and treats it as someone else's — returns
    // NotAvailable via skip_blocking_wait or Timeout via deadline.
    let storage = MemStorage::new();
    let c = LockClient::new(storage, MockClock::new(), opts());

    let mut a1 = AcquireOptions::new(LockKey::new("k"));
    a1.acquire_timeout = Duration::from_millis(0);
    let _outer = c.acquire(a1).unwrap();

    let mut a2 = AcquireOptions::new(LockKey::new("k"));
    a2.skip_blocking_wait = true;
    match c.acquire(a2) {
        Err(ddb_lock_core::AcquireError::NotAvailable) => {}
        Err(e) => panic!("expected NotAvailable, got {e:?}"),
        Ok(_) => panic!("expected NotAvailable, got Ok"),
    }
}

#[test]
fn reentrant_release_is_idempotent_on_already_released_key() {
    // Manually releasing a key that's not held returns Ok(true) (lenient).
    let storage = MemStorage::new();
    let c = LockClient::new(storage, MockClock::new(), opts());
    let ok = c
        .release(
            &LockKey::new("never-held"),
            true,
            &ReleaseOptions::default(),
        )
        .unwrap();
    assert!(ok);
}
