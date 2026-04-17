//! Integration tests for protocol::heartbeat.
//! Lives in tests/ rather than inline #[cfg(test)] to avoid the cargo
//! dev-dep cycle with ddb-lock-memory (see tests/acquire.rs for detail).

use ddb_lock_core::protocol::{acquire, heartbeat};
use ddb_lock_core::{
    AcquireOptions, HeartbeatError, HeartbeatOptions, LockItem, LockKey, LockStorage, OwnerName,
    Rvn,
};
use ddb_lock_memory::{MemStorage, MockClock};
use std::time::Duration;

fn setup() -> (MemStorage, MockClock, LockItem) {
    let s = MemStorage::new();
    let c = MockClock::new();
    let mut o = AcquireOptions::new(LockKey::new("k"));
    o.lease_duration = Duration::from_secs(10);
    o.acquire_timeout = Duration::from_millis(0);
    let item = acquire(&s, &c, &OwnerName::new("alice"), &o).unwrap();
    (s, c, item)
}

#[test]
fn heartbeat_rotates_rvn_and_refreshes_lease() {
    let (s, c, mut item) = setup();
    let old_rvn = item.rvn();
    heartbeat(&s, &c, &mut item, &HeartbeatOptions::default()).unwrap();
    assert_ne!(item.rvn(), old_rvn);
    assert_eq!(s.get(&item.key().clone()).unwrap().unwrap().rvn, item.rvn());
}

#[test]
fn heartbeat_updates_data_when_requested() {
    let (s, c, mut item) = setup();
    let opts = HeartbeatOptions {
        new_data: Some(Some(b"new".to_vec())),
    };
    heartbeat(&s, &c, &mut item, &opts).unwrap();
    assert_eq!(item.data(), Some(&b"new"[..]));
}

#[test]
fn heartbeat_detects_stolen_lock() {
    let (s, c, mut item) = setup();
    let key = item.key().clone();
    let mut current = s.get(&key).unwrap().unwrap();
    current.rvn = Rvn::new();
    current.owner = OwnerName::new("thief");
    s.force_put(current);
    let err = heartbeat(&s, &c, &mut item, &HeartbeatOptions::default()).unwrap_err();
    assert!(matches!(err, HeartbeatError::OwnershipLost));
}

#[test]
fn heartbeat_fails_fast_on_local_expiry() {
    let (s, c, mut item) = setup();
    c.advance(Duration::from_secs(11));
    let err = heartbeat(&s, &c, &mut item, &HeartbeatOptions::default()).unwrap_err();
    assert!(matches!(err, HeartbeatError::LeaseExpired));
}
