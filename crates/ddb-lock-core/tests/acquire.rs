//! Integration tests for `ddb_lock_core::protocol::acquire`.
//!
//! These tests live in `tests/` rather than `#[cfg(test)] mod tests` inside
//! the library because `ddb-lock-memory` depends on `ddb-lock-core`. With a
//! dev-dep on `ddb-lock-memory`, the library's own test build ends up with
//! two type-incompatible copies of `ddb_lock_core`. Integration tests are a
//! separate binary crate that consumes `ddb-lock-core` as an ordinary
//! dependency, so all paths resolve to the same copy.

use ddb_lock_core::errors::AcquireError;
use ddb_lock_core::options::AcquireOptions;
use ddb_lock_core::protocol::acquire;
use ddb_lock_core::types::{LockKey, OwnerName, Rvn, StoredLock};
use ddb_lock_memory::{MemStorage, MockClock};
use std::time::Duration;

fn opts(key: &str) -> AcquireOptions {
    AcquireOptions {
        lease_duration: Duration::from_secs(10),
        acquire_timeout: Duration::from_millis(0),
        refresh_period: Duration::from_millis(100),
        ..AcquireOptions::new(LockKey::new(key))
    }
}

#[test]
fn acquires_new_lock() {
    let s = MemStorage::new();
    let c = MockClock::new();
    let lock = acquire(&s, &c, &OwnerName::new("alice"), &opts("k")).unwrap();
    assert_eq!(lock.owner(), &OwnerName::new("alice"));
}

#[test]
fn acquires_released_soft_lock() {
    let s = MemStorage::new();
    let c = MockClock::new();
    s.force_put(StoredLock {
        key: LockKey::new("k"),
        owner: OwnerName::new("bob"),
        rvn: Rvn::new(),
        lease_duration: Duration::from_secs(10),
        data: Some(b"payload".to_vec()),
        is_released: true,
    });
    let lock = acquire(&s, &c, &OwnerName::new("alice"), &opts("k")).unwrap();
    assert_eq!(lock.owner(), &OwnerName::new("alice"));
    // Data preserved by default (replace_data=false).
    assert_eq!(lock.data(), Some(&b"payload"[..]));
}

#[test]
fn returns_not_available_when_held_and_skip_blocking_wait() {
    let s = MemStorage::new();
    let c = MockClock::new();
    s.force_put(StoredLock {
        key: LockKey::new("k"),
        owner: OwnerName::new("bob"),
        rvn: Rvn::new(),
        lease_duration: Duration::from_secs(10),
        data: None,
        is_released: false,
    });
    let mut o = opts("k");
    o.skip_blocking_wait = true;
    let err = acquire(&s, &c, &OwnerName::new("alice"), &o).unwrap_err();
    assert!(matches!(err, AcquireError::NotAvailable));
}

#[test]
fn steals_stale_lock_after_lease_elapses() {
    let s = MemStorage::new();
    let c = MockClock::new();
    s.force_put(StoredLock {
        key: LockKey::new("k"),
        owner: OwnerName::new("bob"),
        rvn: Rvn::new(),
        lease_duration: Duration::from_secs(10),
        data: None,
        is_released: false,
    });

    // Drive acquire on a worker thread; advance virtual time past the lease.
    let s2 = s.clone();
    let c2 = c.clone();
    let handle = std::thread::spawn(move || {
        let mut o = opts("k");
        o.acquire_timeout = Duration::from_secs(60);
        acquire(&s2, &c2, &OwnerName::new("alice"), &o)
    });
    // Give the worker a moment to record first-seen, then expire the lease.
    std::thread::sleep(Duration::from_millis(20));
    c.advance(Duration::from_secs(11));
    let lock = handle.join().unwrap().unwrap();
    assert_eq!(lock.owner(), &OwnerName::new("alice"));
}

#[test]
fn times_out_when_lock_stays_held() {
    let s = MemStorage::new();
    let c = MockClock::new();
    s.force_put(StoredLock {
        key: LockKey::new("k"),
        owner: OwnerName::new("bob"),
        rvn: Rvn::new(),
        lease_duration: Duration::from_secs(300), // longer than we'll wait
        data: None,
        is_released: false,
    });

    let s2 = s.clone();
    let c2 = c.clone();
    let handle = std::thread::spawn(move || {
        let mut o = opts("k");
        o.acquire_timeout = Duration::from_secs(5);
        o.refresh_period = Duration::from_secs(1);
        acquire(&s2, &c2, &OwnerName::new("alice"), &o)
    });
    std::thread::sleep(Duration::from_millis(20));
    c.advance(Duration::from_secs(6));
    let err = handle.join().unwrap().unwrap_err();
    assert!(matches!(err, AcquireError::Timeout));
}
