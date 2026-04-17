//! Integration tests for `ddb_lock_core::protocol::acquire`.
//!
//! These tests live in `tests/` rather than `#[cfg(test)] mod tests` inside
//! the library because `ddb-lock-memory` depends on `ddb-lock-core`. With a
//! dev-dep on `ddb-lock-memory`, the library's own test build ends up with
//! two type-incompatible copies of `ddb_lock_core`. Integration tests are a
//! separate binary crate that consumes `ddb-lock-core` as an ordinary
//! dependency, so all paths resolve to the same copy.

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
