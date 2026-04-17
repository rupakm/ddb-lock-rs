//! Integration tests for protocol::release.
//! Lives in tests/ to avoid the cargo dev-dep cycle with ddb-lock-memory.

use ddb_lock_core::protocol::{acquire, release};
use ddb_lock_core::{
    AcquireOptions, LockItem, LockKey, LockStorage, OwnerName, ReleaseError, ReleaseOptions, Rvn,
};
use ddb_lock_memory::{MemStorage, MockClock};
use std::time::Duration;

fn setup() -> (MemStorage, LockItem) {
    let s = MemStorage::new();
    let c = MockClock::new();
    let mut o = AcquireOptions::new(LockKey::new("k"));
    o.lease_duration = Duration::from_secs(10);
    o.acquire_timeout = Duration::from_millis(0);
    let item = acquire(&s, &c, &OwnerName::new("alice"), &o).unwrap();
    (s, item)
}

#[test]
fn delete_release_removes_item() {
    let (s, item) = setup();
    release(&s, &item, true, &ReleaseOptions::default()).unwrap();
    assert!(s.get(item.key()).unwrap().is_none());
}

#[test]
fn soft_release_marks_released_and_preserves_item() {
    let (s, item) = setup();
    let rvn_before = item.rvn();
    release(&s, &item, false, &ReleaseOptions::default()).unwrap();
    let stored = s.get(item.key()).unwrap().unwrap();
    assert!(stored.is_released);
    // RVN preservation is load-bearing: acquire's soft-release takeover
    // and hot-reconnect both require the stored RVN to match the handle.
    assert_eq!(stored.rvn, rvn_before);
}

#[test]
fn release_with_final_data() {
    let (s, item) = setup();
    let opts = ReleaseOptions {
        new_data: Some(Some(b"final".to_vec())),
        best_effort: false,
    };
    release(&s, &item, false, &opts).unwrap();
    let stored = s.get(item.key()).unwrap().unwrap();
    assert_eq!(stored.data.as_deref(), Some(&b"final"[..]));
}

#[test]
fn release_errors_when_stolen() {
    let (s, item) = setup();
    let mut current = s.get(item.key()).unwrap().unwrap();
    current.rvn = Rvn::new();
    s.force_put(current);
    let err = release(&s, &item, true, &ReleaseOptions::default()).unwrap_err();
    assert!(matches!(err, ReleaseError::OwnershipLost));
}

#[test]
fn best_effort_release_swallows_ownership_loss() {
    let (s, item) = setup();
    let mut current = s.get(item.key()).unwrap().unwrap();
    current.rvn = Rvn::new();
    s.force_put(current);
    let ok = release(
        &s,
        &item,
        true,
        &ReleaseOptions {
            new_data: None,
            best_effort: true,
        },
    )
    .unwrap();
    assert!(!ok);
}
