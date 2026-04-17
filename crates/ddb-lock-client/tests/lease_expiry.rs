//! Integration test: when the holding client "crashes" (leaks its lock without
//! releasing), a waiting client eventually steals the lease after it expires.

use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::{AcquireOptions, LockKey, OwnerName};
use ddb_lock_memory::{MemStorage, MockClock};
use std::time::Duration;

#[test]
fn crashed_owner_lock_is_stolen_after_lease_expires() {
    let storage = MemStorage::new();
    let clock = MockClock::new();

    // Alice acquires with no background heartbeat, then leaks the handle
    // via std::mem::forget — simulating a crash where Drop never fires.
    let mut alice_opts = ClientOptions::new(OwnerName::new("alice"));
    alice_opts.background_heartbeat = false;
    alice_opts.lease_duration = Duration::from_secs(5);
    let alice = LockClient::new(storage.clone(), clock.clone(), alice_opts);
    let mut a = AcquireOptions::new(LockKey::new("k"));
    a.lease_duration = Duration::from_secs(5);
    a.acquire_timeout = Duration::from_millis(0);
    let alice_lock = alice.acquire(a).unwrap();
    std::mem::forget(alice_lock);
    // Also leak the client Arc so its Drop doesn't best-effort-release.
    std::mem::forget(alice);

    // Bob tries on a separate client. Blocks in polling until lease expires.
    let mut bob_opts = ClientOptions::new(OwnerName::new("bob"));
    bob_opts.background_heartbeat = false;
    bob_opts.lease_duration = Duration::from_secs(5);
    let bob = LockClient::new(storage.clone(), clock.clone(), bob_opts);

    let bob_handle = std::thread::spawn(move || {
        let mut a = AcquireOptions::new(LockKey::new("k"));
        a.lease_duration = Duration::from_secs(5);
        a.acquire_timeout = Duration::from_secs(30);
        a.refresh_period = Duration::from_millis(20);
        bob.acquire(a).unwrap()
    });

    // Let Bob enter the poll loop, then expire the lease.
    std::thread::sleep(Duration::from_millis(100));
    clock.advance(Duration::from_secs(7));
    // Worker's MockClock::sleep unblocks when virtual time passes refresh_period,
    // so advance a bit more to cover the remaining wake-ups.
    for _ in 0..5 {
        std::thread::sleep(Duration::from_millis(20));
        clock.advance(Duration::from_millis(100));
    }

    let bob_lock = bob_handle.join().unwrap();
    assert_eq!(bob_lock.key(), &LockKey::new("k"));
}
