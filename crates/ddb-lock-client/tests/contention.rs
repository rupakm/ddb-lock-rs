//! Integration test: N clients on distinct threads contending for the same
//! key, asserting mutual exclusion across all interleavings.

use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::{AcquireError, AcquireOptions, LockKey, OwnerName, ReleaseOptions};
use ddb_lock_memory::{MemStorage, MockClock};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

#[test]
fn at_most_one_owner_per_key_under_contention() {
    let storage = MemStorage::new();
    let clock = MockClock::new();
    let live_holders = Arc::new(AtomicUsize::new(0));
    let max_concurrent = Arc::new(AtomicUsize::new(0));

    let mut threads = Vec::new();
    for i in 0..8 {
        let s = storage.clone();
        let cl = clock.clone();
        let lh = Arc::clone(&live_holders);
        let mc = Arc::clone(&max_concurrent);
        threads.push(std::thread::spawn(move || {
            let mut opts = ClientOptions::new(OwnerName::new(format!("worker-{i}")));
            opts.background_heartbeat = false;
            opts.lease_duration = Duration::from_secs(30);
            let client = LockClient::new(s, cl, opts);

            for _ in 0..20 {
                let mut a = AcquireOptions::new(LockKey::new("K"));
                a.lease_duration = Duration::from_secs(30);
                a.acquire_timeout = Duration::from_secs(10);
                a.refresh_period = Duration::from_millis(5);

                let lock = match client.acquire(a) {
                    Ok(l) => l,
                    Err(AcquireError::Timeout) => continue,
                    Err(e) => panic!("acquire: {e:?}"),
                };

                let now = lh.fetch_add(1, Ordering::SeqCst) + 1;
                mc.fetch_max(now, Ordering::SeqCst);
                assert_eq!(now, 1, "more than one thread in critical section");
                // Brief "critical section" work.
                std::thread::sleep(Duration::from_millis(1));
                lh.fetch_sub(1, Ordering::SeqCst);

                let _ = lock.release(true, &ReleaseOptions::default());
            }
        }));
    }

    // Tick the clock while workers run so any poll-sleeps see virtual time move.
    // MockClock::sleep blocks workers until we advance; without this ticker
    // workers polling via `refresh_period` would hang forever.
    let ticker_clock = clock.clone();
    let ticker = std::thread::spawn(move || {
        for _ in 0..400 {
            std::thread::sleep(Duration::from_millis(2));
            ticker_clock.advance(Duration::from_millis(2));
        }
    });

    for t in threads {
        t.join().unwrap();
    }
    ticker.join().unwrap();

    assert_eq!(
        max_concurrent.load(Ordering::SeqCst),
        1,
        "never more than one owner at a time"
    );
}
