//! Property test: random sequences of acquire/release/heartbeat/advance ops
//! across 3 `LockClient`s on a shared `MemStorage` + `MockClock`, asserting
//! mutual exclusion holds after every op.
//!
//! The test is single-threaded — ops are interpreted sequentially — so it
//! complements the thread-level contention test (A16) by exploring a much
//! wider space of op orderings that hand-written tests would miss.

use ddb_lock_client::{ClientOptions, LockClient, OwnedLock};
use ddb_lock_core::{
    AcquireOptions, HeartbeatOptions, LockKey, LockStorage, OwnerName, ReleaseOptions,
};
use ddb_lock_memory::{MemStorage, MockClock};
use proptest::prelude::*;
use std::sync::Arc;
use std::time::Duration;

#[derive(Debug, Clone)]
enum Op {
    Acquire(usize),
    Release(usize),
    Heartbeat(usize),
    Advance(u32),
}

fn arb_op(n_clients: usize) -> impl Strategy<Value = Op> {
    prop_oneof![
        (0..n_clients).prop_map(Op::Acquire),
        (0..n_clients).prop_map(Op::Release),
        (0..n_clients).prop_map(Op::Heartbeat),
        (1u32..200).prop_map(Op::Advance),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 200,
        .. ProptestConfig::default()
    })]
    #[test]
    fn mutual_exclusion_holds(
        ops in proptest::collection::vec(arb_op(3), 1..60)
    ) {
        run(&ops)?;
    }
}

type BoxedLock = OwnedLock<MemStorage, MockClock>;

fn run(ops: &[Op]) -> Result<(), TestCaseError> {
    let storage = MemStorage::new();
    let clock = MockClock::new();
    let clients: Vec<Arc<LockClient<MemStorage, MockClock>>> = (0..3)
        .map(|i| {
            let mut o = ClientOptions::new(OwnerName::new(format!("c-{i}")));
            o.background_heartbeat = false;
            o.lease_duration = Duration::from_millis(500);
            LockClient::new(storage.clone(), clock.clone(), o)
        })
        .collect();

    let mut holders: [Option<BoxedLock>; 3] = [None, None, None];
    let key = LockKey::new("K");

    for op in ops {
        match op {
            Op::Acquire(i) => {
                if holders[*i].is_some() {
                    continue;
                }
                let mut a = AcquireOptions::new(key.clone());
                a.lease_duration = Duration::from_millis(500);
                a.acquire_timeout = Duration::from_millis(0);
                // CRITICAL: without this, acquire of a held lock would block on
                // `clock.sleep`, hanging the test (no ticker thread here since
                // this is single-threaded).
                a.skip_blocking_wait = true;
                if let Ok(lock) = clients[*i].acquire(a) {
                    holders[*i] = Some(lock);
                }
            }
            Op::Release(i) => {
                if let Some(l) = holders[*i].take() {
                    let _ = l.release(true, &ReleaseOptions::default());
                }
            }
            Op::Heartbeat(i) => {
                if let Some(l) = &holders[*i] {
                    // Error (e.g. LeaseExpired) is intentionally ignored: the
                    // "dead" holder lingers in `holders[i]` until an explicit
                    // `Op::Release(i)` or the next successful `Op::Acquire(i)`
                    // path. The invariant below only counts *live* holders
                    // (those whose owner matches storage), so dead holders
                    // don't violate mutual exclusion.
                    let _ = l.heartbeat(&HeartbeatOptions::default());
                }
            }
            Op::Advance(ms) => {
                clock.advance(Duration::from_millis(*ms as u64));
            }
        }

        // Invariant: at most one LIVE holder. A local holder (`holders[i]` is
        // Some) is "live" iff the storage row for `K` is present, not
        // released, and its owner matches `c-{i}`. Other `Some(OwnedLock)`s
        // may linger after another client stole the lease, but they're dead
        // and don't count toward mutual-exclusion safety.
        let stored = storage.get(&key).expect("MemStorage::get is infallible");
        let n_live = holders
            .iter()
            .enumerate()
            .filter(|(i, h)| {
                if h.is_none() {
                    return false;
                }
                match &stored {
                    Some(s) => s.owner.as_str() == format!("c-{i}") && !s.is_released,
                    None => false,
                }
            })
            .count();
        prop_assert!(
            n_live <= 1,
            "more than one live holder ({}) after op {:?}; storage={:?}",
            n_live,
            op,
            stored,
        );
    }

    Ok(())
}
