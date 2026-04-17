// ddb-lock-client/src/heartbeat_thread.rs
//! Background thread that heartbeats every lock in `HeldLocks` on a period.

use crate::client::ClientOptions;
use crate::session_monitor::SessionMonitorRegistry;
use crate::tracking::HeldLocks;
use ddb_lock_core::{Clock, HeartbeatError, HeartbeatOptions, LockStorage, StorageError};
use parking_lot::{Condvar, Mutex};
use std::sync::Arc;
use std::thread::JoinHandle;

pub struct HeartbeatHandle {
    state: Arc<HeartbeatState>,
    join: Option<JoinHandle<()>>,
}

#[derive(Default)]
struct HeartbeatState {
    shutting_down: Mutex<bool>,
    cv: Condvar,
}

impl HeartbeatHandle {
    pub fn shutdown(mut self) {
        {
            let mut g = self.state.shutting_down.lock();
            *g = true;
            self.state.cv.notify_all();
        }
        if let Some(j) = self.join.take() {
            let _ = j.join();
        }
    }
}

/// Spawn a daemon thread that heartbeats every lock in `held` on
/// `options.heartbeat_period`. Does not hold a reference to `LockClient`;
/// takes the subcomponents it needs so there is no ownership cycle.
pub fn spawn<S, C>(
    storage: Arc<S>,
    clock: Arc<C>,
    held: HeldLocks,
    session_monitors: SessionMonitorRegistry,
    options: ClientOptions,
) -> HeartbeatHandle
where
    S: LockStorage + 'static,
    C: Clock + 'static,
{
    let state = Arc::new(HeartbeatState::default());
    let state2 = Arc::clone(&state);
    let join = std::thread::Builder::new()
        .name("ddb-lock-heartbeat".into())
        .spawn(move || run(storage, clock, held, session_monitors, options, state2))
        .expect("spawn heartbeat thread");
    HeartbeatHandle {
        state,
        join: Some(join),
    }
}

fn run<S, C>(
    storage: Arc<S>,
    clock: Arc<C>,
    held: HeldLocks,
    session_monitors: SessionMonitorRegistry,
    options: ClientOptions,
    state: Arc<HeartbeatState>,
) where
    S: LockStorage,
    C: Clock,
{
    loop {
        // Wait for period-or-shutdown, under the shutdown mutex.
        {
            let mut g = state.shutting_down.lock();
            if *g {
                return;
            }
            state.cv.wait_for(&mut g, options.heartbeat_period);
            if *g {
                return;
            }
        }
        // Heartbeat every held lock. Error-handling decision tree:
        //   - OwnershipLost / LeaseExpired: ALWAYS drop the key from `held`
        //     (and shut down its session monitor). Storage says we no longer
        //     own the row; keeping it locally would be a lie.
        //   - Storage::Unavailable: branch on `hold_lock_on_service_unavailable`.
        //       * true  -> keep the lock locally, retry next tick (debug log).
        //       * false -> drop the lock (warn log), so callers don't continue
        //                  using a row whose liveness we can't confirm.
        //   - any other error: warn and keep locally for the next tick.
        for key in held.keys() {
            match held.heartbeat_in_place(&key, &*storage, &*clock, &HeartbeatOptions::default()) {
                Ok(()) => {
                    // Tell any associated session monitor its lease was
                    // refreshed; this resets the danger-zone timer.
                    session_monitors.record_heartbeat(&key);
                }
                Err(HeartbeatError::OwnershipLost) | Err(HeartbeatError::LeaseExpired) => {
                    let _ = held.remove(&key);
                    if let Some(m) = session_monitors.remove(&key) {
                        m.shutdown();
                    }
                }
                Err(HeartbeatError::Storage(StorageError::Unavailable(reason))) => {
                    if options.hold_lock_on_service_unavailable {
                        tracing::debug!(
                            ?key,
                            %reason,
                            "storage unavailable; keeping lock locally"
                        );
                    } else {
                        tracing::warn!(
                            ?key,
                            %reason,
                            "storage unavailable; dropping lock (set hold_lock_on_service_unavailable=true to retry)"
                        );
                        let _ = held.remove(&key);
                        if let Some(m) = session_monitors.remove(&key) {
                            m.shutdown();
                        }
                    }
                }
                Err(e) => {
                    tracing::warn!(?key, ?e, "heartbeat error");
                }
            }
        }
    }
}
