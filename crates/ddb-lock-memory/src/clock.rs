// ddb-lock-memory/src/clock.rs
use ddb_lock_core::Clock;
use parking_lot::{Condvar, Mutex};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// Manually-advanced clock for deterministic tests.
///
/// `sleep` blocks the caller until another thread calls `advance(…)` such
/// that the cumulative advancement is at least the requested duration.
/// `now()` returns an `Instant` that moves forward only via `advance`.
#[derive(Debug, Clone, Default)]
pub struct MockClock {
    inner: Arc<Inner>,
}

#[derive(Debug)]
struct Inner {
    state: Mutex<State>,
    cv: Condvar,
}

#[derive(Debug)]
struct State {
    base: Instant,
    offset: Duration,
}

impl Default for Inner {
    fn default() -> Self {
        Self {
            state: Mutex::new(State {
                base: Instant::now(),
                offset: Duration::ZERO,
            }),
            cv: Condvar::new(),
        }
    }
}

impl MockClock {
    pub fn new() -> Self {
        Self::default()
    }

    /// Advance virtual time by `d`, waking any threads sleeping past the new
    /// virtual now.
    pub fn advance(&self, d: Duration) {
        let mut guard = self.inner.state.lock();
        guard.offset += d;
        self.inner.cv.notify_all();
    }
}

impl Clock for MockClock {
    fn now(&self) -> Instant {
        let guard = self.inner.state.lock();
        guard.base + guard.offset
    }

    fn sleep(&self, duration: Duration) {
        let mut guard = self.inner.state.lock();
        let wake_offset = guard.offset + duration;
        while guard.offset < wake_offset {
            self.inner.cv.wait(&mut guard);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::thread;

    #[test]
    fn now_moves_only_via_advance() {
        let c = MockClock::new();
        let t0 = c.now();
        assert_eq!(c.now(), t0);
        c.advance(Duration::from_secs(3));
        assert_eq!(c.now(), t0 + Duration::from_secs(3));
    }

    #[test]
    fn sleep_blocks_until_advanced() {
        let c = MockClock::new();
        let c2 = c.clone();
        let handle = thread::spawn(move || {
            c2.sleep(Duration::from_secs(5));
        });
        thread::sleep(Duration::from_millis(20));
        assert!(!handle.is_finished());
        c.advance(Duration::from_secs(6));
        handle.join().unwrap();
    }
}
