use std::time::{Duration, Instant};

/// Source of monotonic time for the protocol.
///
/// The protocol uses `Clock` instead of `std::time::Instant::now` directly
/// so that concurrency tests can drive lease expiry deterministically via
/// `MockClock`. Implementations must be `Send + Sync`.
pub trait Clock: Send + Sync {
    fn now(&self) -> Instant;
    fn sleep(&self, duration: Duration);
}

#[derive(Debug, Default, Clone, Copy)]
pub struct SystemClock;

impl Clock for SystemClock {
    fn now(&self) -> Instant {
        Instant::now()
    }
    fn sleep(&self, duration: Duration) {
        std::thread::sleep(duration);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn system_clock_advances() {
        let c = SystemClock;
        let t0 = c.now();
        c.sleep(Duration::from_millis(1));
        let t1 = c.now();
        assert!(t1 > t0);
    }
}
