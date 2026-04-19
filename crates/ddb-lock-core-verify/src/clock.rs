//! Verus-annotated shadow of `ddb_lock_core::clock::Clock`.
//!
//! Closes B2 in bridge-plan.md §12. The real `Clock` trait has `now` and
//! `sleep`; we model `now` with a ghost timeline so Verus can reason about
//! monotonicity across successive calls. `sleep` is modeled as a no-op for
//! spec purposes (timing is a liveness concern, not safety — skipping it
//! preserves the safety proof but loses liveness, which is fine for now).
//!
//! # Ghost timeline
//!
//! Each `VerifiedClock` carries `last: Ghost<u64>` — the last value returned
//! by `now`. `now`'s `ensures` guarantees `r >= old(self).last@ && self.last@ == r`,
//! so a caller holding two successive `now()` return values knows the second
//! is >= the first. This is exactly the invariant heartbeat's `is_expired`
//! fast-path (B3) and acquire's stale-detection loop (B1) rely on.

use vstd::prelude::*;

verus! {

/// Verus shadow for `ddb_lock_core::clock::Clock`. Parameterization pattern
/// is the same as `VerifiedLockStorage`: protocol bodies take `&mut impl
/// VerifiedClock` and concrete impls (`SystemClock`, `MockClock`) are proven
/// to satisfy the trait in Phase 1.7.
pub trait VerifiedClock {
    /// Ghost timeline: the most recent value returned by `now`. Starts at 0
    /// in `VerifiedClock::new`-style constructors.
    spec fn ghost_last(&self) -> u64;

    /// Current time. Monotonically non-decreasing across successive calls on
    /// the same clock.
    fn now(&mut self) -> (r: u64)
        ensures
            r >= old(self).ghost_last(),
            self.ghost_last() == r;

    /// Sleep for `duration` nanoseconds. Spec: may advance `ghost_last` by
    /// any amount >= duration (real `sleep` guarantees at least that).
    fn sleep(&mut self, duration: u64)
        ensures self.ghost_last() >= old(self).ghost_last() + duration;
}

} // verus!
