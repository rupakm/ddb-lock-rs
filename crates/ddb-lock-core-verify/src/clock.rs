//! Verus-annotated shadow of `ddb_lock_core::clock::Clock`.
//!
//! Uses real `Instant` and `Duration` (Phase 1.5 migrated). The ghost
//! timeline is modeled via an uninterpreted `instant_ge` relation — Verus
//! doesn't have built-in Instant arithmetic, so we axiomatize "the clock
//! never goes backwards" through the trait's ensures directly.

use vstd::prelude::*;

#[allow(unused_imports)]
use crate::real_types::*;

use std::time::{Duration, Instant};

verus! {

/// Spec-level `Instant` comparison: `a >= b` on the timeline.
pub uninterp spec fn instant_ge(a: Instant, b: Instant) -> bool;

/// Verus shadow for `ddb_lock_core::clock::Clock`.
pub trait VerifiedClock {
    /// Ghost timeline: the most recent value returned by `now`.
    spec fn ghost_last(&self) -> Instant;

    /// Current time. Monotonically non-decreasing.
    fn now(&mut self) -> (r: Instant)
        ensures
            instant_ge(r, old(self).ghost_last()),
            self.ghost_last() == r;

    /// Sleep for `duration`. `ghost_last` advances by at least the duration
    /// (in the abstract timeline; we don't model wall-clock arithmetic).
    fn sleep(&mut self, duration: Duration)
        ensures instant_ge(self.ghost_last(), old(self).ghost_last());
}

} // verus!
