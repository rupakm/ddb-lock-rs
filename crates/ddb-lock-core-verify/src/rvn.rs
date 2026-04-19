//! Verus-annotated fresh-RVN generator.
//!
//! Models `ddb_lock_core::types::Rvn::new()` (which wraps `Uuid::new_v4()`)
//! as a ghost-tracked stateful generator. Each call to `fresh` returns a
//! `Uuid` provably distinct from every previously-returned value. Real
//! `Uuid::v4()` relies on probabilistic randomness; we axiomatize
//! non-collision via `#[verifier::external_body]`.
//!
//! Closes B6 in bridge-plan.md §12: protocol bodies (acquire, heartbeat)
//! CALL `fresh` internally rather than accepting an already-fresh value,
//! so the V2 freshness obligation is discharged inside the verified body
//! rather than assumed at the call site.
//!
//! Phase 1.5a — migrated from `u64` stand-in to real `uuid::Uuid`.

use vstd::prelude::*;

// Pull in the external_type_specification for Uuid.
#[allow(unused_imports)]
use crate::real_types::*;

use uuid::Uuid;

verus! {

/// Ghost-tracked generator of fresh `Uuid` values. Models `Uuid::new_v4()`.
/// In production, `used` vanishes (it's `Ghost<_>`); the verifier uses it
/// to track non-collision across a sequence of `fresh` calls.
pub struct RvnGen {
    pub used: Ghost<Set<Uuid>>,
}

impl RvnGen {
    /// Create a new generator with empty history.
    pub fn new() -> (r: Self)
        ensures r.used@ == Set::<Uuid>::empty(),
    {
        RvnGen { used: Ghost(Set::empty()) }
    }

    /// Produce a fresh RVN. The returned value is provably distinct from
    /// every value returned by any prior call on this generator. Body is
    /// trusted (axiomatization of UUID v4's collision resistance).
    #[verifier::external_body]
    pub fn fresh(&mut self) -> (rvn: Uuid)
        ensures
            !old(self).used@.contains(rvn),
            self.used@ == old(self).used@.insert(rvn),
    {
        Uuid::new_v4()
    }
}

} // verus!
