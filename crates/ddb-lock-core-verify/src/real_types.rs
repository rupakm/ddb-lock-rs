//! Verus-compatible wrappers for real Rust types used by `ddb-lock-core`.
//!
//! `external_type_specification` declares the types as opaque to Verus; the
//! `external_body` makes the verifier trust the implementation. For the Eq
//! traits, `assume_specification` lifts the concrete `PartialEq::eq` body
//! into a Verus axiom that `a == b` in exec space equals `a == b` in spec
//! space.
//!
//! ## Phase 1.5 coverage (closed)
//!
//! - `Uuid` — rvn identity. Opaque with `==` via `PartialEq::eq` spec.
//! - `Instant` — wall-clock timestamp. Opaque; comparison via uninterpreted
//!   spec `instant_ge`. `Duration` uses `vstd::std_specs::core::ExDuration`
//!   (already present in vstd).
//!
//! Per Phase 1.5b plan `docs/verus-phase-1.5b-plan.md`, String / Vec / Option
//! clones come from vstd's own specs — no duplicates here.

use vstd::prelude::*;

verus! {

// ----- Uuid (rvn identity) -----

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUuid(uuid::Uuid);

pub assume_specification [<uuid::Uuid as core::cmp::PartialEq>::eq]
    (a: &uuid::Uuid, b: &uuid::Uuid) -> (r: bool)
    ensures r == (a == b);

// ----- Instant (wall-clock timestamp) -----

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExInstant(std::time::Instant);

pub assume_specification [<std::time::Instant as core::cmp::PartialEq>::eq]
    (a: &std::time::Instant, b: &std::time::Instant) -> (r: bool)
    ensures r == (a == b);

} // verus!
