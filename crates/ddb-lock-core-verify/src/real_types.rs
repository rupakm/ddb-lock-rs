//! Verus-compatible wrappers for real Rust types used by `ddb-lock-core`.
//!
//! `external_type_specification` declares the types as opaque to Verus; the
//! `external_body` makes the verifier trust the implementation. For the Eq
//! traits, `assume_specification` lifts the concrete `PartialEq::eq` body
//! into a Verus axiom that `a == b` in exec space equals `a == b` in spec
//! space.
//!
//! ## Phase 1.5a coverage (this commit)
//!
//! - `Uuid` — rvn identity. Opaque with `==`.
//!
//! ## Phase 1.5b — deferred (see bridge-plan.md §12 Phase 1.5b notes)
//!
//! Full migration of `String`, `Vec<u8>`, `Instant`, `Duration` to real
//! types requires:
//! - Converting `StoredLock`/`LockItem` from `Copy` to `Clone`-only.
//! - Adding `assume_specification`s for `String::clone`, `Vec<T>::clone`
//!   (generic form — `allocator_api` unstable feature needed).
//! - Rewriting all `.clone()` sites in protocol bodies through explicit
//!   clone helpers (Verus can't infer Clone spec for user structs with
//!   derived Clone impls; `assume_specification` on a type with `derive(Clone)`
//!   triggers a verifier panic: `assertion failed: !method_impls.contains(&p)`
//!   in `vir/src/traits.rs:501`).
//! - Converting trait signatures from by-value (`item: StoredLock`) to
//!   by-reference (`item: &StoredLock`) — which requires revisiting the
//!   existing ensures that rely on by-value ownership semantics.
//!
//! The Phase 1.5b migration is structurally doable but needs ~1 day of
//! careful refactoring + Verus-idiom research. Scheduled for a later session.

use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUuid(uuid::Uuid);

pub assume_specification [<uuid::Uuid as core::cmp::PartialEq>::eq]
    (a: &uuid::Uuid, b: &uuid::Uuid) -> (r: bool)
    ensures r == (a == b);

} // verus!
