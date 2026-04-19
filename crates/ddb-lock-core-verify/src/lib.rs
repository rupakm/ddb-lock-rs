//! Verus verification shadow crate for `ddb-lock-core`.
//!
//! This crate does not ship any runtime behavior. Its only job is to carry
//! the Verus spec/ensures annotations for the types and protocols defined in
//! `ddb-lock-core`, so that `cargo verus verify -p ddb-lock-core-verify`
//! produces a verification result. Under ordinary `cargo build` the entire
//! crate compiles to an empty lib (Verus annotations erase through `vstd`).
//!
//! # Layout
//!
//! - `storage`  — shadow `VerifiedLockStorage` trait mirroring
//!                `ddb_lock_core::LockStorage` with ghost-state spec fns.
//! - `protocol` — shadow of `ddb_lock_core::protocol` with verified bodies
//!                for `acquire_nonblock`, `heartbeat`, and `release`.
//!
//! The pattern is borrowed from the standalone prototypes in
//! `verus-prototype/`. See `bridge-plan.md` §12 Phase 1.8 for why this lives
//! in a sibling crate rather than under `#[cfg(feature = "verus")]` on
//! `ddb-lock-core` itself (cargo-verus bug: features don't propagate to
//! `cargo metadata`, so optional `vstd` stays invisible to the verus driver).

use vstd::prelude::*;

pub mod real_types;
pub mod clock;
pub mod rvn;
pub mod storage;
pub mod protocol;
pub mod dynamodb_impl;
pub mod mem_impl;
