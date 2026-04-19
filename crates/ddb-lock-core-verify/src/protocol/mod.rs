//! Verus-annotated shadow of `ddb_lock_core::protocol`.
//!
//! Each module here mirrors the corresponding file in
//! `ddb-lock-core/src/protocol/`, carrying spec/ensures annotations that
//! discharge the V1–V6 verification conditions from bridge-plan.md §3.

pub mod acquire;
pub mod heartbeat;
pub mod release;
