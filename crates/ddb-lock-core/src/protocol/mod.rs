// ddb-lock-core/src/protocol/mod.rs
//! Protocol functions, aligned with Leslie's `MsgLeaseLock` actions.
//!
//! These functions are the sync, backend-agnostic heart of the lock client.
//! Each is a pure state transition over a `LockStorage` and a `Clock`.
//!
//! # Leslie ↔ Rust mapping
//!
//! When we port this module to Verus (plan Track A task M7 / implementation
//! A18–A22 done, porting deferred), each function below becomes a
//! `state_machine!` transition with `requires`/`ensures` clauses derived from
//! the Leslie `MsgNetInv` and `SimRel` invariants in `/Users/rupak/Code/tla/leslie/Leslie/Examples/MsgLeaseLock.lean`.
//! The function names are deliberately chosen to make that mapping as local
//! as possible:
//!
//! | Rust function           | Leslie action phases                                        |
//! |-------------------------|-------------------------------------------------------------|
//! | `acquire::acquire`      | `sendAcquireReq ; processAcquire ; recvAcquireResp`         |
//! | `heartbeat::heartbeat`  | `sendHeartbeatReq ; processHeartbeat ; recvHeartbeatResp`   |
//! | `release::release`      | `sendReleaseReq ; processRelease ; recvReleaseResp`         |
//!
//! `processHeartbeat` / `recvHeartbeatResp` / `sendHeartbeatReq` are NOT yet
//! in the upstream Leslie `MsgLeaseLock` model; Track B of the plan adds them.
//!
//! # What's NOT here
//!
//! - **`expireLease`** — modelled in Leslie; surfaced in Rust only as
//!   `HeartbeatError::LeaseExpired` when the heartbeat fails-fast on a locally
//!   expired lease.
//! - **`dropMsg`** — DynamoDB requests don't silently drop; transport failures
//!   surface as `StorageError::Unavailable`. The model's nondeterministic drop
//!   action is conservatively covered by retry loops in `acquire`.
//! - **`processWrite`** — Leslie models application-level writes through the
//!   lock's fencing token. The Rust client is a lock primitive, not a writer;
//!   the application layer's fenced writes live outside this crate.

pub mod acquire;
pub mod heartbeat;
pub mod release;

pub use acquire::acquire;
pub use heartbeat::heartbeat;
pub use release::release;
