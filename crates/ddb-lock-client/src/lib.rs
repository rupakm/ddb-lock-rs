// ddb-lock-client/src/lib.rs
//! Threaded lock client built on top of `ddb-lock-core`.

pub mod client;
pub mod heartbeat_thread;
pub mod session_monitor;
pub mod tracking;

pub use client::{ClientOptions, LockClient, OwnedLock};
