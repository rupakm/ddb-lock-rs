//! Minimal example: a single thread acquires a lock backed by `MemStorage`,
//! holds it for 3 seconds while pretending to do work, then drops it.
//!
//!     cargo run -p ddb-lock-examples --bin single_writer

use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::clock::SystemClock;
use ddb_lock_core::{AcquireOptions, LockKey, OwnerName};
use ddb_lock_memory::MemStorage;
use std::time::Duration;

fn main() {
    let storage = MemStorage::new();
    let mut co = ClientOptions::new(OwnerName::new("single-writer"));
    co.lease_duration = Duration::from_secs(5);
    co.heartbeat_period = Duration::from_secs(1);
    let client = LockClient::new(storage, SystemClock, co);

    let mut ao = AcquireOptions::new(LockKey::new("my-resource"));
    ao.lease_duration = Duration::from_secs(5);
    ao.acquire_timeout = Duration::from_secs(5);

    let lock = client.acquire(ao).expect("acquire failed");
    println!("acquired lock on {:?}", lock.key());
    std::thread::sleep(Duration::from_secs(3));
    drop(lock);
    println!("released");
}
