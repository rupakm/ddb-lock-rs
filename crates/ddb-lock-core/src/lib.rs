//! Protocol core for a lease-based distributed lock, parameterized by a
//! `LockStorage` backend and a `Clock`. No threads or I/O live in this crate.

pub mod clock;
pub mod errors;
pub mod options;
pub mod protocol;
pub mod storage;
pub mod types;

#[cfg(feature = "trace")]
pub mod trace;

pub use clock::Clock;
pub use errors::{AcquireError, HeartbeatError, ReleaseError};
pub use options::{AcquireOptions, HeartbeatOptions, ReleaseOptions};
pub use storage::{LockStorage, StorageError};
pub use types::{LockItem, LockKey, OwnerName, Rvn, StoredLock};
