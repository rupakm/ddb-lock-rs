// ddb-lock-core/src/storage.rs
use crate::types::{LockKey, OwnerName, Rvn, StoredLock};

#[derive(Debug, thiserror::Error)]
pub enum StorageError {
    /// A conditional write (put_if_absent, update_if, delete_if) was rejected
    /// because the precondition on RVN or owner did not match.
    #[error("conditional check failed")]
    ConditionalCheckFailed,
    /// The backend is transiently unavailable (e.g. 5xx from DynamoDB).
    /// Callers may decide to retry or surface the error.
    #[error("backend temporarily unavailable: {0}")]
    Unavailable(String),
    #[error("backend error: {0}")]
    Backend(Box<dyn std::error::Error + Send + Sync>),
}

/// Low-level storage abstraction shaped after DynamoDB's conditional-write API.
///
/// Implementations MUST make each method atomic with respect to the backing
/// store. In particular:
/// - `put_if_absent` succeeds iff no item exists at `key`.
/// - `update_if` succeeds iff the existing item's RVN and owner match exactly.
/// - `delete_if` succeeds iff the existing item's RVN and owner match exactly.
///
/// All methods are synchronous. Adapters for async backends (DynamoDB) spin
/// up a runtime internally; this keeps `ddb-lock-core` free of async machinery.
pub trait LockStorage: Send + Sync {
    fn get(&self, key: &LockKey) -> Result<Option<StoredLock>, StorageError>;

    fn put_if_absent(&self, item: &StoredLock) -> Result<(), StorageError>;

    fn update_if(
        &self,
        expect_rvn: &Rvn,
        expect_owner: &OwnerName,
        new: &StoredLock,
    ) -> Result<(), StorageError>;

    fn delete_if(
        &self,
        key: &LockKey,
        expect_rvn: &Rvn,
        expect_owner: &OwnerName,
    ) -> Result<(), StorageError>;
}
