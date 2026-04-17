// ddb-lock-core/src/errors.rs
use crate::storage::StorageError;

#[derive(Debug, thiserror::Error)]
pub enum AcquireError {
    #[error("lock is currently held and acquire_timeout elapsed")]
    Timeout,
    #[error("lock is currently held (skip_blocking_wait=true)")]
    NotAvailable,
    #[error(transparent)]
    Storage(#[from] StorageError),
}

#[derive(Debug, thiserror::Error)]
pub enum HeartbeatError {
    /// The lock has been stolen (RVN/owner mismatch). The caller should treat
    /// the `LockItem` as no longer held.
    #[error("lock no longer owned by this client")]
    OwnershipLost,
    /// Local lease already expired when we went to heartbeat. Storage may or
    /// may not still have our row.
    #[error("lock already expired locally")]
    LeaseExpired,
    #[error(transparent)]
    Storage(#[from] StorageError),
}

#[derive(Debug, thiserror::Error)]
pub enum ReleaseError {
    #[error("lock no longer owned by this client")]
    OwnershipLost,
    #[error(transparent)]
    Storage(#[from] StorageError),
}
