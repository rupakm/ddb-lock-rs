// ddb-lock-core/src/options.rs
use crate::types::LockKey;
use std::time::Duration;

/// Options for `acquire`. Matches (a subset of) Java's `AcquireLockOptions`.
#[derive(Debug, Clone)]
pub struct AcquireOptions {
    pub key: LockKey,
    pub data: Option<Vec<u8>>,
    /// If true, on acquiring an existing released/stale lock, overwrite its `data`
    /// with `self.data`. If false, preserve the existing item's data.
    pub replace_data: bool,
    /// If true, release deletes the DynamoDB item. If false, release marks
    /// `is_released=true` but keeps the item (Java's soft-release semantics).
    pub delete_on_release: bool,
    pub lease_duration: Duration,
    /// Total time budget spent polling before returning `AcquireError::Timeout`.
    pub acquire_timeout: Duration,
    /// Polling interval while another owner holds the lock. One full
    /// `acquire_timeout / refresh_period` polls will happen in the worst case.
    pub refresh_period: Duration,
    /// If true and this client already holds `key`, return the cached `LockItem`
    /// instead of `AcquireError::NotAvailable`.
    pub reentrant: bool,
    /// If true, `acquire` never sleeps: it returns `AcquireError::NotAvailable`
    /// immediately if the lock is currently held and non-stale.
    pub skip_blocking_wait: bool,
    /// Additional DynamoDB attributes merged into the item at acquire time.
    /// Pure pass-through for the DynamoDB adapter; ignored by other backends.
    pub additional_attrs: std::collections::HashMap<String, Vec<u8>>,
}

impl AcquireOptions {
    pub fn new(key: LockKey) -> Self {
        Self {
            key,
            data: None,
            replace_data: false,
            delete_on_release: false,
            lease_duration: Duration::from_secs(20),
            acquire_timeout: Duration::from_secs(10),
            refresh_period: Duration::from_secs(1),
            reentrant: false,
            skip_blocking_wait: false,
            additional_attrs: Default::default(),
        }
    }
}

/// Options for `heartbeat`. Mirrors `SendHeartbeatOptions`.
#[derive(Debug, Clone, Default)]
pub struct HeartbeatOptions {
    /// `None` = leave data unchanged; `Some(None)` = clear; `Some(Some(v))` = set.
    pub new_data: Option<Option<Vec<u8>>>,
}

/// Options for `release`. Mirrors `ReleaseLockOptions`.
#[derive(Debug, Clone, Default)]
pub struct ReleaseOptions {
    /// If `Some`, update `data` as part of the release (useful when leaving
    /// a "final state" payload in a soft-released lock).
    pub new_data: Option<Option<Vec<u8>>>,
    /// If true, missing/stolen-lock errors are swallowed and release returns Ok.
    pub best_effort: bool,
}
