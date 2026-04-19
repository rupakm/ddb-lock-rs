// ddb-lock-dynamodb/src/storage.rs
//! `LockStorage` impl backed by AWS DynamoDB.
//!
//! The `LockStorage` trait is sync; this adapter holds a tokio `runtime::Handle`
//! and calls `handle.block_on(...)` on each storage operation. Callers must
//! supply a runtime handle — we don't create one internally so that binaries
//! using the adapter can share a single runtime across components.
//!
//! # Important contracts
//!
//! 1. **Table must be lock-client-exclusive.** `update_if` issues `PutItem`
//!    with a conditional expression, which overwrites the entire item. If any
//!    other code writes non-lock attributes into the same row, those
//!    attributes are lost on every lease renewal.
//!
//! 2. **Do not call `LockStorage` methods from within a tokio task running on
//!    the same runtime** that was passed to `new()`. `block_on` nested inside
//!    its own runtime panics with `"Cannot start a runtime from within a
//!    runtime"`. From an async context, wrap calls in `tokio::task::
//!    spawn_blocking` or use a dedicated runtime for the lock client.

use crate::{attrs, conditions};
use aws_sdk_dynamodb::error::{ProvideErrorMetadata, SdkError};
use aws_sdk_dynamodb::operation::delete_item::DeleteItemError;
use aws_sdk_dynamodb::operation::put_item::PutItemError;
use aws_sdk_dynamodb::Client;
use ddb_lock_core::{LockKey, LockStorage, OwnerName, Rvn, StorageError, StoredLock};
use std::sync::Arc;
use tokio::runtime::Handle as RtHandle;

pub struct DynamoDbStorage {
    client: Arc<Client>,
    table: String,
    runtime: RtHandle,
}

impl DynamoDbStorage {
    /// Construct from an existing `aws_sdk_dynamodb::Client`, the table name,
    /// and a tokio runtime handle. The caller owns the runtime and is
    /// responsible for keeping it alive.
    pub fn new(client: Client, table: impl Into<String>, runtime: RtHandle) -> Self {
        Self {
            client: Arc::new(client),
            table: table.into(),
            runtime,
        }
    }
}

/// Translate an AWS `SdkError` to our `StorageError`. Transient errors
/// (throttling, timeouts, dispatch failures) become `Unavailable`; everything
/// else becomes `Backend`. CCF is handled at the operation call-site.
fn convert<E>(e: SdkError<E>) -> StorageError
where
    E: ProvideErrorMetadata + std::fmt::Debug + Send + Sync + 'static,
{
    let transient = match &e {
        SdkError::TimeoutError(_) | SdkError::DispatchFailure(_) => true,
        SdkError::ServiceError(svc) => svc
            .err()
            .code()
            .map(|c| {
                c == "ProvisionedThroughputExceededException"
                    || c == "ThrottlingException"
                    || c == "InternalServerError"
                    || c == "ServiceUnavailable"
            })
            .unwrap_or(false),
        _ => false,
    };
    if transient {
        StorageError::Unavailable(format!("{e}"))
    } else {
        StorageError::Backend(Box::new(std::io::Error::other(format!("{e:?}"))))
    }
}

impl LockStorage for DynamoDbStorage {
    fn get(&self, key: &LockKey) -> Result<Option<StoredLock>, StorageError> {
        // Note: `attrs::from_item` returns `Option<StoredLock>` and conflates
        // "row absent" with "row malformed". We compensate here: DynamoDB
        // tells us whether a row was returned (via `resp.item.is_none()`), so
        // `None` from `from_item` on a present row means corruption, which we
        // surface as `Backend` rather than silently masking as "not found".
        let client = Arc::clone(&self.client);
        let table = self.table.clone();
        let km = attrs::key_map(key);
        self.runtime.block_on(async move {
            let resp = client
                .get_item()
                .table_name(&table)
                .consistent_read(true)
                .set_key(Some(km))
                .send()
                .await
                .map_err(convert)?;
            match resp.item {
                None => Ok(None),
                Some(item) => match attrs::from_item(item) {
                    Some(sl) => Ok(Some(sl)),
                    None => Err(StorageError::Backend(Box::new(std::io::Error::other(
                        "dynamodb row present but could not be parsed as StoredLock",
                    )))),
                },
            }
        })
    }

    fn put_if_absent(&self, item: &StoredLock) -> Result<(), StorageError> {
        let client = Arc::clone(&self.client);
        let table = self.table.clone();
        let m = attrs::to_item(item);
        let names = conditions::names();
        self.runtime.block_on(async move {
            match client
                .put_item()
                .table_name(&table)
                .condition_expression(conditions::PK_NOT_EXISTS)
                .set_expression_attribute_names(Some(names))
                .set_item(Some(m))
                .send()
                .await
            {
                Ok(_) => Ok(()),
                Err(e) => match &e {
                    SdkError::ServiceError(svc)
                        if matches!(
                            svc.err(),
                            PutItemError::ConditionalCheckFailedException(_)
                        ) =>
                    {
                        Err(StorageError::ConditionalCheckFailed)
                    }
                    _ => Err(convert(e)),
                },
            }
        })
    }

    fn update_if(
        &self,
        expect_rvn: &Rvn,
        expect_owner: &OwnerName,
        expect_is_released: bool,
        new: &StoredLock,
    ) -> Result<(), StorageError> {
        // We implement update_if via PutItem with a conditional expression,
        // because StoredLock is the whole item — this is simpler than
        // UpdateItem with per-attribute SET expressions. Java uses UpdateItem;
        // PutItem is correct iff no other code writes non-lock attributes into
        // the same row, which is the case here because the table is
        // lock-client-only by convention.
        //
        // The `expect_is_released` parameter selects the appropriate CAS:
        //   false (heartbeat / soft-release): require `is_released` attribute
        //         absent — matches `attrs::to_item`'s convention of only
        //         writing the attribute when the flag is true.
        //   true  (acquire-takeover): require `is_released = "1"`.
        // This is the E1 fix (see `docs/findings-for-paper.md`).
        let client = Arc::clone(&self.client);
        let table = self.table.clone();
        let m = attrs::to_item(new);
        let names = conditions::names();
        let (condition, values) = if expect_is_released {
            (
                conditions::PK_EXISTS_RVN_OWNER_RELEASED,
                conditions::values_rvn_owner_released(expect_rvn, expect_owner),
            )
        } else {
            (
                conditions::PK_EXISTS_RVN_OWNER_ACTIVE,
                conditions::values_rvn_owner(expect_rvn, expect_owner),
            )
        };
        self.runtime.block_on(async move {
            match client
                .put_item()
                .table_name(&table)
                .condition_expression(condition)
                .set_expression_attribute_names(Some(names))
                .set_expression_attribute_values(Some(values))
                .set_item(Some(m))
                .send()
                .await
            {
                Ok(_) => Ok(()),
                Err(e) => match &e {
                    SdkError::ServiceError(svc)
                        if matches!(
                            svc.err(),
                            PutItemError::ConditionalCheckFailedException(_)
                        ) =>
                    {
                        Err(StorageError::ConditionalCheckFailed)
                    }
                    _ => Err(convert(e)),
                },
            }
        })
    }

    fn delete_if(
        &self,
        key: &LockKey,
        expect_rvn: &Rvn,
        expect_owner: &OwnerName,
    ) -> Result<(), StorageError> {
        let client = Arc::clone(&self.client);
        let table = self.table.clone();
        let km = attrs::key_map(key);
        let names = conditions::names();
        let values = conditions::values_rvn_owner(expect_rvn, expect_owner);
        self.runtime.block_on(async move {
            match client
                .delete_item()
                .table_name(&table)
                .condition_expression(conditions::PK_EXISTS_RVN_OWNER_MATCH)
                .set_expression_attribute_names(Some(names))
                .set_expression_attribute_values(Some(values))
                .set_key(Some(km))
                .send()
                .await
            {
                Ok(_) => Ok(()),
                Err(e) => match &e {
                    SdkError::ServiceError(svc)
                        if matches!(
                            svc.err(),
                            DeleteItemError::ConditionalCheckFailedException(_)
                        ) =>
                    {
                        Err(StorageError::ConditionalCheckFailed)
                    }
                    _ => Err(convert(e)),
                },
            }
        })
    }
}
