//! AWS DynamoDB adapter for `ddb-lock-core::LockStorage`.

pub mod attrs;
pub mod conditions;
pub mod storage;

pub use storage::DynamoDbStorage;
