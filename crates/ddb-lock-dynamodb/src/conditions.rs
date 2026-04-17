// ddb-lock-dynamodb/src/conditions.rs
//! Conditional expression strings used by `DynamoDbStorage` for atomic writes.
//!
//! DynamoDB's `ConditionExpression` is a DSL evaluated server-side against the
//! current item before a write is applied. The strings below encode:
//!
//! - `PK_NOT_EXISTS` — for `put_if_absent`. Succeeds only if no item exists.
//! - `PK_EXISTS_RVN_OWNER_MATCH` — for `update_if`/`delete_if`. Succeeds only if
//!   the existing item's RVN and owner match the caller's expectations.
//!
//! The `#pk`, `#rvn`, `#owner` placeholders are resolved via
//! `ExpressionAttributeNames`; `:rvn`, `:owner` via `ExpressionAttributeValues`.

use aws_sdk_dynamodb::types::AttributeValue;
use ddb_lock_core::{OwnerName, Rvn};
use std::collections::HashMap;

pub const PK_NOT_EXISTS: &str = "attribute_not_exists(#pk)";

pub const PK_EXISTS_RVN_OWNER_MATCH: &str =
    "attribute_exists(#pk) AND #rvn = :rvn AND #owner = :owner";

pub fn names() -> HashMap<String, String> {
    let mut m = HashMap::new();
    m.insert("#pk".into(), crate::attrs::A_PK.into());
    m.insert("#rvn".into(), crate::attrs::A_RVN.into());
    m.insert("#owner".into(), crate::attrs::A_OWNER.into());
    m
}

pub fn values_rvn_owner(rvn: &Rvn, owner: &OwnerName) -> HashMap<String, AttributeValue> {
    let mut m = HashMap::new();
    m.insert(":rvn".into(), AttributeValue::S(rvn.0.to_string()));
    m.insert(":owner".into(), AttributeValue::S(owner.0.clone()));
    m
}
