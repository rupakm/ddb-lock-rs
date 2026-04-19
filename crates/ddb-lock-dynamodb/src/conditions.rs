// ddb-lock-dynamodb/src/conditions.rs
//! Conditional expression strings used by `DynamoDbStorage` for atomic writes.
//!
//! DynamoDB's `ConditionExpression` is a DSL evaluated server-side against the
//! current item before a write is applied. The strings below encode:
//!
//! - `PK_NOT_EXISTS` — for `put_if_absent`. Succeeds only if no item exists.
//! - `PK_EXISTS_RVN_OWNER_MATCH` — for `delete_if`. Succeeds only if the
//!   existing item's RVN and owner match the caller's expectations.
//! - `PK_EXISTS_RVN_OWNER_ACTIVE` — for `update_if` with
//!   `expect_is_released=false` (heartbeat / soft-release). Additionally
//!   requires the row's `is_released` attribute to be absent (i.e. "live").
//!   This is the E1 fix: without the released check, a stale local handle
//!   from before a soft-release could rotate the RVN and resurrect the lock.
//! - `PK_EXISTS_RVN_OWNER_RELEASED` — for `update_if` with
//!   `expect_is_released=true` (acquire-takeover of a soft-released row).
//!   Requires `is_released = "1"` (the serialized form from `attrs::to_item`).
//!
//! The `#pk`, `#rvn`, `#owner`, `#released` placeholders are resolved via
//! `ExpressionAttributeNames`; `:rvn`, `:owner`, `:released` via
//! `ExpressionAttributeValues`.

use aws_sdk_dynamodb::types::AttributeValue;
use ddb_lock_core::{OwnerName, Rvn};
use std::collections::HashMap;

pub const PK_NOT_EXISTS: &str = "attribute_not_exists(#pk)";

pub const PK_EXISTS_RVN_OWNER_MATCH: &str =
    "attribute_exists(#pk) AND #rvn = :rvn AND #owner = :owner";

/// For `update_if` with `expect_is_released = false` (heartbeat / soft-release).
/// The `attribute_not_exists(#released)` check relies on
/// `attrs::to_item` only writing the `is_released` attribute when the flag is
/// true — absence of the attribute means "active / not released".
pub const PK_EXISTS_RVN_OWNER_ACTIVE: &str =
    "attribute_exists(#pk) AND #rvn = :rvn AND #owner = :owner \
     AND attribute_not_exists(#released)";

/// For `update_if` with `expect_is_released = true` (acquire-takeover).
/// Requires the serialized `is_released = "1"` attribute to be present.
pub const PK_EXISTS_RVN_OWNER_RELEASED: &str =
    "attribute_exists(#pk) AND #rvn = :rvn AND #owner = :owner \
     AND #released = :released";

pub fn names() -> HashMap<String, String> {
    let mut m = HashMap::new();
    m.insert("#pk".into(), crate::attrs::A_PK.into());
    m.insert("#rvn".into(), crate::attrs::A_RVN.into());
    m.insert("#owner".into(), crate::attrs::A_OWNER.into());
    m.insert("#released".into(), crate::attrs::A_RELEASED.into());
    m
}

pub fn values_rvn_owner(rvn: &Rvn, owner: &OwnerName) -> HashMap<String, AttributeValue> {
    let mut m = HashMap::new();
    m.insert(":rvn".into(), AttributeValue::S(rvn.0.to_string()));
    m.insert(":owner".into(), AttributeValue::S(owner.0.clone()));
    m
}

/// Companion to `PK_EXISTS_RVN_OWNER_RELEASED`. Same as
/// `values_rvn_owner` plus a `:released` binding matching the serialized
/// "1" value that `attrs::to_item` writes for a soft-released row.
pub fn values_rvn_owner_released(
    rvn: &Rvn,
    owner: &OwnerName,
) -> HashMap<String, AttributeValue> {
    let mut m = values_rvn_owner(rvn, owner);
    m.insert(":released".into(), AttributeValue::S("1".into()));
    m
}
