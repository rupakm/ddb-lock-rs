// ddb-lock-dynamodb/src/attrs.rs
//! Serialize `StoredLock` to/from a DynamoDB `HashMap<String, AttributeValue>`.

use aws_sdk_dynamodb::types::AttributeValue;
use ddb_lock_core::{LockKey, OwnerName, Rvn, StoredLock};
use std::collections::HashMap;
use std::time::Duration;
use uuid::Uuid;

pub const A_PK: &str = "lock_key";
pub const A_SK: &str = "sort_key";
pub const A_OWNER: &str = "owner_name";
pub const A_RVN: &str = "record_version_number";
pub const A_LEASE_MS: &str = "lease_duration_ms";
pub const A_DATA: &str = "data";
pub const A_RELEASED: &str = "is_released";

pub fn to_item(lock: &StoredLock) -> HashMap<String, AttributeValue> {
    let mut m = HashMap::new();
    m.insert(A_PK.into(), AttributeValue::S(lock.key.partition.clone()));
    if let Some(s) = &lock.key.sort {
        m.insert(A_SK.into(), AttributeValue::S(s.clone()));
    }
    m.insert(A_OWNER.into(), AttributeValue::S(lock.owner.0.clone()));
    m.insert(A_RVN.into(), AttributeValue::S(lock.rvn.0.to_string()));
    m.insert(
        A_LEASE_MS.into(),
        AttributeValue::N(lock.lease_duration.as_millis().to_string()),
    );
    if let Some(d) = &lock.data {
        m.insert(
            A_DATA.into(),
            AttributeValue::B(aws_sdk_dynamodb::primitives::Blob::new(d.clone())),
        );
    }
    if lock.is_released {
        m.insert(A_RELEASED.into(), AttributeValue::S("1".into()));
    }
    m
}

pub fn from_item(mut m: HashMap<String, AttributeValue>) -> Option<StoredLock> {
    let partition = m.remove(A_PK)?.as_s().ok()?.clone();
    let sort = m.remove(A_SK).and_then(|v| v.as_s().ok().cloned());
    let owner = m.remove(A_OWNER)?.as_s().ok()?.clone();
    let rvn_str = m.remove(A_RVN)?.as_s().ok()?.clone();
    let rvn = Rvn(Uuid::parse_str(&rvn_str).ok()?);
    let lease_ms: u64 = m.remove(A_LEASE_MS)?.as_n().ok()?.parse().ok()?;
    let data = m
        .remove(A_DATA)
        .and_then(|v| v.as_b().ok().map(|b| b.as_ref().to_vec()));
    let is_released = m
        .remove(A_RELEASED)
        .and_then(|v| v.as_s().ok().cloned())
        .map(|s| s == "1")
        .unwrap_or(false);
    Some(StoredLock {
        key: LockKey { partition, sort },
        owner: OwnerName(owner),
        rvn,
        lease_duration: Duration::from_millis(lease_ms),
        data,
        is_released,
    })
}

pub fn key_map(key: &LockKey) -> HashMap<String, AttributeValue> {
    let mut m = HashMap::new();
    m.insert(A_PK.into(), AttributeValue::S(key.partition.clone()));
    if let Some(s) = &key.sort {
        m.insert(A_SK.into(), AttributeValue::S(s.clone()));
    }
    m
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_all_fields() {
        let lock = StoredLock {
            key: LockKey {
                partition: "p".into(),
                sort: Some("s".into()),
            },
            owner: OwnerName("alice".into()),
            rvn: Rvn::new(),
            lease_duration: Duration::from_secs(20),
            data: Some(b"payload".to_vec()),
            is_released: false,
        };
        let m = to_item(&lock);
        let back = from_item(m).unwrap();
        assert_eq!(back, lock);
    }

    #[test]
    fn round_trip_minimal() {
        let lock = StoredLock {
            key: LockKey {
                partition: "p".into(),
                sort: None,
            },
            owner: OwnerName("alice".into()),
            rvn: Rvn::new(),
            lease_duration: Duration::from_millis(500),
            data: None,
            is_released: false,
        };
        let m = to_item(&lock);
        let back = from_item(m).unwrap();
        assert_eq!(back, lock);
    }

    #[test]
    fn round_trip_released_with_data() {
        let lock = StoredLock {
            key: LockKey {
                partition: "p".into(),
                sort: None,
            },
            owner: OwnerName("alice".into()),
            rvn: Rvn::new(),
            lease_duration: Duration::from_secs(10),
            data: Some(b"final".to_vec()),
            is_released: true,
        };
        let m = to_item(&lock);
        let back = from_item(m).unwrap();
        assert_eq!(back, lock);
    }

    #[test]
    fn key_map_respects_sort_key() {
        let k_no_sort = LockKey::new("p");
        let m = key_map(&k_no_sort);
        assert!(m.contains_key(A_PK));
        assert!(!m.contains_key(A_SK));

        let k_sort = LockKey::with_sort("p", "s");
        let m = key_map(&k_sort);
        assert!(m.contains_key(A_PK));
        assert!(m.contains_key(A_SK));
    }
}
