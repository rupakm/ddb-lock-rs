use std::time::{Duration, Instant};
use uuid::Uuid;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LockKey {
    pub partition: String,
    pub sort: Option<String>,
}

impl LockKey {
    pub fn new(partition: impl Into<String>) -> Self {
        Self {
            partition: partition.into(),
            sort: None,
        }
    }

    pub fn with_sort(partition: impl Into<String>, sort: impl Into<String>) -> Self {
        Self {
            partition: partition.into(),
            sort: Some(sort.into()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct OwnerName(pub String);

impl OwnerName {
    pub fn new(name: impl Into<String>) -> Self {
        Self(name.into())
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rvn(pub Uuid);

impl Rvn {
    pub fn new() -> Self {
        Self(Uuid::new_v4())
    }
}

impl Default for Rvn {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredLock {
    pub key: LockKey,
    pub owner: OwnerName,
    pub rvn: Rvn,
    pub lease_duration: Duration,
    pub data: Option<Vec<u8>>,
    pub is_released: bool,
}

#[derive(Debug, Clone)]
pub struct LockItem {
    pub stored: StoredLock,
    pub acquired_at: Instant,
}

impl LockItem {
    pub fn key(&self) -> &LockKey {
        &self.stored.key
    }
    pub fn owner(&self) -> &OwnerName {
        &self.stored.owner
    }
    pub fn rvn(&self) -> Rvn {
        self.stored.rvn
    }
    pub fn data(&self) -> Option<&[u8]> {
        self.stored.data.as_deref()
    }

    pub fn is_expired(&self, now: Instant) -> bool {
        now.saturating_duration_since(self.acquired_at) > self.stored.lease_duration
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rvn_generates_unique_values() {
        let a = Rvn::new();
        let b = Rvn::new();
        assert_ne!(a, b);
    }

    #[test]
    fn lock_key_equality() {
        let k1 = LockKey::new("foo");
        let k2 = LockKey::new("foo");
        let k3 = LockKey::with_sort("foo", "bar");
        assert_eq!(k1, k2);
        assert_ne!(k1, k3);
    }

    #[test]
    fn lock_item_is_expired_after_lease_duration() {
        let now = Instant::now();
        let stored = StoredLock {
            key: LockKey::new("foo"),
            owner: OwnerName::new("alice"),
            rvn: Rvn::new(),
            lease_duration: Duration::from_secs(5),
            data: None,
            is_released: false,
        };
        let item = LockItem {
            stored,
            acquired_at: now,
        };
        assert!(!item.is_expired(now + Duration::from_secs(4)));
        assert!(item.is_expired(now + Duration::from_secs(6)));
    }
}
