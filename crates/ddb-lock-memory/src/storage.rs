// ddb-lock-memory/src/storage.rs
use ddb_lock_core::{LockKey, LockStorage, OwnerName, Rvn, StorageError, StoredLock};
use parking_lot::Mutex;
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Debug, Clone, Default)]
pub struct MemStorage {
    inner: Arc<Mutex<HashMap<LockKey, StoredLock>>>,
}

impl MemStorage {
    pub fn new() -> Self {
        Self::default()
    }

    /// Test-only: forcibly insert or overwrite an item, bypassing conditions.
    #[doc(hidden)]
    pub fn force_put(&self, item: StoredLock) {
        self.inner.lock().insert(item.key.clone(), item);
    }

    /// Test-only: forcibly remove an item, bypassing conditions.
    #[doc(hidden)]
    pub fn force_remove(&self, key: &LockKey) {
        self.inner.lock().remove(key);
    }

    pub fn len(&self) -> usize {
        self.inner.lock().len()
    }
    pub fn is_empty(&self) -> bool {
        self.inner.lock().is_empty()
    }
}

impl LockStorage for MemStorage {
    fn get(&self, key: &LockKey) -> Result<Option<StoredLock>, StorageError> {
        Ok(self.inner.lock().get(key).cloned())
    }

    fn put_if_absent(&self, item: &StoredLock) -> Result<(), StorageError> {
        let mut guard = self.inner.lock();
        if guard.contains_key(&item.key) {
            return Err(StorageError::ConditionalCheckFailed);
        }
        guard.insert(item.key.clone(), item.clone());
        Ok(())
    }

    fn update_if(
        &self,
        expect_rvn: &Rvn,
        expect_owner: &OwnerName,
        new: &StoredLock,
    ) -> Result<(), StorageError> {
        let mut guard = self.inner.lock();
        match guard.get(&new.key) {
            Some(existing) if existing.rvn == *expect_rvn && existing.owner == *expect_owner => {
                guard.insert(new.key.clone(), new.clone());
                Ok(())
            }
            _ => Err(StorageError::ConditionalCheckFailed),
        }
    }

    fn delete_if(
        &self,
        key: &LockKey,
        expect_rvn: &Rvn,
        expect_owner: &OwnerName,
    ) -> Result<(), StorageError> {
        let mut guard = self.inner.lock();
        match guard.get(key) {
            Some(existing) if existing.rvn == *expect_rvn && existing.owner == *expect_owner => {
                guard.remove(key);
                Ok(())
            }
            _ => Err(StorageError::ConditionalCheckFailed),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    fn sample(key: &str, owner: &str, rvn: Rvn) -> StoredLock {
        StoredLock {
            key: LockKey::new(key),
            owner: OwnerName::new(owner),
            rvn,
            lease_duration: Duration::from_secs(10),
            data: None,
            is_released: false,
        }
    }

    #[test]
    fn put_if_absent_inserts_when_empty() {
        let s = MemStorage::new();
        let item = sample("k", "alice", Rvn::new());
        s.put_if_absent(&item).unwrap();
        assert_eq!(s.get(&item.key).unwrap(), Some(item));
    }

    #[test]
    fn put_if_absent_rejects_duplicate() {
        let s = MemStorage::new();
        let item = sample("k", "alice", Rvn::new());
        s.put_if_absent(&item).unwrap();
        let err = s.put_if_absent(&item).unwrap_err();
        assert!(matches!(err, StorageError::ConditionalCheckFailed));
    }

    #[test]
    fn update_if_requires_matching_rvn_and_owner() {
        let s = MemStorage::new();
        let old = sample("k", "alice", Rvn::new());
        s.put_if_absent(&old).unwrap();

        let new = StoredLock {
            rvn: Rvn::new(),
            ..old.clone()
        };

        // Wrong RVN
        let err = s.update_if(&Rvn::new(), &old.owner, &new).unwrap_err();
        assert!(matches!(err, StorageError::ConditionalCheckFailed));

        // Wrong owner
        let err = s
            .update_if(&old.rvn, &OwnerName::new("bob"), &new)
            .unwrap_err();
        assert!(matches!(err, StorageError::ConditionalCheckFailed));

        // Correct: succeeds
        s.update_if(&old.rvn, &old.owner, &new).unwrap();
        assert_eq!(s.get(&old.key).unwrap().unwrap().rvn, new.rvn);
    }

    #[test]
    fn delete_if_removes_with_correct_preconditions() {
        let s = MemStorage::new();
        let item = sample("k", "alice", Rvn::new());
        s.put_if_absent(&item).unwrap();
        s.delete_if(&item.key, &item.rvn, &item.owner).unwrap();
        assert_eq!(s.get(&item.key).unwrap(), None);
    }
}
