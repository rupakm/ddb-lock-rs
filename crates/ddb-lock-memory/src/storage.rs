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
        expect_is_released: bool,
        new: &StoredLock,
    ) -> Result<(), StorageError> {
        // CAS on rvn + owner + is_released. The extra `is_released` check
        // eliminates the E1 race (see `docs/findings-for-paper.md`): without
        // it, a stale local handle from before a soft-release could rotate
        // the RVN and resurrect the lock. Callers pass `expect_is_released`
        // matching their intent (heartbeat / soft-release pass `false`;
        // acquire-takeover of a soft-released row passes `true`).
        let mut guard = self.inner.lock();
        match guard.get(&new.key) {
            Some(existing)
                if existing.rvn == *expect_rvn
                    && existing.owner == *expect_owner
                    && existing.is_released == expect_is_released =>
            {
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
        let err = s
            .update_if(&Rvn::new(), &old.owner, false, &new)
            .unwrap_err();
        assert!(matches!(err, StorageError::ConditionalCheckFailed));

        // Wrong owner
        let err = s
            .update_if(&old.rvn, &OwnerName::new("bob"), false, &new)
            .unwrap_err();
        assert!(matches!(err, StorageError::ConditionalCheckFailed));

        // Correct: succeeds
        s.update_if(&old.rvn, &old.owner, false, &new).unwrap();
        assert_eq!(s.get(&old.key).unwrap().unwrap().rvn, new.rvn);
    }

    /// Regression test for the E1 race fix. Once a row is soft-released,
    /// `update_if` with `expect_is_released=false` must reject even when
    /// RVN + owner match — preventing a stale handle from resurrecting the
    /// lock on a subsequent heartbeat. Conversely, `update_if` with
    /// `expect_is_released=true` (the acquire-takeover path) succeeds on a
    /// soft-released row.
    #[test]
    fn update_if_rejects_soft_released_when_expecting_active() {
        let s = MemStorage::new();
        let mut live = sample("k", "alice", Rvn::new());
        s.put_if_absent(&live).unwrap();

        // Soft-release: caller owns the rvn/owner, row flips to is_released=true.
        let released = StoredLock {
            is_released: true,
            ..live.clone()
        };
        s.update_if(&live.rvn, &live.owner, false, &released).unwrap();
        assert!(s.get(&live.key).unwrap().unwrap().is_released);

        // Simulate a stale handle trying to heartbeat (expect active live row).
        // With the E1 fix, this must be rejected even though rvn+owner still match.
        let rotated = StoredLock {
            rvn: Rvn::new(),
            ..live.clone()
        };
        let err = s
            .update_if(&live.rvn, &live.owner, false, &rotated)
            .unwrap_err();
        assert!(matches!(err, StorageError::ConditionalCheckFailed));

        // The row is unchanged (still soft-released).
        let after = s.get(&live.key).unwrap().unwrap();
        assert!(after.is_released);
        assert_eq!(after.rvn, live.rvn);

        // Sanity: acquire-takeover (expect_is_released=true) succeeds on the
        // soft-released row.
        live.rvn = Rvn::new();
        live.is_released = false;
        s.update_if(&released.rvn, &released.owner, true, &live)
            .unwrap();
        let taken = s.get(&live.key).unwrap().unwrap();
        assert!(!taken.is_released);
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
