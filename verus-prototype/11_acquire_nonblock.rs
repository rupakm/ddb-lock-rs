// Prototype 11: Verus-annotated non-blocking acquire.
//
// Extends prototype 10 with soft-release takeover (Case 2) and a safe
// Case 3 (held + not released → return NotAvailable without polling).
// Equivalent to ddb-lock-core::protocol::acquire with skip_blocking_wait=true.
//
// The stale-detection poll loop (real Case 3) will be a follow-up. This
// prototype covers all storage-write paths (put_if_absent + update_if)
// and all ensures V1/V3/V6.

use vstd::prelude::*;

verus! {

#[derive(Copy, Clone)]
pub struct LockKey {
    pub partition: u64,
    pub sort: Option<u64>,
}

#[derive(Copy, Clone)]
pub struct StoredLock {
    pub key: LockKey,
    pub owner: u64,
    pub rvn: u64,
    pub lease_ms: u64,
    pub is_released: bool,
}

#[derive(Copy, Clone)]
pub struct LockItem {
    pub stored: StoredLock,
    pub acquired_at: u64,
}

pub enum StorageError {
    ConditionalCheckFailed,
    Unavailable,
    Backend,
}

pub enum AcquireError {
    NotAvailable,
    Timeout,
    Storage(StorageError),
}

pub trait VerifiedLockStorage {
    spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;

    fn get(&self, key: LockKey) -> (r: Result<Option<StoredLock>, StorageError>)
        ensures match r {
            Ok(opt) => opt == (if self.ghost_items().dom().contains(key) {
                Some(self.ghost_items()[key])
            } else {
                None::<StoredLock>
            }),
            Err(StorageError::ConditionalCheckFailed) => false,
            Err(_) => true,
        };

    fn put_if_absent(&mut self, item: StoredLock) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => !old(self).ghost_items().dom().contains(item.key)
                   && self.ghost_items() == old(self).ghost_items().insert(item.key, item),
            Err(StorageError::ConditionalCheckFailed) =>
                old(self).ghost_items().dom().contains(item.key)
             && self.ghost_items() == old(self).ghost_items(),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };

    fn update_if(
        &mut self,
        expect_rvn: u64,
        expect_owner: u64,
        new: StoredLock,
    ) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => old(self).ghost_items().dom().contains(new.key)
                  && old(self).ghost_items()[new.key].rvn == expect_rvn
                  && old(self).ghost_items()[new.key].owner == expect_owner
                  && self.ghost_items() == old(self).ghost_items().insert(new.key, new),
            Err(StorageError::ConditionalCheckFailed) =>
                self.ghost_items() == old(self).ghost_items(),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };
}

pub struct AcquireOptions {
    pub key: LockKey,
    pub lease_ms: u64,
    pub acquire_timeout_ms: u64,
}

// Build a fresh StoredLock (Case 1 and Case 2 both use this).
pub fn build_new(
    key: LockKey,
    owner: u64,
    fresh_rvn: u64,
    opts: &AcquireOptions,
) -> (r: StoredLock)
    ensures
        r.key == key,
        r.owner == owner,
        r.rvn == fresh_rvn,
        r.lease_ms == opts.lease_ms,
        r.is_released == false,
{
    StoredLock {
        key,
        owner,
        rvn: fresh_rvn,
        lease_ms: opts.lease_ms,
        is_released: false,
    }
}

// Non-blocking acquire: one-shot attempt, no polling.
//
// Behavior:
// - If storage has no entry at opts.key: try put_if_absent.
//   - Ok → Ok(new LockItem).
//   - CCF (raced with another client) → Err(NotAvailable).
//   - Other storage error → Err(Storage(...)).
// - If storage has an entry and is_released=true: try update_if to take over.
//   - Ok → Ok(new LockItem with fresh RVN).
//   - CCF (raced) → Err(NotAvailable).
//   - Other → Err(Storage(...)).
// - If storage has an entry and is_released=false: return Err(NotAvailable)
//   immediately (the blocking/stale-detection variant lives in a later prototype).
pub fn acquire_nonblock<S: VerifiedLockStorage>(
    storage: &mut S,
    owner: u64,
    fresh_rvn: u64,
    now_ns: u64,
    opts: &AcquireOptions,
) -> (r: Result<LockItem, AcquireError>)
    ensures
        // V6: on error, storage unchanged.
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items(),
            Ok(_) => true,
        },
        // V3: on success, returned handle matches post-storage and carries
        // the requested owner + fresh RVN.
        match r {
            Ok(item) => storage.ghost_items().dom().contains(item.stored.key)
                     && storage.ghost_items()[item.stored.key] == item.stored
                     && item.stored.key == opts.key
                     && item.stored.owner == owner
                     && item.stored.rvn == fresh_rvn
                     && item.stored.lease_ms == opts.lease_ms
                     && item.stored.is_released == false
                     && item.acquired_at == now_ns,
            Err(_) => true,
        },
{
    match storage.get(opts.key) {
        Err(e) => Err(AcquireError::Storage(e)),

        Ok(None) => {
            // Case 1: no entry — try to install.
            let new_lock = build_new(opts.key, owner, fresh_rvn, opts);
            match storage.put_if_absent(new_lock) {
                Ok(()) => Ok(LockItem {
                    stored: new_lock,
                    acquired_at: now_ns,
                }),
                Err(StorageError::ConditionalCheckFailed) => {
                    Err(AcquireError::NotAvailable)
                }
                Err(e) => Err(AcquireError::Storage(e)),
            }
        }

        Ok(Some(existing)) if existing.is_released => {
            // Case 2: soft-released — take over.
            let new_lock = build_new(opts.key, owner, fresh_rvn, opts);
            match storage.update_if(existing.rvn, existing.owner, new_lock) {
                Ok(()) => Ok(LockItem {
                    stored: new_lock,
                    acquired_at: now_ns,
                }),
                Err(StorageError::ConditionalCheckFailed) => {
                    Err(AcquireError::NotAvailable)
                }
                Err(e) => Err(AcquireError::Storage(e)),
            }
        }

        Ok(Some(_)) => {
            // Case 3: held and not released. Non-blocking variant.
            Err(AcquireError::NotAvailable)
        }
    }
}

} // verus!

fn main() {}
