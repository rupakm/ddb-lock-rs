// Prototype 10: Verus-annotated acquire() new-lock case.
//
// Takes the shape of ddb-lock-core::protocol::acquire's "no existing lock"
// path. Encodes §4 of bridge-plan.md:
//   V1 (fencing): the only state change is via put_if_absent
//   V3 (handle/storage correspondence): on Ok, returned LockItem matches post-storage
//   V6 (safe failures): errors leave storage unchanged
//
// Does NOT handle:
//   - soft-released case (Case 2 of real acquire)
//   - stale-detection loop (Case 3 of real acquire)
//
// Prototype 11 will extend this with contention handling.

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
    pub acquired_at: u64, // nanoseconds since some epoch
}

pub enum StorageError {
    ConditionalCheckFailed,
    Unavailable,
    Backend,
}

pub enum AcquireError {
    NotAvailable, // lock already held, don't try to steal (this prototype)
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
}

pub struct AcquireOptions {
    pub key: LockKey,
    pub lease_ms: u64,
    pub acquire_timeout_ms: u64,
}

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

// Acquire's new-lock case. Takes &mut storage, a fresh RVN from the caller
// (who is responsible for tracking RVN freshness — see prototype 07 for the
// pattern), and returns a LockItem on success.
pub fn acquire_new_lock<S: VerifiedLockStorage>(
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
        // V3: on success, returned handle matches post-storage, has the
        // requested owner/key/rvn/lease, and is not released.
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
        // V1: on success, state changed specifically by insertion at opts.key;
        // pre-state did not contain opts.key.
        match r {
            Ok(_) => !old(storage).ghost_items().dom().contains(opts.key),
            Err(_) => true,
        },
{
    match storage.get(opts.key) {
        Err(e) => Err(AcquireError::Storage(e)),
        Ok(Some(_)) => Err(AcquireError::NotAvailable),
        Ok(None) => {
            let new_lock = build_new(opts.key, owner, fresh_rvn, opts);
            match storage.put_if_absent(new_lock) {
                Ok(()) => Ok(LockItem {
                    stored: new_lock,
                    acquired_at: now_ns,
                }),
                Err(StorageError::ConditionalCheckFailed) => {
                    // Someone inserted between our get and put.
                    Err(AcquireError::NotAvailable)
                }
                Err(e) => Err(AcquireError::Storage(e)),
            }
        }
    }
}

} // verus!

fn main() {}
