// Prototype 05: LockStorage-shaped trait with all four methods, plus a
// toy generic caller mimicking the shape of protocol::acquire's new-lock
// case (get + put_if_absent + post-state observation).
//
// Goal: confirm the trait-annotation pattern scales to our real shape
// before committing to Phase 1 of the bridge.

use vstd::prelude::*;

verus! {

#[derive(Copy, Clone)]
pub struct LockKey(pub u64);

// Simplified StoredLock: just key + rvn + owner for shape testing.
#[derive(Copy, Clone)]
pub struct StoredLock {
    pub key: LockKey,
    pub rvn: u64,
    pub owner: u64,
}

pub enum StorageError {
    ConditionalCheckFailed,
    Unavailable,
}

pub trait LockStorage {
    spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;

    fn get(&self, key: LockKey) -> (r: Result<Option<StoredLock>, StorageError>)
        ensures match r {
            Ok(opt) => opt == (if self.ghost_items().dom().contains(key) {
                Some(self.ghost_items()[key])
            } else {
                None::<StoredLock>
            }),
            Err(StorageError::ConditionalCheckFailed) => false, // get never CCFs
            Err(StorageError::Unavailable) => true,
        };

    fn put_if_absent(&mut self, item: StoredLock) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => !old(self).ghost_items().dom().contains(item.key)
                   && self.ghost_items() == old(self).ghost_items().insert(item.key, item),
            Err(StorageError::ConditionalCheckFailed) =>
                old(self).ghost_items().dom().contains(item.key)
             && self.ghost_items() == old(self).ghost_items(),
            Err(StorageError::Unavailable) =>
                self.ghost_items() == old(self).ghost_items(),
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
            Err(StorageError::Unavailable) =>
                self.ghost_items() == old(self).ghost_items(),
        };

    fn delete_if(
        &mut self,
        key: LockKey,
        expect_rvn: u64,
        expect_owner: u64,
    ) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => old(self).ghost_items().dom().contains(key)
                  && old(self).ghost_items()[key].rvn == expect_rvn
                  && old(self).ghost_items()[key].owner == expect_owner
                  && self.ghost_items() == old(self).ghost_items().remove(key),
            Err(StorageError::ConditionalCheckFailed) =>
                self.ghost_items() == old(self).ghost_items(),
            Err(StorageError::Unavailable) =>
                self.ghost_items() == old(self).ghost_items(),
        };
}

pub enum AcquireError { NotAvailable, Transient }

// Toy acquire: the simplest case of protocol::acquire — "new-lock" path.
// If storage has no entry for key, try put_if_absent with a fresh entry.
// If it succeeds, storage now has our entry.
pub fn toy_acquire_new_only<S: LockStorage>(
    storage: &mut S,
    key: LockKey,
    owner: u64,
    fresh_rvn: u64,
) -> (r: Result<StoredLock, AcquireError>)
    ensures match r {
        Ok(item) => item.key == key
                 && item.owner == owner
                 && item.rvn == fresh_rvn
                 && storage.ghost_items().dom().contains(key)
                 && storage.ghost_items()[key] == item,
        Err(AcquireError::NotAvailable) =>
                 storage.ghost_items().dom().contains(key)
              && storage.ghost_items() == old(storage).ghost_items(),
        Err(AcquireError::Transient) =>
                 storage.ghost_items() == old(storage).ghost_items(),
    },
{
    // Observe current storage state.
    match storage.get(key) {
        Err(_) => Err(AcquireError::Transient),
        Ok(Some(_)) => {
            // Held by someone (or released — but toy doesn't handle that case).
            Err(AcquireError::NotAvailable)
        }
        Ok(None) => {
            // Empty — try to create a new entry.
            let new_item = StoredLock { key, rvn: fresh_rvn, owner };
            match storage.put_if_absent(new_item) {
                Ok(()) => Ok(new_item),
                Err(StorageError::ConditionalCheckFailed) => {
                    // Raced — someone else inserted between our get and put.
                    Err(AcquireError::NotAvailable)
                }
                Err(StorageError::Unavailable) => Err(AcquireError::Transient),
            }
        }
    }
}

} // verus!

fn main() {}
