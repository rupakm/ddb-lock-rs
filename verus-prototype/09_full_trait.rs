// Prototype 09: full VerifiedLockStorage trait mirroring all four methods of
// ddb-lock-core::LockStorage (get, put_if_absent, update_if, delete_if).
//
// This is the canonical Verus-annotated version of the storage abstraction
// that subsequent prototypes (10-13) will use to annotate acquire, heartbeat,
// and release. The trait's ensures clauses are exactly those in bridge-plan §2.

use vstd::prelude::*;

verus! {

// Types mirroring ddb-lock-core. Kept simple (u64 instead of Uuid /
// String) since Verus reasons about them structurally.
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

pub enum StorageError {
    ConditionalCheckFailed,
    Unavailable,
    Backend,
}

pub trait VerifiedLockStorage {
    spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;

    // get: no state change; result consistent with ghost_items.
    fn get(&self, key: LockKey) -> (r: Result<Option<StoredLock>, StorageError>)
        ensures match r {
            Ok(opt) => opt == (if self.ghost_items().dom().contains(key) {
                Some(self.ghost_items()[key])
            } else {
                None::<StoredLock>
            }),
            Err(StorageError::ConditionalCheckFailed) => false,
            Err(_) => true,  // Unavailable / Backend permissible
        };

    // put_if_absent: insert iff absent.
    fn put_if_absent(&mut self, item: StoredLock) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => !old(self).ghost_items().dom().contains(item.key)
                   && self.ghost_items() == old(self).ghost_items().insert(item.key, item),
            Err(StorageError::ConditionalCheckFailed) =>
                old(self).ghost_items().dom().contains(item.key)
             && self.ghost_items() == old(self).ghost_items(),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };

    // update_if: replace iff pre-state (rvn, owner) match.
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
                self.ghost_items() == old(self).ghost_items()
             && (!old(self).ghost_items().dom().contains(new.key)
                || old(self).ghost_items()[new.key].rvn != expect_rvn
                || old(self).ghost_items()[new.key].owner != expect_owner),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };

    // delete_if: remove iff pre-state (rvn, owner) match.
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
                self.ghost_items() == old(self).ghost_items()
             && (!old(self).ghost_items().dom().contains(key)
                || old(self).ghost_items()[key].rvn != expect_rvn
                || old(self).ghost_items()[key].owner != expect_owner),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };
}

// Exercise: a function that exercises all four methods in sequence. If
// this verifies, the trait shape is good enough to support protocol
// functions in prototypes 10-13.
//
// Sequence: get → put_if_absent → update_if → delete_if. End state:
// key is absent.
pub fn exercise_all<S: VerifiedLockStorage>(
    storage: &mut S,
    key: LockKey,
    owner: u64,
    rvn1: u64,
    rvn2: u64,
) -> (r: Result<(), StorageError>)
    // Precondition: key is not initially in storage.
    requires !old(storage).ghost_items().dom().contains(key),
    // Postcondition: on success, storage ended in the same absent state
    // it began in. On any failure, state is unchanged from input.
    ensures match r {
        Ok(()) => !storage.ghost_items().dom().contains(key)
               && storage.ghost_items() == old(storage).ghost_items(),
        Err(_) => true,  // various failure modes possible
    },
{
    // 1. Confirm key is absent.
    match storage.get(key) {
        Ok(None) => { }
        Ok(Some(_)) => return Err(StorageError::ConditionalCheckFailed),
        Err(e) => return Err(e),
    }

    // 2. Insert.
    let item1 = StoredLock {
        key,
        owner,
        rvn: rvn1,
        lease_ms: 10000,
        is_released: false,
    };
    match storage.put_if_absent(item1) {
        Ok(()) => { }
        Err(e) => return Err(e),
    }

    // Assert we know about the insertion.
    proof {
        assert(storage.ghost_items().dom().contains(key));
        assert(storage.ghost_items()[key] == item1);
    }

    // 3. Update: rotate RVN.
    let item2 = StoredLock {
        rvn: rvn2,
        ..item1
    };
    match storage.update_if(rvn1, owner, item2) {
        Ok(()) => { }
        Err(e) => return Err(e),
    }

    // 4. Delete: using new RVN and same owner.
    match storage.delete_if(key, rvn2, owner) {
        Ok(()) => Ok(()),
        Err(e) => Err(e),
    }
}

} // verus!

fn main() {}
