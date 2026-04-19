// Prototype 12: Verus-annotated heartbeat.
//
// Mirrors ddb-lock-core::protocol::heartbeat. Encodes §3/V4:
//   - Pre: pre-storage[lock.key] matches (lock.rvn, lock.owner).
//   - On Ok: storage item at lock.key now has fresh_rvn + same owner;
//     lock handle itself is updated in place (rvn + acquired_at).
//   - On CCF (theft): storage unchanged; lock handle unchanged; return
//     OwnershipLost.
//   - On soft-released self: return OwnershipLost immediately without
//     touching storage (prevents resurrection — see E1 in the deep
//     review of ddb-lock-rs).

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

pub enum HeartbeatError {
    OwnershipLost,
    LeaseExpired,
    Storage(StorageError),
}

pub trait VerifiedLockStorage {
    spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;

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

// Heartbeat rotates the RVN of a held lock.
pub fn heartbeat<S: VerifiedLockStorage>(
    storage: &mut S,
    lock: &mut LockItem,
    fresh_rvn: u64,
    now_ns: u64,
) -> (r: Result<(), HeartbeatError>)
    ensures
        // On any error, storage unchanged.
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items(),
            Ok(()) => true,
        },

        // On Ok, lock handle is unchanged EXCEPT rvn and acquired_at.
        match r {
            Ok(()) => lock.stored.key == old(lock).stored.key
                   && lock.stored.owner == old(lock).stored.owner
                   && lock.stored.lease_ms == old(lock).stored.lease_ms
                   && lock.stored.is_released == old(lock).stored.is_released
                   && lock.stored.rvn == fresh_rvn
                   && lock.acquired_at == now_ns,
            Err(_) => lock.stored == old(lock).stored
                   && lock.acquired_at == old(lock).acquired_at,
        },

        // V4: on Ok, storage at lock.key now reflects the new RVN + same
        // owner/key/etc. Pre-storage[lock.key] had the pre-RVN (what the
        // caller was holding); post-storage[lock.key] has the new_rvn.
        match r {
            Ok(()) => storage.ghost_items().dom().contains(lock.stored.key)
                  && storage.ghost_items()[lock.stored.key] == lock.stored
                  && old(storage).ghost_items().dom().contains(old(lock).stored.key)
                  && old(storage).ghost_items()[old(lock).stored.key].rvn == old(lock).stored.rvn
                  && old(storage).ghost_items()[old(lock).stored.key].owner == old(lock).stored.owner,
            Err(_) => true,
        },
{
    // Short-circuit: if the handle is already self-released, reject
    // without touching storage. Prevents a released lock from being
    // resurrected via update_if (see E1 in the ddb-lock-rs deep review).
    if lock.stored.is_released {
        return Err(HeartbeatError::OwnershipLost);
    }

    let new_stored = StoredLock {
        rvn: fresh_rvn,
        ..lock.stored
    };

    match storage.update_if(lock.stored.rvn, lock.stored.owner, new_stored) {
        Ok(()) => {
            lock.stored = new_stored;
            lock.acquired_at = now_ns;
            Ok(())
        }
        Err(StorageError::ConditionalCheckFailed) => {
            Err(HeartbeatError::OwnershipLost)
        }
        Err(e) => Err(HeartbeatError::Storage(e)),
    }
}

} // verus!

fn main() {}
