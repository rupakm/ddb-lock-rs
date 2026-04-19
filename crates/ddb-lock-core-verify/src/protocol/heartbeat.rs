//! Verus-annotated shadow of `ddb_lock_core::protocol::heartbeat`.
//!
//! Discharges ensures V4 (heartbeat rotates RVN, preserves ownership) from
//! bridge-plan.md §3. Additionally encodes the E1 short-circuit: a handle
//! whose `is_released=true` is rejected without touching storage, which
//! prevents soft-released self-handles from being resurrected via
//! `update_if` (see the ddb-lock-rs deep review).
//!
//! Deferred (bridge-plan.md §12 B3, B4, B5):
//! - `is_expired(now)` fast-path — real `heartbeat.rs:26-28` returns
//!   `LeaseExpired` BEFORE touching storage. Not modeled here.
//! - `opts.new_data` tri-state — real code can preserve/clear/set the
//!   `data` field via `Option<Option<Vec<u8>>>`. Not modeled here.
//!
//! Ported from `verus-prototype/12_heartbeat.rs` with shared types
//! consolidated into `crate::storage`.

use vstd::prelude::*;

use crate::rvn::RvnGen;
use crate::storage::{LockItem, StoredLock, StorageError, VerifiedLockStorage};

verus! {

/// Protocol-layer error surface for heartbeat. Mirrors
/// `ddb_lock_core::errors::HeartbeatError`.
pub enum HeartbeatError {
    OwnershipLost,
    LeaseExpired,
    Storage(StorageError),
}

/// Rotate the RVN on a held lock. On success, both the storage entry and
/// the caller's handle are updated in place to a fresh RVN drawn from
/// `gen`. On CCF (lock stolen or deleted), the handle is left untouched
/// and `OwnershipLost` is returned.
///
/// # Freshness (V2)
///
/// Heartbeat draws the new RVN from `gen.fresh()` which Verus trusts as
/// never-seen-before (bridge-plan.md §12 B6). On Err, `gen` may still have
/// been advanced if the fresh call happened before CCF — this is fine
/// because freshness is a one-way predicate: a value drawn but not used
/// just stays in the history.
pub fn heartbeat<S: VerifiedLockStorage>(
    storage: &mut S,
    gen: &mut RvnGen,
    lock: &mut LockItem,
    now_ns: u64,
) -> (r: Result<(), HeartbeatError>)
    ensures
        // On any error, storage is unchanged.
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items(),
            Ok(()) => true,
        },
        // On Ok, lock handle is unchanged EXCEPT rvn (fresh) and
        // acquired_at (→ now_ns). On error, handle is completely unchanged.
        match r {
            Ok(()) => lock.stored.key == old(lock).stored.key
                   && lock.stored.owner == old(lock).stored.owner
                   && lock.stored.lease_ms == old(lock).stored.lease_ms
                   && lock.stored.is_released == old(lock).stored.is_released
                   && lock.acquired_at == now_ns,
            Err(_) => lock.stored == old(lock).stored
                   && lock.acquired_at == old(lock).acquired_at,
        },
        // V2: on Ok, the new RVN was never before produced by gen AND is
        // now recorded in gen's history.
        match r {
            Ok(()) => !old(gen).used@.contains(lock.stored.rvn)
                   && gen.used@.contains(lock.stored.rvn),
            Err(_) => true,
        },
        // V4: on Ok, storage at lock.key now reflects the new RVN + same
        // owner/key/etc. The CAS that succeeded means pre-storage had the
        // pre-RVN; post-storage has the new RVN.
        match r {
            Ok(()) => storage.ghost_items().dom().contains(lock.stored.key)
                  && storage.ghost_items()[lock.stored.key] == lock.stored
                  && old(storage).ghost_items().dom().contains(old(lock).stored.key)
                  && old(storage).ghost_items()[old(lock).stored.key].rvn == old(lock).stored.rvn
                  && old(storage).ghost_items()[old(lock).stored.key].owner == old(lock).stored.owner,
            Err(_) => true,
        },
{
    // E1 short-circuit. A handle that already thinks it's self-released
    // should not be able to CAS storage. Without this check, a soft-released
    // handle could rotate its RVN via update_if and effectively resurrect
    // the lock. See the ddb-lock-rs deep review of the Java and Rust client
    // behavior under self-release races.
    if lock.stored.is_released {
        return Err(HeartbeatError::OwnershipLost);
    }

    let fresh_rvn = gen.fresh();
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
