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

#[allow(unused_imports)]
use crate::real_types::*;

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

/// Mirrors `ddb_lock_core::options::HeartbeatOptions`. `new_data` uses the
/// tri-state `Option<Option<u64>>` pattern (stand-in for `Option<Option<Vec<u8>>>`):
/// `None` → preserve existing data; `Some(None)` → clear; `Some(Some(v))` → set.
pub struct HeartbeatOptions {
    pub new_data: Option<Option<u64>>,
}

/// Apply the tri-state `new_data` operator to a pre-existing data value.
/// Pure spec helper so both the body and the ensures can share logic.
pub open spec fn apply_new_data(existing: Option<u64>, new_data: Option<Option<u64>>) -> Option<u64> {
    match new_data {
        None => existing,
        Some(v) => v,
    }
}

/// Rotate the RVN on a held lock. On success, both the storage entry and
/// the caller's handle are updated in place to a fresh RVN drawn from
/// `gen`. On CCF (lock stolen or deleted), the handle is left untouched
/// and `OwnershipLost` is returned. If the lease has already expired at
/// `now_ns`, returns `LeaseExpired` immediately without touching storage
/// or `gen` — see B3 in bridge-plan.md §12.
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
    opts: &HeartbeatOptions,
) -> (r: Result<(), HeartbeatError>)
    ensures
        // On any error, storage is unchanged.
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items(),
            Ok(()) => true,
        },
        // B3: if the pre-lock is already expired at now_ns, heartbeat
        // returns LeaseExpired without ever calling storage or gen.
        match r {
            Err(HeartbeatError::LeaseExpired) =>
                old(lock).is_expired_spec(now_ns)
             && storage.ghost_items() == old(storage).ghost_items()
             && gen.used@ == old(gen).used@
             && lock.stored == old(lock).stored
             && lock.acquired_at == old(lock).acquired_at,
            _ => true,
        },
        // On Ok, lock handle is unchanged EXCEPT rvn (fresh),
        // acquired_at (→ now_ns), and data (per the tri-state opts.new_data).
        // On error, handle is completely unchanged.
        match r {
            Ok(()) => lock.stored.key == old(lock).stored.key
                   && lock.stored.owner == old(lock).stored.owner
                   && lock.stored.lease_ms == old(lock).stored.lease_ms
                   && lock.stored.is_released == old(lock).stored.is_released
                   && lock.stored.data == apply_new_data(old(lock).stored.data, opts.new_data)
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
    // B3 fast-path. If the caller's handle has already expired at now_ns,
    // there's no point attempting the CAS — another acquirer may already
    // have taken over. Refuse without touching storage or generator.
    if lock.is_expired(now_ns) {
        return Err(HeartbeatError::LeaseExpired);
    }

    // E1 short-circuit. A handle that already thinks it's self-released
    // should not be able to CAS storage. Without this check, a soft-released
    // handle could rotate its RVN via update_if and effectively resurrect
    // the lock. See the ddb-lock-rs deep review of the Java and Rust client
    // behavior under self-release races.
    if lock.stored.is_released {
        return Err(HeartbeatError::OwnershipLost);
    }

    let fresh_rvn = gen.fresh();
    let new_data = match opts.new_data {
        None => lock.stored.data,
        Some(v) => v,
    };
    let new_stored = StoredLock {
        rvn: fresh_rvn,
        data: new_data,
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
