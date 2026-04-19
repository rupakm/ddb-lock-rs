//! Verus-annotated shadow of `ddb_lock_core::protocol::acquire`.
//!
//! Currently covers the non-blocking path (all three cases: absent /
//! soft-released / held). The blocking path with stale-detection poll loop
//! (Phase 1.6, bridge-plan.md §12 B1) is deferred to a future revision of
//! this file — it will replace `acquire_nonblock` or add a sibling
//! `acquire_blocking`.
//!
//! Discharges ensures V1 (fencing), V3 (handle/storage correspondence),
//! V6 (safe failures) for the non-blocking path.
//!
//! Ported from `verus-prototype/11_acquire_nonblock.rs` with shared types
//! consolidated into `crate::storage`.

use vstd::prelude::*;

use crate::rvn::RvnGen;
use crate::storage::{LockKey, LockItem, StoredLock, StorageError, VerifiedLockStorage};

verus! {

/// Protocol-layer error surface for acquire. Mirrors
/// `ddb_lock_core::errors::AcquireError`.
pub enum AcquireError {
    NotAvailable,
    Timeout,
    Storage(StorageError),
}

/// Mirrors `ddb_lock_core::options::AcquireOptions`, field-for-field for the
/// ones the protocol reads. Missing fields vs. real type (pending Phase 1.5):
/// `replace_data`, `reentrant`, `additional_attrs`, `refresh_period`,
/// `skip_blocking_wait` (here subsumed by calling the nonblock variant),
/// `data`.
pub struct AcquireOptions {
    pub key: LockKey,
    pub lease_ms: u64,
    pub acquire_timeout_ms: u64,
}

/// Build a fresh `StoredLock` for Case-1 (install) or Case-2 (takeover).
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

/// Non-blocking acquire. One-shot attempt; no polling. Handles the three
/// cases in one place:
///
/// - **Case 1** (`get` returns `None`): try `put_if_absent` with a fresh
///   RVN. CCF → raced, return `NotAvailable`. Other storage error →
///   propagate.
/// - **Case 2** (`get` returns `Some` with `is_released=true`): try
///   `update_if` to take over with a fresh RVN. CCF → raced, return
///   `NotAvailable`. Other → propagate.
/// - **Case 3** (`get` returns `Some` with `is_released=false`): the lock is
///   held by someone else and not yet expired (stale detection lives in the
///   blocking variant). Return `NotAvailable`.
///
/// # Freshness (V2)
///
/// The RVN baked into the returned `LockItem` comes from `gen.fresh()`,
/// which Verus trusts as never-seen-before. So V2 ("every successful
/// acquire returns a previously-unused RVN") is discharged inside this
/// function rather than being assumed via the caller's contract — see
/// bridge-plan.md §12 B6.
pub fn acquire_nonblock<S: VerifiedLockStorage>(
    storage: &mut S,
    gen: &mut RvnGen,
    owner: u64,
    now_ns: u64,
    opts: &AcquireOptions,
) -> (r: Result<LockItem, AcquireError>)
    ensures
        // V6: on error, storage is unchanged.
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items(),
            Ok(_) => true,
        },
        // V3: on success, the returned handle reflects post-storage and
        // carries the requested owner + a fresh RVN.
        match r {
            Ok(item) => storage.ghost_items().dom().contains(item.stored.key)
                     && storage.ghost_items()[item.stored.key] == item.stored
                     && item.stored.key == opts.key
                     && item.stored.owner == owner
                     && item.stored.lease_ms == opts.lease_ms
                     && item.stored.is_released == false
                     && item.acquired_at == now_ns,
            Err(_) => true,
        },
        // V2: on success, the returned RVN was never before produced by
        // this generator AND is now recorded in the generator's history.
        match r {
            Ok(item) => !old(gen).used@.contains(item.stored.rvn)
                     && gen.used@.contains(item.stored.rvn),
            Err(_) => true,
        },
{
    match storage.get(opts.key) {
        Err(e) => Err(AcquireError::Storage(e)),

        Ok(None) => {
            // Case 1: slot empty, try install with a fresh RVN.
            let fresh_rvn = gen.fresh();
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
            // Case 2: soft-released, try takeover with a fresh RVN.
            let fresh_rvn = gen.fresh();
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
            // Case 3: held and not released. Non-blocking variant gives
            // up; blocking variant (Phase 1.6) polls with stale detection.
            Err(AcquireError::NotAvailable)
        }
    }
}

} // verus!
