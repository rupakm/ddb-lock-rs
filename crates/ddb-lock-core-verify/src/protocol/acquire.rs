//! Verus-annotated shadow of `ddb_lock_core::protocol::acquire`.
//!
//! Phase 1.5 migrated — real types throughout. Covers non-blocking +
//! bounded-poll blocking. Discharges V1/V2/V3/V6 (stale-detection still
//! deferred per §12 B1).

use vstd::prelude::*;

#[allow(unused_imports)]
use crate::real_types::*;

use std::time::{Duration, Instant};
use uuid::Uuid;

use crate::clock::VerifiedClock;
use crate::rvn::RvnGen;
use crate::storage::*;

verus! {

pub enum AcquireError {
    NotAvailable,
    Timeout,
    Storage(StorageError),
}

/// Mirrors `ddb_lock_core::options::AcquireOptions`.
pub struct AcquireOptions {
    pub key: LockKey,
    pub lease_duration: Duration,
    pub acquire_timeout: Duration,
    pub data: Option<Vec<u8>>,
    pub replace_data: bool,
}

/// Build a fresh `StoredLock` for Case-1 (install).
pub fn build_new(
    key: &LockKey,
    owner: &String,
    fresh_rvn: Uuid,
    opts: &AcquireOptions,
) -> (r: StoredLock)
    ensures
        r.key == *key,
        r.owner == *owner,
        r.rvn == fresh_rvn,
        r.lease_duration == opts.lease_duration,
        option_vec_u8_eq(r.data, opts.data),
        r.is_released == false,
{
    StoredLock {
        key: key.clone(),
        owner: owner.clone(),
        rvn: fresh_rvn,
        lease_duration: opts.lease_duration,
        data: opts.data.clone(),
        is_released: false,
    }
}

/// Build a `StoredLock` for Case-2 (takeover). Uses `opts.data` if
/// `replace_data=true`, otherwise `existing.data`. Mirrors `acquire.rs:113-134`.
pub fn build_takeover(
    owner: &String,
    fresh_rvn: Uuid,
    existing: &StoredLock,
    opts: &AcquireOptions,
) -> (r: StoredLock)
    ensures
        r.key == opts.key,
        r.owner == *owner,
        r.rvn == fresh_rvn,
        r.lease_duration == opts.lease_duration,
        option_vec_u8_eq(r.data, if opts.replace_data { opts.data } else { existing.data }),
        r.is_released == false,
{
    let data = if opts.replace_data { opts.data.clone() } else { existing.data.clone() };
    StoredLock {
        key: opts.key.clone(),
        owner: owner.clone(),
        rvn: fresh_rvn,
        lease_duration: opts.lease_duration,
        data,
        is_released: false,
    }
}

/// Non-blocking acquire. One-shot attempt; no polling.
pub fn acquire_nonblock<S: VerifiedLockStorage>(
    storage: &mut S,
    gen: &mut RvnGen,
    owner: &String,
    now: Instant,
    opts: &AcquireOptions,
) -> (r: Result<LockItem, AcquireError>)
    ensures
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items(),
            Ok(_) => true,
        },
        match r {
            Ok(item) => storage.ghost_items().dom().contains(item.stored.key)
                     && stored_lock_eq(item.stored, storage.ghost_items()[item.stored.key])
                     && item.stored.key == opts.key
                     && item.stored.owner == *owner
                     && item.stored.lease_duration == opts.lease_duration
                     && item.stored.is_released == false
                     && item.acquired_at == now,
            Err(_) => true,
        },
        match r {
            Ok(item) => !old(gen).used@.contains(item.stored.rvn)
                     && gen.used@.contains(item.stored.rvn),
            Err(_) => true,
        },
        old(gen).used@.subset_of(gen.used@),
{
    match storage.get(&opts.key) {
        Err(e) => Err(AcquireError::Storage(e)),

        Ok(None) => {
            let fresh_rvn = gen.fresh();
            let new_lock = build_new(&opts.key, owner, fresh_rvn, opts);
            match storage.put_if_absent(&new_lock) {
                Ok(()) => Ok(LockItem {
                    stored: new_lock,
                    acquired_at: now,
                }),
                Err(StorageError::ConditionalCheckFailed) => {
                    Err(AcquireError::NotAvailable)
                }
                Err(e) => Err(AcquireError::Storage(e)),
            }
        }

        Ok(Some(existing)) if existing.is_released => {
            let fresh_rvn = gen.fresh();
            let new_lock = build_takeover(owner, fresh_rvn, &existing, opts);
            match storage.update_if(&existing.rvn, &existing.owner, &new_lock) {
                Ok(()) => Ok(LockItem {
                    stored: new_lock,
                    acquired_at: now,
                }),
                Err(StorageError::ConditionalCheckFailed) => {
                    Err(AcquireError::NotAvailable)
                }
                Err(e) => Err(AcquireError::Storage(e)),
            }
        }

        Ok(Some(_)) => Err(AcquireError::NotAvailable),
    }
}

/// Bounded-iteration blocking acquire (B1 skeleton).
pub fn acquire_blocking<S: VerifiedLockStorage, C: VerifiedClock>(
    storage: &mut S,
    gen: &mut RvnGen,
    clock: &mut C,
    owner: &String,
    opts: &AcquireOptions,
    refresh_period: Duration,
    max_iters: u64,
) -> (r: Result<LockItem, AcquireError>)
    ensures
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items(),
            Ok(_) => true,
        },
        match r {
            Ok(item) => storage.ghost_items().dom().contains(item.stored.key)
                     && stored_lock_eq(item.stored, storage.ghost_items()[item.stored.key])
                     && item.stored.key == opts.key
                     && item.stored.owner == *owner
                     && item.stored.lease_duration == opts.lease_duration
                     && item.stored.is_released == false,
            Err(_) => true,
        },
        match r {
            Ok(item) => !old(gen).used@.contains(item.stored.rvn)
                     && gen.used@.contains(item.stored.rvn),
            Err(_) => true,
        },
{
    let mut iter: u64 = 0;
    loop
        invariant
            storage.ghost_items() == old(storage).ghost_items(),
            old(gen).used@.subset_of(gen.used@),
        decreases max_iters - iter,
    {
        if iter >= max_iters {
            return Err(AcquireError::Timeout);
        }

        let now = clock.now();
        let ghost pre_nonblock_used = gen.used@;
        match acquire_nonblock(storage, gen, owner, now, opts) {
            Ok(item) => {
                assert(!pre_nonblock_used.contains(item.stored.rvn));
                assert(old(gen).used@.subset_of(pre_nonblock_used));
                assert(!old(gen).used@.contains(item.stored.rvn));
                return Ok(item);
            }
            Err(AcquireError::NotAvailable) => {
                iter = iter + 1;
                clock.sleep(refresh_period);
                continue;
            }
            Err(e) => return Err(e),
        }
    }
}

} // verus!
