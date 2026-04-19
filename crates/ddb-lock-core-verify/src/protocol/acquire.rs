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

#[allow(unused_imports)]
use crate::real_types::*;

use uuid::Uuid;

use crate::clock::VerifiedClock;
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

/// Mirrors `ddb_lock_core::options::AcquireOptions`. Missing fields vs.
/// real type (pending Phase 1.5): `reentrant`, `additional_attrs`,
/// `refresh_period`, `skip_blocking_wait` (here subsumed by calling the
/// nonblock variant). `data` is `Option<u64>` stand-in for `Option<Vec<u8>>`.
pub struct AcquireOptions {
    pub key: LockKey,
    pub lease_ms: u64,
    pub acquire_timeout_ms: u64,
    pub data: Option<u64>,
    /// When taking over a soft-released lock (Case 2), `true` overwrites
    /// its data with `self.data`; `false` preserves the existing data.
    /// Case 1 (brand-new lock) always uses `self.data`.
    pub replace_data: bool,
}

/// Build a fresh `StoredLock` for Case-1 (install) — uses `opts.data`.
pub fn build_new(
    key: LockKey,
    owner: u64,
    fresh_rvn: Uuid,
    opts: &AcquireOptions,
) -> (r: StoredLock)
    ensures
        r.key == key,
        r.owner == owner,
        r.rvn == fresh_rvn,
        r.lease_ms == opts.lease_ms,
        r.data == opts.data,
        r.is_released == false,
{
    StoredLock {
        key,
        owner,
        rvn: fresh_rvn,
        lease_ms: opts.lease_ms,
        data: opts.data,
        is_released: false,
    }
}

/// Build a `StoredLock` for Case-2 (takeover). The key always comes from
/// `opts.key`; the data is either `opts.data` (if `replace_data=true`) or
/// `existing.data` (preserved). Mirrors the real `acquire.rs:113-134`.
pub fn build_takeover(
    owner: u64,
    fresh_rvn: Uuid,
    existing: StoredLock,
    opts: &AcquireOptions,
) -> (r: StoredLock)
    ensures
        r.key == opts.key,
        r.owner == owner,
        r.rvn == fresh_rvn,
        r.lease_ms == opts.lease_ms,
        r.data == (if opts.replace_data { opts.data } else { existing.data }),
        r.is_released == false,
{
    StoredLock {
        key: opts.key,
        owner,
        rvn: fresh_rvn,
        lease_ms: opts.lease_ms,
        data: if opts.replace_data { opts.data } else { existing.data },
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
        // Gen grows monotonically on every path (Ok, any Err). This is
        // what `acquire_blocking`'s loop invariant needs to stay intact
        // across retries.
        old(gen).used@.subset_of(gen.used@),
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
            let new_lock = build_takeover(owner, fresh_rvn, existing, opts);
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
            // up; `acquire_blocking` below polls.
            Err(AcquireError::NotAvailable)
        }
    }
}

// ------------------------------------------------------------------------
// B1 skeleton: bounded poll-loop acquire. Does NOT yet include
// stale-detection steal-after-lease-expiry — that's a follow-up. Every
// iteration does the same one-shot attempt as `acquire_nonblock`, so
// Case 1 (absent) and Case 2 (soft-released) both succeed immediately;
// Case 3 (held, not released) triggers a sleep+retry up to `max_iters`
// iterations. If Case 3 persists, returns `Err(Timeout)`.
//
// Discharges V1/V3/V6 for the iterative path; V2 (freshness) via gen.
// Stale-detection (steal a lease-expired Case-3 lock) is NOT covered yet
// and is tracked in §12 B1 of bridge-plan.md as the remaining HIGH-priority
// gap.
// ------------------------------------------------------------------------

/// Bounded-iteration blocking acquire. Sleeps `refresh_period_ns` between
/// attempts; gives up after `max_iters` iterations. Delegates each attempt
/// to `acquire_nonblock`, looping on `NotAvailable`.
///
/// Discharges V6 (safe failures). V3 (handle correctness) carries through
/// because each attempt returns an item satisfying V3 on success. V2
/// freshness relative to `old(gen)` requires bridging through the loop
/// invariant — the assert below carries it.
pub fn acquire_blocking<S: VerifiedLockStorage, C: VerifiedClock>(
    storage: &mut S,
    gen: &mut RvnGen,
    clock: &mut C,
    owner: u64,
    opts: &AcquireOptions,
    refresh_period_ns: u64,
    max_iters: u64,
) -> (r: Result<LockItem, AcquireError>)
    ensures
        // V6: on error, storage unchanged.
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items(),
            Ok(_) => true,
        },
        // V3: on success, handle reflects post-storage + requested fields.
        match r {
            Ok(item) => storage.ghost_items().dom().contains(item.stored.key)
                     && storage.ghost_items()[item.stored.key] == item.stored
                     && item.stored.key == opts.key
                     && item.stored.owner == owner
                     && item.stored.lease_ms == opts.lease_ms
                     && item.stored.is_released == false,
            Err(_) => true,
        },
        // V2: on success, the returned RVN was never in gen's history at
        // function entry (freshness across the full blocking acquire).
        match r {
            Ok(item) => !old(gen).used@.contains(item.stored.rvn)
                     && gen.used@.contains(item.stored.rvn),
            Err(_) => true,
        },
{
    let mut iter: u64 = 0;
    loop
        invariant
            // Storage is unchanged across loop iterations: every failed
            // attempt (via acquire_nonblock's V6 ensures) leaves storage
            // intact.
            storage.ghost_items() == old(storage).ghost_items(),
            // gen only grows monotonically; function-entry history ⊆ current.
            old(gen).used@.subset_of(gen.used@),
        decreases max_iters - iter,
    {
        if iter >= max_iters {
            return Err(AcquireError::Timeout);
        }

        let now_ns = clock.now();
        let ghost pre_nonblock_used = gen.used@;
        match acquire_nonblock(storage, gen, owner, now_ns, opts) {
            Ok(item) => {
                // Bridge V2: acquire_nonblock gives us
                //   !pre_nonblock_used.contains(item.stored.rvn)
                // The loop invariant says old(gen).used@ ⊆ pre_nonblock_used.
                // Therefore !old(gen).used@.contains(item.stored.rvn).
                assert(!pre_nonblock_used.contains(item.stored.rvn));
                assert(old(gen).used@.subset_of(pre_nonblock_used));
                assert(!old(gen).used@.contains(item.stored.rvn));
                return Ok(item);
            }
            Err(AcquireError::NotAvailable) => {
                // Raced (Case 1/2 CCF) or held (Case 3). Retry.
                iter = iter + 1;
                clock.sleep(refresh_period_ns);
                continue;
            }
            Err(e) => return Err(e),
        }
    }
}

} // verus!
