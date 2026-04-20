//! Verus-annotated shadow of `ddb_lock_core::protocol::heartbeat`.
//!
//! Phase 1.5 migrated. Discharges V4, E1 (self-released short-circuit),
//! B3 (is_expired fast-path), V2 (freshness), B4 (data tri-state).

use vstd::prelude::*;

#[allow(unused_imports)]
use crate::real_types::*;

use std::time::Instant;

use crate::rvn::RvnGen;
use crate::storage::*;

verus! {

pub enum HeartbeatError {
    OwnershipLost,
    LeaseExpired,
    Storage(StorageError),
}

/// Mirrors `ddb_lock_core::options::HeartbeatOptions`.
pub struct HeartbeatOptions {
    /// `None` = preserve; `Some(None)` = clear; `Some(Some(v))` = set.
    pub new_data: Option<Option<Vec<u8>>>,
}

/// Tri-state data apply (structural choice). The resulting data's view
/// equality is established by `option_vec_u8_eq_after_apply` below.
pub open spec fn apply_new_data_choice(
    existing: Option<Vec<u8>>,
    new_data: Option<Option<Vec<u8>>>,
) -> Option<Vec<u8>> {
    match new_data {
        None => existing,
        Some(v) => v,
    }
}

pub fn heartbeat<S: VerifiedLockStorage>(
    storage: &mut S,
    gen: &mut RvnGen,
    lock: &mut LockItem,
    now: Instant,
    opts: &HeartbeatOptions,
) -> (r: Result<(), HeartbeatError>)
    // Protocol-level precondition: whenever the caller's `lock` handle
    // corresponds to a row currently present in storage (same key, rvn,
    // owner), the lock's `lease_token` stamp equals the stored row's
    // stamp. This is an ambient client-layer invariant — any `LockItem`
    // returned by a successful `acquire_nonblock` or `heartbeat` call on
    // this same storage has a stamp that matches the storage entry by
    // construction (the two are stamped from the same counter value in
    // the same transaction). The refinement-layer induction maintains it
    // across the top theorem.
    requires
        old(storage).ghost_items().dom().contains(old(lock).stored.key)
          && old(storage).ghost_items()[old(lock).stored.key].rvn == old(lock).stored.rvn
          && old(storage).ghost_items()[old(lock).stored.key].owner == old(lock).stored.owner
        ==> old(storage).ghost_items()[old(lock).stored.key].lease_token
            == old(lock).stored.lease_token,
    ensures
        match r {
            Err(_) => storage.ghost_items() == old(storage).ghost_items()
                   && (forall |k: LockKey| #[trigger] storage.ghost_next_lease_token_at(k)
                        == old(storage).ghost_next_lease_token_at(k)),
            Ok(()) => true,
        },
        match r {
            Err(HeartbeatError::LeaseExpired) =>
                old(lock).is_expired_spec(now)
             && storage.ghost_items() == old(storage).ghost_items()
             && gen.used@ == old(gen).used@
             && stored_lock_eq(lock.stored, old(lock).stored)
             && lock.acquired_at == old(lock).acquired_at,
            _ => true,
        },
        match r {
            Ok(()) => lock.stored.key == old(lock).stored.key
                   && lock.stored.owner == old(lock).stored.owner
                   && lock.stored.lease_duration == old(lock).stored.lease_duration
                   && lock.stored.is_released == old(lock).stored.is_released
                   && option_vec_u8_eq(lock.stored.data,
                        apply_new_data_choice(old(lock).stored.data, opts.new_data))
                   && lock.acquired_at == now
                   // Per-key ghost counter & lease_token stamp preservation
                   // (Phase 3 soundness fix + multi-key lift). Heartbeat
                   // rotates the RVN but does NOT bump any counter; the
                   // outgoing lock's lease_token equals the pre-call lock's
                   // lease_token.
                   && lock.stored.lease_token == old(lock).stored.lease_token
                   && (forall |k: LockKey| #[trigger] storage.ghost_next_lease_token_at(k)
                        == old(storage).ghost_next_lease_token_at(k)),
            Err(_) => stored_lock_eq(lock.stored, old(lock).stored)
                   && lock.acquired_at == old(lock).acquired_at,
        },
        match r {
            Ok(()) => !old(gen).used@.contains(lock.stored.rvn)
                   && gen.used@.contains(lock.stored.rvn),
            Err(_) => true,
        },
        match r {
            Ok(()) => storage.ghost_items().dom().contains(lock.stored.key)
                  && stored_lock_eq(storage.ghost_items()[lock.stored.key], lock.stored)
                  && old(storage).ghost_items().dom().contains(old(lock).stored.key)
                  && old(storage).ghost_items()[old(lock).stored.key].rvn == old(lock).stored.rvn
                  && old(storage).ghost_items()[old(lock).stored.key].owner == old(lock).stored.owner
                  // Ghost counter: the pre-state row's lease_token equals
                  // the caller's pre-lock's lease_token. This is the trait-
                  // level CAS witness that lets the Lean refinement prove
                  // `SimRelV2.token_eq` / `nextToken_coherence` across a
                  // heartbeat rotation without needing a bridge axiom.
                  && old(storage).ghost_items()[old(lock).stored.key].lease_token
                     == old(lock).stored.lease_token,
            Err(_) => true,
        },
{
    // B3 fast-path.
    if lock.is_expired(now) {
        return Err(HeartbeatError::LeaseExpired);
    }

    // E1 short-circuit.
    if lock.stored.is_released {
        return Err(HeartbeatError::OwnershipLost);
    }

    let fresh_rvn = gen.fresh();
    let new_data = match &opts.new_data {
        None => lock.stored.data.clone(),
        Some(v) => v.clone(),
    };
    let new_stored = StoredLock {
        key: lock.stored.key.clone(),
        owner: lock.stored.owner.clone(),
        rvn: fresh_rvn,
        lease_duration: lock.stored.lease_duration,
        data: new_data,
        is_released: lock.stored.is_released,
        // Preserve the lease_token stamp across the rotation. This is
        // the Phase 3 soundness hinge: because heartbeat does NOT bump
        // the ghost counter, stamping the new row with the incoming
        // lock's lease_token keeps the stored row's Leslie-side token
        // stable under the rotation.
        lease_token: lock.stored.lease_token,
    };

    match storage.update_if(
        &lock.stored.rvn,
        &lock.stored.owner,
        false,
        &new_stored,
    ) {
        Ok(()) => {
            lock.stored = new_stored;
            lock.acquired_at = now;
            Ok(())
        }
        Err(StorageError::ConditionalCheckFailed) => {
            Err(HeartbeatError::OwnershipLost)
        }
        Err(e) => Err(HeartbeatError::Storage(e)),
    }
}

} // verus!
