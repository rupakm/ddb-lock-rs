//! Verus-annotated shadow of `ddb_lock_core::storage::LockStorage` and the
//! ambient types the protocol bodies reason over.
//!
//! This file is the ghost-state layer for the verify crate. It mirrors
//! `LockStorage` from `ddb-lock-core::storage`, adding spec functions and
//! ensures clauses that Verus reads. The real `LockStorage` in
//! `ddb-lock-core/src/storage.rs` is unchanged. Concrete impls
//! (`MemStorage`, `DynamoDbStorage`) will get paired `VerifiedLockStorage`
//! impls in Phase 1.7 (bridge-plan.md §12 C1/C2).
//!
//! # Type fidelity — Phase 1.5 (COMPLETE)
//!
//! All fields now use real types from `ddb-lock-core::types`:
//! - `LockKey.partition: String`, `sort: Option<String>`
//! - `StoredLock.owner: String` (represents `OwnerName(pub String)`)
//! - `StoredLock.rvn: Uuid`
//! - `StoredLock.lease_duration: Duration`
//! - `StoredLock.data: Option<Vec<u8>>`
//! - `LockItem.acquired_at: Instant`
//!
//! Because `String` and `Vec<u8>` are not `Copy`, `StoredLock`/`LockKey`/
//! `LockItem` are `Clone`-only. `Clone` is hand-rolled inside `verus! { }`
//! with explicit ensures (the plan's Blocker 1 idiom). Trait signatures
//! pass `&T` (Blocker 3). Struct equality uses the custom
//! `stored_lock_eq` predicate rather than `==` (Blocker 2 Approach B)
//! because `Option<Vec<u8>>::clone` doesn't give us structural `==`.

use vstd::prelude::*;

#[allow(unused_imports)]
use crate::real_types::*;

use std::time::{Duration, Instant};
use uuid::Uuid;

verus! {

/// Shadow of `ddb_lock_core::storage::StorageError`.
pub enum StorageError {
    ConditionalCheckFailed,
    Unavailable,
    Backend,
}

/// Composite key. Mirrors `ddb_lock_core::types::LockKey`.
#[derive(Debug, PartialEq, Eq)]
pub struct LockKey {
    pub partition: String,
    pub sort: Option<String>,
}

impl Clone for LockKey {
    fn clone(&self) -> (res: Self)
        ensures res == *self,
    {
        LockKey {
            partition: self.partition.clone(),
            sort: self.sort.clone(),
        }
    }
}

/// Persisted lock record. Mirrors `ddb_lock_core::types::StoredLock`.
#[derive(Debug)]
pub struct StoredLock {
    pub key: LockKey,
    pub owner: String,
    pub rvn: Uuid,
    pub lease_duration: Duration,
    pub data: Option<Vec<u8>>,
    pub is_released: bool,
}

/// Spec-level equality for `Option<Vec<u8>>`. Needed because `Vec<u8>::clone`
/// gives `c@ == v@` (view equality) but not structural `==`, and
/// `Option<Vec<u8>>::clone` doesn't lift that through to structural `==`.
pub open spec fn option_vec_u8_eq(a: Option<Vec<u8>>, b: Option<Vec<u8>>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x@ == y@,
        _ => false,
    }
}

/// Spec-level equality for `StoredLock`. Composes field-level equalities,
/// routing `data: Option<Vec<u8>>` through `option_vec_u8_eq`. Used in
/// trait ensures where `==` on `StoredLock` would otherwise require proof
/// obligations that `Option<Vec<u8>>::clone` can't discharge.
pub open spec fn stored_lock_eq(a: StoredLock, b: StoredLock) -> bool {
    &&& a.key == b.key
    &&& a.owner == b.owner
    &&& a.rvn == b.rvn
    &&& a.lease_duration == b.lease_duration
    &&& option_vec_u8_eq(a.data, b.data)
    &&& a.is_released == b.is_released
}

impl Clone for StoredLock {
    fn clone(&self) -> (res: Self)
        ensures stored_lock_eq(res, *self),
    {
        StoredLock {
            key: self.key.clone(),
            owner: self.owner.clone(),
            rvn: self.rvn,
            lease_duration: self.lease_duration,
            data: self.data.clone(),
            is_released: self.is_released,
        }
    }
}

/// Client-side lock handle. Mirrors `ddb_lock_core::types::LockItem`.
#[derive(Debug)]
pub struct LockItem {
    pub stored: StoredLock,
    pub acquired_at: Instant,
}

impl Clone for LockItem {
    fn clone(&self) -> (res: Self)
        ensures
            stored_lock_eq(res.stored, self.stored),
            res.acquired_at == self.acquired_at,
    {
        LockItem {
            stored: self.stored.clone(),
            acquired_at: self.acquired_at,
        }
    }
}

impl LockItem {
    /// Spec-level expiration predicate. Real code:
    /// `now.saturating_duration_since(acquired_at) > lease_duration`.
    /// Instant/Duration arithmetic is opaque; axiomatized.
    pub uninterp spec fn is_expired_spec(&self, now: Instant) -> bool;

    /// Executable expiration check.
    #[verifier::external_body]
    pub fn is_expired(&self, now: Instant) -> (r: bool)
        ensures r == self.is_expired_spec(now),
    {
        now.saturating_duration_since(self.acquired_at) > self.stored.lease_duration
    }
}

/// Verus shadow trait for `LockStorage`. Uses `&T` parameters to match
/// `ddb_lock_core::storage::LockStorage`. Ensures use `stored_lock_eq`
/// where structural `==` on `StoredLock` would fail (see plan Blocker 2).
pub trait VerifiedLockStorage {
    spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;

    fn get(&self, key: &LockKey) -> (r: Result<Option<StoredLock>, StorageError>)
        ensures match r {
            Ok(Some(item)) => self.ghost_items().dom().contains(*key)
                           && stored_lock_eq(item, self.ghost_items()[*key]),
            Ok(None) => !self.ghost_items().dom().contains(*key),
            Err(StorageError::ConditionalCheckFailed) => false,
            Err(_) => true,
        };

    fn put_if_absent(&mut self, item: &StoredLock) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => !old(self).ghost_items().dom().contains(item.key)
                   && self.ghost_items().dom().contains(item.key)
                   && stored_lock_eq(self.ghost_items()[item.key], *item)
                   && (forall |k: LockKey| #[trigger] self.ghost_items().dom().contains(k)
                        ==> k == item.key
                         || (old(self).ghost_items().dom().contains(k)
                          && self.ghost_items()[k] == old(self).ghost_items()[k])),
            Err(StorageError::ConditionalCheckFailed) =>
                old(self).ghost_items().dom().contains(item.key)
             && self.ghost_items() == old(self).ghost_items(),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };

    fn update_if(
        &mut self,
        expect_rvn: &Uuid,
        expect_owner: &String,
        new: &StoredLock,
    ) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => old(self).ghost_items().dom().contains(new.key)
                  && old(self).ghost_items()[new.key].rvn == *expect_rvn
                  && old(self).ghost_items()[new.key].owner == *expect_owner
                  && self.ghost_items().dom().contains(new.key)
                  && stored_lock_eq(self.ghost_items()[new.key], *new)
                  && (forall |k: LockKey| #[trigger] self.ghost_items().dom().contains(k)
                        ==> k == new.key
                         || (old(self).ghost_items().dom().contains(k)
                          && self.ghost_items()[k] == old(self).ghost_items()[k])),
            Err(StorageError::ConditionalCheckFailed) =>
                self.ghost_items() == old(self).ghost_items(),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };

    fn delete_if(
        &mut self,
        key: &LockKey,
        expect_rvn: &Uuid,
        expect_owner: &String,
    ) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => old(self).ghost_items().dom().contains(*key)
                  && old(self).ghost_items()[*key].rvn == *expect_rvn
                  && old(self).ghost_items()[*key].owner == *expect_owner
                  && !self.ghost_items().dom().contains(*key)
                  && (forall |k: LockKey| #[trigger] self.ghost_items().dom().contains(k)
                        ==> k != *key
                         && old(self).ghost_items().dom().contains(k)
                         && self.ghost_items()[k] == old(self).ghost_items()[k]),
            Err(StorageError::ConditionalCheckFailed) =>
                self.ghost_items() == old(self).ghost_items(),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };
}

} // verus!
