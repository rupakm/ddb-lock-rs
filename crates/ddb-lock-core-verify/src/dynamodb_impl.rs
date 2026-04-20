//! Verus-trusted wrapper around `ddb_lock_dynamodb::DynamoDbStorage`.
//!
//! Closes Phase 1.7 C2 in bridge-plan.md §12. The DynamoDB client's
//! conditional-write semantics (documented at
//! <https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Expressions.ConditionExpressions.html>)
//! satisfy the four `VerifiedLockStorage` ensures clauses by construction:
//!
//! - `PutItem` with `attribute_not_exists(pk)` is atomic and returns
//!   `ConditionalCheckFailedException` iff the row already exists.
//!   → matches `put_if_absent` ensures exactly.
//! - `PutItem` with `#rvn = :expected_rvn AND #owner = :expected_owner`
//!   is atomic and rejects iff the stored RVN/owner differ.
//!   → matches `update_if` ensures exactly.
//! - `DeleteItem` with the same CAS condition behaves symmetrically.
//!   → matches `delete_if` ensures exactly.
//! - `GetItem` with `ConsistentRead: true` returns the current item
//!   (already strong-consistent per DynamoDB docs).
//!   → matches `get` ensures.
//!
//! The ghost-state invariant is that `ghost_items()` is the abstract view
//! of the DynamoDB table at the current point in time, and each method's
//! ensures clause captures exactly the observable state change that the
//! DynamoDB API performs.
//!
//! **TRUST BOUNDARY**: Everything in this file is `#[verifier::external_body]`.
//! The verifier does not inspect the bodies. Soundness of the refinement
//! proof depends on the DynamoDB API contract matching our trait ensures —
//! this is a true axiom, not a theorem. If AWS ever changes conditional-
//! write semantics, this file is the canonical place to audit.
//!
//! Conversions between verify-crate shadow types and real `ddb-lock-core`
//! types are defined outside the `verus! { }` block — plain Rust the
//! verifier never sees.

use vstd::prelude::*;

use ddb_lock_core as real;
use ddb_lock_core::LockStorage;
use ddb_lock_dynamodb::DynamoDbStorage;

#[allow(unused_imports)]
use crate::real_types::*;

use crate::storage::*;

// ----- Conversions (plain Rust; Verus never reads these bodies) -----

fn verify_lock_key_to_real(k: &LockKey) -> real::LockKey {
    real::LockKey {
        partition: k.partition.clone(),
        sort: k.sort.clone(),
    }
}

fn real_lock_key_to_verify(k: &real::LockKey) -> LockKey {
    LockKey {
        partition: k.partition.clone(),
        sort: k.sort.clone(),
    }
}

fn verify_stored_to_real(s: &StoredLock) -> real::StoredLock {
    real::StoredLock {
        key: verify_lock_key_to_real(&s.key),
        owner: real::OwnerName(s.owner.clone()),
        rvn: real::Rvn(s.rvn),
        lease_duration: s.lease_duration,
        data: s.data.clone(),
        is_released: s.is_released,
    }
}

// `lease_token: Ghost<nat>` has no runtime representation; the real
// DynamoDB row doesn't carry it. We use `Ghost::assume_new` (the erased
// constructor available outside `verus! { }`) and rely on the verify-side
// trait ensures to pin the stamp's abstract value through proof updates.
fn real_stored_to_verify(s: &real::StoredLock) -> StoredLock {
    StoredLock {
        key: real_lock_key_to_verify(&s.key),
        owner: s.owner.0.clone(),
        rvn: s.rvn.0,
        lease_duration: s.lease_duration,
        data: s.data.clone(),
        is_released: s.is_released,
        lease_token: Ghost::assume_new(),
    }
}

fn real_err_to_verify(e: real::StorageError) -> StorageError {
    match e {
        real::StorageError::ConditionalCheckFailed => StorageError::ConditionalCheckFailed,
        real::StorageError::Unavailable(_) => StorageError::Unavailable,
        real::StorageError::Backend(_) => StorageError::Backend,
    }
}

verus! {

/// Declare `DynamoDbStorage` opaque to Verus. We never inspect its fields —
/// the wrapper below delegates via external_body bodies.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDynamoDbStorage(DynamoDbStorage);

/// Verus-trusted wrapper. All `VerifiedLockStorage` methods below are
/// `external_body` — verus trusts the bodies and takes the ensures as
/// axioms. Those axioms reflect the documented DynamoDB API contract.
pub struct VerifiedDynamoDbStorage {
    inner: DynamoDbStorage,
}

impl VerifiedDynamoDbStorage {
    #[verifier::external_body]
    pub fn new(inner: DynamoDbStorage) -> Self {
        Self { inner }
    }
}

impl VerifiedLockStorage for VerifiedDynamoDbStorage {
    /// Uninterpreted abstract view of the DynamoDB table contents. Each
    /// method's ensures clause relates pre- and post-state via this view.
    /// Verus doesn't know what map the function returns on any specific
    /// call; it only knows what the trait ensures stipulate.
    uninterp spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;

    /// Uninterpreted per-key ghost counter for the lease-token stamp.
    /// Like `ghost_items`, the body of each mutating method is
    /// `external_body` — the trait ensures are the axiomatized contract
    /// and the DynamoDB API docs are the trust edge.
    uninterp spec fn ghost_next_lease_token_at(&self, k: LockKey) -> nat;

    #[verifier::external_body]
    fn get(&self, key: &LockKey) -> (r: Result<Option<StoredLock>, StorageError>)
    {
        let real_key = verify_lock_key_to_real(key);
        match self.inner.get(&real_key) {
            Ok(Some(real_stored)) => Ok(Some(real_stored_to_verify(&real_stored))),
            Ok(None) => Ok(None),
            Err(e) => Err(real_err_to_verify(e)),
        }
    }

    #[verifier::external_body]
    fn put_if_absent(&mut self, item: &StoredLock) -> (r: Result<(), StorageError>)
    {
        let real_item = verify_stored_to_real(item);
        self.inner.put_if_absent(&real_item).map_err(real_err_to_verify)
    }

    #[verifier::external_body]
    fn update_if(
        &mut self,
        expect_rvn: &uuid::Uuid,
        expect_owner: &String,
        expect_is_released: bool,
        new: &StoredLock,
    ) -> (r: Result<(), StorageError>)
    {
        // E1 fix: `expect_is_released` is forwarded to
        // `DynamoDbStorage::update_if`, which routes to either
        // `PK_EXISTS_RVN_OWNER_ACTIVE` (false, heartbeat / soft-release)
        // or `PK_EXISTS_RVN_OWNER_RELEASED` (true, acquire-takeover) —
        // see `ddb-lock-dynamodb/src/conditions.rs`. The trait ensures
        // are axiomatized here (external_body); the trust edge to AWS's
        // documented conditional-write semantics now also covers the
        // strengthened CAS on `is_released`.
        let real_rvn = real::Rvn(*expect_rvn);
        let real_owner = real::OwnerName(expect_owner.clone());
        let real_new = verify_stored_to_real(new);
        self.inner
            .update_if(&real_rvn, &real_owner, expect_is_released, &real_new)
            .map_err(real_err_to_verify)
    }

    #[verifier::external_body]
    fn delete_if(
        &mut self,
        key: &LockKey,
        expect_rvn: &uuid::Uuid,
        expect_owner: &String,
    ) -> (r: Result<(), StorageError>)
    {
        let real_key = verify_lock_key_to_real(key);
        let real_rvn = real::Rvn(*expect_rvn);
        let real_owner = real::OwnerName(expect_owner.clone());
        self.inner
            .delete_if(&real_key, &real_rvn, &real_owner)
            .map_err(real_err_to_verify)
    }
}

/// Smoke test that a generic caller bound over `VerifiedLockStorage` can
/// be monomorphized with `VerifiedDynamoDbStorage`. If this verifies, the
/// trait impl wires up correctly and the protocol bodies (acquire /
/// heartbeat / release) can be instantiated against a real DynamoDB client.
pub fn smoke_get_through_trait<S: VerifiedLockStorage>(
    storage: &S,
    key: &LockKey,
) -> (r: Result<bool, StorageError>)
    ensures match r {
        Ok(present) => present == storage.ghost_items().dom().contains(*key),
        Err(_) => true,
    },
{
    match storage.get(key) {
        Ok(Some(_)) => Ok(true),
        Ok(None) => Ok(false),
        Err(e) => Err(e),
    }
}

} // verus!
