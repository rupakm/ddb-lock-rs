// Prototype 08: resolve the §10 Q1 "&self vs &mut self" question.
//
// The real ddb-lock-core::LockStorage trait uses &self on mutating methods
// (needed for Arc<S> sharing across threads with interior mutability).
// Verus requires &mut self on methods that change ghost state (because
// `spec fn ghost_items(&self)` must be deterministic — different values
// on successive &self calls would violate that).
//
// Resolution: define a SEPARATE VerifiedLockStorage trait with &mut self
// methods. Verified protocol functions take &mut impl VerifiedLockStorage.
// The real ddb-lock-core::LockStorage remains &self — untouched, with no
// Verus annotations. Real impls can additionally `impl VerifiedLockStorage`
// if they want to be part of the verified chain.
//
// Threaded-client question (does ddb-lock-client use VerifiedLockStorage?)
// is DEFERRED. The verified protocol's correctness transfers to any call
// site that provides &mut access. ddb-lock-client's Arc<S> pattern is
// above the cut (§1) and serializes internally — giving &mut access is
// the caller's concern, not the bridge's.

use vstd::prelude::*;

verus! {

#[derive(Copy, Clone)]
pub struct LockKey(pub u64);

#[derive(Copy, Clone)]
pub struct StoredLock {
    pub key: LockKey,
    pub rvn: u64,
    pub owner: u64,
}

pub enum StorageError {
    ConditionalCheckFailed,
    Unavailable,
}

// The verified trait. Note &mut self on mutating methods.
pub trait VerifiedLockStorage {
    spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;

    fn get(&self, key: LockKey) -> (r: Result<Option<StoredLock>, StorageError>)
        ensures match r {
            Ok(opt) => opt == (if self.ghost_items().dom().contains(key) {
                Some(self.ghost_items()[key])
            } else {
                None::<StoredLock>
            }),
            Err(StorageError::ConditionalCheckFailed) => false,
            Err(_) => true,
        };

    fn put_if_absent(&mut self, item: StoredLock) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => !old(self).ghost_items().dom().contains(item.key)
                   && self.ghost_items() == old(self).ghost_items().insert(item.key, item),
            Err(StorageError::ConditionalCheckFailed) =>
                old(self).ghost_items().dom().contains(item.key)
             && self.ghost_items() == old(self).ghost_items(),
            Err(_) => self.ghost_items() == old(self).ghost_items(),
        };
}

// A concrete impl. In the real codebase this might be `MemStorage`
// (wrapping `HashMap`) or an adapter wrapping `ddb-lock-core::MemStorage`
// and tracking ghost state via `Ghost<Map<...>>` fields.
pub struct ToyStorage {
    items: Ghost<Map<LockKey, StoredLock>>,
}

impl ToyStorage {
    pub fn new() -> (r: Self)
        ensures r.ghost_items() == Map::<LockKey, StoredLock>::empty(),
    {
        ToyStorage { items: Ghost(Map::empty()) }
    }
}

impl VerifiedLockStorage for ToyStorage {
    closed spec fn ghost_items(&self) -> Map<LockKey, StoredLock> {
        self.items@
    }

    // For a real impl, `get` would consult some runtime storage and
    // produce a StoredLock. For this prototype, we mark the body
    // external_body to avoid a full runtime implementation — the key
    // point is that the Verus trait pattern compiles and verifies.
    #[verifier::external_body]
    fn get(&self, _key: LockKey) -> Result<Option<StoredLock>, StorageError> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn put_if_absent(&mut self, _item: StoredLock) -> Result<(), StorageError> {
        unimplemented!()
    }
}

// A generic verified caller, analogous to `protocol::acquire`'s new-lock
// case. Takes &mut impl VerifiedLockStorage.
pub fn toy_acquire_new<S: VerifiedLockStorage>(
    storage: &mut S,
    key: LockKey,
    owner: u64,
    fresh_rvn: u64,
) -> (r: Result<StoredLock, StorageError>)
    ensures match r {
        Ok(item) => item.key == key
                 && item.owner == owner
                 && item.rvn == fresh_rvn
                 && storage.ghost_items().dom().contains(key)
                 && storage.ghost_items()[key] == item,
        Err(_) => true,
    }
{
    match storage.get(key) {
        Ok(None) => {
            let new_item = StoredLock { key, rvn: fresh_rvn, owner };
            match storage.put_if_absent(new_item) {
                Ok(()) => Ok(new_item),
                Err(e) => Err(e),
            }
        }
        Ok(Some(_)) => Err(StorageError::ConditionalCheckFailed),
        Err(e) => Err(e),
    }
}

} // verus!

fn main() {}
