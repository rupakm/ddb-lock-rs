// Prototype 04: Map<K, V> as ghost state + insert/contains semantics in ensures.
//
// Goal: confirm Verus handles the map-valued ghost accessor pattern needed
// for `spec fn ghost_items(&self) -> Map<LockKey, StoredLock>`.

use vstd::prelude::*;

verus! {

pub enum StorageError { ConditionalCheckFailed, Transient }

// A minimal "storage" trait shaped like LockStorage::put_if_absent.
pub trait KvStore {
    spec fn items(&self) -> Map<int, int>;

    fn put_if_absent(&mut self, key: int, val: int) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => !old(self).items().dom().contains(key)
                   && self.items() == old(self).items().insert(key, val),
            Err(StorageError::ConditionalCheckFailed) =>
                old(self).items().dom().contains(key)
             && self.items() == old(self).items(),
            Err(StorageError::Transient) =>
                self.items() == old(self).items(),
        };

    fn contains(&self, key: int) -> (r: bool)
        ensures r == self.items().dom().contains(key);
}

// Generic caller: put, then observe.
pub fn put_then_check<S: KvStore>(s: &mut S, key: int, val: int) -> (r: bool)
    ensures
        // Whether the put succeeded or CCF'd on a pre-existing key,
        // post-state contains the key either way.
        r == s.items().dom().contains(key),
{
    let _ = s.put_if_absent(key, val);
    s.contains(key)
}

} // verus!

fn main() {}
