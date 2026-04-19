// Prototype 06: verify a `loop { match storage.get(...) { ... continue; ... } }`
// pattern analogous to protocol::acquire's poll loop.
//
// Goal: confirm Verus handles our `loop { ... }` + `continue` + early-return
// shape. The acquire function polls in a loop with:
//   - `let now = clock.now();`
//   - `match storage.get(...)? { None => { ... try put_if_absent; continue on CCF }
//                                Some(_) => { ... maybe steal; maybe return; } }`

use vstd::prelude::*;

verus! {

pub enum StorageError { ConditionalCheckFailed, Unavailable }

pub trait Store {
    spec fn contains(&self, k: int) -> bool;

    fn get(&self, k: int) -> (r: Result<bool, StorageError>)
        ensures match r {
            Ok(present) => present == self.contains(k),
            Err(_) => true,
        };

    fn put_if_absent(&mut self, k: int) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) => !old(self).contains(k) && self.contains(k),
            Err(StorageError::ConditionalCheckFailed) =>
                old(self).contains(k) && self.contains(k) == old(self).contains(k),
            Err(StorageError::Unavailable) =>
                self.contains(k) == old(self).contains(k),
        };
}

pub enum AcquireError { Transient, Stopped }

// Loop pattern: keep trying to install key until we succeed or give up.
// Decreases counter bounds the loop.
pub fn acquire_loop<S: Store>(storage: &mut S, k: int, max_tries: u64) -> (r: Result<(), AcquireError>)
    ensures match r {
        Ok(()) => storage.contains(k),
        Err(_) => true,
    }
{
    let mut tries: u64 = 0;
    loop
        invariant
            true,
        decreases max_tries - tries,
    {
        if tries >= max_tries {
            return Err(AcquireError::Stopped);
        }
        match storage.get(k) {
            Err(_) => { return Err(AcquireError::Transient); }
            Ok(true) => {
                // Someone else has it — for this prototype, give up.
                return Err(AcquireError::Stopped);
            }
            Ok(false) => {
                // Try to install.
                match storage.put_if_absent(k) {
                    Ok(()) => { return Ok(()); }
                    Err(StorageError::ConditionalCheckFailed) => {
                        // Raced — retry.
                        tries = tries + 1;
                        continue;
                    }
                    Err(StorageError::Unavailable) => {
                        return Err(AcquireError::Transient);
                    }
                }
            }
        }
    }
}

} // verus!

fn main() {}
