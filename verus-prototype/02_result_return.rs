// Prototype 02: Result<T, E> return type on trait method, with ensures
// distinguishing Ok/Err via match.
//
// Goal: confirm Verus handles our actual return shape
// (Result<Option<StoredLock>, StorageError>) at the trait level.

use vstd::prelude::*;

verus! {

pub enum TrivialError {
    Transient,
}

pub trait MaybeProducer {
    spec fn good_value(&self) -> int;
    spec fn ok_to_produce(&self) -> bool;

    fn produce(&self) -> (r: Result<int, TrivialError>)
        ensures match r {
            Ok(v) => self.ok_to_produce() && v == self.good_value(),
            Err(TrivialError::Transient) => true,
        };
}

pub fn caller<M: MaybeProducer>(m: &M) -> (r: Option<int>)
    ensures match r {
        Some(v) => m.ok_to_produce() && v == m.good_value(),
        None => true,
    }
{
    match m.produce() {
        Ok(v) => Some(v),
        Err(_) => None,
    }
}

} // verus!

fn main() {}
