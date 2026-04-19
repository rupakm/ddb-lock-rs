// Prototype 03: &mut self on trait method + old(self) in ensures.
//
// Goal: confirm Verus handles the "mutating method" pattern needed for
// put_if_absent / update_if / delete_if. The ensures clause must relate
// the post-state to old(self)'s state.

use vstd::prelude::*;

verus! {

pub enum OpError { Rejected }

pub trait Counter {
    spec fn value(&self) -> int;

    fn increment(&mut self) -> (r: Result<(), OpError>)
        ensures match r {
            Ok(()) => self.value() == old(self).value() + 1,
            Err(OpError::Rejected) => self.value() == old(self).value(),
        };
}

// Generic caller: increments twice, ensures value grew by 0, 1, or 2.
pub fn caller<C: Counter>(c: &mut C)
    ensures
        c.value() >= old(c).value(),
        c.value() <= old(c).value() + 2,
{
    let _ = c.increment();
    let _ = c.increment();
}

} // verus!

fn main() {}
