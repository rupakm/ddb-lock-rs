// Prototype 01: minimal trait with spec fn + ensures + generic caller.
//
// Goal: confirm Verus accepts a trait with `spec fn` that describes an
// abstract state, and a generic function can verify using only the trait's
// `ensures` as facts about the state.
//
// If this verifies, we've cleared the basic trait-annotation pattern.

use vstd::prelude::*;

verus! {

pub trait Ident {
    spec fn tag(&self) -> int;

    fn observe(&self) -> (r: int)
        ensures r == self.tag();
}

// Generic caller: proves a property using only the trait ensures.
pub fn caller<I: Ident>(x: &I) -> (r: int)
    ensures r == x.tag()
{
    x.observe()
}

} // verus!

fn main() {}
