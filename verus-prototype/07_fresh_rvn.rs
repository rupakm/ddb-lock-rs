// Prototype 07: ghost-tracked "fresh RVN" generator analogous to Uuid::v4().
//
// The real `Rvn::new()` returns a UUID v4 which we assume never collides
// with any previously returned value. Model this as a ghost set of
// previously-returned RVNs, with the generator's `ensures` promising the
// returned value is not in that set (and adds it to the set).

use vstd::prelude::*;

verus! {

// A ghost handle tracking which RVNs have been generated so far.
// In the real system this is implicit (UUID randomness); here we make
// it explicit so Verus can reason about freshness.
pub struct RvnGen {
    // A ghost-only field tracking used rvns.
    pub used: Ghost<Set<u64>>,
}

impl RvnGen {
    pub fn new() -> (r: Self)
        ensures r.used@ == Set::<u64>::empty(),
    {
        RvnGen { used: Ghost(Set::empty()) }
    }

    // Generate a fresh RVN. The #[verifier::external_body] means Verus
    // trusts the body; we axiomatize the ensures. In reality this calls
    // `Uuid::new_v4()`.
    #[verifier::external_body]
    pub fn fresh(&mut self) -> (rvn: u64)
        ensures
            !old(self).used@.contains(rvn),
            self.used@ == old(self).used@.insert(rvn),
    {
        unimplemented!()
    }
}

// A caller that grabs two rvns and reasons about their distinctness.
pub fn two_distinct_rvns(gen: &mut RvnGen) -> (r: (u64, u64))
    ensures r.0 != r.1,
{
    let a = gen.fresh();
    let b = gen.fresh();
    // Verus knows from `fresh`'s ensures:
    //   - `a !∈ gen.used` (at the old state before first fresh call)
    //   - after first call, `gen.used.insert(a)`
    //   - `b !∈ gen.used.insert(a)` so `b != a`
    (a, b)
}

} // verus!

fn main() {}
