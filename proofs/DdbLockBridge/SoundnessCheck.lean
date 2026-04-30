import DdbLockBridge.Refinement

/-!
# Soundness check (regression test — EXPECTED TO FAIL TO COMPILE)

This file is a regression test that ensures the refinement proof's
axiom set is NOT jointly inconsistent. It was the diagnostic fixture
that surfaced the Phase 3 D soundness bug.

## History

Prior to Phase 3 D (2026-04-19), `DdbLockBridge.Refinement` carried
two cross-layer bridge axioms:

* `rvn_fresh_matches_nextToken` — "a fresh (never-issued) RVN's
  `Nat` image equals the Leslie `nextToken`."
* `heartbeat_bridge_inv` — among other things, "a successful
  heartbeat's post-rotation RVN maps to the same Leslie token as
  the pre-state RVN."

These two axioms, combined with `SimRelV2.nextToken_coherence`
(`rvnToNat sl.rvn + 1 = m.nextToken` when there's a holder) imply
**False**. The heartbeat post-state RVN is fresh (per the contract's
freshness conjunct); applying axiom 1 pins its image to
`m.nextToken`. Axiom 2 says it equals the pre-state RVN's image,
which via `nextToken_coherence` equals `m.nextToken - 1`. So
`m.nextToken = m.nextToken - 1` — contradiction.

The `example` below instantiated this contradiction. Before the
fix it compiled (proving `False`); after the fix it no longer
does, because:

1. `rvn_fresh_matches_nextToken` has been **eliminated entirely**
   — its role is now taken by `StoredLock.leaseToken` (a concrete
   ghost field on the Verus side, reflected in Lean as a field
   projection) plus `SimRelV2.nextToken_counter` (a provable
   simulation-relation field rather than an axiom).
2. `heartbeat_bridge_inv` has been **replaced** by
   `heartbeat_bridge_inv_residual`, which no longer carries the
   RVN-preservation conjunct (now provable as a theorem from the
   updated heartbeat contract). The residual axiom only retains
   the two refinement-layer claims (stored-`isReleased` alignment
   and `believesLeader`) that can't be jointly derived to
   contradiction.

## This file's expected state

**This file should FAIL to compile.** `lake build` does not include
this file by default (it is not listed in `DdbLockBridge.lean`), so
workspace builds are unaffected. The intended CI check is
`lake env lean DdbLockBridge/SoundnessCheck.lean` — which should
return non-zero and print `Unknown identifier
rvn_fresh_matches_nextToken` (among others).

If you ever see this file compile again, **the axiom set has become
inconsistent and safety transfer is unsound**. Fix the regression
before landing.
-/

namespace DdbLockBridge
namespace SoundnessCheck

open DdbLockBridge.VerusContracts
open DdbLockBridge.SimRel
open DdbLockBridge.Refinement
open MsgLeaseLock

/-- **EXPECTED TO FAIL TO COMPILE.** If this type-checks, the axiom
    set used by `ddb_lock_rs_writes_serialized_at` is inconsistent.
    See the module docstring for the historical context and the
    Phase 3 D fix.

    Multi-key lift (2026-04-19): `SimRelV2` now takes a `k : LockKey`
    parameter. The removed axioms (`rvn_fresh_matches_nextToken`,
    `heartbeat_bridge_inv`) are still absent, so the example still
    fails to compile — now via "unknown identifier" on those two
    names. -/
example
    {n : Nat} (hn : n ≥ 1) (k : LockKey)
    (rPre : RustState) (mPre : MsgLeaseState n)
    (lockPre lockPost : LockItem)
    (slPre : StoredLock)
    (hSim : SimRelV2 hn k rPre mPre)
    (hRustPre : rustHolderAtKey k rPre = some slPre)
    (hSlRvn : slPre.rvn = (lockPre.stored).rvn)
    (hFresh : ¬ rPre.usedRvns (lockPost.stored).rvn)
    (result : HeartbeatResult)
    (hResult : result = HeartbeatResult.ok) :
    False := by
  -- (1) Fresh RVN maps to mPre.nextToken (Phase 3 axiom — REMOVED in D).
  have h1 : rvnToNat (lockPost.stored).rvn = mPre.nextToken :=
    rvn_fresh_matches_nextToken hSim (lockPost.stored).rvn hFresh
  -- (2) Holder's RVN maps to mPre.nextToken - 1 (SimRelV2 invariant —
  -- reformulated to use leaseToken in D, so this line now has a
  -- different type and the proof fails here too).
  have h2 : rvnToNat slPre.rvn + 1 = mPre.nextToken :=
    hSim.nextToken_coherence slPre hRustPre
  -- (3) Heartbeat preserves RVN Nat image (Phase 2 axiom — REMOVED in D).
  have h3 := heartbeat_bridge_inv hn rPre lockPre lockPost result mPre hSim
  obtain ⟨hRvnEq, _, _⟩ := h3 hResult
  rw [hSlRvn] at h2
  rw [hRvnEq] at h1
  omega

end SoundnessCheck
end DdbLockBridge
