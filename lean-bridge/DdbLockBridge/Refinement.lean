import DdbLockBridge.VerusContracts
import DdbLockBridge.SimRel
import Leslie.Examples.MsgLeaseLock
import Leslie.Examples.LeaseLock
import Leslie.Refinement

/-!
# Per-call refinement obligations and the top theorem

Skeleton for the refinement proof per `docs/bridge-plan.md` §6. Three
per-call obligations (`acquire_refines`, `heartbeat_refines`,
`release_refines`) plus the top-level trace-refinement theorem
`ddb_lock_rs_refines_msg_lease_lock` and the safety-transfer corollary
`ddb_lock_rs_writes_serialized`.

All theorems are stated; proofs are `sorry` with comments explaining
which tier of `docs/bridge-plan.md` (typically §6 or Phase 3) is
expected to discharge them.
-/

namespace DdbLockBridge
namespace Refinement

open DdbLockBridge.VerusContracts
open DdbLockBridge.SimRel
open MsgLeaseLock
open TLA

/-! ## Obligation 1: `acquire_refines`

Plan §6, "Obligation 1":

> For any Rust state `r` and any call `acquire(storage=r, owner=O, opts=A)`
> returning `(r', result)`:
> - If `result = Ok(item)`: ∃ Leslie trace from `m` (where `SimRel_v2 r m`)
>   to `m'` consisting of `sendAcquireReq O; processAcquire O;
>   recvAcquireResp O item.rvn`, with `SimRel_v2 r' m'`.
> - If `result = Err(_)`: `r = r'`; Leslie stutters.

Consumes the `acquire_contract` axiom.

The Leslie trace is the transitive closure of the per-action transition
relation `(msgLeaseSpec n).toSpec.next`; Leslie's proof infrastructure
uses `Star` for this (see `Leslie.Refinement`). -/

/-- Statement of the acquire refinement obligation.

    **Bridge hypothesis `hBridge`** (added 2026-04-19 alongside the proof):
    in the `.ok item` case, the fresh RVN's `Nat` image equals the Leslie
    pre-state `nextToken`. This is NOT a Rust-trait ensures clause; it is
    the refinement-layer invariant that links the Rust-side RVN generator
    to the Leslie abstract token counter. It will be carried as a trace
    invariant alongside `SimRelV2` in the top-level induction: every
    successful `acquire_nonblock` bumps both the Rust RVN generator's
    "next" pointer and `mPost.nextToken` by one, keeping them synchronized.
    Phase 3 grounds this via a concrete `RvnGen` that issues monotonic
    tokens + a `rvnToNat` bijection. For Phase 2 we thread it as a
    hypothesis at each call site. -/
theorem acquire_refines
    {n : Nat} (hn : n ≥ 1)
    (rPre rPost : RustState) (owner : OwnerName) (now : Instant)
    (opts : AcquireOptions) (result : AcquireResult)
    (mPre : MsgLeaseState n)
    (hSim : SimRelV2 hn rPre mPre)
    -- Contract body: the hypothesis form available inside `RustStep.acquire`.
    (hContract :
      (match result with
        | .err => rPost.items = rPre.items
        | .ok item =>
            rPost.items.dom item.stored.key ∧
            rPost.items item.stored.key = some item.stored ∧
            item.stored.key = opts.key ∧
            item.stored.owner = owner ∧
            item.stored.isReleased = false ∧
            item.acquiredAt = now ∧
            ¬ rPre.usedRvns item.stored.rvn ∧
            rPost.usedRvns item.stored.rvn ∧
            (rPre.items item.stored.key = none ∨
             ∃ sl, rPre.items item.stored.key = some sl ∧ sl.isReleased = true)) ∧
      (∀ k, k ≠ opts.key → rPost.items k = rPre.items k) ∧
      (∀ x, rPre.usedRvns x → rPost.usedRvns x))
    -- Bridge hypothesis: fresh RVN matches Leslie nextToken. See docstring.
    -- Phrased as an implication (rather than a `match`) so the rewrite
    -- tactic on `result` inside the proof does not hit a
    -- motive-type-correctness snag.
    (hBridge :
      ∀ item, result = AcquireResult.ok item →
        rvnToNat item.stored.rvn = mPre.nextToken) :
    ∃ (mPost : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mPre mPost ∧ SimRelV2 hn rPost mPost := by
  -- Unpack hContract into (ensures, frame, rvn-monotone).
  obtain ⟨hEnsures, hFrame, _hRvnMono⟩ := hContract
  -- Stutter helper (mirrors `release_refines`): if `rPost.items primaryKey =
  -- rPre.items primaryKey` then `SimRelV2` transfers from `rPre` to `rPost`
  -- at the unchanged abstract state `mPre`.
  have stutter : ∀ (_h : rPost.items primaryKey = rPre.items primaryKey),
      SimRelV2 hn rPost mPre := by
    intro hItemsPrimary
    have hHolder : rustHolder rPost = rustHolder rPre := by
      unfold rustHolder
      rw [hItemsPrimary]
    refine ⟨hSim.network_clean, ?_, ?_, ?_, ?_⟩
    · rw [hHolder]; exact hSim.holder_eq
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.token_eq sl hSl
    · rw [hHolder]; exact hSim.leaseActive_eq
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.nextToken_coherence sl hSl
  -- Case-split on the result.
  cases hr : result with
  | err =>
    -- `hEnsures : rPost.items = rPre.items`.
    rw [hr] at hEnsures
    refine ⟨mPre, Star.refl, ?_⟩
    apply stutter
    rw [hEnsures]
  | ok item =>
    rw [hr] at hEnsures
    obtain ⟨_hDom, hPostEntry, hKeyOpts, _hOwner, hReleasedFalse, _hAcqAt,
            _hRvnFresh, _hRvnUsedPost, hPreState⟩ := hEnsures
    -- Apply `hBridge` to get `rvnToNat item.stored.rvn = mPre.nextToken`.
    have hBridgeApp : rvnToNat item.stored.rvn = mPre.nextToken := hBridge item hr
    -- Sub-case on whether `item.stored.key = primaryKey` (equivalent to
    -- `opts.key = primaryKey` via `hKeyOpts`).
    by_cases hKey : item.stored.key = primaryKey
    · -- Primary-key acquire. Fire the three-step Leslie sub-trace.
      -- `rustHolder rPre = none` because the pre-state at the primary key
      -- is either absent (Case 1) or has `isReleased = true` (Case 2).
      have hRustPre : rustHolder rPre = none := by
        unfold rustHolder
        rw [← hKey]
        cases hPreState with
        | inl hNone => rw [hNone]
        | inr hSome =>
          obtain ⟨sl, hslEq, hslReleased⟩ := hSome
          rw [hslEq]
          simp [hslReleased]
      -- `rustHolder rPost = some item.stored` since `rPost.items primaryKey =
      -- some item.stored` with `isReleased = false`.
      have hRustPost : rustHolder rPost = some item.stored := by
        unfold rustHolder
        rw [← hKey] at *
        rw [hPostEntry]
        simp [hReleasedFalse]
      -- Leslie principal + token.
      let p : Fin n := ownerToFinN n hn item.stored.owner
      let token : Nat := rvnToNat item.stored.rvn
      -- Derive SimRelV2 properties from `hRustPre = none`.
      have hHolderPre : mPre.lockHolder = none := by
        have := hSim.holder_eq
        rw [hRustPre] at this
        exact this
      have _hLeaseActivePre : mPre.leaseActive = false := by
        have := hSim.leaseActive_eq
        rw [hRustPre] at this
        simpa using this
      -- `hBridgeApp : token = mPre.nextToken`.
      have hTokenEq : token = mPre.nextToken := hBridgeApp
      -- Build the three intermediate abstract states.
      let m1 : MsgLeaseState n :=
        { mPre with network := mPre.network ++ [Msg.acquireReq p] }
      let m2 : MsgLeaseState n :=
        { m1 with
          lockHolder := some p
          leaseActive := true
          nextToken := m1.nextToken + 1
          network := (m1.network.erase (Msg.acquireReq p)).filter
            (fun m => match m with
              | .acquireResp q _ => decide (q ≠ p)
              | .heartbeatResp q _ => decide (q ≠ p)
              | _ => true) ++
            [Msg.acquireResp p m1.nextToken] }
      let m3 : MsgLeaseState n :=
        { m2 with
          myToken := fun q => if q = p then token else m2.myToken q
          writeSeq := fun q => if q = p then 0 else m2.writeSeq q
          believesLeader := fun q =>
            if q = p then true else m2.believesLeader q
          network := (m2.network.erase (Msg.acquireResp p token)).filter
            (fun m => match m with
              | .writeResp q _ _ => decide (q ≠ p)
              | .releaseResp q _ => decide (q ≠ p)
              | _ => true) }
      -- Build the three step witnesses.
      have hStep1 : (msgLeaseSpec n).toSpec.next mPre m1 := by
        refine ⟨MsgLeaseAction.sendAcquireReq p, trivial, ?_⟩
        rfl
      have hStep2 : (msgLeaseSpec n).toSpec.next m1 m2 := by
        refine ⟨MsgLeaseAction.processAcquire p, ?_, ?_⟩
        · -- Gate: acquireReq in network ∧ (lockHolder = none ∨ leaseActive = false).
          refine ⟨?_, ?_⟩
          · show Msg.acquireReq p ∈ mPre.network ++ [Msg.acquireReq p]
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          · left
            -- m1.lockHolder = mPre.lockHolder = none.
            show m1.lockHolder = none
            exact hHolderPre
        · rfl
      -- After processAcquire, m2.network contains `acquireResp p m1.nextToken`.
      -- `m1.nextToken = mPre.nextToken = token` (via hTokenEq).
      have hStep3 : (msgLeaseSpec n).toSpec.next m2 m3 := by
        refine ⟨MsgLeaseAction.recvAcquireResp p token, ?_, ?_⟩
        · -- Gate: acquireResp p token ∈ m2.network.
          -- m2.network = (m1.network.erase acquireReq).filter (...) ++ [acquireResp p m1.nextToken]
          -- `m1.nextToken = mPre.nextToken = token`.
          show Msg.acquireResp p token ∈ m2.network
          have hm2_net : m2.network =
              (m1.network.erase (Msg.acquireReq p)).filter
                (fun m => match m with
                  | .acquireResp q _ => decide (q ≠ p)
                  | .heartbeatResp q _ => decide (q ≠ p)
                  | _ => true) ++
              [Msg.acquireResp p m1.nextToken] := rfl
          rw [hm2_net]
          have hm1_nt : m1.nextToken = mPre.nextToken := rfl
          rw [hm1_nt]
          rw [← hTokenEq]
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · -- Transition: m3 = m2 updated with myToken/writeSeq/believesLeader/network.
          rfl
      refine ⟨m3, Star.step hStep1 (Star.step hStep2 (Star.single hStep3)), ?_⟩
      -- Rebuild `SimRelV2` on (rPost, m3).
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- network_clean: m3.network = [].
        -- m1.network = mPre.network ++ [acquireReq p] = [acquireReq p] (by network_clean).
        -- m1.network.erase acquireReq = [].
        -- m2.network = [].filter(...) ++ [acquireResp p m1.nextToken]
        --            = [acquireResp p m1.nextToken].
        -- m2.network.erase (acquireResp p token) = [] (since m1.nextToken = token).
        -- m3.network = [].filter(...) = [].
        have hm1_net : m1.network = mPre.network ++ [Msg.acquireReq p] := rfl
        have hm1_erase : m1.network.erase (Msg.acquireReq p) = [] := by
          rw [hm1_net, hSim.network_clean, List.nil_append]
          simp
        show (m2.network.erase (Msg.acquireResp p token)).filter _ = []
        have hm2_net : m2.network =
            (m1.network.erase (Msg.acquireReq p)).filter
              (fun m => match m with
                | .acquireResp q _ => decide (q ≠ p)
                | .heartbeatResp q _ => decide (q ≠ p)
                | _ => true) ++
            [Msg.acquireResp p m1.nextToken] := rfl
        rw [hm2_net, hm1_erase]
        simp
        have hm1_nt : m1.nextToken = mPre.nextToken := rfl
        rw [hm1_nt, ← hTokenEq]
        simp
      · -- holder_eq: m3.lockHolder = some p matches rustHolder rPost = some item.stored.
        rw [hRustPost]
      · -- token_eq: for the current holder sl (= item.stored), m3.myToken p = rvnToNat sl.rvn.
        intro sl hSl
        rw [hRustPost] at hSl
        cases hSl
        show (if ownerToFinN n hn item.stored.owner = p then token
              else m2.myToken (ownerToFinN n hn item.stored.owner))
             = rvnToNat item.stored.rvn
        simp [p, token]
      · -- leaseActive_eq: m3.leaseActive = true matches rustHolder rPost = some _.
        rw [hRustPost]
      · -- nextToken_coherence: rvnToNat item.stored.rvn + 1 = m3.nextToken.
        intro sl hSl
        rw [hRustPost] at hSl
        cases hSl
        show rvnToNat item.stored.rvn + 1 = mPre.nextToken + 1
        rw [hBridgeApp]
    · -- Non-primary-key acquire: the frame clause gives
      -- `rPost.items primaryKey = rPre.items primaryKey`, so this is a
      -- Leslie stutter.
      refine ⟨mPre, Star.refl, ?_⟩
      apply stutter
      -- `item.stored.key = opts.key ≠ primaryKey` from `hKeyOpts` and `hKey`.
      have hOptsNePrim : opts.key ≠ primaryKey := by
        rw [← hKeyOpts]; exact hKey
      exact hFrame primaryKey (fun h => hOptsNePrim h.symm)

/-! ## Obligation 2: `heartbeat_refines`

Plan §6, "Obligation 2": `heartbeat` success corresponds to
`sendHeartbeatReq; processHeartbeat; recvHeartbeatResp`. The
`processHeartbeat` non-local gates (MsgLeaseLock.lean:284-285) are
vacuously satisfied via `SimRelV2.no_msg_in_network`. -/

/-- Statement of the heartbeat refinement obligation.

    **Bridge hypothesis bundle `hBridge`** (added 2026-04-19 alongside the
    proof, mirroring the `acquire_refines` pattern — see design notes
    there). The bundle carries three cross-layer refinement claims that
    fire only in the `.ok` branch:

    1. **RVN token-image preservation**: `rvnToNat postLock.stored.rvn =
       rvnToNat preLock.stored.rvn`. This is NOT a Rust-trait ensures
       clause — on the concrete Rust side the post-RVN is a FRESH UUID
       distinct from the pre-RVN. Leslie's `processHeartbeat` does NOT
       bump `nextToken` (MsgLeaseLock.lean:286-289), so to preserve
       `SimRelV2.token_eq` and `nextToken_coherence` after firing the
       Leslie sub-trace the holder's post-state token image must remain
       equal to the pre-state one.

    2. **Pre-state active witness**: the pre-state entry at the target
       key has `isReleased = false`. This is NOT directly provided by
       the heartbeat contract (the `update_if` trait CAS only checks
       rvn+owner, not isReleased — so a concurrent soft-release could
       race with heartbeat). In the Rust runtime the caller's `lockPre`
       has `isReleased = false` (by heartbeat.rs:93-96's E1
       short-circuit), and the trace induction maintains this as a
       refinement invariant.

    3. **Principal believes leader**: `mPre.believesLeader p = true`
       where `p = ownerToFinN n hn slPre.owner`. Needed for
       `sendHeartbeatReq`'s gate. Not reflected in `SimRelV2`; a
       consequence of the Leslie `MsgNetInv.holder_believes` plus
       network_clean. The trace induction establishes this invariant.

    Phase 3 will ground these: (1) via a concrete `RvnGen` whose
    `rvnToNat` image is invariant under heartbeat rotation, (2) by
    strengthening the heartbeat CAS to also check `isReleased`, (3) by
    augmenting `SimRelV2` with `believesLeader` coherence. For Phase 2
    we thread them as hypotheses. -/
theorem heartbeat_refines
    {n : Nat} (hn : n ≥ 1)
    (rPre rPost : RustState)
    (lockPre lockPost : LockItem)
    (now : Instant)
    (_optsNewData : Option (Option (List Nat)))
    (result : HeartbeatResult)
    (mPre : MsgLeaseState n)
    (hSim : SimRelV2 hn rPre mPre)
    -- Contract body + frame clause: hypothesis form available inside
    -- `RustStep.heartbeat`.
    (hCall :
      (match result with
        | .err =>
            rPost.items = rPre.items ∧ lockPost = lockPre
        | .leaseExpired =>
            lockPre.isExpiredSpec now ∧
            rPost.items = rPre.items ∧
            lockPost = lockPre
        | .ok =>
            (lockPost.stored).key = (lockPre.stored).key ∧
            (lockPost.stored).owner = (lockPre.stored).owner ∧
            (lockPost.stored).isReleased = (lockPre.stored).isReleased ∧
            (lockPre.stored).isReleased = false ∧
            lockPost.acquiredAt = now ∧
            ¬ rPre.usedRvns (lockPost.stored).rvn ∧
            rPost.usedRvns (lockPost.stored).rvn ∧
            rPre.items.dom (lockPre.stored).key ∧
            (∃ sl, rPre.items (lockPre.stored).key = some sl ∧
                   sl.owner = (lockPre.stored).owner ∧
                   sl.rvn = (lockPre.stored).rvn) ∧
            rPost.items.dom (lockPost.stored).key ∧
            rPost.items (lockPost.stored).key = some (lockPost.stored)) ∧
      (∀ k, k ≠ (lockPre.stored).key → rPost.items k = rPre.items k) ∧
      (∀ x, rPre.usedRvns x → rPost.usedRvns x))
    -- Bridge hypothesis bundle: see theorem docstring for justification.
    -- Phrased as an implication (rather than a `match`) so the rewrite
    -- tactic on `result` inside the proof does not hit a
    -- motive-type-correctness snag.
    (hBridge :
      result = HeartbeatResult.ok →
        -- (1) RVN token-image preservation: post-rotation RVN maps to
        -- the same Leslie token as the pre-state RVN.
        rvnToNat (lockPost.stored).rvn = rvnToNat (lockPre.stored).rvn ∧
        -- (2) Stored-row isReleased matches caller's view. Needed to
        -- conclude that the stored row (slPre, obtained from the CAS
        -- witness) has `isReleased = false` consistently with the
        -- caller's `lockPre.stored.isReleased = false`. This is a
        -- refinement-level sim invariant (the trace induction
        -- maintains it): no other op toggles isReleased on a key that
        -- some caller holds, because release also goes through a CAS.
        (∀ sl, rPre.items (lockPre.stored).key = some sl →
               sl.isReleased = (lockPre.stored).isReleased) ∧
        -- (3) Principal believes leader: Leslie gate for
        -- `sendHeartbeatReq`. Corollary of Leslie's
        -- `MsgNetInv.holder_believes` plus `SimRelV2.network_clean`,
        -- but MsgNetInv is not carried in SimRelV2 — thread as bridge.
        mPre.believesLeader (ownerToFinN n hn (lockPre.stored).owner) = true) :
    ∃ (mPost : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mPre mPost ∧ SimRelV2 hn rPost mPost := by
  -- Unpack hCall into (ensures, frame, rvn-monotone).
  obtain ⟨hEnsures, hFrame, _hRvnMono⟩ := hCall
  -- Stutter helper (mirrors `release_refines` / `acquire_refines`): if
  -- `rPost.items primaryKey = rPre.items primaryKey` then `SimRelV2`
  -- transfers from `rPre` to `rPost` at the unchanged abstract state `mPre`.
  have stutter : ∀ (_h : rPost.items primaryKey = rPre.items primaryKey),
      SimRelV2 hn rPost mPre := by
    intro hItemsPrimary
    have hHolder : rustHolder rPost = rustHolder rPre := by
      unfold rustHolder
      rw [hItemsPrimary]
    refine ⟨hSim.network_clean, ?_, ?_, ?_, ?_⟩
    · rw [hHolder]; exact hSim.holder_eq
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.token_eq sl hSl
    · rw [hHolder]; exact hSim.leaseActive_eq
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.nextToken_coherence sl hSl
  -- Case-split on the result.
  cases hr : result with
  | err =>
    -- `hEnsures : rPost.items = rPre.items ∧ lockPost = lockPre`.
    rw [hr] at hEnsures
    refine ⟨mPre, Star.refl, ?_⟩
    apply stutter
    rw [hEnsures.1]
  | leaseExpired =>
    -- `hEnsures : isExpiredSpec ∧ rPost.items = rPre.items ∧ lockPost = lockPre`.
    rw [hr] at hEnsures
    refine ⟨mPre, Star.refl, ?_⟩
    apply stutter
    rw [hEnsures.2.1]
  | ok =>
    rw [hr] at hEnsures
    obtain ⟨hKeyEq, hOwnerEq, hReleasedEq, hLockPreReleasedFalse, _hAcqAt,
            _hRvnFresh, _hRvnUsedPost, _hPreDom, hPreCAS, _hPostDom, hPostEntry⟩ := hEnsures
    obtain ⟨slPre, hPreEntry, hPreSlOwner, hPreSlRvn⟩ := hPreCAS
    -- Apply `hBridge` to get the three bridge facts.
    obtain ⟨hBridgeRvn, hBridgeReleasedAlign, hBridgeBelieves⟩ := hBridge hr
    -- Sub-case on whether `lockPre.stored.key = primaryKey`.
    by_cases hKey : (lockPre.stored).key = primaryKey
    · -- Primary-key heartbeat. Fire the three-step Leslie sub-trace.
      -- Derive slPre.isReleased = false from bridge(2) + lockPre fact.
      have hSlReleasedFalse : slPre.isReleased = false := by
        have h := hBridgeReleasedAlign slPre hPreEntry
        rw [hLockPreReleasedFalse] at h
        exact h
      -- Derive lockPost.stored.isReleased = false.
      have hLockPostReleasedFalse : (lockPost.stored).isReleased = false := by
        rw [hReleasedEq, hLockPreReleasedFalse]
      -- `rustHolder rPre = some slPre`.
      have hRustPre : rustHolder rPre = some slPre := by
        unfold rustHolder
        rw [hKey] at hPreEntry
        rw [hPreEntry]
        simp [hSlReleasedFalse]
      -- `rustHolder rPost = some lockPost.stored`. We need
      -- `rPost.items primaryKey = some lockPost.stored`. From
      -- `hPostEntry : rPost.items (lockPost.stored).key = some lockPost.stored`
      -- and `(lockPost.stored).key = (lockPre.stored).key = primaryKey`.
      have hPostEntryAtPrimary : rPost.items primaryKey = some lockPost.stored := by
        have : (lockPost.stored).key = primaryKey := by rw [hKeyEq]; exact hKey
        rw [← this]
        exact hPostEntry
      have hRustPost : rustHolder rPost = some lockPost.stored := by
        unfold rustHolder
        rw [hPostEntryAtPrimary]
        simp [hLockPostReleasedFalse]
      -- Leslie principal + token. We use `p` from the caller's
      -- `lockPre.stored.owner`, which equals `slPre.owner` (from CAS) and
      -- `lockPost.stored.owner` (from hOwnerEq).
      let p : Fin n := ownerToFinN n hn (lockPre.stored).owner
      let token : Nat := rvnToNat (lockPre.stored).rvn
      -- slPre.owner = lockPre.stored.owner ⇒ ownerToFinN slPre.owner = p.
      have hSlPEq : ownerToFinN n hn slPre.owner = p := by
        simp [p, hPreSlOwner]
      -- slPre.rvn = lockPre.stored.rvn ⇒ rvnToNat slPre.rvn = token.
      have hSlTokenEq : rvnToNat slPre.rvn = token := by
        simp [token, hPreSlRvn]
      -- Derive SimRelV2 pre-state properties for p and token.
      have hHolder : mPre.lockHolder = some p := by
        have := hSim.holder_eq
        rw [hRustPre] at this
        rw [this, hSlPEq]
      have hLeaseActive : mPre.leaseActive = true := by
        have := hSim.leaseActive_eq
        rw [hRustPre] at this
        simp at this
        exact this
      have hMyToken : mPre.myToken p = token := by
        have := hSim.token_eq slPre hRustPre
        rw [hSlPEq, hSlTokenEq] at this
        exact this
      have hNextTok : token + 1 = mPre.nextToken := by
        have := hSim.nextToken_coherence slPre hRustPre
        rw [hSlTokenEq] at this
        exact this
      -- Build the three intermediate abstract states.
      let m1 : MsgLeaseState n :=
        { mPre with network := mPre.network ++ [Msg.heartbeatReq p token] }
      let m2 : MsgLeaseState n :=
        { m1 with
          network := m1.network.erase (Msg.heartbeatReq p token) ++
            [Msg.heartbeatResp p token] }
      let m3 : MsgLeaseState n :=
        { m2 with
          network := m2.network.erase (Msg.heartbeatResp p token) }
      -- Build the three step witnesses.
      have hStep1 : (msgLeaseSpec n).toSpec.next mPre m1 := by
        refine ⟨MsgLeaseAction.sendHeartbeatReq p, ?_, ?_⟩
        · -- Gate: believesLeader p = true.
          show mPre.believesLeader p = true
          exact hBridgeBelieves
        · -- Transition: s' = { s with network := s.network ++ [heartbeatReq p (s.myToken p)] }
          show m1 = { mPre with network := mPre.network ++ [Msg.heartbeatReq p (mPre.myToken p)] }
          rw [hMyToken]
      have hStep2 : (msgLeaseSpec n).toSpec.next m1 m2 := by
        refine ⟨MsgLeaseAction.processHeartbeat p token, ?_, ?_⟩
        · -- Gate.
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · show Msg.heartbeatReq p token ∈ mPre.network ++ [Msg.heartbeatReq p token]
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          · exact hHolder
          · exact hLeaseActive
          · exact hNextTok
          · -- ∀ t, acquireResp p t ∉ m1.network.
            intro t hmem
            have : Msg.acquireResp p t ∈ mPre.network ++ [Msg.heartbeatReq p token] := hmem
            rw [hSim.network_clean, List.nil_append] at this
            simp at this
          · -- heartbeatResp p token ∉ m1.network.
            intro hmem
            have : Msg.heartbeatResp p token ∈ mPre.network ++ [Msg.heartbeatReq p token] := hmem
            rw [hSim.network_clean, List.nil_append] at this
            simp at this
        · rfl
      have hStep3 : (msgLeaseSpec n).toSpec.next m2 m3 := by
        refine ⟨MsgLeaseAction.recvHeartbeatResp p token, ?_, ?_⟩
        · -- Gate: heartbeatResp p token ∈ m2.network ∧ myToken p = token.
          refine ⟨?_, ?_⟩
          · show Msg.heartbeatResp p token ∈
                m1.network.erase (Msg.heartbeatReq p token) ++
                  [Msg.heartbeatResp p token]
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          · exact hMyToken
        · rfl
      refine ⟨m3, Star.step hStep1 (Star.step hStep2 (Star.single hStep3)), ?_⟩
      -- Rebuild `SimRelV2` on (rPost, m3).
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- network_clean: m3.network = [].
        -- m1.network = mPre.network ++ [heartbeatReq p token] = [heartbeatReq p token]
        -- m1.network.erase heartbeatReq = [].
        -- m2.network = [] ++ [heartbeatResp p token] = [heartbeatResp p token].
        -- m3.network = [].
        have hm1_net : m1.network = mPre.network ++ [Msg.heartbeatReq p token] := rfl
        have hm1_erase : m1.network.erase (Msg.heartbeatReq p token) = [] := by
          rw [hm1_net, hSim.network_clean, List.nil_append]
          simp
        show (m1.network.erase (Msg.heartbeatReq p token) ++
                [Msg.heartbeatResp p token]).erase (Msg.heartbeatResp p token) = []
        rw [hm1_erase, List.nil_append]
        simp
      · -- holder_eq: m3.lockHolder = some (ownerToFinN lockPost.stored.owner).
        rw [hRustPost]
        show m3.lockHolder = some (ownerToFinN n hn (lockPost.stored).owner)
        -- m3.lockHolder = mPre.lockHolder = some p (via hHolder).
        -- p = ownerToFinN lockPre.stored.owner = ownerToFinN lockPost.stored.owner
        -- via hOwnerEq.
        show mPre.lockHolder = some (ownerToFinN n hn (lockPost.stored).owner)
        rw [hHolder]
        show some p = some (ownerToFinN n hn (lockPost.stored).owner)
        simp [p, hOwnerEq]
      · -- token_eq.
        intro sl hSl
        rw [hRustPost] at hSl
        cases hSl
        show m3.myToken (ownerToFinN n hn (lockPost.stored).owner)
             = rvnToNat (lockPost.stored).rvn
        -- m3.myToken = mPre.myToken.
        show mPre.myToken (ownerToFinN n hn (lockPost.stored).owner)
             = rvnToNat (lockPost.stored).rvn
        have hOwnerMatch : ownerToFinN n hn (lockPost.stored).owner = p := by
          simp [p, hOwnerEq]
        rw [hOwnerMatch, hMyToken]
        show token = rvnToNat (lockPost.stored).rvn
        show rvnToNat (lockPre.stored).rvn = rvnToNat (lockPost.stored).rvn
        exact hBridgeRvn.symm
      · -- leaseActive_eq: m3.leaseActive = true.
        rw [hRustPost]
        show m3.leaseActive = true
        exact hLeaseActive
      · -- nextToken_coherence.
        intro sl hSl
        rw [hRustPost] at hSl
        cases hSl
        show rvnToNat (lockPost.stored).rvn + 1 = m3.nextToken
        show rvnToNat (lockPost.stored).rvn + 1 = mPre.nextToken
        rw [hBridgeRvn]
        exact hNextTok
    · -- Non-primary-key heartbeat: frame clause gives
      -- `rPost.items primaryKey = rPre.items primaryKey`, so Leslie stutters.
      refine ⟨mPre, Star.refl, ?_⟩
      apply stutter
      exact hFrame primaryKey (fun h => hKey h.symm)

/-! ## Obligation 3: `release_refines`

Plan §6, "Obligation 3": `release` (delete variant) →
`sendReleaseReq; processRelease; recvReleaseResp`. The non-local gate
`∀ t, heartbeatResp p t ∉ network` holds vacuously via
`SimRelV2.no_msg_in_network`. -/

theorem release_refines
    {n : Nat} (hn : n ≥ 1)
    (rPre rPost : RustState)
    (lock : LockItem)
    (opts : ReleaseOptions)
    (result : ReleaseResult)
    (mPre : MsgLeaseState n)
    (hSim : SimRelV2 hn rPre mPre)
    -- Contract body + frame clause: hypothesis form available inside
    -- `RustStep.release`.
    (hCall :
      (match result with
        | .err => rPost.items = rPre.items
        | .ok false =>
            opts.bestEffort = true ∧ rPost.items = rPre.items
        | .ok true =>
            (∃ sl, rPre.items (lock.stored).key = some sl ∧
                   sl.owner = (lock.stored).owner ∧
                   sl.rvn = (lock.stored).rvn) ∧
            (if opts.deleteOnRelease = true then
              ¬ rPost.items.dom (lock.stored).key
            else
              rPost.items.dom (lock.stored).key ∧
              (∃ sl, rPost.items (lock.stored).key = some sl ∧
                     sl.isReleased = true ∧
                     sl.owner = (lock.stored).owner ∧
                     sl.rvn = (lock.stored).rvn))) ∧
      (∀ k, k ≠ (lock.stored).key → rPost.items k = rPre.items k)) :
    ∃ (mPost : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mPre mPost ∧ SimRelV2 hn rPost mPost := by
  -- Unpack the contract into the point-wise ensures and the frame clause.
  obtain ⟨hEnsures, hFrame⟩ := hCall
  -- Stutter helper: if `rPost.items primaryKey = rPre.items primaryKey`, then
  -- `rustHolder rPost = rustHolder rPre`, and `SimRelV2` transfers from
  -- `rPre` to `rPost` at the unchanged abstract state `mPre`.
  have stutter : ∀ (h : rPost.items primaryKey = rPre.items primaryKey),
      SimRelV2 hn rPost mPre := by
    intro hItemsPrimary
    have hHolder : rustHolder rPost = rustHolder rPre := by
      unfold rustHolder
      rw [hItemsPrimary]
    refine ⟨hSim.network_clean, ?_, ?_, ?_, ?_⟩
    · rw [hHolder]; exact hSim.holder_eq
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.token_eq sl hSl
    · rw [hHolder]; exact hSim.leaseActive_eq
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.nextToken_coherence sl hSl
  -- Case-split on the result.
  cases hr : result with
  | err =>
    -- `hEnsures : rPost.items = rPre.items`.
    rw [hr] at hEnsures
    refine ⟨mPre, Star.refl, ?_⟩
    apply stutter
    rw [hEnsures]
  | ok didAct =>
    cases hDid : didAct with
    | false =>
      -- `hEnsures : opts.bestEffort = true ∧ rPost.items = rPre.items`.
      rw [hr, hDid] at hEnsures
      refine ⟨mPre, Star.refl, ?_⟩
      apply stutter
      rw [hEnsures.2]
    | true =>
      -- Successful release. Unpack the `.ok true` hypothesis.
      rw [hr, hDid] at hEnsures
      obtain ⟨hPreCAS, hPost⟩ := hEnsures
      obtain ⟨slPre, hPreEntry, hOwnerEq, hRvnEq⟩ := hPreCAS
      -- Sub-case on whether `lock.stored.key = primaryKey`.
      by_cases hKey : (lock.stored).key = primaryKey
      · -- Primary-key release. Derive `rustHolder rPost = none` from `hPost`:
        -- either the delete branch (no entry) or the soft-release branch
        -- (entry with `isReleased = true`), in both cases
        -- `rustHolder rPost = none`.
        have hRustPost : rustHolder rPost = none := by
          unfold rustHolder
          by_cases hDel : opts.deleteOnRelease = true
          · -- delete branch: `¬ rPost.items.dom (lock.stored).key`.
            simp only [hDel, if_true] at hPost
            rw [hKey] at hPost
            unfold StorageMap.dom at hPost
            cases hx : rPost.items primaryKey with
            | none => rfl
            | some sl =>
              exfalso; apply hPost; rw [hx]; rfl
          · -- soft-release branch.
            simp only [hDel] at hPost
            rw [hKey] at hPost
            obtain ⟨_, slPost, hPostEntry, hPostReleased, _, _⟩ := hPost
            cases hx : rPost.items primaryKey with
            | none => rfl
            | some sl =>
              rw [hx] at hPostEntry
              have hslEq : sl = slPost := by injection hPostEntry
              subst hslEq
              simp [hPostReleased]
        -- Sub-case on whether pre-state's primaryKey entry is "active".
        by_cases hActive : slPre.isReleased = true
        · -- Pre-state entry already soft-released → `rustHolder rPre = none`
          -- → `mPre.lockHolder = none`. Leslie stutters.
          refine ⟨mPre, Star.refl, ?_⟩
          have hRustPre : rustHolder rPre = none := by
            unfold rustHolder
            rw [hKey] at hPreEntry
            rw [hPreEntry]
            simp [hActive]
          refine ⟨hSim.network_clean, ?_, ?_, ?_, ?_⟩
          · rw [hRustPost]
            have := hSim.holder_eq; rw [hRustPre] at this; exact this
          · intro sl hSl; rw [hRustPost] at hSl; cases hSl
          · rw [hRustPost]
            have := hSim.leaseActive_eq; rw [hRustPre] at this; exact this
          · intro sl hSl; rw [hRustPost] at hSl; cases hSl
        · -- Pre-state entry is active (not released). Fire the three-step
          -- Leslie sub-trace. Under `hSim.holder_eq` + `leaseActive_eq` +
          -- `token_eq` + `nextToken_coherence`, all gates discharge.
          have hReleasedFalse : slPre.isReleased = false := by
            cases hxx : slPre.isReleased
            · rfl
            · exact absurd hxx hActive
          -- `rustHolder rPre = some slPre`
          have hRustPre : rustHolder rPre = some slPre := by
            unfold rustHolder
            rw [hKey] at hPreEntry
            rw [hPreEntry]
            simp [hReleasedFalse]
          -- Leslie principal + token.
          let p : Fin n := ownerToFinN n hn slPre.owner
          let token : Nat := rvnToNat slPre.rvn
          -- Derive SimRelV2 properties for p and token.
          have hHolder : mPre.lockHolder = some p := by
            have := hSim.holder_eq
            rw [hRustPre] at this
            exact this
          have hLeaseActive : mPre.leaseActive = true := by
            have := hSim.leaseActive_eq
            rw [hRustPre] at this
            simp at this
            exact this
          have hMyToken : mPre.myToken p = token := hSim.token_eq slPre hRustPre
          have hNextTok : token + 1 = mPre.nextToken :=
            hSim.nextToken_coherence slPre hRustPre
          -- Build the three intermediate abstract states.
          let m1 : MsgLeaseState n :=
            { mPre with network := mPre.network ++ [Msg.releaseReq p token] }
          let m2 : MsgLeaseState n :=
            { m1 with
              lockHolder := none
              leaseActive := false
              network := m1.network.erase (Msg.releaseReq p token) ++
                [Msg.releaseResp p token] }
          let m3 : MsgLeaseState n :=
            { m2 with
              believesLeader := fun q => if q = p then false else m2.believesLeader q
              network := m2.network.erase (Msg.releaseResp p token) }
          -- Build the three step witnesses separately with explicit types.
          have hStep1 : (msgLeaseSpec n).toSpec.next mPre m1 := by
            refine ⟨MsgLeaseAction.sendReleaseReq p, trivial, ?_⟩
            -- Transition: s' = { s with network := s.network ++ [releaseReq p (s.myToken p)] }
            show m1 = { mPre with network := mPre.network ++ [Msg.releaseReq p (mPre.myToken p)] }
            rw [hMyToken]
          have hStep2 : (msgLeaseSpec n).toSpec.next m1 m2 := by
            refine ⟨MsgLeaseAction.processRelease p token, ?_, ?_⟩
            · -- Gate.
              refine ⟨?_, ?_, ?_, ?_⟩
              · show Msg.releaseReq p token ∈ mPre.network ++ [Msg.releaseReq p token]
                exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
              · exact hHolder
              · exact hLeaseActive
              · exact hNextTok
            · rfl
          have hStep3 : (msgLeaseSpec n).toSpec.next m2 m3 := by
            refine ⟨MsgLeaseAction.recvReleaseResp p token, ?_, ?_⟩
            · -- Gate.
              refine ⟨?_, ?_, ?_⟩
              · show Msg.releaseResp p token ∈
                    m1.network.erase (Msg.releaseReq p token) ++
                      [Msg.releaseResp p token]
                exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
              · exact hMyToken
              · intro t hmem
                simp only [show m2.network =
                    m1.network.erase (Msg.releaseReq p token) ++
                      [Msg.releaseResp p token] from rfl] at hmem
                have h1 : m1.network.erase (Msg.releaseReq p token) = [] := by
                  show (mPre.network ++ [Msg.releaseReq p token]).erase
                       (Msg.releaseReq p token) = []
                  rw [hSim.network_clean, List.nil_append]
                  simp
                rw [h1] at hmem
                simp at hmem
            · rfl
          refine ⟨m3, Star.step hStep1 (Star.step hStep2 (Star.single hStep3)), ?_⟩
          · -- SimRelV2 on rPost and m3.
            -- `hRustPost : rustHolder rPost = none` is already in scope from
            -- the outer hypothesis-derivation block above.
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · -- network_clean: m3.network = [].
              show m2.network.erase (Msg.releaseResp p token) = []
              -- m2.network = m1.network.erase (releaseReq) ++ [releaseResp]
              -- = [] ++ [releaseResp] = [releaseResp].
              have hm1 : m1.network = mPre.network ++ [Msg.releaseReq p token] := rfl
              have hm1_erase : m1.network.erase (Msg.releaseReq p token) = [] := by
                rw [hm1, hSim.network_clean, List.nil_append]
                simp
              show (m1.network.erase (Msg.releaseReq p token) ++
                      [Msg.releaseResp p token]).erase (Msg.releaseResp p token) = []
              rw [hm1_erase, List.nil_append]
              simp
            · -- holder_eq: m3.lockHolder = none matches rustHolder rPost = none.
              rw [hRustPost]
            · -- token_eq: vacuously — no holder.
              intro sl hSl; rw [hRustPost] at hSl; cases hSl
            · -- leaseActive_eq: m3.leaseActive = false matches rustHolder rPost = none.
              rw [hRustPost]
            · -- nextToken_coherence: vacuously — no holder.
              intro sl hSl; rw [hRustPost] at hSl; cases hSl
      · -- Non-primary-key release: the frame clause gives
        -- `rPost.items primaryKey = rPre.items primaryKey`, so this is a
        -- Leslie stutter.
        refine ⟨mPre, Star.refl, ?_⟩
        apply stutter
        exact hFrame primaryKey (fun h => hKey h.symm)

/-! ## Top theorem: trace refinement

Plan §6:

```
theorem ddb_lock_rs_refines_msg_lease_lock :
    ∀ (τ : RustTrace), RustTraceValid τ →
    ∃ (τ' : MsgLeaseTrace), MsgLeaseTraceValid τ' ∧ SimRelOnTraces τ τ' := by
  -- Induction on trace length, invoking obligations 1–3.
```

The Rust side does not (yet) have a formal `RustTrace` type in this
bridge — the verified callers are each one of the three protocol
functions, and a "trace" is any sequence of such calls on a shared
storage. We model it below as an inductive transition relation
`RustStep` and a standard `Star` closure. -/

/-- One step of the Rust-side transition system: any of the three
    protocol functions fired with some input/output pair consistent
    with its contract.

    Each constructor carries the *body* of the corresponding contract
    axiom (the `match r with …` clause) as a hypothesis. Semantically
    this adds nothing — the axioms hold universally — but it gives the
    per-call refinement proofs a named, destructure-ready hypothesis
    without re-invoking the axiom at every call site. -/
inductive RustStep : RustState → RustState → Prop where
  | acquire
      (pre post : RustState) (owner : OwnerName) (now : Instant)
      (opts : AcquireOptions) (r : AcquireResult)
      -- Contract body: the conjunction of ensures clauses for `acquire_nonblock`.
      -- See `VerusContracts.acquire_contract` for the source mapping.
      (hContract :
        (match r with
          | .err => post.items = pre.items
          | .ok item =>
              post.items.dom item.stored.key ∧
              post.items item.stored.key = some item.stored ∧
              item.stored.key = opts.key ∧
              item.stored.owner = owner ∧
              item.stored.isReleased = false ∧
              item.acquiredAt = now ∧
              ¬ pre.usedRvns item.stored.rvn ∧
              post.usedRvns item.stored.rvn ∧
              (pre.items item.stored.key = none ∨
               ∃ sl, pre.items item.stored.key = some sl ∧ sl.isReleased = true)) ∧
        (∀ k, k ≠ opts.key → post.items k = pre.items k) ∧
        (∀ x, pre.usedRvns x → post.usedRvns x)) :
      RustStep pre post
  | heartbeat
      (pre post : RustState)
      (lockPre lockPost : LockItem)
      (now : Instant)
      (opts : Option (Option (List Nat)))
      (r : HeartbeatResult)
      -- Contract body from `VerusContracts.heartbeat_contract`.
      (hContract :
        (match r with
          | .err =>
              post.items = pre.items ∧ lockPost = lockPre
          | .leaseExpired =>
              lockPre.isExpiredSpec now ∧
              post.items = pre.items ∧
              lockPost = lockPre
          | .ok =>
              (lockPost.stored).key = (lockPre.stored).key ∧
              (lockPost.stored).owner = (lockPre.stored).owner ∧
              (lockPost.stored).isReleased = (lockPre.stored).isReleased ∧
              (lockPre.stored).isReleased = false ∧
              lockPost.acquiredAt = now ∧
              ¬ pre.usedRvns (lockPost.stored).rvn ∧
              post.usedRvns (lockPost.stored).rvn ∧
              pre.items.dom (lockPre.stored).key ∧
              (∃ sl, pre.items (lockPre.stored).key = some sl ∧
                     sl.owner = (lockPre.stored).owner ∧
                     sl.rvn = (lockPre.stored).rvn) ∧
              post.items.dom (lockPost.stored).key ∧
              post.items (lockPost.stored).key = some (lockPost.stored)) ∧
        (∀ k, k ≠ (lockPre.stored).key → post.items k = pre.items k) ∧
        (∀ x, pre.usedRvns x → post.usedRvns x)) :
      RustStep pre post
  | release
      (pre post : RustState)
      (lock : LockItem)
      (opts : ReleaseOptions)
      (r : ReleaseResult)
      -- Contract body from `VerusContracts.release_contract`.
      (hContract :
        (match r with
          | .err => post.items = pre.items
          | .ok false =>
              opts.bestEffort = true ∧ post.items = pre.items
          | .ok true =>
              (∃ sl, pre.items (lock.stored).key = some sl ∧
                     sl.owner = (lock.stored).owner ∧
                     sl.rvn = (lock.stored).rvn) ∧
              (if opts.deleteOnRelease = true then
                ¬ post.items.dom (lock.stored).key
              else
                post.items.dom (lock.stored).key ∧
                (∃ sl, post.items (lock.stored).key = some sl ∧
                       sl.isReleased = true ∧
                       sl.owner = (lock.stored).owner ∧
                       sl.rvn = (lock.stored).rvn))) ∧
        (∀ k, k ≠ (lock.stored).key → post.items k = pre.items k)) :
      RustStep pre post

/-- Top theorem skeleton. Proves that every Rust trace admits a matching
    Leslie trace via `Star` (reflexive-transitive closure of `next`).

    TODO(Phase 2 continuation / Phase 3): discharge this by induction
    on `Star RustStep` using `acquire_refines`, `heartbeat_refines`,
    `release_refines` plus transitivity of `Star`. -/
theorem ddb_lock_rs_refines_msg_lease_lock
    {n : Nat} (hn : n ≥ 1)
    (rInit rFinal : RustState) (mInit : MsgLeaseState n)
    (_hSim : SimRelV2 hn rInit mInit)
    (_hTrace : Star RustStep rInit rFinal) :
    ∃ (mFinal : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mInit mFinal ∧ SimRelV2 hn rFinal mFinal := by
  -- Standard induction on the transitive-closure `_hTrace`, calling the
  -- three per-call obligations for each step. Not in Phase 2 skeleton scope.
  sorry

/-! ## Safety transfer: `msg_writes_serialized` to the Rust side

Plan §6:

```
theorem ddb_lock_rs_writes_serialized : ... := by
  intro τ hValid
  obtain ⟨τ', h', hSim⟩ := ddb_lock_rs_refines_msg_lease_lock τ hValid
  exact MsgLeaseLock.msg_writes_serialized τ' h' |>.transfer hSim
```

In this skeleton we state the fact as: every reachable `RustState`'s
image under the simulation has a sorted journal in the Leslie abstract
state. The "sorted journal" property on the Rust side is downstream
infrastructure — e.g., an interpretation of `journal` as the sequence
of committed data payloads. Fleshed out in Phase 3.
-/

theorem ddb_lock_rs_writes_serialized
    {n : Nat} (hn : n ≥ 1)
    (rInit rFinal : RustState) (mInit : MsgLeaseState n)
    (hInit : (msgLeaseSpec n).init mInit)
    (_hSim : SimRelV2 hn rInit mInit)
    (_hTrace : Star RustStep rInit rFinal) :
    ∃ (mFinal : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mInit mFinal ∧
      SimRelV2 hn rFinal mFinal ∧
      LeaseLock.Sorted (fun e₁ e₂ => LeaseLock.entry_lt e₁ e₂) mFinal.journal := by
  -- Outline:
  --   1. Apply `ddb_lock_rs_refines_msg_lease_lock` to obtain `mFinal`.
  --   2. Use `MsgLeaseLock.msg_writes_serialized` (top-level theorem in
  --      `/Users/rupak/Code/tla/leslie/Leslie/Examples/MsgLeaseLock.lean:2539`)
  --      at `mFinal`, applied to the safety-implying reachability of `mFinal`.
  --   3. Conclude sortedness.
  --
  -- This is Phase 3 wiring work; left as `sorry` with the explicit
  -- structure above so a follow-up session can pick it up directly.
  sorry

end Refinement
end DdbLockBridge
