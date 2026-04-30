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

Consumes a contract-body hypothesis. Post step-6-deep this is
sourced from `VerusTranslation.acquire_contract_via_F5F6` at a
specific F5+F6+F7 call site (the universal `acquire_contract`
hand-axiom is gone).

The Leslie trace is the transitive closure of the per-action transition
relation `(msgLeaseSpec n).toSpec.next`; Leslie's proof infrastructure
uses `Star` for this (see `Leslie.Refinement`). -/

/-- Statement of the acquire refinement obligation.

    **Multi-key lift (2026-04-19)**: the theorem is now parameterised by
    a key `k : LockKey`. For each `k`, the Rust trace refines a Leslie
    trace tracking key `k`:
      * `opts.key = k`: fire the three-step Leslie sub-trace (acquire
        at k).
      * `opts.key ≠ k`: frame clause ⇒ storage and counter at `k` are
        unchanged ⇒ Leslie stutters at `mPre`.
    The `hKeyPrim` hypothesis is gone; the `primaryKey` axiom is gone.

    **Phase 3 D (2026-04-19)**: the pre-existing `hBridge` hypothesis
    (`rvnToNat item.stored.rvn = mPre.nextToken`) is now **derivable**
    from the contract's ghost lease-token ensures plus
    `SimRelV2.nextToken_counter`. -/
theorem acquire_refines
    {n : Nat} (hn : n ≥ 1) (k : LockKey)
    (rPre rPost : RustState) (owner : OwnerName) (now : Instant)
    (opts : AcquireOptions) (result : AcquireResult)
    (mPre : MsgLeaseState n)
    (hSim : SimRelV2 hn k rPre mPre)
    -- Contract body: the hypothesis form available inside `RustStep.acquire`.
    (hContract :
      (match result with
        | .err =>
            rPost.items = rPre.items ∧
            (∀ k, rPost.nextLeaseTokenAt k = rPre.nextLeaseTokenAt k)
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
             ∃ sl, rPre.items item.stored.key = some sl ∧ sl.isReleased = true) ∧
            item.stored.leaseToken = rPre.nextLeaseTokenAt opts.key ∧
            rPost.nextLeaseTokenAt opts.key = rPre.nextLeaseTokenAt opts.key + 1 ∧
            (∀ k, k ≠ opts.key → rPost.nextLeaseTokenAt k = rPre.nextLeaseTokenAt k)) ∧
      (∀ k, k ≠ opts.key → rPost.items k = rPre.items k) ∧
      (∀ x, rPre.usedRvns x → rPost.usedRvns x)) :
    ∃ (mPost : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mPre mPost ∧ SimRelV2 hn k rPost mPost := by
  -- Unpack hContract into (ensures, frame, rvn-monotone).
  obtain ⟨hEnsures, hFrame, _hRvnMono⟩ := hContract
  -- Stutter helper: if `rPost.items k = rPre.items k` AND the per-key
  -- counter at `k` is preserved, `SimRelV2` transfers from `rPre` to
  -- `rPost` at the unchanged abstract state `mPre`.
  have stutter : ∀ (_hItems : rPost.items k = rPre.items k)
                   (_hCtr  : rPost.nextLeaseTokenAt k = rPre.nextLeaseTokenAt k),
      SimRelV2 hn k rPost mPre := by
    intro hItemsAtK hCtr
    have hHolder : rustHolderAtKey k rPost = rustHolderAtKey k rPre := by
      unfold rustHolderAtKey
      rw [hItemsAtK]
    refine ⟨hSim.network_clean, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hHolder]; exact hSim.holder_eq
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.token_eq sl hSl
    · rw [hHolder]; exact hSim.leaseActive_eq
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.nextToken_coherence sl hSl
    · rw [hCtr]; exact hSim.nextToken_counter
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.believesLeader_coherence sl hSl
  -- Case-split on the result.
  cases hr : result with
  | err =>
    -- `hEnsures : rPost.items = rPre.items ∧ ∀ k', post[k'] = pre[k']`.
    rw [hr] at hEnsures
    refine ⟨mPre, Star.refl, ?_⟩
    refine stutter ?_ (hEnsures.2 k)
    rw [hEnsures.1]
  | ok item =>
    rw [hr] at hEnsures
    obtain ⟨_hDom, hPostEntry, hKeyOpts, _hOwner, hReleasedFalse, _hAcqAt,
            _hRvnFresh, _hRvnUsedPost, hPreState, hStamp, hCtrBump, hCtrFrame⟩ := hEnsures
    -- Sub-case on whether `opts.key = k` (focus key) vs not (stutter).
    by_cases hKeyEq : opts.key = k
    · -- Focus-key acquire. Fire the three-step Leslie sub-trace.
      -- item.stored.key = opts.key = k.
      have hKey : item.stored.key = k := hKeyOpts.trans hKeyEq
      -- `rustHolderAtKey k rPre = none` because the pre-state at k is
      -- either absent (Case 1) or has `isReleased = true` (Case 2).
      have hRustPre : rustHolderAtKey k rPre = none := by
        unfold rustHolderAtKey
        rw [← hKey]
        cases hPreState with
        | inl hNone => rw [hNone]
        | inr hSome =>
          obtain ⟨sl, hslEq, hslReleased⟩ := hSome
          rw [hslEq]
          simp [hslReleased]
      -- `rustHolderAtKey k rPost = some item.stored` since `rPost.items k =
      -- some item.stored` with `isReleased = false`.
      have hRustPost : rustHolderAtKey k rPost = some item.stored := by
        unfold rustHolderAtKey
        rw [← hKey] at *
        rw [hPostEntry]
        simp [hReleasedFalse]
      -- Leslie principal + token (now grounded in `leaseToken`, not `rvnToNat`).
      let p : Fin n := ownerToFinN n hn item.stored.owner
      let token : Nat := item.stored.leaseToken
      -- Derive SimRelV2 properties from `hRustPre = none`.
      have hHolderPre : mPre.lockHolder = none := by
        have := hSim.holder_eq
        rw [hRustPre] at this
        exact this
      have _hLeaseActivePre : mPre.leaseActive = false := by
        have := hSim.leaseActive_eq
        rw [hRustPre] at this
        simpa using this
      -- Bridge: `token = mPre.nextToken` — provable from contract + hSim.
      -- `item.stored.leaseToken = rPre.nextLeaseTokenAt opts.key` (hStamp);
      -- `opts.key = k` (hKeyEq) so it = `rPre.nextLeaseTokenAt k`;
      -- `rPre.nextLeaseTokenAt k = mPre.nextToken` (hSim.nextToken_counter).
      have hTokenEq : token = mPre.nextToken := by
        show item.stored.leaseToken = mPre.nextToken
        rw [hStamp, hKeyEq]
        exact hSim.nextToken_counter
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
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      · -- holder_eq: m3.lockHolder = some p matches rustHolderAtKey k rPost = some item.stored.
        rw [hRustPost]
      · -- token_eq: for the current holder sl (= item.stored), m3.myToken p = sl.leaseToken.
        intro sl hSl
        rw [hRustPost] at hSl
        cases hSl
        show (if ownerToFinN n hn item.stored.owner = p then token
              else m2.myToken (ownerToFinN n hn item.stored.owner))
             = item.stored.leaseToken
        simp [p, token]
      · -- leaseActive_eq: m3.leaseActive = true matches rustHolderAtKey k rPost = some _.
        rw [hRustPost]
      · -- nextToken_coherence: item.stored.leaseToken + 1 = m3.nextToken.
        intro sl hSl
        rw [hRustPost] at hSl
        cases hSl
        show item.stored.leaseToken + 1 = mPre.nextToken + 1
        rw [← hTokenEq]
      · -- nextToken_counter: rPost.nextLeaseTokenAt k = m3.nextToken.
        show rPost.nextLeaseTokenAt k = mPre.nextToken + 1
        rw [← hKeyEq, hCtrBump, hKeyEq]
        rw [hSim.nextToken_counter]
      · -- believesLeader_coherence: Leslie's `recvAcquireResp` sets
        -- `believesLeader p := true` for the new holder.
        intro sl hSl
        rw [hRustPost] at hSl
        cases hSl
        show (if ownerToFinN n hn item.stored.owner = p then true
              else m2.believesLeader (ownerToFinN n hn item.stored.owner)) = true
        simp [p]
    · -- Non-focus-key acquire (opts.key ≠ k). The storage entry at `k`
      -- and the counter at `k` are both preserved by the frame clauses
      -- (`hFrame` and `hCtrFrame`), so the stutter helper closes.
      refine ⟨mPre, Star.refl, ?_⟩
      refine stutter ?_ ?_
      · exact hFrame k (fun h => hKeyEq h.symm)
      · exact hCtrFrame k (fun h => hKeyEq h.symm)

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
    {n : Nat} (hn : n ≥ 1) (k : LockKey)
    (rPre rPost : RustState)
    (lockPre lockPost : LockItem)
    (now : Instant)
    (_optsNewData : Option (Option (List Nat)))
    (result : HeartbeatResult)
    (mPre : MsgLeaseState n)
    (hSim : SimRelV2 hn k rPre mPre)
    -- Contract body + frame clause: hypothesis form available inside
    -- `RustStep.heartbeat`.
    --
    -- Multi-key lift (2026-04-19): `hKeyPrim` is gone; the per-call
    -- refinement dispatches on `(lockPre.stored).key = k` (focus) vs
    -- not (stutter via the frame clause).
    (hCall :
      (match result with
        | .err =>
            rPost.items = rPre.items ∧
            (∀ k, rPost.nextLeaseTokenAt k = rPre.nextLeaseTokenAt k) ∧
            lockPost = lockPre
        | .leaseExpired =>
            lockPre.isExpiredSpec now ∧
            rPost.items = rPre.items ∧
            (∀ k, rPost.nextLeaseTokenAt k = rPre.nextLeaseTokenAt k) ∧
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
                   sl.rvn = (lockPre.stored).rvn ∧
                   sl.isReleased = false ∧
                   sl.leaseToken = (lockPre.stored).leaseToken) ∧
            rPost.items.dom (lockPost.stored).key ∧
            rPost.items (lockPost.stored).key = some (lockPost.stored) ∧
            (lockPost.stored).leaseToken = (lockPre.stored).leaseToken ∧
            (∀ k, rPost.nextLeaseTokenAt k = rPre.nextLeaseTokenAt k)) ∧
      (∀ k, k ≠ (lockPre.stored).key → rPost.items k = rPre.items k) ∧
      (∀ x, rPre.usedRvns x → rPost.usedRvns x))
    :
    ∃ (mPost : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mPre mPost ∧ SimRelV2 hn k rPost mPost := by
  -- Unpack hCall into (ensures, frame, rvn-monotone).
  obtain ⟨hEnsures, hFrame, _hRvnMono⟩ := hCall
  -- Stutter helper: if `rPost.items k = rPre.items k` AND the per-key
  -- counter at `k` is preserved, `SimRelV2` transfers at mPre.
  have stutter : ∀ (_hItems : rPost.items k = rPre.items k)
                   (_hCtr : rPost.nextLeaseTokenAt k = rPre.nextLeaseTokenAt k),
      SimRelV2 hn k rPost mPre := by
    intro hItemsAtK hCtr
    have hHolder : rustHolderAtKey k rPost = rustHolderAtKey k rPre := by
      unfold rustHolderAtKey
      rw [hItemsAtK]
    refine ⟨hSim.network_clean, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hHolder]; exact hSim.holder_eq
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.token_eq sl hSl
    · rw [hHolder]; exact hSim.leaseActive_eq
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.nextToken_coherence sl hSl
    · rw [hCtr]; exact hSim.nextToken_counter
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.believesLeader_coherence sl hSl
  -- Case-split on the result.
  cases hr : result with
  | err =>
    rw [hr] at hEnsures
    refine ⟨mPre, Star.refl, ?_⟩
    refine stutter ?_ (hEnsures.2.1 k)
    rw [hEnsures.1]
  | leaseExpired =>
    rw [hr] at hEnsures
    refine ⟨mPre, Star.refl, ?_⟩
    refine stutter ?_ (hEnsures.2.2.1 k)
    rw [hEnsures.2.1]
  | ok =>
    rw [hr] at hEnsures
    obtain ⟨hKeyEq, hOwnerEq, hReleasedEq, hLockPreReleasedFalse, _hAcqAt,
            _hRvnFresh, _hRvnUsedPost, _hPreDom, hPreCAS, _hPostDom, hPostEntry,
            hLockPostTokenEq, hCtrPreserved⟩ := hEnsures
    -- E1 fix: the pre-state CAS witness now also exposes
    -- `sl.isReleased = false`. A direct consequence of the
    -- strengthened `update_if` CAS.
    obtain ⟨slPre, hPreEntry, hPreSlOwner, _hPreSlRvn, hSlReleasedFalse,
            hPreSlTokenEq⟩ := hPreCAS
    -- Sub-case on whether `(lockPre.stored).key = k` (focus) vs not.
    by_cases hKeyEqK : (lockPre.stored).key = k
    · -- Focus-key heartbeat. Fire the three-step Leslie sub-trace.
    -- Derive lockPost.stored.isReleased = false.
      have hLockPostReleasedFalse : (lockPost.stored).isReleased = false := by
        rw [hReleasedEq, hLockPreReleasedFalse]
      -- `rustHolderAtKey k rPre = some slPre`.
      have hRustPre : rustHolderAtKey k rPre = some slPre := by
        unfold rustHolderAtKey
        rw [hKeyEqK] at hPreEntry
        rw [hPreEntry]
        simp [hSlReleasedFalse]
      -- `rustHolderAtKey k rPost = some lockPost.stored`.
      have hPostEntryAtK : rPost.items k = some lockPost.stored := by
        have : (lockPost.stored).key = k := by rw [hKeyEq]; exact hKeyEqK
        rw [← this]
        exact hPostEntry
      have hRustPost : rustHolderAtKey k rPost = some lockPost.stored := by
        unfold rustHolderAtKey
        rw [hPostEntryAtK]
        simp [hLockPostReleasedFalse]
      -- Leslie principal + token — now grounded in `leaseToken`.
      let p : Fin n := ownerToFinN n hn (lockPre.stored).owner
      let token : Nat := (lockPre.stored).leaseToken
      -- slPre.owner = lockPre.stored.owner ⇒ ownerToFinN slPre.owner = p.
      have hSlPEq : ownerToFinN n hn slPre.owner = p := by
        simp [p, hPreSlOwner]
      -- slPre.leaseToken = lockPre.stored.leaseToken = token (from CAS witness).
      have hSlTokenEq : slPre.leaseToken = token := hPreSlTokenEq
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
      -- `mPre.believesLeader p = true` from `hSim.believesLeader_coherence`.
      have hBridgeBelieves : mPre.believesLeader p = true := by
        have := hSim.believesLeader_coherence slPre hRustPre
        rw [hSlPEq] at this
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
        · show mPre.believesLeader p = true
          exact hBridgeBelieves
        · show m1 = { mPre with network := mPre.network ++ [Msg.heartbeatReq p (mPre.myToken p)] }
          rw [hMyToken]
      have hStep2 : (msgLeaseSpec n).toSpec.next m1 m2 := by
        refine ⟨MsgLeaseAction.processHeartbeat p token, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · show Msg.heartbeatReq p token ∈ mPre.network ++ [Msg.heartbeatReq p token]
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          · exact hHolder
          · exact hLeaseActive
          · exact hNextTok
          · intro t hmem
            have : Msg.acquireResp p t ∈ mPre.network ++ [Msg.heartbeatReq p token] := hmem
            rw [hSim.network_clean, List.nil_append] at this
            simp at this
          · intro hmem
            have : Msg.heartbeatResp p token ∈ mPre.network ++ [Msg.heartbeatReq p token] := hmem
            rw [hSim.network_clean, List.nil_append] at this
            simp at this
        · rfl
      have hStep3 : (msgLeaseSpec n).toSpec.next m2 m3 := by
        refine ⟨MsgLeaseAction.recvHeartbeatResp p token, ?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · show Msg.heartbeatResp p token ∈
                m1.network.erase (Msg.heartbeatReq p token) ++
                  [Msg.heartbeatResp p token]
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          · exact hMyToken
        · rfl
      refine ⟨m3, Star.step hStep1 (Star.step hStep2 (Star.single hStep3)), ?_⟩
      -- Rebuild `SimRelV2` on (rPost, m3).
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- network_clean: m3.network = [].
        have hm1_net : m1.network = mPre.network ++ [Msg.heartbeatReq p token] := rfl
        have hm1_erase : m1.network.erase (Msg.heartbeatReq p token) = [] := by
          rw [hm1_net, hSim.network_clean, List.nil_append]
          simp
        show (m1.network.erase (Msg.heartbeatReq p token) ++
                [Msg.heartbeatResp p token]).erase (Msg.heartbeatResp p token) = []
        rw [hm1_erase, List.nil_append]
        simp
      · -- holder_eq.
        rw [hRustPost]
        show m3.lockHolder = some (ownerToFinN n hn (lockPost.stored).owner)
        show mPre.lockHolder = some (ownerToFinN n hn (lockPost.stored).owner)
        rw [hHolder]
        show some p = some (ownerToFinN n hn (lockPost.stored).owner)
        simp [p, hOwnerEq]
      · -- token_eq — uses leaseToken (Phase 3 D).
        intro sl hSl
        rw [hRustPost] at hSl
        cases hSl
        show m3.myToken (ownerToFinN n hn (lockPost.stored).owner)
             = (lockPost.stored).leaseToken
        show mPre.myToken (ownerToFinN n hn (lockPost.stored).owner)
             = (lockPost.stored).leaseToken
        have hOwnerMatch : ownerToFinN n hn (lockPost.stored).owner = p := by
          simp [p, hOwnerEq]
        rw [hOwnerMatch, hMyToken]
        show token = (lockPost.stored).leaseToken
        show (lockPre.stored).leaseToken = (lockPost.stored).leaseToken
        exact hLockPostTokenEq.symm
      · -- leaseActive_eq.
        rw [hRustPost]
        show m3.leaseActive = true
        exact hLeaseActive
      · -- nextToken_coherence — uses leaseToken (Phase 3 D).
        intro sl hSl
        rw [hRustPost] at hSl
        cases hSl
        show (lockPost.stored).leaseToken + 1 = m3.nextToken
        show (lockPost.stored).leaseToken + 1 = mPre.nextToken
        rw [hLockPostTokenEq]
        exact hNextTok
      · -- nextToken_counter: preserved by heartbeat (at every key, hence at k).
        show rPost.nextLeaseTokenAt k = mPre.nextToken
        rw [hCtrPreserved k]
        exact hSim.nextToken_counter
      · -- believesLeader_coherence: `processHeartbeat` / `recvHeartbeatResp`
        -- do not touch `believesLeader`, and `lockPost.owner = lockPre.owner`.
        intro sl hSl
        rw [hRustPost] at hSl
        cases hSl
        show m3.believesLeader (ownerToFinN n hn (lockPost.stored).owner) = true
        show mPre.believesLeader (ownerToFinN n hn (lockPost.stored).owner) = true
        have hOwnerMatch : ownerToFinN n hn (lockPost.stored).owner = p := by
          simp [p, hOwnerEq]
        rw [hOwnerMatch]
        exact hBridgeBelieves
    · -- Non-focus-key heartbeat ((lockPre.stored).key ≠ k). Storage
      -- entry at `k` is unchanged by the frame clause; counter at `k`
      -- is preserved (all counters are preserved in the Ok case).
      refine ⟨mPre, Star.refl, ?_⟩
      refine stutter ?_ (hCtrPreserved k)
      exact hFrame k (fun h => hKeyEqK h.symm)

/-! ## Obligation 3: `release_refines`

Plan §6, "Obligation 3": `release` (delete variant) →
`sendReleaseReq; processRelease; recvReleaseResp`. The non-local gate
`∀ t, heartbeatResp p t ∉ network` holds vacuously via
`SimRelV2.no_msg_in_network`. -/

theorem release_refines
    {n : Nat} (hn : n ≥ 1) (k : LockKey)
    (rPre rPost : RustState)
    (lock : LockItem)
    (opts : ReleaseOptions)
    (result : ReleaseResult)
    (mPre : MsgLeaseState n)
    (hSim : SimRelV2 hn k rPre mPre)
    -- Contract body + frame clause: hypothesis form available inside
    -- `RustStep.release`.
    --
    -- Multi-key lift (2026-04-19): `hKeyPrim` is gone; dispatch on
    -- `(lock.stored).key = k` (focus) vs not (stutter via frame).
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
      (∀ k, k ≠ (lock.stored).key → rPost.items k = rPre.items k) ∧
      (∀ k, rPost.nextLeaseTokenAt k = rPre.nextLeaseTokenAt k)) :
    ∃ (mPost : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mPre mPost ∧ SimRelV2 hn k rPost mPost := by
  -- Unpack the contract into the point-wise ensures, frame clause, counter.
  obtain ⟨hEnsures, hFrame, hCtrPreserved⟩ := hCall
  -- Stutter helper: if `rPost.items k = rPre.items k`, then
  -- `rustHolderAtKey k rPost = rustHolderAtKey k rPre`, and `SimRelV2`
  -- transfers from `rPre` to `rPost` at the unchanged abstract state.
  -- The counter at `k` is preserved by the contract.
  have stutter : ∀ (_h : rPost.items k = rPre.items k),
      SimRelV2 hn k rPost mPre := by
    intro hItemsAtK
    have hHolder : rustHolderAtKey k rPost = rustHolderAtKey k rPre := by
      unfold rustHolderAtKey
      rw [hItemsAtK]
    refine ⟨hSim.network_clean, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hHolder]; exact hSim.holder_eq
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.token_eq sl hSl
    · rw [hHolder]; exact hSim.leaseActive_eq
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.nextToken_coherence sl hSl
    · rw [hCtrPreserved k]; exact hSim.nextToken_counter
    · intro sl hSl; rw [hHolder] at hSl; exact hSim.believesLeader_coherence sl hSl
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
      obtain ⟨slPre, hPreEntry, _hOwnerEq, _hRvnEq⟩ := hPreCAS
      -- Sub-case on whether `(lock.stored).key = k` (focus) vs not (stutter).
      by_cases hKeyEqK : (lock.stored).key = k
      · -- Focus-key release. Derive `rustHolderAtKey k rPost = none`.
        have hRustPost : rustHolderAtKey k rPost = none := by
          unfold rustHolderAtKey
          by_cases hDel : opts.deleteOnRelease = true
          · simp only [hDel, if_true] at hPost
            rw [hKeyEqK] at hPost
            unfold StorageMap.dom at hPost
            cases hx : rPost.items k with
            | none => rfl
            | some sl =>
              exfalso; apply hPost; rw [hx]; rfl
          · simp only [hDel] at hPost
            rw [hKeyEqK] at hPost
            obtain ⟨_, slPost, hPostEntry, hPostReleased, _, _⟩ := hPost
            cases hx : rPost.items k with
            | none => rfl
            | some sl =>
              rw [hx] at hPostEntry
              have hslEq : sl = slPost := by injection hPostEntry
              subst hslEq
              simp [hPostReleased]
        -- Sub-case on whether pre-state's `k` entry is "active".
        by_cases hActive : slPre.isReleased = true
        · -- Pre-state entry already soft-released → `rustHolderAtKey k rPre = none`
          -- → `mPre.lockHolder = none`. Leslie stutters.
          refine ⟨mPre, Star.refl, ?_⟩
          have hRustPre : rustHolderAtKey k rPre = none := by
            unfold rustHolderAtKey
            rw [hKeyEqK] at hPreEntry
            rw [hPreEntry]
            simp [hActive]
          refine ⟨hSim.network_clean, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hRustPost]
            have := hSim.holder_eq; rw [hRustPre] at this; exact this
          · intro sl hSl; rw [hRustPost] at hSl; cases hSl
          · rw [hRustPost]
            have := hSim.leaseActive_eq; rw [hRustPre] at this; exact this
          · intro sl hSl; rw [hRustPost] at hSl; cases hSl
          · rw [hCtrPreserved k]; exact hSim.nextToken_counter
          · intro sl hSl; rw [hRustPost] at hSl; cases hSl
        · -- Pre-state entry is active (not released). Fire the three-step
          -- Leslie sub-trace.
          have hReleasedFalse : slPre.isReleased = false := by
            cases hxx : slPre.isReleased
            · rfl
            · exact absurd hxx hActive
          -- `rustHolderAtKey k rPre = some slPre`.
          have hRustPre : rustHolderAtKey k rPre = some slPre := by
            unfold rustHolderAtKey
            rw [hKeyEqK] at hPreEntry
            rw [hPreEntry]
            simp [hReleasedFalse]
          -- Leslie principal + token — uses `slPre.leaseToken`.
          let p : Fin n := ownerToFinN n hn slPre.owner
          let token : Nat := slPre.leaseToken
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
          have hStep1 : (msgLeaseSpec n).toSpec.next mPre m1 := by
            refine ⟨MsgLeaseAction.sendReleaseReq p, trivial, ?_⟩
            show m1 = { mPre with network := mPre.network ++ [Msg.releaseReq p (mPre.myToken p)] }
            rw [hMyToken]
          have hStep2 : (msgLeaseSpec n).toSpec.next m1 m2 := by
            refine ⟨MsgLeaseAction.processRelease p token, ?_, ?_⟩
            · refine ⟨?_, ?_, ?_, ?_⟩
              · show Msg.releaseReq p token ∈ mPre.network ++ [Msg.releaseReq p token]
                exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
              · exact hHolder
              · exact hLeaseActive
              · exact hNextTok
            · rfl
          have hStep3 : (msgLeaseSpec n).toSpec.next m2 m3 := by
            refine ⟨MsgLeaseAction.recvReleaseResp p token, ?_, ?_⟩
            · refine ⟨?_, ?_, ?_⟩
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
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · -- network_clean: m3.network = [].
            show m2.network.erase (Msg.releaseResp p token) = []
            have hm1 : m1.network = mPre.network ++ [Msg.releaseReq p token] := rfl
            have hm1_erase : m1.network.erase (Msg.releaseReq p token) = [] := by
              rw [hm1, hSim.network_clean, List.nil_append]
              simp
            show (m1.network.erase (Msg.releaseReq p token) ++
                    [Msg.releaseResp p token]).erase (Msg.releaseResp p token) = []
            rw [hm1_erase, List.nil_append]
            simp
          · rw [hRustPost]
          · intro sl hSl; rw [hRustPost] at hSl; cases hSl
          · rw [hRustPost]
          · intro sl hSl; rw [hRustPost] at hSl; cases hSl
          · -- nextToken_counter at k: preserved + processRelease doesn't bump nextToken.
            show rPost.nextLeaseTokenAt k = m3.nextToken
            show rPost.nextLeaseTokenAt k = mPre.nextToken
            rw [hCtrPreserved k]; exact hSim.nextToken_counter
          · -- believesLeader_coherence: `rustHolderAtKey k rPost = none`, vacuous.
            intro sl hSl; rw [hRustPost] at hSl; cases hSl
      · -- Non-focus-key release. The storage entry at `k` is unchanged
        -- by the frame clause; counter at `k` is preserved. Stutter.
        refine ⟨mPre, Star.refl, ?_⟩
        apply stutter
        exact hFrame k (fun h => hKeyEqK h.symm)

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
      -- Source mapping: `VerusTranslation.acquire_contract_via_F5F6`
      -- (post step-6-deep). Body matches the Verus-emitted ensures of
      -- `acquire_nonblock` translated through per-projection axioms.
      --
      -- Multi-key lift (2026-04-19): the `hKeyPrim` parameter is gone;
      -- acquires on any key are modelled. The target key is exposed via
      -- `opts.key` and the per-call refinement proof dispatches on
      -- `opts.key = k` (focus key) vs `opts.key ≠ k` (stutter on k).
      (hContract :
        (match r with
          | .err =>
              post.items = pre.items ∧
              (∀ k, post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k)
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
               ∃ sl, pre.items item.stored.key = some sl ∧ sl.isReleased = true) ∧
              -- Per-key ghost lease-token stamp + counter bump.
              item.stored.leaseToken = pre.nextLeaseTokenAt opts.key ∧
              post.nextLeaseTokenAt opts.key = pre.nextLeaseTokenAt opts.key + 1 ∧
              (∀ k, k ≠ opts.key → post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k)) ∧
        (∀ k, k ≠ opts.key → post.items k = pre.items k) ∧
        (∀ x, pre.usedRvns x → post.usedRvns x)) :
      RustStep pre post
  | heartbeat
      (pre post : RustState)
      (lockPre lockPost : LockItem)
      (now : Instant)
      (opts : Option (Option (List Nat)))
      (r : HeartbeatResult)
      -- Contract body sourced from
      -- `VerusTranslation.heartbeat_contract_via_F5F6` (post step-6-deep).
      (hContract :
        (match r with
          | .err =>
              post.items = pre.items ∧
              (∀ k, post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k) ∧
              lockPost = lockPre
          | .leaseExpired =>
              lockPre.isExpiredSpec now ∧
              post.items = pre.items ∧
              (∀ k, post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k) ∧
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
              -- Pre-state CAS witness incl. leaseToken (Phase 3 D) and
              -- isReleased (E1 fix, 2026-04-19 later session).
              (∃ sl, pre.items (lockPre.stored).key = some sl ∧
                     sl.owner = (lockPre.stored).owner ∧
                     sl.rvn = (lockPre.stored).rvn ∧
                     sl.isReleased = false ∧
                     sl.leaseToken = (lockPre.stored).leaseToken) ∧
              post.items.dom (lockPost.stored).key ∧
              post.items (lockPost.stored).key = some (lockPost.stored) ∧
              -- Lease-token preserved + per-key counters unchanged.
              (lockPost.stored).leaseToken = (lockPre.stored).leaseToken ∧
              (∀ k, post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k)) ∧
        (∀ k, k ≠ (lockPre.stored).key → post.items k = pre.items k) ∧
        (∀ x, pre.usedRvns x → post.usedRvns x)) :
      RustStep pre post
  | release
      (pre post : RustState)
      (lock : LockItem)
      (opts : ReleaseOptions)
      (r : ReleaseResult)
      -- Contract body sourced from
      -- `VerusTranslation.release_contract_via_F5F6` (post step-6-deep).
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
        (∀ k, k ≠ (lock.stored).key → post.items k = pre.items k) ∧
        -- Per-key counters preserved by release.
        (∀ k, post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k)) :
      RustStep pre post

/-! ## Cross-layer refinement invariants

Each `RustStep` constructor carries its own `hContract` (the Verus `ensures`
body). The per-call refinement theorem `heartbeat_refines` additionally
requires a (leaner) bridge hypothesis tying the Rust-side storage's
`isReleased` flag to the caller's local view of it, plus a `believesLeader`
coherence claim. These are refinement-layer invariants that the trace
induction maintains.

### Phase 3 D (2026-04-19) — soundness fix

The Phase 2 and Phase 3-earlier axiom sets each had two "bridge
invariant" axioms. Crucially, *jointly* they were inconsistent: see
`SoundnessCheck.lean` for a derivation of `False` from
`rvn_fresh_matches_nextToken` ∧ `heartbeat_bridge_inv` ∧
`SimRelV2.nextToken_coherence`.

Phase 3 D fixes this by grounding the fresh-RVN claim AND the heartbeat
RVN-preservation claim in a provable theorem — both now follow from
the Verus ghost lease-token counter. Specifically:

1. **Eliminated `rvn_fresh_matches_nextToken`.** The Verus-level ghost
   counter (see
   `ddb-lock-core-verify/src/storage.rs::VerifiedLockStorage::ghost_next_lease_token`)
   is reflected in Lean as `RustState.nextLeaseToken : Nat`. Acquire
   stamps the new row's `StoredLock.leaseToken` with the pre-counter
   and bumps the counter; combined with `SimRelV2.nextToken_counter :
   r.nextLeaseToken = m.nextToken`, `acquire_bridge_inv` becomes a
   provable theorem.

2. **Eliminated `heartbeat_bridge_inv`'s conjunct (1).** The heartbeat
   contract now guarantees `postLock.stored.leaseToken =
   preLock.stored.leaseToken`; the simulation relation's `token_eq`
   was reworked from `rvnToNat sl.rvn` to `sl.leaseToken`; the RVN
   preservation claim is now a provable theorem derived from the
   contract alone.

3. **Residual `heartbeat_bridge_inv` kept as a tighter axiom.**

   After the E1 fix (2026-04-19 later session), conjunct (2)
   "stored-row `isReleased` aligned with caller's view" is ALSO a
   provable theorem — the Verus-side `update_if` CAS was
   strengthened to include `is_released=false`, and the heartbeat
   contract's pre-state CAS witness now carries that conjunct. So
   only one refinement-layer invariant remains:

    - (3) Principal believes itself leader. Corollary of Leslie's
      `MsgNetInv.holder_believes` plus `SimRelV2.network_clean`, but
      `MsgNetInv` isn't carried in `SimRelV2`; threaded as an axiom.
      Fix-2 plan: add `believesLeader_coherence` as a new
      `SimRelV2` field and prove it by induction.

### Axiom-count accounting

* Before D: `rvn_fresh_matches_nextToken` + `heartbeat_bridge_inv`
  (with 3 conjuncts) = **2 axioms**, jointly inconsistent.
* After D: `heartbeat_bridge_inv_residual` (with 2 conjuncts) =
  **1 axiom**, consistent.
* After E1 fix (this session): `heartbeat_bridge_inv_residual` (with
  1 conjunct — `believesLeader`) = **1 axiom** still, but leaner.
  The `isReleased`-alignment conjunct was absorbed into the
  strengthened heartbeat contract. -/

/-- Bridge invariant consumed by `acquire_refines` when the acquire
    targets the focus key `k`: the fresh item's `leaseToken` equals
    `mPre.nextToken`.

    **Phase 3 D (2026-04-19) — a theorem derived from contract +
    `SimRelV2.nextToken_counter`, no axioms involved.**

    **Multi-key lift (2026-04-19)**: requires the sub-hypothesis
    `opts.key = k`; without it the contract-side `rPre.nextLeaseTokenAt
    opts.key` doesn't reduce to `rPre.nextLeaseTokenAt k` and the
    simulation's `nextToken_counter` (which speaks about key `k`)
    doesn't fire. Used only in `acquire_refines`' focus-key branch,
    where this equation is available. -/
theorem acquire_bridge_inv
    {n : Nat} (hn : n ≥ 1) (k : LockKey)
    (rPre rPost : RustState) (owner : OwnerName) (now : Instant)
    (opts : AcquireOptions) (result : AcquireResult)
    (mPre : MsgLeaseState n)
    (hSim : SimRelV2 hn k rPre mPre)
    (hKeyEq : opts.key = k)
    (hContract :
      (match result with
        | .err =>
            rPost.items = rPre.items ∧
            (∀ k, rPost.nextLeaseTokenAt k = rPre.nextLeaseTokenAt k)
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
             ∃ sl, rPre.items item.stored.key = some sl ∧ sl.isReleased = true) ∧
            item.stored.leaseToken = rPre.nextLeaseTokenAt opts.key ∧
            rPost.nextLeaseTokenAt opts.key = rPre.nextLeaseTokenAt opts.key + 1 ∧
            (∀ k, k ≠ opts.key → rPost.nextLeaseTokenAt k = rPre.nextLeaseTokenAt k)) ∧
      (∀ k, k ≠ opts.key → rPost.items k = rPre.items k) ∧
      (∀ x, rPre.usedRvns x → rPost.usedRvns x)) :
    ∀ item, result = AcquireResult.ok item →
      item.stored.leaseToken = mPre.nextToken := by
  intro item hEq
  obtain ⟨hEnsures, _hFrame, _hRvnMono⟩ := hContract
  rw [hEq] at hEnsures
  obtain ⟨_hDom, _hPostEntry, _hKeyOpts, _hOwner, _hReleasedFalse, _hAcqAt,
          _hRvnFresh, _hRvnUsedPost, _hPreState, hStamp, _hCtrBump, _hCtrFrame⟩ := hEnsures
  rw [hStamp, hKeyEq]
  exact hSim.nextToken_counter

/-! ### `heartbeat_bridge_inv_residual` — ELIMINATED

The Phase-2 and Phase-3 `heartbeat_bridge_inv_residual` axiom no
longer exists. Its three historic conjuncts are now all
theorems-from-contract / theorems-from-SimRel:

* **(1)** `rvnToNat postRvn = rvnToNat preRvn` — provable from the
  Phase 3 D heartbeat contract (`(lockPost.stored).leaseToken =
  (lockPre.stored).leaseToken`) + `SimRelV2.token_eq`'s switch to
  `leaseToken`.
* **(2)** storage-row `isReleased` aligned with caller's view —
  provable from the E1-fixed heartbeat contract: the strengthened
  `update_if` CAS pins the pre-state row's `is_released = false`
  and the contract's pre-state CAS witness now carries that
  conjunct directly.
* **(3)** principal believes itself the leader — provable from
  `SimRelV2.believesLeader_coherence` (Fix 2, 2026-04-19 later
  session), a new SimRelV2 field whose preservation is discharged
  at each of the three per-call obligations + the initial state.

With all three conjuncts grounded, the residual axiom was deleted
wholesale (see commit history). `ddb_lock_rs_writes_serialized`
depends on one fewer axiom. -/

/-! ## Top theorem: trace induction

Proves that every Rust trace admits a matching Leslie trace. Proof by
induction on `Star RustStep`; each step invokes one of the three per-call
obligations (with the bridge invariants supplied by the axioms above) and
concatenates via `Star.trans`. -/

theorem ddb_lock_rs_refines_msg_lease_lock
    {n : Nat} (hn : n ≥ 1) (k : LockKey)
    (rInit rFinal : RustState) (mInit : MsgLeaseState n)
    (hSim : SimRelV2 hn k rInit mInit)
    (hTrace : Star RustStep rInit rFinal) :
    ∃ (mFinal : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mInit mFinal ∧ SimRelV2 hn k rFinal mFinal := by
  induction hTrace generalizing mInit with
  | refl =>
    -- Zero-step trace: Leslie stutters.
    exact ⟨mInit, Star.refl, hSim⟩
  | step hStep _hRest ih =>
    rename_i rA rB rC
    -- hStep : RustStep rA rB
    -- hRest : Star RustStep rB rC
    cases hStep with
    | acquire owner now opts r hContract =>
      -- Fire `acquire_refines` on rA → rB at focus key `k`. Internal
      -- case split on `opts.key = k` (focus) vs not (stutter).
      obtain ⟨m', hStar_pre, hSim'⟩ :=
        acquire_refines hn k rA rB owner now opts r mInit hSim hContract
      obtain ⟨mFinal, hStar_tail, hSimFinal⟩ := ih m' hSim'
      exact ⟨mFinal, Star.trans hStar_pre hStar_tail, hSimFinal⟩
    | heartbeat lockPre lockPost now opts r hContract =>
      obtain ⟨m', hStar_pre, hSim'⟩ :=
        heartbeat_refines hn k rA rB lockPre lockPost now opts r mInit hSim hContract
      obtain ⟨mFinal, hStar_tail, hSimFinal⟩ := ih m' hSim'
      exact ⟨mFinal, Star.trans hStar_pre hStar_tail, hSimFinal⟩
    | release lock opts r hContract =>
      obtain ⟨m', hStar_pre, hSim'⟩ :=
        release_refines hn k rA rB lock opts r mInit hSim hContract
      obtain ⟨mFinal, hStar_tail, hSimFinal⟩ := ih m' hSim'
      exact ⟨mFinal, Star.trans hStar_pre hStar_tail, hSimFinal⟩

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

/-! ### Exec construction from a `Star` path

Any `Star next m m'` starting from an init state can be packaged into a
full `exec` satisfying `(msgLeaseSpec n).toSpec.safety`. This lets us
invoke `msg_writes_serialized` on an arbitrary reachable state.

Since `Star` is `Prop`-valued (can't eliminate to `Type`), we work
through classical existence: the Star witness is first converted into an
existential claim that a suitable `(exec, L)` pair exists, then extracted
via `Classical.choice`.

The infinite-padding trick uses `sendAcquireReq ⟨0, hn⟩`, which has
gate `True`, so it's always fireable once `n ≥ 1`. -/

/-- Pad a state with `k` extra `sendAcquireReq 0` steps appended to the
    network. Used to extend a finite path into a full infinite exec. -/
private def padState {n : Nat} (hn : n ≥ 1) (m : MsgLeaseState n) :
    Nat → MsgLeaseState n
  | 0 => m
  | k + 1 =>
    let prev := padState hn m k
    { prev with network := prev.network ++ [Msg.acquireReq ⟨0, hn⟩] }

/-- Each pad-step is a valid `sendAcquireReq 0` transition. -/
private theorem padState_next {n : Nat} (hn : n ≥ 1) (m : MsgLeaseState n) (k : Nat) :
    (msgLeaseSpec n).toSpec.next (padState hn m k) (padState hn m (k + 1)) := by
  refine ⟨MsgLeaseAction.sendAcquireReq ⟨0, hn⟩, trivial, ?_⟩
  rfl

/-- Given a `Star` witness, produce an `exec` that passes through both
    endpoints and satisfies the spec's safety formula (assuming the start
    is an init state). The existence statement uses `Classical.choice`
    internally via existential elimination.

    Proof by induction on the `Star`. -/
private theorem star_gives_exec {n : Nat} (hn : n ≥ 1)
    {a b : MsgLeaseState n} (h : Star (msgLeaseSpec n).toSpec.next a b) :
    ∃ (e : exec (MsgLeaseState n)) (L : Nat),
      e 0 = a ∧ e L = b ∧ ∀ k, (msgLeaseSpec n).toSpec.next (e k) (e (k+1)) := by
  induction h with
  | refl =>
    -- Zero-step case: the exec is the constant padding from `a`.
    refine ⟨padState hn _, 0, rfl, rfl, ?_⟩
    intro k
    exact padState_next hn _ k
  | step hab _rest ih =>
    rename_i a0 b0 b1
    -- hab : next a0 b0; ih gives exec from b0 to b1.
    obtain ⟨e0, L0, hE00, hE0L, hE0next⟩ := ih
    -- Build the new exec: e 0 = a0, e (k+1) = e0 k.
    refine ⟨fun k => match k with
                      | 0 => a0
                      | k+1 => e0 k,
            L0 + 1, rfl, ?_, ?_⟩
    · -- e (L0+1) = e0 L0 = b1.
      show e0 L0 = b1
      exact hE0L
    · intro k
      cases k with
      | zero =>
        -- e 0 = a0, e 1 = e0 0 = b0; next a0 b0 = hab.
        show (msgLeaseSpec n).toSpec.next a0 (e0 0)
        rw [hE00]
        exact hab
      | succ k =>
        -- e (k+2) = e0 (k+1); e (k+1) = e0 k; from hE0next k.
        exact hE0next k

/-- The exec produced by `star_gives_exec` satisfies `safety` when the
    Star starts at an init state. -/
private theorem star_gives_safety_exec {n : Nat} (hn : n ≥ 1)
    {a b : MsgLeaseState n} (h : Star (msgLeaseSpec n).toSpec.next a b)
    (hInit : (msgLeaseSpec n).init a) :
    ∃ (e : exec (MsgLeaseState n)) (L : Nat),
      e 0 = a ∧ e L = b ∧ e.satisfies (msgLeaseSpec n).toSpec.safety := by
  obtain ⟨e, L, hE0, hEL, hEnext⟩ := star_gives_exec hn h
  refine ⟨e, L, hE0, hEL, ?_, ?_⟩
  · -- init
    show (msgLeaseSpec n).init (e 0)
    rw [hE0]
    exact hInit
  · -- □⟨next⟩
    intro k
    simp [TLA.action_pred, TLA.exec.drop]
    exact hEnext k

/-- Per-key safety transfer: for every lock key `k`, any Rust trace
    from `rInit` to `rFinal` that starts at a simulation-related
    Leslie init state ends at a reachable Leslie state whose journal
    is sorted.

    Multi-key lift (2026-04-19): parameterised by `k`. The top
    theorem for the Rust side is now
    `∀ k : LockKey, ddb_lock_rs_writes_serialized_at k`. -/
theorem ddb_lock_rs_writes_serialized_at
    {n : Nat} (hn : n ≥ 1) (k : LockKey)
    (rInit rFinal : RustState) (mInit : MsgLeaseState n)
    (hInit : (msgLeaseSpec n).init mInit)
    (hSim : SimRelV2 hn k rInit mInit)
    (hTrace : Star RustStep rInit rFinal) :
    ∃ (mFinal : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mInit mFinal ∧
      SimRelV2 hn k rFinal mFinal ∧
      LeaseLock.Sorted (fun e₁ e₂ => LeaseLock.entry_lt e₁ e₂) mFinal.journal := by
  -- Step 1: apply the trace-refinement theorem to obtain the Leslie trace.
  obtain ⟨mFinal, hStar, hSimFinal⟩ :=
    ddb_lock_rs_refines_msg_lease_lock hn k rInit rFinal mInit hSim hTrace
  refine ⟨mFinal, hStar, hSimFinal, ?_⟩
  -- Step 2: package the Star into an exec satisfying safety.
  obtain ⟨e, L, _hE0, hEL, hSafety⟩ := star_gives_safety_exec hn hStar hInit
  -- Step 3: invoke `msg_writes_serialized` at position `L`.
  have hAlways := MsgLeaseLock.msg_writes_serialized (n := n) e hSafety
  have hAtL := hAlways L
  simp [TLA.state_pred, TLA.exec.drop] at hAtL
  rw [← hEL]
  exact hAtL

end Refinement
end DdbLockBridge
