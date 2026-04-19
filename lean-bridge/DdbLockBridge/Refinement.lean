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

/-- Statement of the acquire refinement obligation. -/
theorem acquire_refines
    {n : Nat} (hn : n ≥ 1)
    (rPre rPost : RustState) (owner : OwnerName) (now : Instant)
    (opts : AcquireOptions) (result : AcquireResult)
    (mPre : MsgLeaseState n)
    (_hSim : SimRelV2 hn rPre mPre)
    (_hCall : True) :  -- placeholder for `acquire_contract pre post owner now opts result`
    ∃ (mPost : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mPre mPost ∧ SimRelV2 hn rPost mPost := by
  -- TODO(Phase 2 continuation):
  --   case-split on `result`:
  --   * `.err` — `rPost = rPre` from `acquire_contract`'s err branch;
  --     return `mPost = mPre` and use `Star.refl` + reuse `hSim`.
  --   * `.ok item` — fire the three Leslie actions
  --     `sendAcquireReq (ownerToFinN n hn owner)`,
  --     `processAcquire (ownerToFinN n hn owner)`,
  --     `recvAcquireResp (ownerToFinN n hn owner) (rvnToNat item.stored.rvn)`
  --     as three `Star.step`s, and rebuild `SimRelV2` on the resulting state.
  --     The `processAcquire` gate needs either `lockHolder = none` (Case 1:
  --     `put_if_absent_ok`) or `leaseActive = false` (Case 2: stealing a
  --     stale/released row), both of which are witnessed by the Rust
  --     contract's pre-state observation `storage.get(&opts.key)`.
  --
  -- This proof is Phase 2 continuation work — bridge-plan.md §6
  -- Obligation 1. Not in Phase 2 *skeleton* scope.
  sorry

/-! ## Obligation 2: `heartbeat_refines`

Plan §6, "Obligation 2": `heartbeat` success corresponds to
`sendHeartbeatReq; processHeartbeat; recvHeartbeatResp`. The
`processHeartbeat` non-local gates (MsgLeaseLock.lean:284-285) are
vacuously satisfied via `SimRelV2.no_msg_in_network`. -/

theorem heartbeat_refines
    {n : Nat} (hn : n ≥ 1)
    (rPre rPost : RustState)
    (lockPre lockPost : LockItem)
    (now : Instant)
    (optsNewData : Option (Option (List Nat)))
    (result : HeartbeatResult)
    (mPre : MsgLeaseState n)
    (_hSim : SimRelV2 hn rPre mPre)
    (_hCall : True) :  -- placeholder for `heartbeat_contract`
    ∃ (mPost : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mPre mPost ∧ SimRelV2 hn rPost mPost := by
  -- TODO(Phase 2 continuation):
  --   case-split on `result`:
  --   * `.err` / `.leaseExpired` — storage unchanged, `lockPost = lockPre`;
  --     `mPost = mPre` and `Star.refl`.
  --   * `.ok` — fire:
  --       .sendHeartbeatReq p
  --       .processHeartbeat p (rvnToNat lockPre.stored.rvn)
  --       .recvHeartbeatResp p (rvnToNat lockPre.stored.rvn)
  --     where `p = ownerToFinN n hn (lockPre.stored).owner`.
  --     The `processHeartbeat` gate reduces to:
  --       * `heartbeatReq p token ∈ network` — provided by sendHeartbeatReq step.
  --       * `lockHolder = some p ∧ leaseActive = true` — from `SimRelV2.holder_eq`
  --         and `leaseActive_eq` using the contract's pre-state witness
  --         (`preStorage.items.dom (preLock.stored).key`).
  --       * `token + 1 = nextToken` — needs strengthening of `SimRelV2` with
  --         a `nextToken` invariant; Phase 2 continuation.
  --       * `∀ t, acquireResp p t ∉ network` and
  --         `heartbeatResp p token ∉ network` — vacuous via
  --         `SimRelV2.no_msg_in_network`.
  --     Note: §6 says the heartbeat leaves highToken/highSeq/journal alone,
  --     so `SimRelV2` is preserved.
  sorry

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
    (_hSim : SimRelV2 hn rPre mPre)
    (_hCall : True) :  -- placeholder for `release_contract`
    ∃ (mPost : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mPre mPost ∧ SimRelV2 hn rPost mPost := by
  -- TODO(Phase 2 continuation):
  --   case-split on `result`:
  --   * `.err` or `.ok false` — storage unchanged; stutter.
  --   * `.ok true` with `delete_on_release = true` — fire:
  --       .sendReleaseReq p
  --       .processRelease p (rvnToNat lock.stored.rvn)
  --       .recvReleaseResp p (rvnToNat lock.stored.rvn)
  --     where p = ownerToFinN n hn lock.stored.owner.
  --     `processRelease` gate needs `lockHolder = some p ∧ leaseActive = true
  --     ∧ token + 1 = nextToken`, from the sim-relation and a nextToken inv.
  --     `recvReleaseResp` gate needs `releaseResp p token ∈ network`
  --     (provided by processRelease step), `myToken p = token` (from
  --     `token_eq`), and `∀ t, heartbeatResp p t ∉ network` (vacuous).
  --   * `.ok true` with `delete_on_release = false` — soft-release. The
  --     Rust post-state has `items[k] = some { is_released := true, … }`.
  --     By the definition of `rustHolder`, this is the same as "no holder"
  --     on the Leslie side, so the same `sendReleaseReq; processRelease;
  --     recvReleaseResp` sub-trace works.
  sorry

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
    with its contract. -/
inductive RustStep : RustState → RustState → Prop where
  | acquire
      (pre post : RustState) (owner : OwnerName) (now : Instant)
      (opts : AcquireOptions) (r : AcquireResult)
      (_ : True /- `acquire_contract pre post owner now opts r` -/) :
      RustStep pre post
  | heartbeat
      (pre post : RustState)
      (lockPre lockPost : LockItem)
      (now : Instant)
      (opts : Option (Option (List Nat)))
      (r : HeartbeatResult)
      (_ : True /- `heartbeat_contract pre post lockPre lockPost now opts r` -/) :
      RustStep pre post
  | release
      (pre post : RustState)
      (lock : LockItem)
      (opts : ReleaseOptions)
      (r : ReleaseResult)
      (_ : True /- `release_contract pre post lock opts r` -/) :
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
