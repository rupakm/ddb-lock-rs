import Leslie.Examples.MsgLeaseLock
import DdbLockBridge.VerusContracts

/-!
# Simulation relation `SimRel_v2 : RustState → MsgLeaseState n → Prop`

Implements `docs/bridge-plan.md` §6. This relation encodes how a Rust-side
concrete state (verified by the contracts in `VerusContracts.lean`) maps
onto the abstract Leslie `MsgLeaseState n`.

## Key decisions (tracked back to §6 and the task's "Hard parts")

1. **Fixed `LockKey`.** The Rust storage is a map over many keys; the
   Leslie model has one `lockHolder` at a time. We scope the refinement
   to **a single distinguished key `primaryKey`**: that key's storage
   entry is what the Leslie state models. Multi-key refinement is a
   strict generalization left for future work (commented below).

2. **`network = []`.** §6 makes this explicit. The Rust model has no
   message queue; Leslie does. By fixing `SimRel_v2.network_clean = []`
   we make the non-local gates in `processHeartbeat` and
   `recvReleaseResp` (see MsgLeaseLock.lean:284-285 and 259-262)
   **vacuously true**, which is what lets the refinement step fire the
   Leslie sub-traces.

3. **Per-principal ghost.** A Rust call by owner `O` corresponds to a
   Leslie sub-trace fired by principal `ownerToFin O`. We thread that
   principal identity through `RustState.currentPrincipal`
   (see `VerusContracts.lean`) and use it in the refinement proofs
   (`lean-bridge/DdbLockBridge/Refinement.lean`).

4. **Holder / token coherence.** The simulation equates the Rust storage
   entry at `primaryKey` with the Leslie `lockHolder` + `myToken`:
     * no Rust entry ⇒ `lockHolder = none`,
     * Rust entry `sl` with `is_released = false` ⇒
       `lockHolder = some (ownerToFin sl.owner)` and
       `myToken (ownerToFin sl.owner) = rvnToNat sl.rvn`,
     * Rust entry with `is_released = true` ⇒ treated as "no holder"
       on the Leslie side (the lock is available for a fresh acquire).
-/

namespace DdbLockBridge
namespace SimRel

open DdbLockBridge.VerusContracts
open MsgLeaseLock

/-! ## Conversions

`ownerToFin` and `rvnToNat` are axiomatized in `VerusContracts.lean`.
For the simulation we need their Leslie-side targets. `n` below is the
principal-count parameter of `MsgLeaseState n`.

* `ownerToFinN : OwnerName → Fin n` — lifts the contract-level
  `ownerToFin (n-1)` into a `Fin n`. (The contract statement uses
  `n+1` to avoid empty-type pitfalls; here we postulate that `n ≥ 1`
  and recast.)

* `rvnToNat : Rvn → Nat` — token identity. Injectivity comes from
  `rvnToNat_injective` in `VerusContracts.lean`.
-/

/-- Recast `ownerToFin` into the Leslie-side `Fin n`. Requires `n ≥ 1`.
    This is an axiom rather than a definition because `ownerToFin` is
    opaque; a concrete lowering happens in Phase 3. -/
axiom ownerToFinN : (n : Nat) → n ≥ 1 → OwnerName → Fin n

/-! ## Primary key

A single distinguished `LockKey` in scope of this refinement. Real
`ddb-lock-core` stores many keys; the Leslie abstract model is per-key.
Multi-key refinement reduces to a family of single-key simulations;
that generalization is not in Phase 2 scope. -/

axiom primaryKey : LockKey

/-! ## Holder coherence

Extract the Leslie-side "holder" view of the Rust storage at `primaryKey`.
-/

noncomputable def rustHolder (r : RustState) : Option StoredLock :=
  match r.items primaryKey with
  | none => none
  | some sl => if sl.isReleased = true then none else some sl

/-! ## `SimRel_v2`

The main relation. Fields follow §6 of the plan.
-/

structure SimRelV2 {n : Nat} (hn : n ≥ 1) (r : RustState) (m : MsgLeaseState n) : Prop where
  /-- The Rust model carries no message queue. Leslie's `network` is empty. -/
  network_clean : m.network = []

  /-- Holder correspondence. Tied to `rustHolder` defined above. -/
  holder_eq :
    match rustHolder r with
    | none => m.lockHolder = none
    | some sl => m.lockHolder = some (ownerToFinN n hn sl.owner)

  /-- Token correspondence: if an active lock is held, its Leslie token
      is the `Nat` image of the Rust `rvn`. -/
  token_eq :
    ∀ sl, rustHolder r = some sl →
          m.myToken (ownerToFinN n hn sl.owner) = rvnToNat sl.rvn

  /-- `leaseActive` corresponds to "Rust storage has a non-released
      entry at `primaryKey`". -/
  leaseActive_eq :
    m.leaseActive = (match rustHolder r with | none => false | some _ => true)

  /-- `nextToken` coherence: if the primary key has an active holder, the
      Leslie `nextToken` is one past the holder's Rust-rvn-token, i.e.
      `rvnToNat sl.rvn + 1 = m.nextToken`. This is the invariant that
      `processRelease` / `processHeartbeat` gates require (`token + 1 =
      s.nextToken`).

      Stretch goal from `docs/bridge-plan.md` §12 D3: the strict
      preservation of this invariant across the three Leslie sub-traces
      we fire (and across the `expireLease` stutter) falls out from the
      Leslie step semantics — none of `sendReleaseReq`, `processRelease`,
      `recvReleaseResp`, `sendHeartbeatReq`, `processHeartbeat`,
      `recvHeartbeatResp`, `sendAcquireReq`, `recvAcquireResp` touch
      `nextToken` except `processAcquire` (which bumps it and creates a
      fresh holder simultaneously, preserving the relation).

      The Rust-side counterpart — ensuring that every successful
      `acquire_nonblock` result's `rvnToNat item.stored.rvn + 1` matches
      the post-state's abstract `nextToken` — is the content of
      `acquire_refines`' `.ok` branch, which must rebuild this field of
      `SimRelV2` after firing its three-step Leslie sub-trace. -/
  nextToken_coherence :
    ∀ sl, rustHolder r = some sl →
          rvnToNat sl.rvn + 1 = m.nextToken

/-! ## Discharged non-local gates — note

§6: "The `processHeartbeat` non-local gates (documented in the
`MsgLeaseLock` header) are satisfied vacuously because Rust's
sim-relation has `network = []`: no stale acquireResp or heartbeatResp
can be present."

The gates in question are:

* `processHeartbeat p token` gate, MsgLeaseLock.lean:279-285 —
    `(∀ t, Msg.acquireResp p t ∉ s.network) ∧
     Msg.heartbeatResp p token ∉ s.network`

* `recvReleaseResp p token` gate, MsgLeaseLock.lean:259-262 —
    `∀ t, Msg.heartbeatResp p t ∉ s.network`

Both are trivially discharged when `s.network = []`.

The refinement proofs in `Refinement.lean` use this via
`SimRelV2.network_clean` combined with `List.not_mem_nil`. -/

/-- Corollary: under `SimRelV2`, no message of any variant is in the
    Leslie network. Useful for discharging the non-local gates. -/
theorem SimRelV2.no_msg_in_network
    {n : Nat} {hn : n ≥ 1} {r : RustState} {m : MsgLeaseState n}
    (h : SimRelV2 hn r m) (msg : Msg n) :
    msg ∉ m.network := by
  simp [h.network_clean]

end SimRel
end DdbLockBridge
