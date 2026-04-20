import Leslie.Examples.MsgLeaseLock
import DdbLockBridge.VerusContracts

/-!
# Simulation relation `SimRel_v2 : LockKey → RustState → MsgLeaseState n → Prop`

Implements `docs/bridge-plan.md` §6, with the multi-key lift of
2026-04-19. This relation encodes how a Rust-side concrete state
(verified by the contracts in `VerusContracts.lean`) maps onto the
abstract Leslie `MsgLeaseState n` — once per `LockKey`.

## Key decisions (tracked back to §6 and the task's "Hard parts")

1. **Per-key refinement (multi-key lift, 2026-04-19).** The Rust
   storage is a map over many keys; the Leslie model has one
   `lockHolder` at a time. We parameterise the relation by a
   `k : LockKey`: for each key, the storage entry at `k` corresponds
   to a Leslie state image for that key. Operations on other keys
   leave the entry at `k` unchanged (frame clauses on the contracts)
   and the matching Leslie state stutters.

   The old single-key scope used an `axiom primaryKey : LockKey`.
   That axiom has been eliminated in favour of per-key
   quantification: the top theorem is now
   `∀ k, ddb_lock_rs_writes_serialized_at k`.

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
   entry at `k` with the Leslie `lockHolder` + `myToken`:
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

/-! ## Per-key holder coherence

Extract the Leslie-side "holder" view of the Rust storage at an
arbitrary key `k`. The multi-key lift (2026-04-19) replaced the
single-key `rustHolder` (which hard-coded `primaryKey`) with this
per-key variant. -/

noncomputable def rustHolderAtKey (k : LockKey) (r : RustState) : Option StoredLock :=
  match r.items k with
  | none => none
  | some sl => if sl.isReleased = true then none else some sl

/-! ## `SimRel_v2`

The main relation, parameterised by a key `k : LockKey`. Fields follow
§6 of the plan, now scoped to the storage entry at `k` and the counter
at `k`.
-/

structure SimRelV2 {n : Nat} (hn : n ≥ 1) (k : LockKey)
    (r : RustState) (m : MsgLeaseState n) : Prop where
  /-- The Rust model carries no message queue. Leslie's `network` is empty. -/
  network_clean : m.network = []

  /-- Holder correspondence. Tied to `rustHolderAtKey k` defined above. -/
  holder_eq :
    match rustHolderAtKey k r with
    | none => m.lockHolder = none
    | some sl => m.lockHolder = some (ownerToFinN n hn sl.owner)

  /-- Token correspondence: if an active lock is held at `k`, its Leslie
      token is the holder's ghost `leaseToken` stamp. -/
  token_eq :
    ∀ sl, rustHolderAtKey k r = some sl →
          m.myToken (ownerToFinN n hn sl.owner) = sl.leaseToken

  /-- `leaseActive` corresponds to "Rust storage has a non-released
      entry at `k`". -/
  leaseActive_eq :
    m.leaseActive = (match rustHolderAtKey k r with | none => false | some _ => true)

  /-- `nextToken` coherence: if the key-`k` entry has an active holder,
      the Leslie `nextToken` is one past the holder's ghost `leaseToken`
      stamp. -/
  nextToken_coherence :
    ∀ sl, rustHolderAtKey k r = some sl →
          sl.leaseToken + 1 = m.nextToken

  /-- `nextToken`-to-counter coherence (multi-key lift, 2026-04-19):
      the per-key Leslie abstract `nextToken` equals the per-key Rust
      ghost counter `r.nextLeaseTokenAt k`. -/
  nextToken_counter :
    r.nextLeaseTokenAt k = m.nextToken

  /-- `believesLeader` coherence. Whenever the Rust storage exposes an
      active holder at `k`, Leslie's `believesLeader` flag for that
      principal is `true`. -/
  believesLeader_coherence :
    ∀ sl, rustHolderAtKey k r = some sl →
          m.believesLeader (ownerToFinN n hn sl.owner) = true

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
    {n : Nat} {hn : n ≥ 1} {k : LockKey} {r : RustState} {m : MsgLeaseState n}
    (h : SimRelV2 hn k r m) (msg : Msg n) :
    msg ∉ m.network := by
  simp [h.network_clean]

end SimRel
end DdbLockBridge
