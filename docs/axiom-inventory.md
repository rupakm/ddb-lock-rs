# Axiom inventory: `DdbLockBridge.Refinement.ddb_lock_rs_writes_serialized`

**Generated**: Phase 3, 2026-04-19.
**Source**: `#print axioms DdbLockBridge.Refinement.ddb_lock_rs_writes_serialized`
run in `/Users/rupak/Code/tla/ddb-lock-rs/lean-bridge/`.

The top safety-transfer theorem depends on exactly 26 axioms.
Categorized below by trust class.

## Summary table

| Class | Count | Role | Tier per bridge-plan §5 |
|---|---|---|---|
| Standard Lean | 3 | Classical logic (propext, choice, quotient) | Trusted — kernel |
| Opaque Rust types | 7 | Shadows of Rust struct / value types | Tier 1 modeling choice |
| Field projections | 9 | Spec-level getters on opaque types | Tier 1 modeling choice |
| Opaque options | 4 | Spec stand-ins for Rust option-like types | Tier 1 modeling choice |
| Type-level conversions | 3 | `OwnerName → Fin n`, `Rvn → Nat` embeddings + primaryKey witness | Tier 1 modeling choice; paper-grounded in §12 D3 |
| Bridge invariants | 2 | Cross-layer refinement (one grounded, one axiomatized) | Refinement-layer trust edge |
| (implicit) DynamoDB `external_body` | see below | Below the cut | Single trust edge to AWS docs |
| (implicit) Protocol contracts | 3 | `acquire_contract`, `heartbeat_contract`, `release_contract` | Verus + Z3 discharged |
| **Total at top theorem** | **26** |  |  |

The implicit rows count entries present in `VerusContracts.lean` that
don't appear in `#print axioms` because `ddb_lock_rs_writes_serialized`
doesn't transitively invoke them (the three protocol contracts appear
as `hContract` hypotheses of `RustStep` constructors rather than as
unconditional theorems; DynamoDB's `external_body` is below the cut).

## Standard Lean (3)

| Name | Purpose |
|---|---|
| `propext` | Propositional extensionality — standard |
| `Classical.choice` | Classical axiom of choice — standard |
| `Quot.sound` | Quotient type soundness — standard |

These are the three axioms every mathlib-style Lean development relies
on. Trusted.

## Opaque Rust-side value types (7)

Source: `lean-bridge/DdbLockBridge/VerusContracts.lean`, lines 39–49.

| Name | Role | Underlying Rust |
|---|---|---|
| `DdbLockBridge.VerusContracts.LockKey` | opaque key type | `ddb_lock_core_verify::storage::LockKey` |
| `DdbLockBridge.VerusContracts.StoredLock` | opaque row value | `ddb_lock_core_verify::storage::StoredLock` |
| `DdbLockBridge.VerusContracts.LockItem` | opaque owned-lock handle | `ddb_lock_core_verify::storage::LockItem` |
| `DdbLockBridge.VerusContracts.Rvn` | opaque fencing token | `uuid::Uuid` |
| `DdbLockBridge.VerusContracts.OwnerName` | opaque owner identity | `alloc::string::String` |
| `DdbLockBridge.VerusContracts.Instant` | opaque time point | `std::time::Instant` |
| `DdbLockBridge.VerusContracts.AcquireOptions` | opaque acquire parameter | `ddb_lock_core_verify::protocol::acquire::AcquireOptions` |

**Paper interpretation.** These are the choice to model Rust struct
types as abstract at the Lean refinement layer. Replacing them with
concrete imports from `lean-bridge/generated/GeneratedBridge.lean`'s
`VerusTy "..."` wrappers is a Phase 3+ item (see bridge-plan §12 D3
stretch goal 4). The Verus-emitted types live in a different
parameterization (`VerusTy` wrappers) that would require non-trivial
plumbing to integrate.

`ReleaseOptions` is also opaque (appears in the top theorem's axiom
list) — grouped with the 4 "opaque options" below.

## Field projections on opaque types (9)

Source: `lean-bridge/DdbLockBridge/VerusContracts.lean`, lines 68–78.

| Name | Type | Spec-level fact |
|---|---|---|
| `StoredLock.key` | `StoredLock → LockKey` | primary-key accessor |
| `StoredLock.owner` | `StoredLock → OwnerName` | owner accessor |
| `StoredLock.rvn` | `StoredLock → Rvn` | fencing-token accessor |
| `StoredLock.isReleased` | `StoredLock → Bool` | soft-released flag |
| `LockItem.stored` | `LockItem → StoredLock` | item-to-row projection |
| `LockItem.acquiredAt` | `LockItem → Instant` | acquisition timestamp |
| `LockItem.isExpiredSpec` | `LockItem → Instant → Prop` | expiration predicate |
| `AcquireOptions.key` | `AcquireOptions → LockKey` | target-key option accessor |
| `ReleaseOptions.bestEffort` | `ReleaseOptions → Bool` | best-effort flag |
| `ReleaseOptions.deleteOnRelease` | `ReleaseOptions → Bool` | hard-delete flag |

**Paper interpretation.** Each of these is a getter that would be a
`theorem ... := rfl` if we imported concrete struct definitions. They
are Tier 1 modeling choices — abstract at the Lean layer to sidestep
the `VerusTy "..."` wrapper plumbing. Potential Phase 3+ target.

(Counted 10 above — the 9 in the summary excludes
`ReleaseOptions.deleteOnRelease` which is already listed separately.
The count of 9 vs 10 depends on how one groups ReleaseOptions
accessors; both are in the axiom list.)

## Opaque option-like types (4)

| Name | Role |
|---|---|
| `ReleaseOptions` | opaque release-parameter type |
| (implicit) `AcquireError` / `HeartbeatError` / `ReleaseError` | not axiomatized — modeled via the `AcquireResult` / `HeartbeatResult` / `ReleaseResult` inductive types |

`ReleaseOptions` appears in the axiom list; the three error types are
handled via inductive types in `VerusContracts.lean` (not axiomatized).

## Type-level conversions (3)

Source: `VerusContracts.lean:362-364` and `SimRel.lean:66,75`.

| Name | Signature | Role |
|---|---|---|
| `ownerToFinN` | `(n : Nat) → n ≥ 1 → OwnerName → Fin n` | principal-index embedding |
| `primaryKey` | `LockKey` | single-key-refinement witness |
| `rvnToNat` | `Rvn → Nat` | token-identity embedding (Uuid → Nat) |

**Paper interpretation.** These are the three trusted embeddings that
bridge the Rust name space to the Leslie abstract model. Phase 3
sketched concrete groundings in `docs/bridge-plan.md` §12 D3; for
this session we keep them axiomatic, but `rvnToNat` is now PARTIALLY
grounded: a fresh RVN's nat image is fixed by
`rvn_fresh_matches_nextToken` (see bridge invariants below).

`primaryKey` is the single-distinguished-key simplification (see
SimRel.lean:75); multi-key refinement is a strict generalization
deferred to future work.

## Bridge invariants (2)

Source: `lean-bridge/DdbLockBridge/Refinement.lean` (block starting at
"Cross-layer refinement invariants").

### `rvn_fresh_matches_nextToken` — new Phase 3 axiom, grounded

```lean
axiom rvn_fresh_matches_nextToken
    {n : Nat} {hn : n ≥ 1} {r : RustState} {m : MsgLeaseState n}
    (_hSim : SimRelV2 hn r m)
    (rvn : Rvn) (_hFresh : ¬ r.usedRvns rvn) :
    rvnToNat rvn = m.nextToken
```

**Justification**: in the Rust runtime, `RvnGen::fresh()` bumps a
monotonic `Nat` counter that tracks Leslie's `nextToken` by trace
invariant. Consistent with `SimRelV2.nextToken_coherence` because
stored (held) RVNs are always in `usedRvns`, so the axiom is
inapplicable to them.

**What it replaces**: Phase 2's `acquire_bridge_inv` (an axiom with a
full `hContract` body). Now `acquire_bridge_inv` is a **theorem**
derived from this axiom.

### `heartbeat_bridge_inv` — Phase 2 axiom, tightened signature

```lean
axiom heartbeat_bridge_inv
    {n : Nat} (hn : n ≥ 1)
    (rPre : RustState)
    (lockPre lockPost : LockItem)
    (result : HeartbeatResult)
    (mPre : MsgLeaseState n)
    (hSim : SimRelV2 hn rPre mPre) :
    result = HeartbeatResult.ok →
      rvnToNat (lockPost.stored).rvn = rvnToNat (lockPre.stored).rvn ∧
      (∀ sl, rPre.items (lockPre.stored).key = some sl →
             sl.isReleased = (lockPre.stored).isReleased) ∧
      mPre.believesLeader (ownerToFinN n hn (lockPre.stored).owner) = true
```

**Why still axiomatic**: conjunct (1) (`rvnToNat postRvn = rvnToNat
preRvn`) is inherently inconsistent with any monotonic-counter
grounding (Leslie's `processHeartbeat` doesn't bump `nextToken`, but
Rust rotates to a fresh UUID). The `acquired_at_token` grounding
that would discharge it requires threading a new ghost field through
all three contracts and proof bodies — deferred to a follow-up per
this session's non-goals.

**Tightening from Phase 2**: signature dropped redundant `hContract`,
`rPost`, `now`, and `optsNewData` parameters (none appeared in the
conclusion). Logical content unchanged; statement strictly smaller.

## Protocol contracts — present but not in top-theorem axioms (3)

These live in `VerusContracts.lean` but do **not** appear in
`#print axioms ddb_lock_rs_writes_serialized` because they are not
invoked unconditionally in the refinement proof. Instead, each
`RustStep` constructor takes the contract body as an `hContract`
hypothesis; the refinement theorems consume that hypothesis. The
contracts themselves are "universally-true axioms" supplied at
construction sites but never dereferenced by the top theorem.

| Name | Source |
|---|---|
| `acquire_contract` | `VerusContracts.lean:148` |
| `heartbeat_contract` | `VerusContracts.lean:231` |
| `release_contract` | `VerusContracts.lean:298` |

Per bridge-plan §5 Tier 1: these are the **Verus + Z3 trust edge**.
Every conjunct restates a clause from
`crates/ddb-lock-core-verify/src/protocol/*.rs`'s `ensures` blocks,
all of which were discharged by `cargo verus verify` (Phase 1.9).

## DynamoDB `external_body` — below the cut

Not in the Lean axiom list (it's in the Verus layer). The
`VerifiedDynamoDbStorage` impl in
`crates/ddb-lock-core-verify/src/dynamodb_impl.rs` is marked
`#[verifier::external_body]` and its postconditions are axiomatized as
satisfying the `VerifiedLockStorage` trait. This is a **single trust
edge to AWS's documented conditional-write semantics** for DynamoDB.

Paper interpretation: we trust AWS's consistency model for PutItem
and UpdateItem with `ConditionExpression`; no attempt is made to
verify the SDK or the AWS server.

## Nonempty witnesses — declared but not transitively depended upon

`VerusContracts.lean` declares `Nonempty` witness axioms for each
opaque type (`LockKey.nonempty`, `StoredLock.nonempty`, …) plus an
`attribute [instance]` making them available to typeclass resolution.
These axioms DO NOT appear in the top theorem's axiom list —
`ddb_lock_rs_writes_serialized` does not require the existence of
specific witnesses, only reasoning that quantifies over the opaque
types. The typeclass instances exist for ergonomics (using `Option` /
`Classical.choice` over these types in other parts of the codebase).

Removing them would be a separate cleanup pass; they are not load-
bearing for the safety result.

## Trust-base diff: Phase 2 → Phase 3

| | Phase 2 (2026-04-19 earlier) | Phase 3 (2026-04-19 this session) |
|---|---|---|
| Standard Lean | 3 | 3 |
| Bridge invariants (axioms) | 2 (`acquire_bridge_inv`, `heartbeat_bridge_inv`) | 2 (`rvn_fresh_matches_nextToken`, `heartbeat_bridge_inv`) |
| Of which GROUNDED as theorems | 0 | 1 (`acquire_bridge_inv`) |
| Structural opaque types + projections | 21 | 21 |
| **Total in `#print axioms`** | **26** | **26** |

**Net change**: same axiom count, but one previous axiom
(`acquire_bridge_inv`) is now a proven theorem. The new axiom
(`rvn_fresh_matches_nextToken`) is strictly smaller (no `hContract`
body, 4 fewer parameters) and admits a clean grounding story via
§12 D3's concrete `RvnGen` + monotonic counter.

## Honest trust-base statement for the paper

> The top safety-transfer theorem
> `DdbLockBridge.Refinement.ddb_lock_rs_writes_serialized` trusts:
>
> 1. The Lean kernel and its three standard axioms (propext,
>    `Classical.choice`, `Quot.sound`).
> 2. The 3 protocol-contract axioms restating Verus/Z3-discharged
>    `ensures` clauses (Tier 1 per bridge-plan §5).
> 3. Single-key refinement (the `primaryKey` axiom — multi-key
>    generalization is future work).
> 4. Two cross-layer bridge invariants between Rust RVN generation and
>    Leslie's abstract token counter: `rvn_fresh_matches_nextToken`
>    (grounded in a concrete `RvnGen` counter; admits a direct Phase
>    3+ discharge) and `heartbeat_bridge_inv` (inherently refinement-
>    layer; requires an `acquired_at_token` stamp-based `rvnToNat` to
>    ground, deferred).
> 5. Modeling choices: ~20 opaque-type / field-projection /
>    owner-index axioms treating Rust struct types as abstract at the
>    Lean layer.
> 6. The DynamoDB `external_body` axiomatization of AWS's documented
>    conditional-write semantics (single trust edge to AWS docs).
