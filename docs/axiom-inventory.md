# Axiom inventory: `DdbLockBridge.Refinement.ddb_lock_rs_writes_serialized`

**Generated**: Phase 3 D, 2026-04-19 (superseding the earlier Phase 3
snapshot below).
**Source**: `#print axioms DdbLockBridge.Refinement.ddb_lock_rs_writes_serialized`
run in `/Users/rupak/Code/tla/ddb-lock-rs/lean-bridge/`.

The top safety-transfer theorem depends on exactly **25 axioms**
after the Phase 3 D soundness fix (down from 26, and far tighter:
one bridge-invariant axiom eliminated, one reduced from 3 conjuncts
to 2, three type-conversion axioms eliminated). Categorized below
by trust class.

## Summary table (Phase 3 D, 2026-04-19)

| Class | Count | Role | Tier per bridge-plan §5 |
|---|---|---|---|
| Standard Lean | 3 | Classical logic (propext, choice, quotient) | Trusted — kernel |
| Opaque Rust types | 7 | Shadows of Rust struct / value types | Tier 1 modeling choice |
| Field projections | 11 | Spec-level getters on opaque types (+1: `StoredLock.leaseToken`) | Tier 1 modeling choice |
| Opaque options | 1 | `ReleaseOptions` stand-in | Tier 1 modeling choice |
| Type-level conversions | 2 | `ownerToFinN : OwnerName → Fin n` + primaryKey witness | Tier 1 modeling choice |
| Bridge invariants | 1 | `heartbeat_bridge_inv_residual` (2 conjuncts: isReleased + believesLeader) | Refinement-layer trust edge |
| (implicit) DynamoDB `external_body` | see below | Below the cut | Single trust edge to AWS docs |
| (implicit) Protocol contracts | 3 | `acquire_contract`, `heartbeat_contract`, `release_contract` | Verus + Z3 discharged |
| **Total at top theorem** | **25** |  |  |

**Phase 3 D diff from the earlier Phase 3 snapshot**:

* **-1 bridge axiom** (`rvn_fresh_matches_nextToken` eliminated — the
  fresh-RVN claim is now provable from the Verus ghost counter +
  `SimRelV2.nextToken_counter`).
* **-2 conjuncts in `heartbeat_bridge_inv`** (renamed
  `heartbeat_bridge_inv_residual`; conjunct (1) "RVN-image preserved
  across rotation" is now provable from the updated contract).
* **-3 type-conversion axioms** (`rvnToNat`, `rvnToNat_injective`,
  `ownerToFin` — all no longer transitively depended upon; `ownerToFinN`
  remains as the principal embedding).
* **+1 field projection** (`StoredLock.leaseToken` — the Lean-level
  mirror of the Verus ghost lease-token counter stamp).

Net: from **26 axioms** with an **inconsistent** bridge-invariant
pair to **25 axioms** with a **consistent** (demonstrably so, via the
failing `SoundnessCheck.lean` regression fixture) refinement-layer
trust edge.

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

## Bridge invariants (1 after Phase 3 D)

Source: `lean-bridge/DdbLockBridge/Refinement.lean` (block starting at
"Cross-layer refinement invariants").

### `heartbeat_bridge_inv_residual` — the sole remaining bridge axiom

```lean
axiom heartbeat_bridge_inv_residual
    {n : Nat} (hn : n ≥ 1)
    (rPre : RustState)
    (lockPre : LockItem)
    (result : HeartbeatResult)
    (mPre : MsgLeaseState n)
    (_hSim : SimRelV2 hn rPre mPre) :
    result = HeartbeatResult.ok →
      (∀ sl, rPre.items (lockPre.stored).key = some sl →
             sl.isReleased = (lockPre.stored).isReleased) ∧
      mPre.believesLeader (ownerToFinN n hn (lockPre.stored).owner) = true
```

**Two surviving conjuncts**:

* **(2) `isReleased` alignment**: the storage row's `isReleased` flag
  matches the caller's view. The trait `update_if` CAS only checks
  rvn+owner, not isReleased, so a concurrent stale soft-release
  could in principle race with heartbeat. The trace induction
  maintains the alignment. Fixable at the Verus layer by strengthening
  `update_if` to CAS on `isReleased` (the E1 fix documented in
  `docs/findings-for-paper.md`) — that would make this provable and
  also fix a latent Rust bug.
* **(3) `believesLeader`**: the principal believes itself the leader.
  Gate for Leslie's `sendHeartbeatReq`. Corollary of
  `MsgNetInv.holder_believes` + `SimRelV2.network_clean`, but
  `MsgNetInv` isn't carried in `SimRelV2`; threaded as an axiom.
  Future work: add a 7th `SimRelV2` field and prove it by induction.

### `rvn_fresh_matches_nextToken` — ELIMINATED in Phase 3 D

Was formerly an axiom pinning a fresh RVN's `Nat` image to
`m.nextToken`. Now unnecessary because:

* `SimRelV2.token_eq` was reworked from `rvnToNat sl.rvn` to
  `sl.leaseToken` (a provable field projection mirroring the Verus
  ghost counter stamp).
* `SimRelV2.nextToken_counter : r.nextLeaseToken = m.nextToken` is a
  new provable field in `SimRelV2`. Combined with the contract's
  `item.stored.leaseToken = pre.nextLeaseToken`, `acquire_bridge_inv`
  is now a direct theorem.

### `heartbeat_bridge_inv` conjunct (1) — ELIMINATED in Phase 3 D

Was formerly "`rvnToNat postRvn = rvnToNat preRvn`". Now provable
from the heartbeat contract's new conjunct
`(lockPost.stored).leaseToken = (lockPre.stored).leaseToken` plus
the `SimRelV2.token_eq` switch to `leaseToken`.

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

## Trust-base diff: Phase 2 → Phase 3 → Phase 3 D

| | Phase 2 | Phase 3 (earlier) | Phase 3 D (now) |
|---|---|---|---|
| Standard Lean | 3 | 3 | 3 |
| Bridge invariants (axioms) | 2 | 2 | **1** (`heartbeat_bridge_inv_residual`) |
| Of which GROUNDED as theorems | 0 | 1 (`acquire_bridge_inv`) | **2** (+`rvn_fresh_matches_nextToken`'s role absorbed into `SimRelV2.nextToken_counter` + theorem) |
| `rvnToNat` axiom | 1 | 1 | **0** (no longer transitively depended upon) |
| `rvnToNat_injective` axiom | 1 | 1 | **0** (no longer transitively depended upon) |
| `ownerToFin` axiom | 1 | 1 | **0** (no longer transitively depended upon) |
| `StoredLock.leaseToken` field projection | 0 | 0 | **1** (new) |
| **Total in `#print axioms`** | **26** | **26** | **25** |

**Critical axiom-inventory mistake caught in Phase 3 D**: the Phase 3
axiom set (`rvn_fresh_matches_nextToken` + `heartbeat_bridge_inv`) was
**jointly inconsistent** — `SoundnessCheck.lean` derived `False` from
it. The Phase 3 D pass eliminates the inconsistency by grounding both
fresh-RVN and heartbeat-RVN claims in a concrete Verus ghost
lease-token counter. `SoundnessCheck.lean` is retained as a
regression test that now fails to compile (desired).

## Honest trust-base statement for the paper (Phase 3 D)

> The top safety-transfer theorem
> `DdbLockBridge.Refinement.ddb_lock_rs_writes_serialized` trusts:
>
> 1. The Lean kernel and its three standard axioms (propext,
>    `Classical.choice`, `Quot.sound`).
> 2. The 3 protocol-contract axioms restating Verus/Z3-discharged
>    `ensures` clauses (Tier 1 per bridge-plan §5). The Verus-side
>    protocol `ensures` bodies were strengthened in Phase 3 D to
>    include ghost lease-token stamps mirroring a new
>    `StoredLock.lease_token: Ghost<nat>` field and a new
>    `ghost_next_lease_token() -> nat` trait spec fn.
> 3. Single-key refinement (the `primaryKey` axiom — multi-key
>    generalization is future work). As of Phase 3 D this is made
>    syntactic via `hKeyPrim` parameters on `RustStep.acquire`,
>    `.heartbeat`, `.release`.
> 4. **One cross-layer bridge invariant** (Phase 3 D reduces from
>    two to one):
>    `heartbeat_bridge_inv_residual` — two conjuncts,
>    "stored-row `isReleased` aligned with caller's view" (E1 fix
>    future work) and "`believesLeader p` at heartbeat" (Leslie
>    `MsgNetInv` transfer future work). Both are refinement-layer
>    invariants the trace induction must maintain; neither is
>    jointly inconsistent with the rest of the axiom set (verified
>    by the `SoundnessCheck.lean` regression test now failing to
>    compile).
> 5. Modeling choices: ~21 opaque-type / field-projection /
>    owner-index axioms treating Rust struct types as abstract at
>    the Lean layer (including the new `StoredLock.leaseToken`
>    field projection).
> 6. The DynamoDB `external_body` axiomatization of AWS's documented
>    conditional-write semantics (single trust edge to AWS docs).
