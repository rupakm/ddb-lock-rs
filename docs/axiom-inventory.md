# Axiom inventory: `DdbLockBridge.Refinement.ddb_lock_rs_writes_serialized_at`

**Generated**: §12 D3.5 Flavor A landing, 2026-04-20 (superseding the
multi-key lift snapshot below).
**Source**: `#print axioms DdbLockBridge.Refinement.ddb_lock_rs_writes_serialized_at`
run in `/Users/rupak/Code/tla/ddb-lock-rs/lean-bridge/`.

The top safety-transfer theorem depends on exactly **23 axioms**
after Flavor A (unchanged in count from the multi-key lift, since
the three pre-Flavor-A contract axioms were never referenced as
proof terms — they were carried as `hContract` hypothesis bodies of
`RustStep` constructors, so converting them from axioms to theorems
does not perturb the top theorem's transitive axiom closure).

What **did** change at Flavor A landing is the trust-edge
accounting: the three "implicit protocol contracts"
(`acquire_contract`, `heartbeat_contract`, `release_contract`)
that used to live as monolithic hand-axioms in `VerusContracts.lean`
are now **theorems** in `DdbLockBridge.VerusTranslation`, each
derived from exactly one `generated_*_ensures` axiom labeled as
the translation-layer trust edge to the Verus-emitted Lean bridge
(`lean-bridge/generated/GeneratedStandalone.lean`). See §
["Trust-edge map after Flavor A"](#trust-edge-map-after-flavor-a)
below.

## Summary table (Flavor A, 2026-04-20)

| Class | Count | Role | Tier per bridge-plan §5 |
|---|---|---|---|
| Standard Lean | 3 | Classical logic (propext, choice, quotient) | Trusted — kernel |
| Opaque Rust types | 7 | Shadows of Rust struct / value types | Tier 1 modeling choice |
| Field projections | 11 | Spec-level getters on opaque types (incl. `StoredLock.leaseToken`) | Tier 1 modeling choice |
| Opaque options | 1 | `ReleaseOptions` stand-in | Tier 1 modeling choice |
| Type-level conversions | 1 | `ownerToFinN : OwnerName → Fin n` | Tier 1 modeling choice |
| Bridge invariants | **0** | — (residual axiom eliminated) | — |
| (implicit) DynamoDB `external_body` | see below | Below the cut | Single trust edge to AWS docs |
| (implicit) Protocol contracts | 3 | `generated_acquire_ensures`, `generated_heartbeat_ensures`, `generated_release_ensures` (in `VerusTranslation.lean`) | Verus + Z3 discharged via the emit-lean bridge |
| **Total at top theorem** | **23** |  |  |

## Trust-edge map after Flavor A

Before Flavor A the three protocol contracts were single monolithic
axioms in `VerusContracts.lean` (each ~15–30 conjuncts). After
Flavor A the trust edges are split into two layers:

1. **Three per-function generated-side axioms** (in
   `DdbLockBridge.VerusTranslation`): `generated_acquire_ensures`,
   `generated_heartbeat_ensures`, `generated_release_ensures`.
   Each is a one-for-one restatement of the matching `theorem
   … := by sorry` stub in `GeneratedStandalone.lean` expressed
   over our domain types. The trust content per function is
   unchanged; what is new is the explicit labeling as "generated
   from Verus via the emit-lean bridge" — traceable to a single
   named theorem in the generated file.
2. **Per-field projection commutation axioms** (in
   `DdbLockBridge.VerusTranslation`):
   `translate_StoredLock_{key,owner,rvn,isReleased,leaseToken}`,
   `translate_LockItem_{stored,acquiredAt}`, and type-level
   translations `translate{StoredLock,LockItem,LockKey,Rvn,
   OwnerName,Instant}`. Each is a single-projection trust edge.

Neither of these two layers is transitively depended on by
`ddb_lock_rs_writes_serialized_at`, because the refinement proof
references the three contract theorems only by name in `RustStep`
comments — the per-call `RustStep` constructors carry the
contract body as an explicit `hContract : …` hypothesis rather
than invoking the contract theorem as a proof term. (This pattern
was already in place pre-Flavor A; Flavor A did not change it.)

The axiom count at the top theorem therefore stays at 23. What
did improve:

* **Auditable trust surface**: three monolithic ~30-conjunct hand-
  axioms are replaced by three generated-side axioms plus ~12
  small per-field projection axioms. Each small axiom is a
  single algebraic equation that can be checked point-wise
  against a specific line of the emit-lean output. The paper
  framing is "we moved the trust boundary to a smaller,
  structural surface" (bridge-plan §12 D3.5, note 4).
* **Explicit link to emit-lean**: the trust edges now have
  names like `generated_acquire_ensures` that point directly
  at `VerusStandalone.acquire_nonblock` in
  `GeneratedStandalone.lean`. Stretch goal 7 of §12 D3.5 is to
  discharge those `theorem … := by sorry` stubs mechanically
  and replace each `generated_*_ensures` axiom with a one-line
  derivation; once done, the trust edge collapses to the
  Verus emit-lean toolchain itself.

**Flavor A landing diff from multi-key lift snapshot**:

* **-0 top-theorem axioms** (count unchanged at 23, as expected).
* **+3 trust-edge axioms** in `VerusTranslation.lean`
  (`generated_{acquire,heartbeat,release}_ensures`) — equivalent
  to the three hand-axioms they replace.
* **+12 single-projection trust-edge axioms** in
  `VerusTranslation.lean` (the `translate_*` family). These
  formalise the shape translation between the emit-lean output
  and our domain types.
* **-3 hand-axioms** in `VerusContracts.lean`
  (`acquire_contract`, `heartbeat_contract`, `release_contract`
  are now theorems). Net: these 3 big axioms → 3 small +
  12 projection axioms; same trust content, point-wise
  auditable.

**Multi-key lift diff from E1 + Fix 2 snapshot**:

* **-1 type-level conversion axiom** (`primaryKey : LockKey`
  DELETED). The simulation relation is now parameterised by a
  `k : LockKey`; the top theorem quantifies universally over
  `k`. For each `k`, the Rust operations targeting `k` drive a
  Leslie sub-trace; operations on other keys stutter via the
  frame clauses. The non-interference property is captured by
  the existing `∀ j, j ≠ target.key → post.items j = pre.items j`
  conjuncts on the three contracts plus a new per-key counter
  frame `∀ k, k ≠ target.key → post.nextLeaseTokenAt k =
  pre.nextLeaseTokenAt k`.
* **Verus side**: `ghost_next_lease_token() -> nat` is generalised
  to `ghost_next_lease_token_at(k: LockKey) -> nat`. Acquire's
  `put_if_absent` / takeover `update_if` bumps the counter at
  `item.key` only; heartbeat / release preserve all counters.

**E1 + Fix 2 landing diff from Phase 3 D snapshot**:

* **-1 bridge axiom** (`heartbeat_bridge_inv_residual` DELETED).
  Both its conjuncts are now theorems:
  * "storage `isReleased` aligned with caller's view" — absorbed
    into the strengthened `heartbeat_contract` pre-state CAS witness
    (mirror of the Verus-side strengthened `update_if` ensures). The
    companion real-code fix in commit `3b201b1` also kills the E1
    race at the protocol layer (a real Rust bug).
  * "`believesLeader p` at heartbeat" — absorbed into a new
    `SimRelV2.believesLeader_coherence` field whose preservation is
    discharged at each per-call obligation + initial state.

Net: from **25 axioms** (with one 2-conjunct refinement-layer
bridge axiom) to **24 axioms** (with zero refinement-layer bridge
axioms). `SoundnessCheck.lean` still fails to compile — used as a
regression test.

**Phase 3 D diff from the earlier Phase 3 snapshot** (for reference):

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

## Type-level conversions (1)

Source: `SimRel.lean` (`ownerToFinN`).

| Name | Signature | Role |
|---|---|---|
| `ownerToFinN` | `(n : Nat) → n ≥ 1 → OwnerName → Fin n` | principal-index embedding |

**Paper interpretation.** `ownerToFinN` is the one remaining trusted
embedding that bridges the Rust name space to the Leslie abstract
model. Phase 3 sketched concrete groundings in
`docs/bridge-plan.md` §12 D3; for now it remains axiomatic.

The `primaryKey : LockKey` axiom was **eliminated in the multi-key
lift** (2026-04-19): the simulation relation is now parameterised
by `k : LockKey` and the top theorem quantifies universally. The
`rvnToNat` and `rvnToNat_injective` axioms were eliminated in
Phase 3 D (replaced by the ghost lease-token counter); `ownerToFin`
was also eliminated in Phase 3 D (subsumed by `ownerToFinN`).

## Bridge invariants (0 after E1 + Fix 2 landing)

Source: `lean-bridge/DdbLockBridge/Refinement.lean` (block starting at
"Cross-layer refinement invariants").

### `heartbeat_bridge_inv_residual` — ELIMINATED

All three historic conjuncts have been grounded:

* **(1) RVN-image preserved** — grounded in Phase 3 D via the Verus
  ghost lease-token counter + `SimRelV2.token_eq`'s switch to
  `leaseToken`.
* **(2) `isReleased` alignment** — grounded by the E1 fix (commit
  `3b201b1`). The Verus `update_if` CAS was strengthened to pin the
  pre-state row's `is_released` to the caller's expectation. The
  `heartbeat_contract`'s pre-state CAS witness now carries
  `sl.isReleased = false` directly; the heartbeat refinement proof
  consumes this witness inline. Same fix also eliminates the
  latent Rust bug — soft-released rows can no longer be
  resurrected by a stale `LockItem` handle.
* **(3) `believesLeader`** — grounded by Fix 2 (commit `c19510d`).
  Added `SimRelV2.believesLeader_coherence : ∀ sl, rustHolder r =
  some sl → m.believesLeader (ownerToFinN n hn sl.owner) = true` as
  a 7th field. Preservation proven at each `*_refines` obligation
  (initial state vacuous; acquire Ok-case from Leslie's
  `recvAcquireResp`; heartbeat Ok-case inherits via owner equality;
  release Ok-case vacuous via `rustHolder rPost = none`).

With all three grounded, the axiom was deleted. See
`lean-bridge/DdbLockBridge/Refinement.lean`'s "heartbeat_bridge_inv_residual
— ELIMINATED" comment block for the rationale.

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

## Trust-base diff: Phase 2 → Phase 3 → Phase 3 D → E1 + Fix 2 → multi-key lift

| | Phase 2 | Phase 3 | Phase 3 D | E1 + Fix 2 | multi-key (now) |
|---|---|---|---|---|---|
| Standard Lean | 3 | 3 | 3 | 3 | 3 |
| Bridge invariants (axioms) | 2 | 2 | 1 | **0** | **0** |
| Of which GROUNDED as theorems | 0 | 1 | 2 | **3** | **3** |
| `rvnToNat` axiom | 1 | 1 | 0 | 0 | 0 |
| `rvnToNat_injective` axiom | 1 | 1 | 0 | 0 | 0 |
| `ownerToFin` axiom | 1 | 1 | 0 | 0 | 0 |
| `primaryKey` axiom | 1 | 1 | 1 | 1 | **0** |
| `StoredLock.leaseToken` field projection | 0 | 0 | 1 | 1 | 1 |
| **Total in `#print axioms`** | **26** | **26** | **25** | **24** | **23** |

**Critical axiom-inventory mistake caught in Phase 3 D**: the Phase 3
axiom set (`rvn_fresh_matches_nextToken` + `heartbeat_bridge_inv`) was
**jointly inconsistent** — `SoundnessCheck.lean` derived `False` from
it. The Phase 3 D pass eliminates the inconsistency by grounding both
fresh-RVN and heartbeat-RVN claims in a concrete Verus ghost
lease-token counter. `SoundnessCheck.lean` is retained as a
regression test that now fails to compile (desired).

## Honest trust-base statement for the paper (multi-key lift landing)

> The top safety-transfer theorem
> `DdbLockBridge.Refinement.ddb_lock_rs_writes_serialized_at`
> (one instantiation per `k : LockKey`) trusts:
>
> 1. The Lean kernel and its three standard axioms (propext,
>    `Classical.choice`, `Quot.sound`).
> 2. The 3 protocol-contract axioms restating Verus/Z3-discharged
>    `ensures` clauses (Tier 1 per bridge-plan §5). The Verus-side
>    protocol `ensures` bodies were strengthened in Phase 3 D to
>    include ghost lease-token stamps, and further strengthened by
>    the E1 fix (2026-04-19 later session) to include
>    `expect_is_released`-dependent CAS witnesses. In the multi-key
>    lift (2026-04-19) the ghost counter is generalised to be
>    per-key (`ghost_next_lease_token_at(k)`); the contracts
>    correspondingly carry a per-key bump + non-target frame.
>    Mirrored at the Lean layer in `heartbeat_contract`'s pre-state
>    CAS witness and counter frames.
> 3. **No `primaryKey` axiom.** The refinement is now parameterised
>    by `k : LockKey` and the top theorem quantifies universally
>    over keys (`∀ k, ddb_lock_rs_writes_serialized_at k`). The
>    non-interference basis is the frame clause
>    `∀ j, j ≠ target.key → post.items j = pre.items j` on every
>    contract, plus the analogous per-key counter frame.
> 4. **Zero cross-layer bridge invariants.** Both Phase 2
>    bridge axioms have been eliminated. `acquire_bridge_inv` is a
>    theorem (Phase 3 D). `heartbeat_bridge_inv_residual` is
>    deleted entirely (E1 fix + Fix 2); its three historic
>    conjuncts are now theorems from contract + SimRel.
>    `SoundnessCheck.lean` still fails to compile (regression test
>    kept live).
> 5. Modeling choices: ~20 opaque-type / field-projection /
>    owner-index axioms treating Rust struct types as abstract at
>    the Lean layer (including the `StoredLock.leaseToken`
>    field projection from Phase 3 D).
> 6. The DynamoDB `external_body` axiomatization of AWS's documented
>    conditional-write semantics (single trust edge to AWS docs).
>    Strengthened by the E1 fix to cover `#released` presence/absence
>    in the `ConditionExpression`; the trust edge now includes the
>    semantics of `attribute_not_exists(#released)` and
>    `#released = :released`.
