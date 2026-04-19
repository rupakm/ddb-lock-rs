# lean-bridge

Lean package containing the refinement proof that ties the
Verus-verified `ddb-lock-core-verify` crate to Leslie's `MsgLeaseLock`
abstract model.

## Layout

- `lakefile.lean` + `lean-toolchain` — Lake package config. Depends on
  Leslie via `require leslie from ".." / ".." / "leslie"`. Lean 4.27.0.
- `DdbLockBridge.lean` — library root.
- `DdbLockBridge/VerusContracts.lean` — Tier-1 axioms restating the
  `ensures` of `acquire_nonblock` / `heartbeat` / `release` from
  `crates/ddb-lock-core-verify/src/protocol/*.rs` (bridge-plan.md §5, §6).
- `DdbLockBridge/SimRel.lean` — `SimRelV2 : RustState → MsgLeaseState n → Prop`
  per bridge-plan.md §6.
- `DdbLockBridge/Refinement.lean` — per-call refinement obligations
  (`acquire_refines`, `heartbeat_refines`, `release_refines`) and the
  top theorems (`ddb_lock_rs_refines_msg_lease_lock`,
  `ddb_lock_rs_writes_serialized`). **All fully discharged** as of
  2026-04-19 — Phase 2 complete.
- `generated/` — output of `verus -V emit-lean` from Phase 1.9.

## Building

```bash
cd lean-bridge
lake build
```

Build expects `/Users/rupak/Code/tla/leslie` checked out at the sibling
path (the `require` in `lakefile.lean` uses a relative path). Takes a
few minutes cold; subsequent builds reuse Leslie's already-compiled
.olean artifacts via Lake's cache.

## Status

**Phase 2 complete — 0 sorries in `DdbLockBridge/`** (2026-04-19).

- `VerusContracts.lean` — axioms, no sorries. 3 protocol contracts + 30
  structural axioms (opaque types, field projections, Nonempty
  witnesses, option types, conversions, primary key).
- `SimRel.lean` — definitions only, one helper theorem, no sorries.
- `Refinement.lean` — **zero sorries** (down from 5 originally). All
  three per-call refinement obligations (`acquire_refines`,
  `heartbeat_refines`, `release_refines`), the top theorem
  `ddb_lock_rs_refines_msg_lease_lock`, and the safety-transfer
  corollary `ddb_lock_rs_writes_serialized` are fully discharged. Two
  new cross-layer bridge-invariant axioms (`acquire_bridge_inv`,
  `heartbeat_bridge_inv`) are flagged as refinement invariants — Phase
  3 grounds them via a concrete `rvnToNat` bijection.

Leslie upstream sorries (`Leslie/Refinement.lean:382` =
`SimulationRel.soundness`, `:469` =
`BackwardSimulationRel.preserves_invariant`) are untouched per bridge
non-goals.

Phase 3 work (not this package's scope) should replace the opaque-type
axioms with concrete imports from `generated/GeneratedStandalone.lean`,
discharge the 3 protocol-contract axioms via the same file's
`theorem ... := by sorry` counterparts, and ground the 2 bridge
invariants via a concrete `RvnGen` that threads `mPre.nextToken`.

## generated/

`generated/` — output of `verus -V emit-lean`:

| File | Contents |
|---|---|
| `GeneratedBridge.lean` | Lean skeleton for Verus state-machine IR: opaque `VerusTy`, plus `VerusMap`/`VerusSet`/`VerusSeq` backed by concrete Lean types. |
| `GeneratedStandalone.lean` | Lean `def`s for every `spec fn` (e.g. `stored_lock_eq`, `option_vec_u8_eq`, `apply_new_data_choice`) and `theorem ... := by sorry` for every exec-function contract. |
| `GeneratedVCs.lean` | Verification-condition Lean theorems, one per verified Verus function. All stubbed with `:= by sorry` for downstream discharge. |
| `GeneratedLeslieBridge.lean` | Packages generated machines as Leslie/TLA `ActionSpec`s. Currently minimal — will grow as Phase 2+ refinement work progresses. |
| `*.md`, `*.json` | Metadata: bridge IR summary, machine inventory. |

## What the sorries mean

Each `theorem f ... := by sorry` in `GeneratedStandalone.lean` /
`GeneratedVCs.lean` restates a `ensures` clause from the Verus source as a
Lean proposition, then leaves the proof as `sorry`. These sorries are
**provable by construction**: Verus has already verified the corresponding
Rust function, so the theorem must hold. The Lean-side refinement proof
(Phase 2+) discharges them either by:

1. Importing Verus's Z3 proof witnesses directly (tool-level), or
2. Re-proving the propositions via Lean tactics (typically `decide`,
   `simp`, `unfold + rfl` for the simpler ones).

The `GeneratedBridge.lean` + `GeneratedLeslieBridge.lean` layers provide
the Leslie-side glue: they package the generated functions as TLA
`ActionSpec`s so the refinement proof in `Leslie/Examples/MsgLeaseLock.lean`
can consume them.

## Regenerating

```bash
cd /Users/rupak/Code/tla/ddb-lock-rs
export PATH="/Users/rupak/Code/tla/verus/source/target-verus/release:$PATH"
mkdir -p lean-bridge/generated
cargo verus verify -p ddb-lock-core-verify -- -V emit-lean=$(pwd)/lean-bridge/generated
# Strip the multi-megabyte VIR dump we don't commit:
rm -f lean-bridge/generated/pre_poly.sst.vir
```

The generation is deterministic given the same verify-crate source, so
diffs against committed output highlight Verus-level changes.

## Current scope — what's emitted

This run emits Lean theorems for all 18 verified Verus functions in
`ddb-lock-core-verify`:

- `storage::*` — `LockKey/StoredLock/LockItem` Clone impls, `stored_lock_eq`,
  `option_vec_u8_eq`, `is_expired_spec`, the `VerifiedLockStorage` trait.
- `protocol::acquire::*` — `build_new`, `build_takeover`, `acquire_nonblock`,
  `acquire_blocking` (the bounded-iteration B1 skeleton).
- `protocol::heartbeat::*` — `heartbeat` with B3 fast-path, B4 tri-state,
  V2/V4 ensures.
- `protocol::release::*` — hard-release / soft-release / best-effort.
- `clock::*` — `VerifiedClock` trait, `instant_ge` axioms.
- `rvn::*` — `RvnGen::{new, fresh}`.
- `mem_impl::*` — `VerifiedMemStorage` proven impl (Phase 1.7 C1).
- `dynamodb_impl::*` — `VerifiedDynamoDbStorage` external_body axiom
  (Phase 1.7 C2).

## Not in scope for 1.9

- No Lean compilation check. These files aren't wired into Leslie's lakefile
  yet — that's Phase 2+ work. If `lake build` fails on the generated files,
  it's a bridge-emission limitation, not a soundness issue.
- No proof of the sorries. Each `by sorry` is a real obligation the
  refinement proof must discharge.
- No automated regeneration in CI. When Verus functions change, the user
  re-runs the command above and commits the diff.

See `docs/bridge-plan.md` §12 for the broader Phase 1 accounting and
§6 for the planned Phase 2+ refinement structure.
