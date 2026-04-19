# Verus prototype: de-risking the bridge plan

Progressively larger Verus experiments validating the trait-annotation pattern proposed in `../docs/bridge-plan.md`. All pass `verus verify` with zero errors.

## Results

| File | Goal | Result |
|---|---|---|
| `01_minimal.rs` | Trait with `spec fn` + `fn` with `ensures` referring to spec; generic caller. | ✓ 1 verified |
| `02_result_return.rs` | `Result<T, E>` return on trait method with match-based ensures. | ✓ 1 verified |
| `03_mut_self.rs` | `&mut self` trait method using `old(self)` in ensures. | ✓ 1 verified |
| `04_map_state.rs` | `Map<K, V>` as the ghost state; `insert` / `dom().contains` semantics. | ✓ 1 verified |
| `05_storage_skeleton.rs` | Full `LockStorage`-shape: `get`, `put_if_absent`, `update_if`, `delete_if` + toy `acquire`. | ✓ 3 verified |
| `06_loop_pattern.rs` | `loop { match storage.get(...) { ... continue; ... } }`. | ✓ 2 verified |
| `07_fresh_rvn.rs` | `Uuid::new_v4()`-analogue: ghost-set-tracked fresh-value generator. | ✓ 2 verified |
| `08_wrapper_trait.rs` | `VerifiedLockStorage` trait pattern (§10 Q1 resolution) with a concrete impl using `Ghost<Map>` state. | ✓ 4 verified |
| `09_full_trait.rs` | Full `VerifiedLockStorage` trait + generic caller exercising all four methods in sequence. | ✓ 3 verified |
| `10_acquire_new.rs` | `protocol::acquire` new-lock path only (Case 1). V1/V3/V6. | ✓ 5 verified |
| `11_acquire_nonblock.rs` | `protocol::acquire` non-blocking: all three cases (absent/released/held). V1/V3/V6. | ✓ 5 verified |
| `12_heartbeat.rs` | `protocol::heartbeat` with RVN rotation, soft-release self-check (E1). V4. | ✓ 4 verified |
| `13_release.rs` | `protocol::release` with delete + soft-release variants + best_effort. V5. | ✓ 4 verified |

## What this de-risks

All of `bridge-plan.md` §10's open questions resolved:

1. **`&self` vs `&mut self`** — Option A wins (separate `VerifiedLockStorage` trait with `&mut self`; real `LockStorage` untouched). Prototype 08.
2. **`loop { ... }` with `continue`/early-return** — verifies with `decreases` clause. Prototype 06.
3. **`Uuid::new_v4()` uniqueness** — ghost `Set<u64>` + `external_body` generator. Prototype 07.

All three ensures families from `bridge-plan.md` §3 have been discharged by Verus on standalone code:

- V1 (fencing), V3 (handle/storage correspondence), V6 (safe failures): prototypes 10 + 11.
- V4 (heartbeat rotates RVN, preserves ownership): prototype 12.
- V5 (release clears or marks): prototype 13.

## Tooling friction (documented in bridge-plan §11)

- `cargo verus verify` (the intended integration path for in-place annotations) crashes on vstd version mismatch. Standalone `verus file.rs` works reliably. Prototypes use the standalone path.

## Deferred

- **Stale-detection poll loop** — the real `protocol::acquire`'s Case 3 with `loop { match ...; continue; }` + `Option<(Rvn, Instant)>` observation state + `deadline` check. Prototype 06 validated that the shape verifies; integrating it into a full `acquire_blocking` prototype is the next step if/when needed. For the Lean refinement proof, the non-blocking `acquire` from prototype 11 is sufficient to establish the core ensures; the blocking variant is a retry wrapper around the same ensures.
- **Real types** (`Uuid`, `String`, `Option<Vec<u8>>`, `Instant`/`Duration`) — prototypes use `u64` stand-ins. Port to real types will surface friction with `vstd` collection types but shouldn't affect the ensures shape.
- **Cargo integration** — blocked on vstd version skew. Revisit after tooling matures.

## Next step

Run `verus -V emit-lean` on 11 / 12 / 13 to produce `GeneratedStandalone.lean` + `GeneratedVCs.lean` for each. That gives the first concrete Lean input for the refinement proof — `VerusContracts.lean` axioms (per `bridge-plan.md` §5 Tier 1) — which feeds into `SimRel.lean` and `Refinement.lean` (Phases 4–8 of the plan).

## Running

```bash
cd /Users/rupak/Code/tla/ddb-lock-rs/verus-prototype
VERUS=/Users/rupak/Code/tla/verus/source/target-verus/release/verus
for f in 0*.rs; do
  echo "=== $f ==="
  $VERUS "$f" | tail -3
done
```

## Verdict

The in-place verification plan from `docs/bridge-plan.md` v2 is sound on every pattern we need. Ready to move to Phase 1: annotating the real `ddb-lock-core::storage` trait and `ddb-lock-core::protocol` functions.
