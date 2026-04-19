# Verus prototype: de-risking the bridge plan

Progressively larger Verus experiments validating the trait-annotation pattern proposed in `../docs/bridge-plan.md`. All pass `verus verify` with zero errors.

> **IMPORTANT — READ FIRST.** These prototypes use simplified types (`u64` stand-ins for `Uuid`/`String`/`Instant`), omit the `data: Option<Vec<u8>>` field from `StoredLock`, omit the stale-detection poll loop from `acquire`, and live in standalone files rather than annotating the real `ddb-lock-core` source. They validate that the Verus pattern WORKS; they do **NOT** verify the actual `ddb-lock-core` implementation.
>
> See `../docs/bridge-plan.md` §12 "Deferred work and required follow-ups" for the complete enumeration of gaps and the sub-phases (1.5–1.9) that must complete before the refinement proof claims to verify the real code.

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

## Deferred (see `../docs/bridge-plan.md` §12 for full accounting)

Summary pointers; the plan's §12 has file/line references for each:

- **Real-type migration** (Phase 1.5). `u64` → `Uuid`/`String`/`Instant`; add `data: Option<Vec<u8>>` to `StoredLock`; add `Duration` for `lease_duration`.
- **Blocking acquire with stale-detection loop** (Phase 1.6). Prototype 06 validated the shape; not yet integrated into a full `acquire_blocking` prototype. Real `ddb-lock-core::protocol::acquire` has this; without it, soundness is incomplete.
- **`is_expired(now)` fast-path in heartbeat** (Phase 1.5). Real code short-circuits; prototype 12 doesn't model it.
- **`opts.new_data` tri-state** (Phase 1.5). Real heartbeat/release preserve, clear, or set the `data` field via `Option<Option<Vec<u8>>>`. Prototype ignores.
- **Fresh RVN generation integrated into protocol bodies** (Phase 1.5). Prototype 07 has the ghost-Set pattern in isolation; prototypes 10–13 take `fresh_rvn: u64` from the caller — freshness is an assumed precondition, not proved.
- **Concrete impl proofs** (Phase 1.7). `MemStorage` doesn't implement `VerifiedLockStorage` with a proof; `DynamoDbStorage` isn't wrapped with `#[verifier::external_body]` + axiom.
- **Tooling integration** (Phase 1.8, CRITICAL BLOCKER). Annotations must move from this directory into `ddb-lock-core` source. Currently blocked on `cargo verus verify` vs. vstd version skew.

## Next step (only AFTER Phase 1.5–1.8 are addressed)

Run `verus -V emit-lean` on the fully-migrated (real-types, blocking acquire, all impls proved) code, producing `GeneratedStandalone.lean` + `GeneratedVCs.lean`. That feeds `VerusContracts.lean` axioms which feed `SimRel.lean` and `Refinement.lean` (Phases 4–8 of the plan).

Running `emit-lean` on the current simplified prototypes is premature — the Lean axioms would reference `u64` types and be non-portable to the real-type version.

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
