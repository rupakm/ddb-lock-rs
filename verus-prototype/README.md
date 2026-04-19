# Verus prototype: de-risking the in-place verification plan

Seven progressively larger Verus experiments validating the trait-annotation pattern proposed in `../docs/bridge-plan.md` (v2). All seven pass `verus verify` with zero errors.

## Results

| File | Goal | Result |
|---|---|---|
| `01_minimal.rs` | Trait with `spec fn` + `fn` with `ensures` referring to spec; generic caller. | ✓ 1 verified, 0 errors |
| `02_result_return.rs` | `Result<T, E>` return on trait method with match-based ensures. | ✓ 1 verified, 0 errors |
| `03_mut_self.rs` | `&mut self` trait method using `old(self)` in ensures. | ✓ 1 verified, 0 errors |
| `04_map_state.rs` | `Map<K, V>` as the ghost state; `insert` / `dom().contains` semantics. | ✓ 1 verified, 0 errors |
| `05_storage_skeleton.rs` | Full `LockStorage`-shape: `get`, `put_if_absent`, `update_if`, `delete_if` + toy `acquire`. | ✓ 3 verified, 0 errors |
| `06_loop_pattern.rs` | `loop { match storage.get(...) { Ok/Err, then maybe put_if_absent with CCF retry } }`. | ✓ 2 verified, 0 errors |
| `07_fresh_rvn.rs` | `Uuid::new_v4()`-analogue: ghost-set-tracked fresh-value generator. | ✓ 2 verified, 0 errors |

## What this de-risks

Three open questions from `bridge-plan.md` §10:

1. **`&self` vs `&mut self` on trait methods.** Prototype 03 + 05 use `&mut self` with `old(self)` in ensures; both verify cleanly. For the bridge plan, `&mut self` is the right default.

   *Open follow-up (not tested here)*: the real `ddb-lock-client` layer holds `Arc<S: LockStorage>` and cannot obtain `&mut S`. For the Verus verification to cover the protocol functions called directly (without the threaded client on top), we pass `&mut S` explicitly. The threaded client above the cut remains unverified.

2. **`loop { ... }` with `continue` and early return.** Prototype 06 verifies a poll-loop shape directly analogous to `protocol::acquire`'s contention case. Requires an explicit `decreases` clause on the loop counter.

3. **`Uuid::new_v4()` uniqueness axiomatization.** Prototype 07 uses an explicit ghost `Set<u64>` tracking returned values; `#[verifier::external_body]` on the generator with an ensures that the returned value is not in the set. Verus reasons about distinctness of successive calls without hardcoding.

## What remains open

- **No real trait impl verified.** Prototypes have abstract trait declarations; no concrete `struct X: LockStorage` with a proof body. Doing so for `MemStorage` is the next experiment.
- **No `lib.rs` crate setup tested.** All prototypes are single-file with a `main` fn. When we annotate `ddb-lock-core` in place, we'll run Verus via `cargo verus` or a similar crate driver. This is a tooling detail, not a semantic one.
- **Two `ddb-lock-core` types with `Vec<u8>` data** (`StoredLock.data: Option<Vec<u8>>`) aren't tested; Verus should handle `Vec` via `vstd::vec`.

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
