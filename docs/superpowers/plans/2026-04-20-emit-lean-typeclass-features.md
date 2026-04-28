# emit-lean typeclass + de-duplication features

**Goal:** Close the three generator gaps that block stretch goal 7 (mechanical discharge of `GeneratedStandalone.lean` sorries), so that file and `GeneratedVCs.lean` compile under `lake build` with typeclass instances resolved and no name collisions.

**Architecture:** Three localized edits to `/Users/rupak/Code/tla/verus/source/vir_to_lean/src/lib.rs`. F1 inserts two generic instances into the `GeneratedBridge.lean` prelude. F2 adds `Ghost<T>` / `Tracked<T>` unwrap to the type translator. F3 replaces `fun_last_segment`-based naming in `write_standalone_functions_lean` with full-qualified mangling (mirroring the already-working VC emitter).

**Tech Stack:** Rust (vir_to_lean crate), Lean 4 (downstream validation).

---

## Scope

Three features:

* **F1 — VerusTy typeclass instances.** Emit one generic `Inhabited (VerusTy s)` (via `verusCtor0 "" ""`) and one generic `DecidableEq (VerusTy s)` (via `Classical.propDecidable`) in the `GeneratedBridge.lean` prelude. All 34 opaque `VerusTy "…"` carriers referenced in `GeneratedStandalone.lean` pick these up automatically.
* **F2 — Ghost<T>/Tracked<T> unwrap.** In `lean_type_expr_ctx`, strip `Ghost<` and `Tracked<` prefixes and recurse. `Ghost<vstd::map::Map<K,V>>` now lowers as `VerusMap K V` instead of opaque `VerusTy "Ghost<…>"`, fixing the 39 current Ghost occurrences including the spec function `ghost_items` which currently has a type mismatch (return `VerusMap` but body typed `VerusTy "Ghost<…>"`).
* **F3 — Name de-duplication for standalone functions.** Replace `sanitize_lean_ident(fun_last_segment(name))` in `write_standalone_functions_lean` with the VC-emitter's scheme: `sanitize_lean_ident(fun_path.replace('!', "_").replace('.', "_").replace("&%", "impl"))`. Eliminates the 18 name collisions (8× `clone`, 3× `arrow_0`, 3× `arrow_Storage_0`, 2× `new`, 2× `eq`, 2× `apply_new_data_choice`).

Out of scope: discharging the `:= by sorry` bodies mechanically. That's stretch goal 7 proper; this plan unblocks it.

## File Structure

| File | Action |
| --- | --- |
| `/Users/rupak/Code/tla/verus/source/vir_to_lean/src/lib.rs` | Edit: three localized changes (F1 ~3582, F2 ~5926, F3 ~3279) |
| `/Users/rupak/Code/tla/ddb-lock-rs/lean-bridge/generated/*` | Regenerate via `cargo verus verify … -V emit-lean=…` |

No new files.

---

## Tasks

### Task 1: F1 — Emit VerusTy instances in GeneratedBridge prelude

**Files:**
- Modify: `/Users/rupak/Code/tla/verus/source/vir_to_lean/src/lib.rs` around line 3583 (right after `opaque VerusTy : String → Type`)

- [ ] **Step 1: Insert two `writeln!` calls** after the `opaque VerusTy` declaration and before the `abbrev VerusMultiset` block, emitting:

```lean
-- Classical instance witnesses for opaque VerusTy carriers.
-- Every VerusTy carrier is inhabited via the `verusCtor0` axiom; decidable
-- equality is discharged classically. Both are sound because opaque VerusTy
-- is non-reducible and instances never escape into runtime code.
instance verusTyInhabited (s : String) : Inhabited (VerusTy s) := ⟨verusCtor0 "" ""⟩
open Classical in
noncomputable instance verusTyDecidableEq (s : String) : DecidableEq (VerusTy s) :=
  fun a b => propDecidable (a = b)
```

- [ ] **Step 2: Rebuild verus** with `cargo build --release --manifest-path /Users/rupak/Code/tla/verus/source/Cargo.toml -p rust_verify` (or whichever crate owns the emitter — check dependency graph).

- [ ] **Step 3: Regenerate the bridge** and confirm the new instances appear in `GeneratedBridge.lean`.

- [ ] **Step 4: Commit** with message `feat(vir_to_lean): emit generic Inhabited/DecidableEq for VerusTy`.

### Task 2: F2 — Unwrap Ghost<T>/Tracked<T> in lean_type_expr_ctx

**Files:**
- Modify: `/Users/rupak/Code/tla/verus/source/vir_to_lean/src/lib.rs` around line 5926 (before the `Option<` check at 5927)

- [ ] **Step 1: Insert two conditional unwrap blocks** right before line 5927:

```rust
// Ghost<T> and Tracked<T> are proof-mode wrappers with no runtime witness;
// their contract-shape is the inner type. Unwrap and recurse.
if let Some(inner) = extract_single_generic_arg(stripped, "Ghost<") {
    return lean_type_expr_ctx(inner, machine_module, type_params, local_datatypes);
}
if let Some(inner) = extract_single_generic_arg(stripped, "Tracked<") {
    return lean_type_expr_ctx(inner, machine_module, type_params, local_datatypes);
}
```

- [ ] **Step 2: Rebuild verus.**

- [ ] **Step 3: Regenerate.** Confirm that `VerusTy "Ghost<vstd::map::Map<…>>"` now emits as `VerusMap (VerusTy "…") (VerusTy "…")` and the `ghost_items` spec function no longer has a body/type mismatch.

- [ ] **Step 4: Commit** with message `feat(vir_to_lean): unwrap Ghost<T>/Tracked<T> in type translator`.

### Task 3: F3 — Qualified Lean names in GeneratedStandalone.lean

**Files:**
- Modify: `/Users/rupak/Code/tla/verus/source/vir_to_lean/src/lib.rs` around line 3279

- [ ] **Step 1: Replace the name computation** currently at line 3279–3280:

```rust
let short_name = fun_last_segment(&function_x.name);
let lean_name = sanitize_lean_ident(&short_name, "fn");
```

with the VC-emitter-style qualified mangling:

```rust
let lean_name = sanitize_lean_ident(
    &fun_path.replace('!', "_").replace('.', "_").replace("&%", "impl"),
    "fn",
);
```

(`fun_path` is already in scope at line 3261.)

- [ ] **Step 2: Rebuild verus.**

- [ ] **Step 3: Regenerate.** Confirm no duplicate theorem/def names in `GeneratedStandalone.lean`. Spot-check: the 8 `clone` variants now appear as e.g. `alloc_string_implimpl6_clone`, `ddb_lock_core_verify_storage_implimpl4_clone`, etc.

- [ ] **Step 4: Commit** with message `feat(vir_to_lean): qualified Lean names in GeneratedStandalone`.

### Task 4: Downstream validation

**Files:**
- Regenerate: `/Users/rupak/Code/tla/ddb-lock-rs/lean-bridge/generated/`

- [ ] **Step 1: Run full regeneration:**

```bash
cd /Users/rupak/Code/tla/ddb-lock-rs
PATH=/Users/rupak/Code/tla/verus/source/target-verus/release:$PATH \
  cargo verus verify -p ddb-lock-core-verify -- \
    -V emit-lean=$(pwd)/lean-bridge/generated
```

Expected: `18 verified, 0 errors` unchanged.

- [ ] **Step 2: Build the bridge Lean library:**

```bash
cd /Users/rupak/Code/tla/ddb-lock-rs/lean-bridge
lake build
```

Expected: builds clean with the existing `VerusGenerated` target (GeneratedBridge only) still passing. The two new files (`GeneratedStandalone.lean`, `GeneratedVCs.lean`) remain not-yet-wired-into-lakefile at this point — that's a follow-up.

- [ ] **Step 3: Optionally wire GeneratedStandalone.lean into the lakefile** to prove it compiles end-to-end (with sorries still intact):

```lean
-- in lakefile.lean, under the VerusGenerated lib
-- Add GeneratedStandalone as a second root
```

If this compiles, the typeclass gap is closed.

- [ ] **Step 4: Commit regenerated artifacts + optional lakefile update** with message `feat(lean-bridge): regenerate with Ghost unwrap + qualified names + VerusTy instances`.

---

## Self-Review

* **Spec coverage.** The three stretch-goal-7 blockers from `docs/bridge-plan.md` §12 D3.5 "Open work" are: (a) `Inhabited (VerusTy "…")` → F1. (b) `Decidable equality` on Verus structs → F1. (c) `Ghost<_>` wrapping → F2. The additional name-collision issue noted in `docs/retrospective-scaling.md` §1 → F3.
* **Placeholder scan.** No TBDs; each step has concrete code.
* **Type consistency.** F1's `Inhabited` uses the existing `verusCtor0` axiom (line 3560 in the emitter). F2's `extract_single_generic_arg` helper is already defined at line 5868. F3's mangling scheme is byte-identical to the VC emitter at line 6501–6510.

## Risk and fallback

* **F1 risk: `propDecidable` not imported.** If Lean 4 doesn't resolve `propDecidable` without `import Mathlib…`, fall back to `fun a b => Classical.dec _` (which only needs `Classical.dec` from core). Validated during Task 1 Step 3.
* **F2 risk: nested `Ghost<Ghost<…>>`.** The recursive call handles it naturally. No special case.
* **F3 risk: name length.** Some names become 60+ chars. Cosmetic only. Documented in the agent's report.

## Implementation log (2026-04-20)

All three features landed in `/Users/rupak/Code/tla/verus/source/vir_to_lean/src/lib.rs`:

* **F1** at line ~3583 (inside `write_bridge_ir_lean`'s prelude): two `noncomputable instance` lines. Initial attempt used `instance verusTyInhabited` (not `noncomputable`); Lean code-gen rejected it because the witness `verusCtor0 "" ""` is an axiom. Fix: `noncomputable instance` — validated by `lake build` of `GeneratedBridge.lean` which passes.
* **F2** at line ~5927 (inside `lean_type_expr_ctx`, before the `Option<` check): two `extract_single_generic_arg` / recurse blocks, one for `Ghost<`, one for `Tracked<`. Post-regeneration count of `Ghost<` substrings in `GeneratedStandalone.lean` dropped from 39 to 0.
* **F3** at line ~3279 (inside `write_standalone_functions_lean`'s per-function loop): replaced `fun_last_segment` / `sanitize_lean_ident(short_name, "fn")` with mangled-full-path naming. Post-regeneration: 41 unique declaration names, zero duplicates (was 8× `clone`, 3× `arrow_0`, 3× `arrow_Storage_0`, 2× `new`, 2× `eq`, 2× `apply_new_data_choice`).

Regeneration validated via `cargo verus verify -p ddb-lock-core-verify -- -V emit-lean=…` → `18 verified, 0 errors`, unchanged.

## F4 — Type-substitution propagation through `try_inline_spec_fn`

Landed in the same session after F1–F3 surfaced the issue.

**Symptom.** Wiring `GeneratedStandalone` into the lakefile revealed a Lean error on `acquire_nonblock`: `∀ (a : VerusTy "A"), …` where the enclosing `verusSetContains` expected `VerusTy "uuid::Uuid"`.

**Root cause.** `try_inline_spec_fn` (previously at `vir_to_lean/src/lib.rs:56`) inlined spec function bodies and substituted value-level arguments (via `body_renames`) but did not substitute the callee's type parameters. When `Set<Uuid>::subset_of`'s body `forall |a: A| self.contains(a) ==> s2.contains(a)` was inlined, the binder `|a: A|` kept its VIR `TypParam("A")` unchanged, which the emitter's fallback rendered as opaque `VerusTy "A"`.

**Fix.**

1. `source/vir/src/sst_util.rs`: changed `pub(crate) fn subst_exp` → `pub fn subst_exp` (one word). `subst_exp` already walks all binders, Call type args, and let-bindings; it was only gated by crate-privacy.
2. `source/vir_to_lean/src/lib.rs`:
   * Added `Ident, Typ, Typs` and `HashMap` to the imports at the top.
   * Added a `typs: &Typs` parameter to `try_inline_spec_fn` and `lower_opaque_call` (the latter is just a thin pass-through).
   * Inside `try_inline_spec_fn`, when the callee has type parameters, build `typ_substs: HashMap<Ident, Typ>` by zipping the callee's `typ_params` against the call-site `typs`, then call `vir::sst_util::subst_exp(&typ_substs, &HashMap::new(), &spec_body.body_exp)` before lowering.
   * Updated both call sites of `lower_opaque_call` (at `~line 1450` and `~line 2165`) to pass the in-scope `typs` from the surrounding `ExpX::Call(CallFun::Fun(fun, _), typs, args)` match.

**Validation.**

* `vargo build --release`: clean.
* `cargo verus verify -p ddb-lock-core-verify -- -V emit-lean=…`: `18 verified, 0 errors`.
* Post-regeneration: `VerusTy "A"` references in `GeneratedStandalone.lean` dropped from several to zero. `VerusTy "C" / "S" / "T" / "Self%"` remain, which is correct — those come from outer theorem generics that have no concrete instantiation at emit time.
* `lake build VerusGenerated`: **4 jobs, build completed successfully.** `GeneratedStandalone.olean` is produced. Remaining `declaration uses 'sorry'` warnings are expected — the bodies are stubs pending stretch goal 7's mechanical discharge.
* Full `lake build`: 198 jobs, clean (same two pre-existing sorry warnings in `Leslie/Refinement.lean`).

## Artifact state after this plan

* `source/vir/src/sst_util.rs`: `subst_exp` publicised (1 word change).
* `source/vir_to_lean/src/lib.rs`: edited (F1/F2/F3/F4; uncommitted alongside ~420 lines of pre-existing prior-session work).
* `lean-bridge/generated/GeneratedBridge.lean`: regenerated with `noncomputable instance verusTyInhabited` / `verusTyDecidableEq`. Compiles cleanly.
* `lean-bridge/generated/GeneratedStandalone.lean`: regenerated; 0 `Ghost<`, 0 duplicate names, 0 `VerusTy "A"`. **Compiles cleanly** with only `sorry` warnings.
* `lean-bridge/generated/GeneratedVCs.lean`: regenerated (naming already qualified).
* `lean-bridge/lakefile.lean`: `VerusGenerated` lib now has `roots := #[\`GeneratedBridge, \`GeneratedStandalone]`.

Stretch goal 7's hard blockers (typeclass story, Ghost wrapping, name collisions, quantifier-type substitution) are all closed. The remaining stretch-goal-7 work is mechanical discharge of the `:= by sorry` bodies themselves — orthogonal to the generator and tractable via `decide` / `simp [spec_fn_defs]` / `unfold + rfl` cascades.
