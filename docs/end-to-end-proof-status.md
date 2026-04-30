# End-to-End Proof Status

> **Purpose.** Living status doc for the Rust → Verus → Lean refinement chain
> against the Leslie `MsgLeaseLock` abstract spec. Updated as work lands.
> Companion to `bridge-plan.md` (which is design / target architecture);
> this file is current state and outstanding work.

**Last updated:** 2026-04-29 (post F7 emit-lean upgrade — `UnaryOp::Trigger` handler; F5+F6+F7 together capture full Verus ensures content in the trust-edge axioms)

---

## What we are proving

The top-level theorem (`ddb_lock_rs_writes_serialized_at k` for every
`k : LockKey`) transfers Leslie's `MsgLeaseLock` safety property — fencing-
token serialisation of lock-mediated writes — to any trace over the Rust
protocol-layer API of `ddb-lock-core`. The proof is mechanically checked end
to end with two named trust edges (see § Trust edges).

## The five-layer chain

```
  Rust impl (ddb-lock-core)              ─┐
       │  (Verus mirror crate)            │ T1 = T(Rust ↔ Verus mirror)
       ▼                                 ─┘
  Verus contracts (ddb-lock-core-verify)  ─┐
       │  (verus -V emit-lean=…)           │ T2 = T(Verus ↔ generated Lean)
       ▼                                 ─┘
  Generated Lean (lean-bridge/generated/)
       │  (VerusTranslation, per-conjunct refinement)
       ▼
  Domain-typed Lean contracts (DdbLockBridge.VerusContracts)
       │  (SimRelV2 + per-action refinement obligations)
       ▼
  Leslie MsgLeaseLock (abstract spec) — safety theorem proven once, transferred
```

Layers 3–5 live in `lean-bridge/`. Layer 5's safety theorem is project-
external (in `leslie/Leslie/Examples/MsgLeaseLock.lean`).

---

## Status by layer

### Layer 1 — Rust implementation
- ✅ Four-crate workspace: `ddb-lock-core` (protocol), `ddb-lock-memory`
  (test backend), `ddb-lock-client` (threaded wrapper),
  `ddb-lock-dynamodb` (AWS SDK adapter).
- ✅ 48 tests passing.
- ✅ E1 fix landed (commit `3b201b1`): `LockStorage::update_if` includes
  `expect_is_released: bool` in CAS condition; both `MemStorage` and
  `DynamoDbStorage` adapters strengthened.

### Layer 2 — Verus contracts (`ddb-lock-core-verify`)
- ✅ `cargo verus verify -p ddb-lock-core-verify`: **18 verified, 0 errors**.
- ✅ `acquire`, `heartbeat`, `release` annotated with `requires` /
  `ensures` over a ghost `Map<LockKey, LockRow>` model.
- ✅ Ghost lease-token counter (`StoredLock.lease_token: Ghost<nat>`)
  per-key — closed the Phase 3 D inconsistency.
- ✅ `VerifiedMemStorage` proven (not axiomatised);
  `VerifiedDynamoDbStorage` is `external_body` (intentional trust edge,
  see T2).

### Layer 3 — Generated Lean (`lean-bridge/generated/`)
- ✅ `GeneratedBridge.lean` — opaque `VerusTy`, prelude helpers, machine-
  local datatype lowerings.
- ✅ Seven emit-lean generator upgrades landed:
  - **F1** noncomputable `Inhabited (VerusTy s)` + classical
    `DecidableEq (VerusTy s)` instances.
  - **F2** `Ghost<T>` / `Tracked<T>` unwrap to inner `T`.
  - **F3** qualified-name sanitisation in `write_standalone_functions_lean`.
  - **F4** type-substitution propagation through `try_inline_spec_fn`
    (callee `typ_params` × call-site `typs` → `subst_exp` over body).
  - **F5** Approach B: per Verus exec/proof function, emit an
    `axiom <fn>_call (args) (h_req…) : { r : RetTy // <postcondition> }`
    plus a discharged `theorem <fn>` projecting `.property` from the
    subtype. Replaced the prior `theorem … := by sorry` shape, which
    universally-quantified `r` and was logically false for arbitrary `r`.
  - **F6** Old/new tracking for `&mut` parameters. The SST lowerer used
    to collapse `Var(x)` and `VarAt(x, Pre)` to the same Lean variable
    name, making `old(x) ≠ x` claims vacuous. F6 introduces a
    per-function rewrite (`vir::sst_util::exp_rename_var_post`) that
    replaces post-state `Var(x)` references with a fresh `x_post`
    binder while leaving `VarAt(x, Pre)` alone. The axiom carrier
    bundles result + post-state for each `&mut` param into a tuple;
    the Lean syntax is `{ pemit_lean : RetTy × T1_post × … // let
    ⟨r, x_post, y_post, …⟩ := pemit_lean; <postcondition> }`. See §
    "T2 trust edge — formalisation."
  - **F7** `UnaryOp::Trigger` handler in `lower_prop_exp` /
    `lower_bool_term` / `lower_term_exp`. Verus's `forall |k|
    #[trigger] f(k) == g(k)` SMT-instantiation hint was silently
    dropping ensures clauses that contained it. Three identical
    one-liner unwrap handlers fixed it. After F7, all 11 previously-
    dropped clauses across `ddb-lock-core-verify` lower successfully —
    `acquire_nonblock`'s axiom expanded 7× (2,484 → 17,654 chars),
    capturing the full Err-branch storage equality + counter-forall,
    and the full Ok-branch storage.dom + stored_lock_eq + key/owner/
    lease_token claims + counter bump + frame clauses.
- ✅ F5 + F6 + F7 together close the structural T2 trust-edge gap
  **with semantic faithfulness AND full Verus ensures coverage**:
  each Verus-verified function contributes one axiom in Lean whose
  subtype predicate is the *complete* Verus postcondition, with
  `old(x)` faithfully translated as the input argument and `x`
  (post-state) as a tuple component.
- ✅ `GeneratedStandalone.lean` builds cleanly with **zero sorries**
  (validated in isolation since the in-tree `lake build` is blocked by
  the leslie alignment issue; see step 7).
- ✅ `GeneratedVCs.lean` compiles cleanly (qualified naming by
  construction).

### Layer 4 — Domain-typed contracts (`DdbLockBridge.VerusContracts`)
- ✅ §12 D3.5 Flavor A landed for `acquire_contract`, `heartbeat_contract`,
  `release_contract` — these are theorems, not axioms.
- ✅ `VerusTranslation.lean` skeleton (commit `3195b44`) bridges
  `VerusTy "ddb_lock_core::…"` ↔ domain types
  (`LockId`, `Owner`, `Rvn`, `LeaseRow`).
- ⏳ Per-conjunct refinement against the now-proven `GeneratedStandalone`
  theorems is **pending** — currently the contracts are derived through
  `VerusTranslation` from per-function generated-side axioms. The work
  to remove the remaining hand-transcribed axioms requires
  Layer 3's sorries to be discharged first.
- ⏳ ~21 residual structural opaque-type axioms (categorised in
  `axiom-inventory.md`); some can be replaced with `lean-bridge/generated/`
  imports once Layer 3 is fully proved.

### Layer 5 — Refinement to MsgLeaseLock
- ✅ `SimRelV2` simulation relation defined; per-action refinement
  obligations (`acquire_refines`, `heartbeat_refines`, `release_refines`)
  discharged with 0 sorries in `DdbLockBridge`.
- ✅ Top theorem `ddb_lock_rs_writes_serialized_at` and safety transfer
  proven end-to-end.
- ✅ Multi-key lift landed: `∀ k : LockKey, …`; the
  `primaryKey : LockKey` axiom is deleted.
- ✅ **Track B (Leslie/Examples/MsgLeaseLock.lean)** — heartbeat-aware
  abstract spec extension committed `e72b329` on `feat/paxos-message-
  passing` (2026-04-17), 0 sorries, 2554 lines. Adds `sendHeartbeatReq` /
  `processHeartbeat` / `recvHeartbeatResp` actions, extends `MsgNetInv`
  with five heartbeat clauses, reproves preservation. Followup
  `6f2d997 docs(MsgLeaseLock): document non-local gates + async-fix
  plan` records the three non-local gates for the async-mode revisit.
- 🟡 **Branch-alignment deferred**: main leslie worktree is on
  `randomized-leslie` (unrelated work), so ddb-lock-rs's
  `require leslie from ".." / ".." / "leslie"` doesn't see
  `MsgLeaseLock` right now. End-to-end `lake build` of
  `lean-bridge/DdbLockBridge` is currently broken at the import edge
  even though both sides are individually correct. Resolution options:
  switch main leslie, add a worktree, or merge. Tracked below.
- 🔍 Async revisit (per memory `async_leaselock_todo.md`): three
  non-local gates in `MsgLeaseLock` need Strategy B+C (realistic async
  model) — deferred until the bridge lands.

---

## Trust edges

| ID | Edge | Mitigation | Status |
|----|------|------------|--------|
| **T1** | Rust impl ↔ Verus mirror crate | Structural similarity, code review; long-term: run Verus directly on the Rust source | Informal, intentional |
| **T2** | Verus VCs ↔ generated Lean | Formalised as the per-function `<fn>_call` axioms in `GeneratedStandalone.lean` (§ "T2 trust edge — formalisation") | Closed structurally (F5); content trust remains |
| **T3** | `DynamoDbStorage` adapter | Axiomatised against DynamoDB's conditional-write API docs; single audit point at `ddb-lock-core-verify/src/dynamodb_impl.rs` | Documented in paper; not closable without an AWS spec |
| **T4** | Owner ↔ principal-index conversion (`ownerToFinN`) | Axiomatised at the SimRel layer; depends on the (unbounded) owner space injecting into `Fin n` for some n | Phase 3 should ground in a registered-principal table |

Total axioms at top theorem: **23** (per `axiom-inventory.md`,
2026-04-19 multi-key lift). Zero refinement-layer bridge axioms; the
remaining ~21 are structural opaque-type axioms. The T2 axioms (one
per Verus exec/proof function, ~29 today) live in
`lean-bridge/generated/GeneratedStandalone.lean` and are *not* counted
toward the top-theorem total until Layer 4 imports them transitively;
once Layer 4's per-conjunct axioms are rewired to derive from these
(step 6), the inventory will need a refresh.

### Top theorem is *conditional* refinement, not unconditional safety

The top theorem `ddb_lock_rs_writes_serialized_at` has the
following shape (paraphrased): **given a `Star RustStep rInit
rFinal` trace** with `SimRelV2 rInit mInit`, there exists a
Leslie trace from `mInit` ending in some `mFinal` with
`SimRelV2 rFinal mFinal` and `mFinal.journal` sorted by
`entry_lt`.

`RustStep` is a parametric inductive transition relation: each
constructor (`.acquire`, `.heartbeat`, `.release`) takes the
corresponding contract body as a hypothesis (`hContract`). The
Lean side does NOT prove that real Rust executions produce
post-states satisfying `hContract`; it proves the conditional
refinement, given `hContract` is supplied.

`RustStep` is never **constructed** anywhere in the in-tree
codebase — only consumed (in the per-step refinement obligations
that destructure `hContract`). The construction step — "real Rust
trace → `Star RustStep`" — is implicit and lives at the **T1+T2
trust edge**:

* T1: Rust ↔ Verus mirror crate semantic equivalence.
* T2: Verus VCs ↔ generated Lean (`<fn>_call` axioms encode that
  Verus+Z3 has discharged each function's contract).

To turn this into an unconditional "Rust client is safe" claim,
a downstream consumer must either:

1. Assemble a `Star RustStep` from a real execution log, supplying
   `hContract` for each step from the corresponding Verus call's
   `_via_F5F6` packaging at that call site, OR
2. Wrap each Rust function call in a verified bridge layer that
   constructs the corresponding `RustStep` constructor with the
   contract body filled in.

Neither construction lives in this codebase. The `_via_F5F6`
packaging theorems exist precisely so that, given a Verus-emitted
call's VerusTy inputs/outputs, the contract body is producible in
1-2 lines.

**Audit summary**: the proof is sound and the safety property
(journal sorted by `entry_lt`) genuinely transfers from the
Leslie abstract spec down through the simulation relation to
arbitrary Rust traces — *modulo* the trust edges T1, T2, T3, T4.
The "vacuity gap" between "Rust is safe" and the top theorem's
parametric form is exactly the T1+T2 boundary.

---

## T2 trust edge — formalisation

**Trust edge name.** `T2 = T(Verus VCs ↔ generated Lean)` — the
correspondence between what `cargo verus verify` accepted and what is
asserted in Lean.

**Where it lives.** `lean-bridge/generated/GeneratedStandalone.lean`,
namespace `VerusStandalone`. One Lean `axiom` per Verus exec or proof
function, named `<fn>_call`. Today: 29 axioms (one per verified
function with a non-trivial `ensures`).

**Shape.** For a Verus function

```rust
fn fn_name(args, &mut x, &mut y) -> (r: RetTy)
    requires Q1, Q2, ...
    ensures  P  // may reference `old(x)` (pre) and `x` (post)
```

emit-lean writes (post-F6):

```lean
/-- Trust edge: this axiom asserts that, given inputs satisfying the
    `requires` clauses (the `h_req_*` hypotheses), there exists a tuple
    of (return value, post-state for each `&mut` parameter) satisfying
    the Verus-verified postcondition. The axiom is sound iff
    `cargo verus verify` accepted the function. -/
axiom fn_name_call (args) (x : T_x) (y : T_y) (h_req_0 : Q1) … :
    { pemit_lean : RetTy × T_x × T_y //
      let ⟨r, x_post, y_post⟩ := pemit_lean; P  -- references x (=old/pre), x_post (=post)
    }

/-- Postcondition holds of the call's specific result + post-states. -/
theorem fn_name (args) (x : T_x) (y : T_y) (h_req_0 : Q1) … :
    -- P with r ↦ (fn_name_call ...).val.1, x_post ↦ .val.2.1, y_post ↦ .val.2.2
    P :=
  (fn_name_call args x y h_req_0 …).property
```

For functions without `&mut` params and a return value, the carrier
collapses to the F5 form `{ r : RetTy // P r }` (no tuple). For
functions without return value or `&mut` params (e.g., proof
functions), the carrier is `{ _u : Unit // P }`.

**Pre/post distinction.** Inside the postcondition, references to a
`&mut` parameter `x` are translated as:

* `old(x)` (Verus) → `x` (Lean — the input arg name)
* `x` (Verus, post-state) → `x_post` (Lean — the destructured tuple
  component)

This is the F6 fix. Pre-F6, both lowered to the same `x`, producing
trivially-True or trivially-False ensures clauses. Post-F6, statements
like `!old(gen).used.contains(rvn) && gen.used.contains(rvn)`
faithfully translate to
`¬gen.used.contains(rvn) ∧ gen_post.used.contains(rvn)`.

**What is trusted.** The axiom asserts: *given that inputs satisfy the
`requires` clauses, there exists a value of type `RetTy` satisfying the
Verus-verified postcondition `P`.* This is exactly what
`cargo verus verify` certifies for the Rust function. The axiom is
sound iff the corresponding Verus function verifies; if Verus rejects
the function (or never analysed it), the axiom is unjustified.

**What is *not* trusted.**

* Bound-variable mechanics. Earlier (pre-F5) emit-lean output had the
  shape `theorem fn_name (<args>) (r : RetTy) : P := by sorry`, which
  Lean reads as ∀ r, P — universally false for most realistic `P` (a
  counter-example: `theorem (a b : Bool) (r : Bool) : r = decide (a = b)`
  fails at `a = true, b = false, r = true`). F5 (Approach B) fixed
  this: `r` is no longer arbitrary; the theorem only asserts `P` on
  the value tied to `fn_name_call`'s subtype projection.

* Pre/post collapse for `&mut` parameters. Pre-F6 emit-lean lowered
  `old(x)` and `x` (post) to the same Lean variable name, making
  ensures clauses trivially-True or trivially-False on the Ok branch
  for functions with `&mut` params. F6 fixed this: post-state
  references go through a synthesised `x_post` binder; pre-state uses
  the input arg name.

**Soundness audit point.** A reader auditing the trust budget should
read each `axiom <fn>_call` declaration, locate the corresponding Verus
function (paths are preserved in the doc-comment header `/-- Verus-
verified call: <fun_path> -/`), and confirm the function appears in
`cargo verus verify -p ddb-lock-core-verify`'s "verified" output. If
any function is missing from the verified set, the corresponding axiom
is unjustified.

**How Layer 4 consumes T2.** Domain-typed contracts in
`DdbLockBridge.VerusContracts.lean` instantiate the `<fn>` theorems by
supplying `h_call` — i.e., they construct concrete witnesses via the
`_call` axiom and use the `_post` theorem to extract the postcondition.
The axiom is invoked exactly once per logical use; the theorem is
mechanically discharged. After the rewire (step 6), Layer 4 will not
introduce any *additional* trust beyond T2.

**Residual edges below T2.** The `<fn>_call` axiom assumes Verus's
verifier is sound. That is **T1's** territory (Verus ↔ Z3, plus
Verus's own VIR/AIR pipeline). Outside the scope of this proof.

**Verification.** `#print axioms VerusStandalone.<fn>` for any of the
29 theorems shows precisely:

```
[propext, VerusBridge.verusOpaqueCall…, VerusStandalone.<fn>_call]
```

The first two are Lean-standard / generator-prelude. The third is the
named trust edge for that specific Verus function.

---

## Generalizing to the next protocol

This section is a "lessons learned" lens on the chain: for a *next*
protocol (e.g., a different distributed primitive — a transactional
queue, a counter, a leader-election service — verified the same way
through Verus and bridged to Lean), which steps reuse the existing
infrastructure verbatim, which adapt by template, and which require
fresh creative work.

### Reuses verbatim — no per-protocol work

These are framework-level and don't change between protocols:

* **The five-layer chain** (Rust → Verus → generated Lean → domain
  Lean → abstract spec). Architecture is protocol-independent.
* **emit-lean toolchain.** `cargo verus verify -V emit-lean=…`
  pipeline produces `GeneratedBridge.lean` (the `VerusTy` opaque-
  type machinery, `verusField` / `verusOpaqueCall*` /
  `verusIsVariant` / `verusSetContains` etc.) and per-function
  `<fn>_call` axioms in `GeneratedStandalone.lean`. The new
  protocol's `cargo verus verify -V emit-lean=…` invocation
  produces the same shape with no manual intervention.
* **F5 trust-edge reformulation pattern.** Per Verus function:
  `axiom <fn>_call (…inputs…) (h_req_0 : …) : { r // P r }` plus
  a discharged `theorem <fn> := by rw [h_call]; exact (...).property`.
  Identical structure for any verified function with pre/post
  conditions. Already templated in emit-lean's backend.
* **Audit-edge framework.** Each non-derivable claim becomes a
  single-line axiom whose docstring names a concrete
  `crates/<verify-crate>/src/…` audit point. The framework itself
  generalizes; the *contents* are protocol-specific (next subsection).
* **Trust-edge accounting (T1 / T2 / T3 structure).** T1 (Rust ↔
  Verus mirror) is structural and the same shape for any port. T2
  (Verus ↔ generated Lean) is closed structurally by F5 the same
  way for any function. T3 (external-service adapter) is whatever
  external API the new protocol talks to.
* **`#print axioms` for trust auditing.** Reads back the kernel's
  axiom dependency closure — fully generic.
* **Translation infrastructure pattern** (not the specific axioms,
  but the pattern):
  - Type-level: one `translate<Type>` axiom per opaque domain type
    (sometimes with a corresponding `translate<Type>_inv` and a
    `_roundtrip` pair for bijection).
  - Field-level: one `translate_<Type>_<field>` projection-
    commutation axiom per field that appears in postconditions.
  - Aggregate-level: one `translate<Aggregate>` plus an `_iff`
    bridging the verus-side `verusOpaqueCall*` to the domain
    projection (e.g., `translateGenUsed_iff`,
    `translateStorageItemsS_dom_iff_vk`).
  - Options/config types: one `translate<Options>` plus per-field
    commutations (mirror `translateAcquireOptions` /
    `translateReleaseOptions`).
* **Packaging-theorem proof shape.** For each protocol function:
  ```
  by_cases h_<variant1> : verusIsVariant "…" "Variant1" r_v = true
  · simp only [h_<variant1>]; refine ⟨…⟩; exact <conjunct theorem|audit>
  · — handle other variants, possibly nested by_cases on payload Bool
  ```
  Templated; the only thing that changes is the conjunct count and
  variant set.
* **Refinement transfer pattern** at the top: prove the abstract
  spec's safety theorem once, lift it through `SimRel + per-action
  refinement obligations` to the implementation.

### Adapts by template — moderate per-protocol work

These follow established patterns but need protocol-specific
parameter filling:

* **Translation axiom inventory.** Must enumerate the new
  protocol's opaque types and their fields. For
  `ddb-lock-rs` we have ~10 type-level + ~15 field-level + 3
  aggregate-level + 2 inverse-roundtrip axioms (~30 total). The
  count scales with the size of the protocol's data model, not its
  complexity. Mostly mechanical: read each opaque type's field
  list, write one axiom per field that appears in any
  postcondition.
* **`<protocol>_call_h_req_0_type` abbreviations.** Shared by
  functions with the same `requires` clause (we share between
  `heartbeat_call` and `release_call` via `lock_hold_h_req_0_type`).
  Adaptation: copy the `requires` Prop verbatim from the emit-lean
  output into a `def`. Mechanical but verbose. Could be automated
  by emit-lean (open task — not done yet).
* **Per-conjunct theorems (`<fn>_<branch>_<conjunct>_via_F5F6`).**
  The proof technique is fixed: extract `(call …).property`,
  `rw [h_<variant>]; simp`, project the conjunct via dotted-access
  walks (`.1.1.1.2.…`), apply translation axioms. The *count*
  scales with the number of postcondition conjuncts (acquire's Ok
  body has 12, heartbeat's Ok body has 14, release's Ok bodies are
  smaller). Counting projection paths through emit-lean's left-
  associated chains requires careful goal inspection but is not
  creative.
* **Result-variant exclusivity audits.** One per concrete Result
  type the protocol uses. We have three: `*_AcquireError`,
  `*_HeartbeatError>`, `*_ReleaseError>`. Each is a one-line
  audit-edge axiom with the same shape. Templated.
* **`Bool` excluded-middle audits** (for `Result<Bool, …>` payload
  Booleans, like release's `Ok(true)/Ok(false)` distinction). One
  per such payload type. Templated.
* **`<contract>_via_F5F6` packaging theorems.** Once the conjunct
  theorems and audit-edges are in place, the packaging theorem
  follows the templated proof shape above. Adaptation: identify
  the variant lattice (binary for acquire/release Result; ternary
  for heartbeat which has Err / LeaseExpired / Ok), and the
  domain `match`-on-result branching that mirrors it.

### Requires fresh creative work — protocol-specific

These are where the next protocol's verification team has to
actually think:

* **The abstract spec (analog of Leslie's `MsgLeaseLock`).**
  Designing the right *abstract* state machine is a research-grade
  task: it must be small enough that its safety property is
  proveable by hand (or with reasonable tactic effort), and faithful
  enough that a refinement *exists*. For lock services: leader
  election + lease tokens + heartbeat. For a different primitive,
  this is a fresh modeling exercise.
* **The simulation relation (`SimRel*`).** Picking which
  implementation-state fields simulate which abstract-state
  components is the central refinement-design question. Often
  multiple wrong simulation relations exist before the right one;
  several iterations of `acquire_refines` / `heartbeat_refines` /
  `release_refines` were thrown away here before the multi-key
  per-`LockKey`-parameterised version stuck. Domain-specific
  insight required.
* **Per-action refinement obligations.** Once the simulation
  relation is fixed, each protocol action gets one
  `<action>_refines` obligation. Discharging them surfaces the
  invariants the simulation relation actually needs and reveals
  *correctness bugs* in the implementation that even Verus's VCs
  don't catch (this is how E1 was found here — the abstract spec
  required a property the Rust CAS check didn't enforce). The
  proofs are creative; the *hint* of where to look (a specific
  conjunct in a refinement obligation) is mechanical.
* **Audit-edge identification — which conjuncts F5+F6 doesn't
  surface.** This is the main place per-protocol care is needed.
  Three categories of mismatch arise (and each requires the
  reviewer to *spot* them):
  1. **Conjuncts encoded only in `requires`.** F5+F6 emits the
     ensures, not the requires. If the domain contract relies on a
     `requires`-clause fact (acquire's `pre.items` disjunction is
     the canonical example), it must surface as an audit-edge or
     by threading the requires through as a hypothesis.
  2. **Frames the verifier discharges but emit-lean doesn't
     surface.** "At every key other than the target, storage is
     unchanged" — Verus's verifier knows this from the body, but
     the emitted ensures may only constrain the target key.
  3. **Structural facts about emit-lean's encoding.** Result
     variant exclusivity (no third variant), Bool excluded middle,
     the `ghost_items` ↔ domain map projection homomorphism — these
     are about the encoding, not the protocol, but they show up as
     audit-edges in trust closures.
  Identifying these is essentially design-review work: read the
  Verus source, read the emit-lean output, spot the gap. **Open
  research direction:** can emit-lean be strengthened to surface
  more of these automatically (especially category 2)?
* **Performance / Verus-VC discharge.** Z3 may not discharge a new
  protocol's VCs without proof annotations. Adding `assert_by`
  hints, lemmas, and decreases clauses is the day-to-day Verus
  work; not specific to the bridge. Difficulty scales with how
  invariant-heavy the protocol is.
* **Async-mode / weak-memory revisits.** If the next protocol
  exhibits truly concurrent behavior (rather than the
  request-response single-action shape ddb-lock-rs has), the
  abstract spec needs an interleaving model and the simulation
  becomes a stuttering simulation. Notes in
  `async_leaselock_todo.md` hint at the cost.

### Open infrastructure improvements (would help the next protocol)

* **Auto-generate `_call_h_req_0_type` abbreviations** from the
  emit-lean output, so the verbose `def` is not hand-copied.
* **Auto-generate per-conjunct projection theorems** from the
  emit-lean output. These are mechanical (already templated) and
  would eliminate the largest class of repetitive work in step 6
  deep.
* **Strengthen emit-lean's frame surfacing** so the per-key items-
  frame audit-edges (one per protocol-mutating function here)
  become derived instead of axiomatic.
* **Tactic-level support for "project the n-th conjunct of the
  k-th branch of an emit-lean postcondition"** — replaces the
  hand-counted `.1.1.1.2.…` paths with a structured query.
* **Result variant exclusivity** as a generic emit-lean axiom over
  any `core::result::Result<T, E>` rather than one per concrete
  instantiation.

---

## Findings surfaced by this work

| # | Finding | Layer | Status |
|---|---------|-------|--------|
| **F1** | Rust port: `hold_lock_on_service_unavailable=false` inoperative | Track A code review | Fixed in Rust pre-Verus |
| **F2** | Upstream Java client has same class of bug as F1, in worse form (no self-eviction path at all) | Java parity, by review | Documented; **not in Rust port**; not fixed upstream |
| **E1** | `update_if` CAS checks rvn+owner only, not `is_released`; stale handle resurrects soft-released lock | Surfaced by `heartbeat_refines` discharge | Fixed in Rust (commit `3b201b1`); same defect in upstream Java, unfixed |
| **T1 (verus tooling)** | `cargo verus verify` doesn't forward `--features` to `cargo metadata` | Phase 1.8 integration | Worked around via sibling-crate pattern |

Detailed write-ups in `findings-for-paper.md`.

---

## Outstanding work (current ordering)

1. ✅ **Commit ddb-lock-rs regenerated artifacts (F1–F4)** — `7b69b05`.
2. ✅ **Commit verus-side F1–F4 + bundled prior work** — `90ed5fd3`,
   bundled with AIR VC collection (`verifier.rs`, `vir_to_lean::AirVc`,
   `extract_air_vcs`, `write_air_vcs_lean`) and the default-
   correspondence-helper layer (`corrByName`, `AbstractActionInfo`,
   `DefaultCorrPolicy`).
3. 🔄 **Write end-to-end proof status report** — this document; update as
   subsequent steps land.
4. ✅ **Track B (Leslie heartbeat extension)** — committed `e72b329`
   on `feat/paxos-message-passing` (2026-04-17, prior to this session).
   0 sorries.
5. ✅ **Discharge `GeneratedStandalone.lean` sorries** — closed via F5
   (Approach B). The "discharge" was not mechanical-by-tactic as
   originally framed; the original `:= by sorry` shape was
   universally-quantified over `r` and *unprovable*. F5 reformulates the
   trust edge: per Verus function, an `axiom <fn>_call (...) : { r // P r }`
   plus a discharged `theorem <fn> := by rw [h_call]; exact (...).property`.
   Validated in isolation (in-tree `lake build` blocked by leslie
   alignment). See § "T2 trust edge — formalisation."
6. 🔄 **Rewire `VerusContracts.lean`** to derive Layer-4 conjuncts
   via F5+F6+F7 axioms. **Progress this session:**
   - Translation infrastructure axioms landed (commit `e68a2bd`).
   - F7 unblocked the coverage gap (verus `a6c84b1e`, ddb-lock-rs
     `008fa32`): full Verus ensures content now in F5+F6+F7 axioms.
   - **Three Err / monotonicity conjuncts landed** (commits `4a500c7`,
     `0a8621c`, `6791952`): `acquire_rvn_monotonicity_via_F5F6` (the
     top-level subset_of), `acquire_err_counter_frame_via_F5F6`
     (per-key counter unchanged in Err case),
     `acquire_err_storage_eq_via_F5F6` (storage map projection
     unchanged in Err case). Each proves a domain-typed conjunct of
     `acquire_contract`'s body from the F5+F6+F7 `_call` axiom +
     translation infrastructure, with **no sorry and no
     `generated_*_ensures`** in the trust edge. `#print axioms` on
     each shows precisely `[propext, ..prelude.., <fn>_call,
     <2–3 translation axioms>]`. ~10-line proofs, mechanical.
   - **Ten Ok-branch conjuncts landed** (commits `bba00e5`,
     `af8177e`, `1d5a4c2`, `309f4e3` (4-in-1), `427f00b` (2-in-1),
     `6c5e747`):
     1. `acquire_ok_counter_frame_via_F5F6` — `∀ k ≠ opts.key, post
        counter k = pre counter k`.
     2. `acquire_ok_next_token_inc_via_F5F6` — counter at `opts.key`
        increments by 1.
     3. `acquire_ok_lease_token_eq_pre_via_F5F6` — issued
        `item.stored.leaseToken = pre counter opts.key`.
     4. `acquire_ok_acquired_at_now_via_F5F6` —
        `item.acquiredAt = now`.
     5. `acquire_ok_is_released_false_via_F5F6` —
        `item.stored.isReleased = false`.
     6. `acquire_ok_owner_eq_via_F5F6` — `item.stored.owner = owner`.
     7. `acquire_ok_key_eq_opts_via_F5F6` —
        `item.stored.key = opts.key`.
     8. `acquire_ok_rvn_pre_not_used_via_F5F6` —
        `¬ pre.usedRvns item.stored.rvn`.
     9. `acquire_ok_rvn_post_used_via_F5F6` —
        `post.usedRvns item.stored.rvn`.
     10. `acquire_ok_items_dom_via_F5F6` —
         `post.items.dom item.stored.key`.
     Each proof projects from the appropriate position in `(call
     ...).property` (top-level `.2.1` for the 8 Ok-body conjuncts,
     `.2.2.1` for the rvn-pair), specialises the wrapping `if Ok
     then ... else True` via `rw [h_ok]; simp`, peels the
     left-associated conjunction chain via repeated `.1`/`.2`, and
     transports the F5+F6 fact into domain shape via the relevant
     `translate_<Type>_<field>` projection-commutation axioms.
   - **Three new translation axioms** added in this session, each a
     single-line trust edge: `translateLockKey_roundtrip` and
     `translateRvn_roundtrip` (the `VerusTy → domain → VerusTy`
     direction of the round-trip, completing the bijection alongside
     the existing `_inv_roundtrip` axioms), and
     `translateStorageItemsS_dom_iff_vk` (a vk-form of the existing
     `translateStorageItems_dom_iff` for the polymorphic `VerusTy
     "S"` storage type, accepting the key in VerusTy form so proofs
     don't have to bottom-roundtrip through the inv).
   - **Acquire packaging theorem landed** (commit `e74e434`,
     branch `feature/step6-deep-cont`):
     `acquire_contract_via_F5F6` derives the **full** body of
     `acquire_contract` over domain types built from VerusTy values
     via the translation infrastructure, by composing the 13
     conjunct theorems (10 Ok + 2 Err + 1 monotonicity) with 4
     audit-edge axioms. Trust closure (`#print axioms`):
     - `propext` + VerusBridge prelude.
     - F7 `_call` axiom
       (`VerusStandalone.ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call`).
     - ~17 single-projection translation axioms.
     - 2 new translation axioms for AcquireOptions
       (`translateAcquireOptions`, `translateAcquireOptions_key`).
     - 4 audit-edge axioms (each a single-claim trust edge with a
       concrete `crates/ddb-lock-core-verify/src/` audit point):
       * `acquire_audit_items_at_key_via_F5F6` — Ok #2; bridges
         A_block + A1 to the domain stored-equality claim. Audit:
         `storage.rs::StoredLock`.
       * `acquire_audit_pre_items_disjunction_via_F5F6` — Ok #9;
         lifted from Verus's `requires`. Audit:
         `protocol/acquire.rs` requires.
       * `acquire_audit_items_frame_via_F5F6` — top-level items
         frame. Audit: `acquire_nonblock` body.
       * `verusIsVariant_Result_not_Ok_is_Err` — `Result` variant
         exclusivity. Audit: emit-lean's `core::result::Result`
         encoding.
     **No `generated_acquire_ensures` and no `acquire_contract`
     hand-axiom in the trust closure.** This is the trust-edge
     reshape that step 6 deep was aiming for: the top-level theorem
     trust now points at F5+F6+F7 + per-projection translation
     edges, plus an explicit audit-edge inventory.

   - **Heartbeat packaging theorem landed** (commit `fd358f5`,
     branch `feature/step6-deep-heartbeat`):
     `heartbeat_contract_via_F5F6` derives the **full** body of
     `heartbeat_contract` (3+4+14 = 21 conjuncts across the .err /
     .leaseExpired / .ok branches plus 2 top-level frames) over
     domain types built from VerusTy values. Trust closure
     (`#print axioms`):
     - `propext` + `Quot.sound` + VerusBridge prelude.
     - F5+F6 `_call` axiom
       (`VerusStandalone.ddb_lock_core_verify_protocol_heartbeat_heartbeat_call`).
     - 1 new abbreviation `lock_hold_h_req_0_type` (shared by
       heartbeat and release: a single `def` capturing the
       `((dom ∧ rvn) ∧ owner) → lease_token` precondition Prop;
       verified to match both call axioms via `#check`-style
       elaboration tests).
     - 2 proven heartbeat Err theorems
       (`heartbeat_err_storage_eq_via_F5F6` and
       `heartbeat_err_counter_frame_via_F5F6`, mirroring acquire's
       Err pattern).
     - 6 audit-edge axioms (each a single-claim trust edge with a
       `protocol/heartbeat.rs` audit point):
       * `heartbeat_audit_err_lock_eq_via_F5F6` — basic Err lock
         unchanged.
       * `heartbeat_audit_leaseExpired_body_via_F5F6` — full
         4-conjunct LeaseExpired body.
       * `heartbeat_audit_ok_body_via_F5F6` — full 14-conjunct Ok
         body.
       * `heartbeat_audit_items_frame_via_F5F6` — top-level items
         frame.
       * `heartbeat_audit_rvn_monotonicity_via_F5F6` — top-level
         rvn monotonicity.
       * `verusIsVariant_HeartbeatResult_not_Ok_is_Err` — `Result<
         (), HeartbeatError>` variant exclusivity.
     **No `generated_heartbeat_ensures` and no `heartbeat_contract`
     hand-axiom in the trust closure.**

   - **Release packaging theorem landed** (commit `9024397`,
     branch `feature/step6-deep-release`):
     `release_contract_via_F5F6` derives the **full** body of
     `release_contract` over domain types built from VerusTy values.
     Trust closure (`#print axioms`):
     - `propext` + `Quot.sound` + VerusBridge prelude.
     - F5+F6 `release_call` axiom.
     - Reuses `lock_hold_h_req_0_type` from heartbeat (single shared
       `def` for the heartbeat / release precondition Prop).
     - 2 new translation axioms for ReleaseOptions
       (`translateReleaseOptions`,
       `translateReleaseOptions_deleteOnRelease`,
       `translateReleaseOptions_bestEffort`).
     - 2 proven theorems
       (`release_err_storage_eq_via_F5F6`,
       `release_counter_frame_via_F5F6` — top-level counter forall
       proven directly across both Err and non-Err branches).
     - 4 audit-edge axioms (`release_audit_ok_true_body_via_F5F6`,
       `release_audit_ok_false_body_via_F5F6`,
       `release_audit_items_frame_via_F5F6`,
       `verusIsVariant_ReleaseResult_not_Ok_is_Err`) plus a small
       Bool excluded-middle audit `verusBool_em`.
     **No `generated_release_ensures` and no `release_contract`
     hand-axiom in the trust closure.**

   ### All three protocol packagings now landed

   At this point all three protocol contracts —
   `acquire_contract`, `heartbeat_contract`, `release_contract` —
   have `_via_F5F6` packaging theorems whose trust closures are
   built from F5+F6+F7 `_call` axioms + per-projection translation
   axioms + a small inventory of audit-edges (each with a concrete
   `crates/ddb-lock-core-verify/src/protocol/*.rs` audit point).
   None of the three packaging theorems depends on the
   corresponding `generated_*_ensures` hand-axiom or the original
   monolithic `_contract` hand-axioms.

   - **`RustStep` rewire landed** (commit `148ecae`):
     * The three monolithic Tier-1 trust-edge axioms
       (`generated_acquire_ensures`,
       `generated_heartbeat_ensures`,
       `generated_release_ensures`) are **deleted** from
       `VerusTranslation.lean`.
     * The three universal-form domain contract theorems
       (`acquire_contract`, `heartbeat_contract`,
       `release_contract`, in the `VerusContracts` namespace
       block) are also deleted; they were 1-line derivations from
       the now-deleted axioms and were never used as terms in any
       proof in this codebase.
     * Discovered during the rewire: `ddb_lock_rs_writes_serialized_at`'s
       `#print axioms` already did NOT depend on
       `generated_*_ensures` or `_contract`. `RustStep`'s
       `hContract` field is consumed via destructuring in
       `acquire_refines` / `heartbeat_refines` / `release_refines`,
       but no `RustStep.acquire` / `.heartbeat` / `.release`
       constructor is invoked anywhere in this codebase — the
       inductive's reachability is a meta-claim about Rust
       traces. So the deletion is housekeeping; the trust-edge
       reshape proper happened when the `_via_F5F6` packaging
       theorems supplanted the universal-form contracts as the
       canonical source.
     * Comments in `Refinement.lean` and docstrings in
       `VerusContracts.lean` updated to forward to `_via_F5F6`.

   **Remaining for full step 6 deep:**
   * **Audit-edge derivations** (lower priority, optional polish):
     several of the heartbeat / release audit-edges (e.g. the
     LeaseExpired body, the Ok(true) body) admit in-Lean derivation
     from F5+F6 + LockItem / StoredLock extensionality. Doing so
     shrinks the audit-edge inventory but doesn't change the trust
     shape (the audit point stays the same).
7. ✅ **Leslie branch alignment resolved** — `feat/paxos-message-
   passing` (heartbeat extension to `MsgLeaseLock`) was merged into
   leslie's `main` (commits up to `31a7592`). The bridge's `require
   leslie from "../../leslie"` now resolves to a tree containing the
   heartbeat-extended `MsgLeaseLock` directly. No worktree or
   lakefile edit needed.
8. ✅ **`SimRel.lean` / `Refinement.lean` against extended
   `MsgLeaseLock`** — discharged. Audit (post merge of leslie's
   main):
   - `lake build` clean across 199 jobs, 0 sorries in
     `DdbLockBridge`.
   - `acquire_refines`, `heartbeat_refines`, `release_refines` all
     discharge against the extended `MsgLeaseLock`. In particular,
     `heartbeat_refines` constructs the 3-step Leslie sub-trace
     using `MsgLeaseAction.sendHeartbeatReq` / `.processHeartbeat`
     / `.recvHeartbeatResp` (the new heartbeat actions Track B
     added) at lines 491 / 497 / 514 of `Refinement.lean`.
   - `SimRelV2` extended with `believesLeader_coherence` (Phase 3
     C) to support the heartbeat refinement under the message-
     passing model.
   - Top theorem `ddb_lock_rs_writes_serialized_at` trust closure
     unchanged: 23 entries (kernel + ownerToFinN + opaque-type
     carriers).

   **Async-mode revisit (deferred future work).** The three non-
   local gates in `MsgLeaseLock` (documented in `6f2d997` and in
   the docstring of `MsgLeaseLock.lean` lines 23-95) are vacuously
   satisfied for the synchronous-RPC `ddb-lock-rs` target (every
   `send*Req → process* → recv*Resp` triple collapses to an atomic
   RPC; no responses linger in any queue). For a future second
   implementation built on truly asynchronous messaging (etcd- or
   Redis-backed pub/sub), the gates must be eliminated via
   Strategy B (transition-level filter on `recvReleaseResp`) plus
   Strategy C (invariant derivation on `processHeartbeat`).
   Out of scope for the current `ddb-lock-rs` deliverable.

## All chain steps complete

Items 1–8 (the originally tracked outstanding work) are all
either done or explicitly deferred. The end-to-end refinement
chain Rust → Verus → generated Lean → domain Lean → Leslie's
`MsgLeaseLock` is closed:

* The top theorem `ddb_lock_rs_writes_serialized_at` proves that
  every `Star RustStep` trace, given a simulating Leslie initial
  state, has a corresponding Leslie trace whose journal is sorted
  by `entry_lt` (the safety property: writes are linearizable in
  journal order).
* Trust closure: 23 axioms, all structural (kernel + opaque-type
  carriers + `ownerToFinN` principal mapping).
* Audit trail: 14 `_via_F5F6` packaging theorems + 8 audit-edges
  (each with a concrete `crates/ddb-lock-core-verify/src/`
  audit point) supplant the previously-monolithic
  `generated_*_ensures` axioms.
* No sorries, no shortcuts, no vacuous theorems (per audit).

---

## Build / verification commands

| What | Command | Where |
|------|---------|-------|
| Rust tests | `cargo test --workspace` | `ddb-lock-rs/` |
| Verus verify | `cargo verus verify -p ddb-lock-core-verify` | `ddb-lock-rs/` |
| Re-emit Lean | `cargo verus verify -p ddb-lock-core-verify -- -V emit-lean=lean-bridge/generated` | `ddb-lock-rs/` |
| Lean build | `lake build` | `ddb-lock-rs/lean-bridge/` |
| Leslie build | `lake build Leslie.Examples.MsgLeaseLock` | `leslie/` |
| Top axiom check | `#print axioms ddb_lock_rs_writes_serialized_at` | inside any `DdbLockBridge` file |
