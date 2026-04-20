# Scaling the Refinement Approach: A Retrospective

**Draft v0.1. Written after the multi-key lift (2026-04-20). Intended as paper material and as a technical-design reference for any team attempting refinement proofs at larger scales.**

## Summary

We verified a distributed lock client — 3 protocol functions, ~400 LOC of core Rust, a 7-field simulation relation, 23 axioms at the top theorem. This is a small protocol by distributed-systems standards. This retrospective asks: what happens when we try to scale this methodology to 10×, 100×, or 1000× the size? Which pieces hold up, which break, and what are the investment priorities?

Short answer:
- **The structural pattern scales**: sibling verification crate, ghost-counter grounding, frame-clause non-interference, soundness regression testing, per-call refinement obligations + trace induction. These are linear in the protocol size and stay tractable.
- **The manual infrastructure breaks**: Tier 1 transcription of Verus ensures into Lean axioms, monolithic simulation relation, per-obligation rebuild cost. These are quadratic in the SimRel field count or the contract surface area.
- **Critical investments for 10× scaling**: automated Tier-2 discharge, preservation-lemma library, named-predicate contract factoring, hierarchical SimRel decomposition. None are research-scale, all are engineering investments worth a few person-months.
- **Honest limits**: heavy internal concurrency within a single protocol function, abstract specs that don't factor along an axis, liveness. These are outside our current toolchain's sweet spot.

## What we built (baseline)

Before evaluating scaling, fix the baseline:

| Axis | Our project |
|---|---|
| Protocol functions | 3 (acquire, heartbeat, release) |
| Rust LOC (protocol core) | ~400 |
| Verus VCs | 18 |
| Lean refinement LOC (bridge files) | ~3000 |
| SimRel fields | 7 |
| Per-call obligation LOC | ~300 each |
| Top-theorem axiom count | 23 |
| Abstract-spec fields | ~10 (`MsgLeaseState`) |
| Per-call sub-trace depth | 3 steps (send, process, recv) |
| Storage trait methods | 4 (get, put_if_absent, update_if, delete_if) |
| External trust edges | 1 (DynamoDB `ConditionExpression`) |

Wall-clock: a single engineer, roughly 4-6 weeks of elapsed time including the E1 and soundness-discipline work.

## What's robust

These are the parts we believe generalise: they scale (near-)linearly with the protocol size, they've been stress-tested by the iteration we did on the refinement, and we see no structural reason for them to break at larger scales.

### The sibling verification crate pattern

The production-vs-verification split at the cargo-workspace level is structurally robust. Adding a new protocol function means adding verification annotations to the sibling crate; production engineers never see it. Build times and dependency graphs for production users are unaffected.

Specifically, this scales because it factors `Compiles(CRATE)` from `Verifies(CRATE_verify)` at the package-system layer. The factoring is preserved by any reasonable increase in protocol complexity.

**Caveat.** Shadow-trait maintenance (the manual equivalence between the production `LockStorage` trait and the verified `VerifiedLockStorage` trait) does grow linearly. At 3 methods it's trivial; at 30 methods it becomes a transcription-error surface. See Brittle §1 for mitigation.

### Ghost-counter grounding

The idiom "when the simulation relation requires a semantic correspondence the base layer doesn't preserve, add ghost state that mediates" is a restatement of the classical auxiliary-variables pattern. It scales in principle. In our project it eliminated 2 axioms (the rvn-fresh-matches-nextToken bridge invariants).

Each grounded invariant costs one ghost field and one simulation-relation field. For a large protocol with many such mismatches (many bookkeeping rates where concrete state is finer than abstract), the pattern applies repeatedly, linearly in the mismatch count.

**Generalisation.** Any refinement where concrete-state bookkeeping is finer-grained than abstract-state bookkeeping is a candidate for grounding. The pattern also works in the opposite direction (abstract coarser than concrete) via the reverse construction.

### Frame-clause-based non-interference

The multi-key lift worked because every protocol contract has a frame clause asserting "non-target state unchanged." This scales: protocols with localized effects (one-key, one-principal, one-record) admit frame-clause reasoning trivially. The multi-key top theorem was `∀ k, ...` with each step either refining or stuttering depending on the target key.

**Generalisation.** Any protocol whose operations have a natural target axis (key, principal, session, partition) admits the same decomposition. The trick: Leslie's `ProductSpec.product_refines_component` formalises the pattern at `Spec` level; we replicated it at `Star` level. Both work; both remain sound under composition.

### Soundness regression testing

`SoundnessCheck.lean` cost 20 lines. It caught the Phase 3 D axiom-consolidation bug. It still fails to compile on every subsequent refactor we've landed (multi-key lift, E1 fix, ghost-counter grounding).

This scales *sublinearly*: one `SoundnessCheck_X.lean` per axiom cluster, independent of protocol size. Adding a new axiom cluster adds one file. Checking takes a second per file.

**Generalisation.** Negative regression testing is a standard CI pattern. What's specific here is treating soundness-check files as first-class proof artifacts, maintained alongside the positive proofs.

### Per-call obligations + trace induction

The structural recipe — "prove each protocol call refines the abstract transition; induct over traces; invoke safety transfer" — is classical. It scales because each obligation is independent (one function, one proof) and trace induction is uniform over the step count.

**Caveat.** The *content* of each obligation scales quadratically with the SimRel field count (see Brittle §2). The *structure* of the induction scales linearly.

### Verus discharge as a black box

Z3 discharges each VC independently. For small protocols the discharge time is sub-second; for large ones, some VCs may time out, but most scale well with the protocol's local complexity. We never had to manually prove a VC in Lean (Tier 2). At 10× our scale we expect occasional timeouts on the most-complex protocol functions — an investment but not a methodology break.

## What's brittle

These are the places where naive scaling will produce pain. Each has a mitigation, but the mitigations are engineering work that someone has to do.

### 1. Shape-translation between generated Lean and consumed Lean axioms

This is the biggest scaling risk. To be precise about where the risk lives, the Verus → Lean path currently has two steps:

**Step 1 (deterministic).** `verus -V emit-lean=DIR` is a mechanical tool that emits, for every verified Verus exec-function contract, a Lean theorem stub with `:= by sorry`. The stub's body is the ensures clause translated into Lean syntax: field accesses go through `verusField`, match arms through `verusIsVariant`, storage maps through `VerusMap`. Every conjunct in the Verus source is faithfully present. This step is not a risk — it is deterministic compilation.

**Step 2 (currently manual).** The refinement proof consumes a different file, `lean-bridge/DdbLockBridge/VerusContracts.lean`, containing axioms we hand-wrote. These axioms restate the ensures in the shape of our domain types (`StoredLock : Type` with projection axioms, inductive `AcquireResult`, native `Map`/`Set`) rather than Verus's opaque-wrapper shape (`VerusTy "…"` with `verusField` helpers). The refinement proof's simulation relation and per-call obligations depend on the hand-written shape, not the generated shape.

The risk lives at step 2:
- A missing conjunct in the hand-axiom is a silent weakening of what Verus actually proved.
- A misspelled field-projection axiom may type-check in Lean but refer to a different Verus ensures than the reader thinks.
- A match-arm translation that collapses `Err(Storage(_))` into just `.err` silently loses payload information.

At 3 contracts × 30 conjuncts = 90 conjuncts, hand-inspection catches drift. At 30 × 30 = 900, inspection fails.

**Mitigation: Flavor A — use the generated file directly (committed design).**

We will import `GeneratedStandalone.lean` and `GeneratedVCs.lean` and discharge their sorries mechanically — either via tactic pattern-matching (`decide`, `simp [spec_fn_defs]`, `unfold + rfl` close 80% of the stubs) or by invoking Verus's Z3 witnesses for the remainder. The refinement proof then imports the *generated theorem* rather than our hand-axiom.

This eliminates the shape-translation step entirely. The consumed contract in Lean *is* the contract Verus emitted; there is no second shape to keep in sync.

The cost is architectural: our current refinement proof uses hand-declared opaque types (`StoredLock : Type`) with explicit projection axioms. Migrating to the generated types means either (a) rewriting `SimRelV2` and the three per-call obligations to work directly over `VerusTy "…"` shapes, or (b) writing a translation layer that maps between the two. Option (b) is the smaller lift but trades the elimination of one shape-translation for another.

Investment estimate: 2-4 weeks for a proof engineer familiar with both Verus and Lean. The payoff is that adding a new protocol function adds one mechanically-discharged contract with zero transcription risk. This is the single highest-leverage scaling investment we have identified.

We considered but rejected **Flavor B** (keep the hand-written axioms, add a mechanical equivalence check between the hand-axiom and the generated theorem). Flavor B is a smaller retrofit but preserves two shapes forever. Flavor A removes a shape entirely; it is the right long-term structure.

### 2. Monolithic `SimRelV2`

Our `SimRelV2` has 7 fields. Each per-call obligation's Ok-case constructs a fresh `mPost` and rebuilds `SimRelV2` at the post-state by proving each field. This is ~100 lines per obligation.

At 15 SimRel fields, each obligation becomes ~200 lines; at 30, ~400. Multiplied by 30 protocol functions, this is 12,000 lines of Lean. Still tractable but expensive, and the proofs get unreadable.

**Mitigation: hierarchical SimRel.** Decompose `SimRelV2` into a structure-of-substructures:

```lean
structure SimRelV2 where
  storage   : SimRel_storage    -- holder_eq, leaseActive_eq
  tokens    : SimRel_tokens     -- token_eq, nextToken_coherence, nextToken_counter
  network   : SimRel_network    -- network_clean
  beliefs   : SimRel_beliefs    -- believesLeader_coherence
```

Each sub-relation has its own preservation lemmas. Each per-call obligation only rebuilds the sub-relations it actually modifies (most obligations leave most sub-relations untouched). The Leslie-side `#gen_frame_lemmas` pattern generates preservation lemmas for trivially-unchanged sub-relations.

### 3. Per-obligation sub-trace construction

Each protocol call's success case fires a 3-step Leslie sub-trace (`sendReq; processX; recvResp`). Constructing the sub-trace is ~100 lines per obligation: defining `m1, m2, m3`, proving each step's gate, applying `Star.step` or `Star.trans`.

At 30 protocol functions this is ~3000 LOC of near-duplicated construction. Fragile because:
- Each construction restates the gates separately.
- Copy-paste errors on sub-trace definitions are easy and hard to catch.

**Mitigation: sub-trace constructor library.** Write a `fire_three_step_protocol` gadget in Leslie that takes a request-message constructor, a process-step gate, a response-message constructor, and produces a `Star` of length 3 plus the resulting abstract state. Each refinement obligation invokes the gadget with its specifics. Estimated cost: 2-3 weeks of Leslie-side work; amortises over any future refinement proof.

### 4. External-service trust edges

We have one `external_body` axiom for DynamoDB. Its trust is documented in a single file citing the relevant AWS docs. At 30 protocol functions touching S3, SQS, Kinesis, and other services, the trust edges multiply — each one is a new file, each with its own docs-citation surface.

Brittle because:
- Each service's documentation changes independently; an axiom that was sound in year N may be silently unsound in year N+1.
- No mechanical link between our axiom and the vendor's spec.

**Mitigation: trust-edge registry.** A canonical `docs/axiom-registry.md` listing every external-service axiom, its categorisation, its justification, and its last-audit date. CI cross-checks that every axiom mentioned in any `#print axioms` output appears in the registry. Not a perfect solution — vendor docs can still drift — but makes the trust surface auditable.

### 5. Hand-crafted SimRel design

Designing `SimRelV2` is creative work. Each field represents a design choice (what to track, how to relate Rust state to Leslie state). We iterated on it — the Phase 3 D bug was a SimRel-related miscalculation.

For larger protocols, SimRel design is harder because:
- The abstract spec is richer (more fields to relate).
- Rust state has more ghost dimensions (counters, per-principal state, logs).
- Invariants are subtler.

Brittle because there's no tooling to derive SimRel from the specs. It's pure human engineering.

**Mitigation: design heuristics + synthesis tooling.** Heuristics: "one SimRel field per abstract-state field; one preservation invariant per concrete action; one global invariant per shared resource." Synthesis tooling (long-term): from an abstract-state type + a Rust-state type, derive a skeleton SimRel with placeholders for the human-interesting projections. This is research-scale but aligned with recent work on invariant synthesis.

## Ways to scale

### Investment priority 1: Tier 2 discharge

Discharging the `emit-lean` sorries mechanically is the single highest-leverage scaling investment. It:

- Eliminates the manual-transcription risk that grows quadratically in contract surface.
- Turns the Lean axiom inventory from hand-coded to tool-emitted.
- Makes contract updates (change Verus → re-emit Lean → re-verify) a single-command workflow.

What's needed: a Lean tactic library that mechanically discharges the common contract-stub shapes (`decide`, `simp [spec_fn_defs]`, `unfold + rfl`). 80% of sorries are closable by one of these three; the remaining 20% need hand proofs but are more tractable than hand-written axioms.

Cost estimate: 2-4 weeks for a proof engineer familiar with Verus and Lean. Payoff: enables 10×-scale protocols without a proportional increase in transcription risk.

### Investment priority 2: preservation-lemma library

Build a catalog of reusable preservation lemmas:

- `action_X_preserves_frame_non_target_keys`
- `action_X_preserves_counter_at_k`
- `action_X_preserves_stamped_token`
- `action_X_preserves_message_count`

Each lemma is proved once; invoked once per refinement obligation. A protocol with 30 functions reuses the same preservation lemmas as one with 3 — the library grows only when the abstract-spec structure changes.

Cost: ~1-2 person-weeks for the initial library seeded from our current proofs; grows incrementally.

### Investment priority 3: named-predicate contracts

Instead of inline 20-conjunct ensures blocks, define named spec predicates:

```rust
pub open spec fn preserves_frame<S: VerifiedLockStorage>(
    old: S, new: S, k_target: LockKey) -> bool { ... }

pub open spec fn stamps_token(storage: S, new_lock: StoredLock) -> bool { ... }

pub open spec fn bumps_counter_at(old: S, new: S, k: LockKey) -> bool { ... }
```

Each contract is then a conjunction of named predicates. Benefits:
- Readability: reader sees the structure, not the details.
- Compositional: a new contract is a combination of existing predicates.
- Maintenance: one predicate change propagates.

This is purely a Verus-side refactor; no Lean-side change required.

Cost: ~1 week refactor for existing protocol functions. Pays off whenever a new function is added.

### Investment priority 4: hierarchical SimRel

Decompose `SimRelV2` into a product structure. Each per-call obligation only rebuilds the sub-relations that changed. Frame-clause reasoning handles the rest.

Cost: 2-3 weeks redesign + re-proof. High near-term cost; high long-term leverage. Recommended *before* scaling past a protocol with 10 functions.

### Investment priority 5: Leslie composition infrastructure

Leslie already has `ProductSpec.product_refines_component` (we didn't use it formally; we mirrored its reasoning). For larger protocols, use Leslie's composition gadgets directly:

- `Layers.lean` for sequential composition (A refines B refines C).
- `Gadgets/ProductSpec.lean` for independent-component composition.
- `Cutoff.lean` for systems with symmetric-principal reduction.

Scaling strategy: restructure the Rust-side refinement into a form that Leslie's gadgets apply to directly. This turns "manual per-key induction" into "one Leslie lemma invocation."

Cost: research-ish, 1-2 months. Pays off for protocols that match the gadgets' shapes.

### Investment priority 6: cross-assistant CI

Single CI job: `cargo test && cargo verus verify && lake build && lake env lean SoundnessCheck.lean`. The last should fail. Run on every PR.

For larger projects with longer discharge times, split into stages: fast path (cargo test + SoundnessCheck) on every PR; Verus + Lean verification nightly.

Cost: ~1 day CI setup. Standard engineering.

### Investment priority 7: documented trust-edge registry

Central file listing every axiom with trust justification. CI guard: fail if `#print axioms` output has entries not in the registry.

Cost: ~1 day + ongoing discipline. Not optional at scale; without it, the TCB is no longer inspectable.

## Where scaling will not go smoothly

### Heavy internal concurrency within a protocol function

Our protocol functions are pure synchronous Rust. A function like `acquire_blocking` has a bounded loop but no threading primitives. For protocols where a single "protocol call" internally spawns threads, uses async/await with interleaved state, or contains lock-free data structures — our approach doesn't apply directly.

Verus has primitive support via `AtomicInvariant` and tokenised state machines, but these are substantially harder to use than the Hoare-style ensures we rely on. A Raft-like protocol where a leader's `appendEntries` call runs concurrently across followers would be at the edge of current tooling.

**What scales**: protocols where per-call logic is sequential.
**What doesn't**: protocols where per-call logic is concurrent.

Workaround: keep concurrent layers *above* the verification cut, as we did with `ddb-lock-client`. Verify the per-call protocol layer; axiomatise the threaded wrapper. This is a scope-limiting decision, not a methodology break.

### Abstract specs that don't factor

Our `MsgLeaseLock` has state that factors by `LockKey`. This is what enables multi-key generalisation. A Paxos-style spec with global acceptor/proposer/learner state doesn't factor this way — different roles interact nonlocally.

**What scales**: abstract specs with a natural factoring axis (key, principal, session).
**What doesn't**: specs with global invariants requiring cross-axis reasoning.

Workaround: identify the layering in the abstract spec. Paxos has it (single-decree → multi-decree); Raft has it (single-log → multi-log); even if the top-level spec is unfactored, its proof usually decomposes into factored sub-theorems. Align the Rust implementation's structure with the spec's factoring.

### Liveness

Our proof is safety-only. Adding liveness (every acquire eventually succeeds under fair scheduling; every heartbeat fires before lease expiry) requires temporal logic tracing beyond what we've built.

Leslie has some liveness infrastructure (`BallotLeaderLiveness.lean`, `AllGatherLiveness.lean`). Using it adds substantial complexity to the simulation relation and to the per-call obligations — each obligation now must show both safety and a liveness contribution.

Workaround: verify safety first; add liveness as a separate refinement, typically via fairness assumptions on the Rust scheduler. For most cloud-system safety properties, safety-only is sufficient.

## Summary — scaling forecast

| Protocol size | Wall-clock estimate | Key investments |
|---|---|---|
| 1× (ours) | 4-6 weeks | baseline — none |
| 3× (~10 functions) | 3-4 months | preservation-lemma library; named-predicate contracts |
| 10× (~30 functions) | 9-12 months | all above + Tier 2 discharge; hierarchical SimRel |
| 100× (Raft, BFT) | multi-year, team of 3-5 | all above + concurrency infrastructure; abstract-spec decomposition; layered refinement |

## Generalisable strategy recipe

If a team were to attempt refinement of a larger protocol using this methodology, we would recommend:

1. **Start with structural baselines.** Sibling crate pattern from day one. Frame clauses on every trait method. Soundness-check file from first commit.

2. **Factor the contracts early.** Define named spec predicates (`preserves_frame`, `bumps_counter`, etc.) in the first protocol function; reuse across all subsequent ones.

3. **Design the SimRel modularly.** One structure per logical component. Each refinement obligation touches only the components that change.

4. **Build preservation lemmas as you go.** For every new SimRel field, add preservation lemmas for every action that touches it. Treat them as standard infrastructure.

5. **Invest in Tier 2 discharge before contract surface exceeds ~100 conjuncts.** Hand-transcription works at small scale; mechanise before it breaks.

6. **Maintain the trust-edge registry.** One line per external-service axiom. Keep it current. CI-check it.

7. **Match the abstract spec's factoring.** If the spec factors by principal, key, or session, ensure the Rust implementation's state factors the same way; then the refinement proof factors too.

8. **Be honest about what's in scope.** Verify the protocol layer; axiomatise below (external services) and above (threaded wrappers). Document every trust edge.

9. **Use Leslie's composition gadgets.** `Layers.lean`, `ProductSpec.lean`, `Cutoff.lean` exist; learn them before reinventing.

10. **Run soundness checks as negative regression tests.** Expected-to-fail. CI must exit non-zero on their success.

## Conclusion

The refinement approach we used — Rust → Verus → emit-lean → Lean → Leslie — is structurally sound and has no inherent scaling barrier up to protocols ~10× ours. Beyond that, the infrastructure investments above become prerequisite. Beyond 100× our size, the methodology composes with the existing large-scale verification techniques (IronFleet's Dafny scaling, Verdi's Coq scaling, TLA+'s TLAPS) but is not obviously better or worse than those; the right choice depends on team expertise and the specifics of the protocol.

What we are confident of:

- The *methodology* (ghost-counter grounding, sibling-crate, soundness regression testing, frame-clause non-interference) transfers.
- The *manual infrastructure* (hand-transcribed contracts, monolithic SimRel, per-obligation rebuild) does not.
- The gap between them is engineering, not research.

The investments to close the gap are tractable. A small team (2-3 engineers, a year) could build the Tier 2 discharge infrastructure, the preservation-lemma library, and the hierarchical SimRel decomposition that would make this methodology scale to real distributed-systems workloads.
