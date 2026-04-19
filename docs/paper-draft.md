# Cross-Assistant Refinement Proofs and How Not to Break Them

**Target venue: POPL. Draft v0.2 — POPL-styled rewrite of v0.1 (now preserved in git history at commit `b328203`).**

Authors: (TBD).

---

## Abstract

Refining a production implementation to a TLA-style abstract specification requires machinery that crosses layers: the implementation lives in one language (here, Rust with Verus annotations), the specification in another (here, Lean 4 + the Leslie framework). Composing their proof obligations requires *bridge axioms* — propositions transcribed from one system's verification into another system's trusted input. Naively managed, bridge axioms introduce soundness drift: a "simplified" axiom that reads as a direct consequence of the underlying semantics can be strictly stronger than its predecessor and jointly inconsistent with other axioms already accepted.

We present a methodology for managing bridge axioms across proof assistants, organised around three principles. First, the *sibling verification crate* pattern separates production build dependencies from verifier dependencies at the package level, avoiding the soundness-irrelevant but adoption-hostile dependency-graph pollution that feature-gated verification induces. Second, *ghost-counter grounding* is a refinement idiom: when an abstract specification uses coarser-grained bookkeeping than the concrete implementation (e.g. a monotonic counter vs. a rotating nonce), add erasable ghost state at the verification layer that mediates, promoting an otherwise axiomatized bridge invariant into a proven theorem. Third, *soundness regression testing* — a commit-tracked file whose job is to *fail to compile* by attempting `False` from the current axiom set — catches axiom-consolidation bugs that local reasoning misses.

We validate on an end-to-end refinement of the Amazon DynamoDB distributed lock client: a 4-crate Rust workspace verified by Verus, connected via `verus -V emit-lean` to a Lean 4 refinement proof, transferring the Leslie `MsgLeaseLock` specification's `msg_writes_serialized` safety theorem to real program traces. The proof's trusted computing base comprises 24 axioms — 3 Lean kernel axioms, 2 modeling-choice restrictions, and 19 opaque-Rust-type projections — with no cross-layer bridge invariants. The refinement obligation surfaced a real data race in the Rust protocol-layer API, which we fixed in the implementation.

---

## 1. Introduction

The refinement-proof pattern for distributed protocols is well-understood in principle. Write a specification in TLA+ or an equivalent action-spec formalism; prove safety invariants at the abstract level; write an implementation; prove a simulation relation between the two; transfer safety from the abstract spec to the concrete implementation by trace induction. This pattern has been instantiated in IronFleet [CITE], Verdi [CITE], Cosmos [CITE], and numerous Coq- and Isabelle-mechanised Paxos and Raft projects.

The methodological challenge is not the pattern itself. It is composing proof assistants that live on opposite sides of the specification/implementation divide. A typical configuration:

1. Implementation-layer verifier. Rust + Verus, C + Dafny, C + VeriFast, OCaml + F*. These tools excel at discharging Hoare-style pre/post conditions against imperative code using SMT.

2. Specification-layer verifier. Coq, Lean 4, Isabelle/HOL, or a dedicated TLA+ tool like TLAPS. These tools excel at higher-order reasoning about inductive invariants on transition systems.

3. Bridge. A mechanism by which facts discharged in (1) become hypotheses in (2).

The bridge is where soundness goes to die. Verifier (1) discharges its proof obligations internally — with its own trusted kernel, its own SMT backend, its own assumptions about the underlying language. Verifier (2) accepts those obligations as input, usually as axioms. Each axiom is a trust edge; composed carelessly, sets of trust edges become jointly inconsistent.

This paper is about that problem. We present three methodological tools for managing it, validated through an end-to-end refinement of a production-adjacent artifact: a Rust port of the Amazon DynamoDB distributed lock client, refined to Leslie's `MsgLeaseLock` TLA-style specification.

### 1.1 The case and the principles

Our refinement transfers the safety theorem

```
msg_writes_serialized :
    ∀ τ, MsgLeaseTraceValid τ → JournalWritesAreSerialized (journalOf τ)
```

— lock-mediated writes appear in a single total order compatible with the fencing-token ordering — to a statement about real Rust program traces. The proof composes Verus (Rust-level, Z3-discharged) with Lean 4 (refinement proof, trace induction) via the `verus -V emit-lean` bridge.

Along the way we identify three principles that we believe generalise beyond our specific stack:

**Principle 1 (§4): the sibling verification crate pattern.** Production code and verification annotations should live in *separate compilation units* — not in the same crate gated by a feature flag. The production crate has zero verifier dependencies; the sibling crate depends on both the production code and the verifier; neither is in the other's dependency closure. This separation survives verifier upgrades, incomplete feature-propagation bugs in the verifier driver, and changes in verifier-versus-production type-inference requirements.

**Principle 2 (§7): ghost-counter grounding.** When a refinement requires a spec-level property that the concrete implementation's semantics do not naturally preserve — e.g. "the abstract token and the concrete nonce map to the same `ℕ`" when the concrete nonce rotates on every heartbeat but the abstract token does not — the refinement proof can eliminate the bridge axiom by introducing *ghost state* at the verification layer: a counter or tag that acquire stamps and heartbeat preserves. The ghost state is erasable at compile time (no runtime cost), but it promotes an axiomatic cross-layer claim into a theorem provable from the concrete contracts and a simulation-relation structure field.

**Principle 3 (§8): soundness regression testing.** Maintain a commit-tracked Lean file whose purpose is to *fail to compile*. It attempts to prove `False` from the current bridge-axiom set. Any edit that makes the attempt succeed indicates that axiom composition has broken soundness. The file is small (20 lines in our project), focused (one instance per axiom cluster), and maintained like any other regression test.

### 1.2 Case-study contribution

As engineering artifact: the proof chain composes a 4-crate Rust workspace (`ddb-lock-core`, `ddb-lock-memory`, `ddb-lock-dynamodb`, `ddb-lock-client`; 48 tests pass, zero verifier deps in production), a sibling Verus verification crate (`ddb-lock-core-verify`; 18 verification conditions discharged, zero sorries), and a Lean 4 refinement package (`lean-bridge`; 0 sorries in the bridge's own files). The top theorem's trusted computing base is 24 axioms: 3 kernel, 2 modeling-choice restrictions, 19 opaque-Rust-type projections. No bridge invariants.

The refinement obligation for heartbeat surfaced E1, a real data race in the Rust protocol-layer API: a heartbeat from a stale pre-release handle could resurrect a soft-released lock. We fixed E1 in the Rust code by strengthening the storage compare-and-swap condition to include `is_released=false`. This is the archetypal "bug that the proof finds because it forces you to write the invariant down" story, as previously documented for IronFleet [CITE] and Verdi [CITE].

### 1.3 Contributions

1. A methodology for composing Verus and Lean 4 across generated-Lean bridge artifacts, stated as three principles (§4, §7, §8) each with an associated programming-language-level generalisation.

2. An end-to-end refinement proof of a real distributed lock client, with a 24-axiom trusted computing base and no cross-layer bridge invariants. Full source and proofs are open.

3. A demonstration that the methodology surfaces real bugs: E1 was present in the Rust port and in the upstream Java code; both remain unfixed in the Java upstream, but we fixed them in Rust.

4. A soundness regression test (`SoundnessCheck.lean`) as a committed artifact. It is expected to fail to compile; it caught an axiom-consolidation bug mid-project.

### 1.4 Roadmap

§2 covers background (refinement proofs; Verus; Lean 4). §3 presents the target specification, `MsgLeaseLock`. §4 describes the sibling verification crate pattern (Principle 1). §5 presents the Verus-side annotations and contracts. §6 presents the Lean-side simulation relation, per-call obligations, and trace-induction top theorem. §7 presents ghost-counter grounding (Principle 2). §8 presents soundness regression testing (Principle 3) and the Phase 3 C bug it caught. §9 is the E1 case. §10 evaluates the TCB and proof effort. §11 covers limitations. §12 surveys related work. §13 concludes.

---

## 2. Background

### 2.1 Refinement proofs for distributed protocols

The basic refinement pattern dates to Lamport [CITE]. Given two transition systems — a concrete one C and an abstract one A — a *simulation relation* `R ⊆ State_C × State_A` lifts `C`-level traces to `A`-level traces: if `R(c, a)` holds and `C` steps `c → c'`, then some Leslie sub-trace `a → ... → a'` yields `R(c', a')`. Trace induction then extends the single-step relation to full traces, and safety properties satisfied by `A` transfer to `C` by composition.

For protocols with message-passing semantics, the natural abstract model is a TLA-style action specification: a transition system labeled by actions `a ∈ A`, each equipped with a *gate* (enabling condition) and a *transition* (state update). Leslie [CITE] is a Lean 4 framework providing such action specs as a first-class type, together with `Star` reflexive-transitive-closure primitives for trace construction and safety-proof infrastructure.

The transferable safety property in our setting is linear-time:

```
pred_implies (□ safety) ≜ ∀ τ exec, MsgLeaseTraceValid τ → safety (exec τ).
```

`pred_implies` is Leslie's exec-level temporal operator. Our top theorem instantiates `safety = JournalWritesAreSerialized` and transfers the `□`-wrapped statement from the abstract trace to the concrete trace via the simulation relation.

### 2.2 Verus

Verus [CITE] is an SMT-backed verifier for Rust. Functions are annotated with `requires` and `ensures` clauses expressed in a spec-level language `spec`. A `verus! { ... }` macro block delimits the verified source; a separate phase compiles spec clauses into SMT-LIB and discharges them via Z3.

The features we rely on:
- `spec fn` for ghost-only functions (e.g. `ghost_items(&self) -> Map<LockKey, StoredLock>`)
- `ensures` clauses compiled into Z3-level verification conditions
- `#[verifier::external_body]` marking functions whose bodies Verus should not inspect (trusted)
- `assume_specification` for lifting foreign-function signatures into the verifier's type system
- `Ghost<T>` for spec-only values with no runtime representation
- `-V emit-lean=DIR` flag, which emits Lean 4 artifacts as a side product of the Z3 discharge

### 2.3 Lean 4

Lean 4 [CITE] is a dependently typed programming language and proof assistant. Mathlib [CITE] is its community mathematics library. The Leslie framework sits on top of Lean 4 and provides action-spec abstractions for distributed-protocol verification.

The features we rely on:
- `structure` for bundling joint invariants (our `SimRelV2` has 7 fields)
- `Star` as a reflexive-transitive closure inductive type, with `refl`/`step`/`trans` constructors
- `#print axioms` — essential diagnostic for TCB inventory work

### 2.4 The bridge

`verus -V emit-lean` produces four Lean files [citations pending verus tooling paper]:
- `GeneratedBridge.lean` — opaque Lean types for Verus-internal entities (`VerusTy`, `VerusMap`, …)
- `GeneratedStandalone.lean` — Lean `def`s for spec functions and `theorem ... := by sorry` stubs for exec-function contracts
- `GeneratedVCs.lean` — AIR (Verus's IR) verification conditions as Lean theorems, stubbed with `sorry`
- `GeneratedLeslieBridge.lean` — Leslie `ActionSpec` packaging

The generated artifacts are *input* to the Lean refinement proof. One integration strategy (not the one we follow) is to discharge every `sorry` in the generated files from Lean first principles, producing a kernel-checked version of every Verus VC. We follow a more pragmatic strategy — documented as *Tier 1* in our project plan [CITE own paper] — in which the Verus contracts are re-stated as Lean axioms (`acquire_contract`, `heartbeat_contract`, `release_contract`) and trusted. The escape hatch to Tier 2 (discharge stubborn VCs in Lean) is provided but not exercised in our current proof.

---

## 3. The specification: `MsgLeaseLock`

The Leslie `MsgLeaseLock` model (Lean 4, approximately 5,750 lines) formalises the DynamoDB distributed-lock protocol as a message-passing labeled transition system over `n` principals.

```lean
structure MsgLeaseState (n : Nat) where
  lockHolder    : Option (Fin n)     -- who currently holds the lease
  leaseActive   : Bool                -- is the lease valid
  myToken       : Fin n → Nat         -- each principal's current token
  believesLeader: Fin n → Bool        -- each principal's "I hold leader" belief
  network       : List (Msg n)        -- in-flight messages
  nextToken     : Nat                 -- monotonic fencing-token counter
  -- journal, writeSeq, highToken, highSeq fields elided
```

The protocol exposes three operations at the user API level — acquire, heartbeat, release — each factored into a three-step message exchange: a client-side request, a server-side processing step, and a client-side response. For example, `acquire` is modeled as the sequence `sendAcquireReq p; processAcquire p; recvAcquireResp p token`, where the second step is gated on `lockHolder = none` and atomically transitions the system to a state with `lockHolder = some p` and `nextToken := nextToken + 1`.

Four properties of the model are load-bearing for our refinement:

1. **Monotonicity of `nextToken`**: `processAcquire` is the only action that increments `nextToken`. `processHeartbeat` explicitly does not (heartbeat refreshes the lease, not the fencing generation).
2. **Per-principal token**: `myToken p` is set by `processAcquire` (new token) and by `recvAcquireResp` (picked up by the receiving client). Heartbeat does not rotate `myToken`.
3. **Vacuity of non-local gates under empty network**: `processHeartbeat` and `recvReleaseResp` both have gates of the form "no stale message in `network`". When `network = []`, these gates hold trivially.
4. **Safety**: the model proves

```lean
theorem MsgLeaseLock.msg_writes_serialized :
    ∀ τ, MsgLeaseTraceValid τ → JournalWritesAreSerialized (journalOf τ)
```

where `JournalWritesAreSerialized` asserts that the journal's writes appear in a total order compatible with the fencing-token order. This is the safety property our refinement transfers to Rust.

---

## 4. Principle 1: the sibling verification crate pattern

### 4.1 The problem

A verification-annotated Rust crate has two audiences: *users* who just want to call the code, and *verifiers* who want to run the discharge pipeline. In standard Rust practice, dependencies that serve only verification are gated behind a Cargo feature:

```toml
[dependencies]
vstd = { version = "…", optional = true }
verus_builtin_macros = { version = "…", optional = true }

[features]
verus = ["dep:vstd", "dep:verus_builtin_macros"]
```

and verification-only annotations are wrapped in `#[cfg(feature = "verus")]`. This is the default pattern for the Rust ecosystem generally.

Three problems arise specifically for Verus:

**(a) Dependency-graph pollution under `--all-features`.** Downstream consumers who run `cargo build --all-features` (common in CI pipelines) will pull in the full verifier dependency graph — around fifteen crates in Verus's case, including procedural macros and vendored copies of `syn`/`quote`. Our users do not want this.

**(b) Lack of feature propagation in the verifier driver.** `cargo verus verify` internally invokes `cargo metadata` to enumerate the dependency graph, then drives Z3 against each crate. The `cargo metadata` invocation in current Verus releases does not forward `--features`, so optional-via-feature Verus dependencies are invisible to the driver. Verification fails with the driver's error about missing `verus_builtin`. This is a fixable upstream bug but illustrates that the feature-gated-verification pattern depends on tooling machinery that may not yet exist.

**(c) Type-system mismatches under verification.** Verus imposes constraints on Rust that production code does not satisfy without manual adaptation. Non-`Copy` types behave differently under `ensures` clauses; certain trait-signature shapes are incompatible with the verifier's type reconstruction. Feature-gated verification requires production types to simultaneously satisfy Rust's and Verus's type-systems, which can force refactoring of production code for verifier ergonomics.

### 4.2 The pattern

Place verification annotations in a *sibling crate* `CRATE-verify` that depends on the production crate `CRATE` but which no production crate depends on. The sibling crate may use whatever Verus-specific constructs (shadow traits, wrapper types, `Ghost<T>` fields) the verification requires, without imposing those constructs on the production code:

```
ddb-lock-core/           — production, zero Verus deps
ddb-lock-core-verify/    — sibling, Verus deps unconditional
```

Rust's cargo workspace mechanism supports this directly: `ddb-lock-core-verify` is a crate in the same workspace as `ddb-lock-core`, with `ddb-lock-core = { path = "../ddb-lock-core" }` as a dependency. No production crate depends on the sibling; `cargo build` excludes it unless explicitly requested.

The sibling typically defines *shadow* versions of the production types (e.g. `VerifiedLockStorage` as a shadow of `LockStorage`), connected to the production types via wrapper structs. The proof then goes: "if production type `T` is wrappable into shadow type `T_verify`, and `T_verify` satisfies spec `S`, then `T` satisfies `S`". Wrapping is mechanical (one file per production impl); the heavy proof work lives in the sibling.

### 4.3 Formalising the factoring

The factoring separates two predicates usually conflated in verification literature:
- `Compiles(CRATE)` — the production crate builds under the production toolchain.
- `Verifies(CRATE_verify)` — the verification sibling discharges all its VCs.

The two are independent. `CRATE` compiles regardless of verifier availability; `CRATE_verify` verifies only when the verifier toolchain is available. CI pipelines run them separately — `cargo build && cargo test` on PR merge, `cargo verus verify -p CRATE_verify` on nightly.

The pattern is specific to build systems that separate production compilation from verification. It applies to Rust/Verus, OCaml/F*, or any language family where verifier deps are expressible as package dependencies. It does not apply directly to Coq or Isabelle, which do not have a production compilation pass.

### 4.4 Operational consequences

In the `ddb-lock-rs` workspace we measure:

| Production `cargo build` | 5 crates compiled, ~10s cold, ~0.5s warm |
| Verification `cargo verus verify -p ddb-lock-core-verify` | ~15 crates compiled (Verus deps), ~60s cold, ~2s warm |
| Number of production crates that include Verus in their transitive dep graph | 0 |

The overhead on production users is zero. The sibling crate is an additional workspace member that production users and CI can ignore.

---

## 5. The verified shadow

### 5.1 The storage trait

The production `LockStorage` trait (in `ddb-lock-core::storage`) has four methods: `get`, `put_if_absent`, `update_if`, `delete_if`. Each is atomic with respect to the backing store. The trait is used polymorphically by the three protocol functions.

The sibling `VerifiedLockStorage` trait mirrors `LockStorage` with spec augmentation:

```rust
pub trait VerifiedLockStorage {
    spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;
    spec fn ghost_next_lease_token(&self) -> nat;

    fn update_if(
        &mut self,
        expect_rvn: &Uuid,
        expect_owner: &String,
        new: &StoredLock,
        expect_is_released: bool,              // added after E1 (§9)
        takeover: Ghost<bool>,                 // added in ghost-counter grounding (§7)
    ) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) =>
                old(self).ghost_items().dom().contains(new.key)
             && old(self).ghost_items()[new.key].rvn == *expect_rvn
             && old(self).ghost_items()[new.key].owner == *expect_owner
             && old(self).ghost_items()[new.key].is_released == expect_is_released
             && self.ghost_items() == old(self).ghost_items().insert(new.key, *new)
             && (if takeover@ { self.ghost_next_lease_token()
                                == old(self).ghost_next_lease_token() + 1 }
                 else         { self.ghost_next_lease_token()
                                == old(self).ghost_next_lease_token() }),
            Err(StorageError::ConditionalCheckFailed) =>
                self.ghost_items() == old(self).ghost_items()
             && self.ghost_next_lease_token() == old(self).ghost_next_lease_token(),
            // …
        };
}
```

The `ghost_next_lease_token` spec fn is the Principle 2 hook (§7); the `expect_is_released` and `takeover` parameters were added in response to findings discussed later in the paper.

### 5.2 The protocol functions

Each of `acquire_nonblock`, `acquire_blocking`, `heartbeat`, `release` is annotated with a full pre/post-condition. The annotations are ordinary Verus `requires`/`ensures` clauses; they compile to Z3 goals which the discharge pipeline verifies.

Selected excerpt from heartbeat (details elided for space; full source at `crates/ddb-lock-core-verify/src/protocol/heartbeat.rs`):

```rust
pub fn heartbeat<S: VerifiedLockStorage>(
    storage: &mut S, gen: &mut RvnGen, lock: &mut LockItem,
    now: Instant, opts: &HeartbeatOptions,
) -> (r: Result<(), HeartbeatError>)
    requires
        old(storage).ghost_items().dom().contains(old(lock).stored.key)
          ==> old(storage).ghost_items()[old(lock).stored.key].lease_token
              == old(lock).stored.lease_token,
    ensures /* 6-7 clauses … */
```

The `requires` clause is the ambient client-layer invariant (any `LockItem` returned by a previous `acquire` or `heartbeat` on this storage carries a matching `lease_token` stamp). The `ensures` clauses cover all three outcome branches (`Ok`, `LeaseExpired`, `OwnershipLost`) and specify ghost-state evolution.

### 5.3 The two backend implementations

**`VerifiedMemStorage`.** The in-memory backend is proved to implement `VerifiedLockStorage`. The proof uses a `Ghost<Map<LockKey, StoredLock>>` field on the wrapper that mirrors the underlying `Arc<Mutex<HashMap>>`; each executable call is followed by a `proof { self.items@ = ...; }` block that updates the ghost state alongside the real state. The trust edge for `VerifiedMemStorage` is four `assume_specification` blocks (~12 lines total) lifting the delegated `MemStorage::*` methods into Verus's type system. The trait-impl body itself is a proven theorem.

**`VerifiedDynamoDbStorage`.** The DynamoDB backend is marked `#[verifier::external_body]`. The trust edge is a single-file comment citing DynamoDB's `ConditionExpression` atomicity documentation. The Verus layer treats each trait method as a black box whose `ensures` clause matches the AWS API's documented semantics.

### 5.4 Verification statistics

```
cargo verus verify -p ddb-lock-core-verify
  18 verified, 0 errors
  compile time: 60s cold, 2s warm
  Z3 discharge time: < 2s total
```

---

## 6. The Lean refinement

### 6.1 The simulation relation

`SimRelV2` is a seven-field Lean structure.

```lean
structure SimRelV2 {n : Nat} (hn : n ≥ 1)
    (r : RustState) (m : MsgLeaseState n) : Prop where
  network_clean            : m.network = []
  holder_eq                : /* Rust holder ↔ Leslie lockHolder */
  token_eq                 : ∀ sl, rustHolder r = some sl →
                             m.myToken (ownerToFinN n hn sl.owner) = sl.leaseToken
  leaseActive_eq           : /* Rust active ↔ Leslie leaseActive */
  nextToken_coherence      : ∀ sl, rustHolder r = some sl →
                             sl.leaseToken + 1 = m.nextToken
  nextToken_counter        : r.nextLeaseToken = m.nextToken
  believesLeader_coherence : ∀ sl, rustHolder r = some sl →
                             m.believesLeader (ownerToFinN n hn sl.owner) = true
```

Four design decisions merit comment. `network_clean` exploits the fact that each Rust call corresponds to a Leslie sub-trace starting and ending with empty network; the invariant holds at trace boundaries, not inside sub-traces. `token_eq` and `nextToken_coherence` refer to `sl.leaseToken`, a projection field from the `StoredLock` ghost state introduced by Principle 2. `nextToken_counter` provides the global coupling between Rust's ghost counter and Leslie's token counter, synchronised by every acquire. `believesLeader_coherence` is an *integrated* Leslie invariant — what would otherwise be a bridge axiom, carried in the simulation-relation structure.

### 6.2 The three per-call obligations

One per protocol function. Obligations are stated as Lean theorems over the Verus contract body (passed as a parameter):

```lean
theorem acquire_refines
    (hn : n ≥ 1) (rPre rPost : RustState) (owner : OwnerName) (now : Instant)
    (opts : AcquireOptions) (result : AcquireResult)
    (mPre : MsgLeaseState n)
    (hSim : SimRelV2 hn rPre mPre)
    (hKeyPrim : opts.key = primaryKey)
    (hContract : /* acquire_nonblock's ensures body */) :
    ∃ (mPost : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mPre mPost
      ∧ SimRelV2 hn rPost mPost
```

Each obligation is proved by:
1. Case-splitting on `result` (Ok / various Err variants).
2. For Err: establishing Leslie `Star.refl` via a local "stutter" helper (pre- and post-state `SimRelV2` are equal under `rustHolder`-unchanged).
3. For Ok: constructing three intermediate Leslie states `m1 m2 m3` and firing the matching three-step sub-trace (`sendReq; processX; recvResp`). Each step's gate discharges from SimRelV2 fields and from contract conjuncts. The post-state SimRelV2 is re-proved field by field.

Each obligation is approximately 300 lines of Lean. All three close without `sorry`, using only `propext` and `Classical.choice` from Lean's kernel.

### 6.3 Trace induction

The top theorem is proved by induction on the Rust-level trace (represented as `Star RustStep`):

```lean
theorem ddb_lock_rs_refines_msg_lease_lock
    (hn : n ≥ 1) (rInit rFinal : RustState) (mInit : MsgLeaseState n)
    (hSim : SimRelV2 hn rInit mInit)
    (hTrace : Star RustStep rInit rFinal) :
    ∃ (mFinal : MsgLeaseState n),
      Star (msgLeaseSpec n).toSpec.next mInit mFinal
      ∧ SimRelV2 hn rFinal mFinal
```

The base case is `Star.refl`; the inductive case dispatches on the `RustStep` constructor (acquire, heartbeat, release), invokes the matching per-call obligation to get a Leslie sub-trace, concatenates via `Star.trans`, and applies the induction hypothesis.

### 6.4 The safety transfer

```lean
theorem ddb_lock_rs_writes_serialized
    (hn : n ≥ 1) (rInit rFinal : RustState) (mInit : MsgLeaseState n)
    (hInit : MsgLeaseInit mInit)
    (hSim : SimRelV2 hn rInit mInit)
    (hTrace : Star RustStep rInit rFinal) :
    ∃ mFinal, Star (msgLeaseSpec n).toSpec.next mInit mFinal
              ∧ SimRelV2 hn rFinal mFinal
              ∧ JournalWritesAreSerialized (journalOf mFinal)
```

The proof applies `ddb_lock_rs_refines_msg_lease_lock` to obtain a matching Leslie trace, invokes Leslie's `msg_writes_serialized`, and rewrites through the simulation relation. One piece of ceremony: Leslie's safety theorem is phrased over infinite executions (`□⌜…⌝`), so the finite `Star` trace is padded to an infinite one via a standing `sendAcquireReq` action (gate always holds under `n ≥ 1`), the safety theorem invoked at the pad's initial suffix, and the conclusion rewritten back to the finite endpoint.

---

## 7. Principle 2: ghost-counter grounding

### 7.1 The mismatch

The Rust `Rvn` is a UUID rotated on every heartbeat; the Leslie `nextToken` is a monotonic `ℕ` counter bumped only by `processAcquire`. A refinement that identifies "fresh RVN" with "next token" must bridge this mismatch.

### 7.2 The naive bridge

One natural attempt introduces two bridge axioms:

```lean
axiom rvn_fresh_matches_nextToken :
    ∀ r m, SimRelV2 hn r m →
    ∀ rvn, ¬ r.usedRvns rvn → rvnToNat rvn = m.nextToken

axiom heartbeat_bridge_inv :
    ∀ pre post, /* heartbeat ran successfully */ →
    rvnToNat (post.rvn) = rvnToNat (pre.rvn)
```

The first axiom pins any fresh RVN's `ℕ`-image to the current `nextToken`. The second claims `rvnToNat` is invariant under heartbeat rotation.

Both read as plausible. But combined with `SimRelV2.nextToken_coherence` (`rvnToNat sl.rvn + 1 = m.nextToken` when there is a holder), they derive `False`: heartbeat's post-RVN is fresh (contract), so axiom 1 pins its `ℕ`-image to `m.nextToken`; axiom 2 equates it to the pre-RVN's `ℕ`-image, which nextToken-coherence pins to `m.nextToken - 1`; contradiction.

### 7.3 The grounding

Add a `Ghost<nat>` field to `StoredLock` at the Verus verification layer:

```rust
pub struct StoredLock {
    pub key: LockKey,
    pub owner: String,
    pub rvn: Uuid,
    pub lease_duration: Duration,
    pub data: Option<Vec<u8>>,
    pub is_released: bool,
    pub lease_token: Ghost<nat>,   // ← added
}
```

`lease_token` is erasable at runtime (`Ghost<T>` has no runtime representation) but observable to the verifier. The `VerifiedLockStorage` trait gets a ghost counter `ghost_next_lease_token` and the invariant: every successful `acquire`-path `put_if_absent` or `update_if` (with `takeover = true`) bumps the counter and stamps the new row's `lease_token` with the pre-call counter value. `heartbeat`-path `update_if` preserves both.

On the Lean side, the bridge axioms disappear. `rvnToNat` is replaced by a field projection `StoredLock.leaseToken : StoredLock → Nat`. The facts "fresh RVN matches `nextToken`" and "heartbeat preserves RVN's Nat-image" become derivable theorems: the first from the acquire contract's ensures (`item.lease_token = pre.nextLeaseToken`) combined with `SimRelV2.nextToken_counter` (`pre.nextLeaseToken = mPre.nextToken`); the second from the heartbeat contract's ensures (`postLock.lease_token = preLock.lease_token`).

### 7.4 The principle

Call this *grounding* a bridge axiom: replacing the axiom by extending the verification-layer state with ghost bookkeeping sufficient to prove the axiom from the verifier's discharged contracts.

Grounding applies when:

1. The refinement's simulation relation requires an equality or ordering between concrete-state and abstract-state projections.
2. The concrete-state projection varies at a finer grain than the abstract-state projection (concrete bookkeeping is more granular than abstract bookkeeping).
3. The verification layer can accept additional ghost state that records the coarser projection at the finer granularity.

The pattern decomposes into a ghost-state field, a state-maintenance invariant in each action, and a simulation-relation field coupling the ghost to the abstract projection. The underlying production code is unchanged.

The ghost-counter grounding idiom is visible in prior work — the "auxiliary variables" literature of Lamport and Schneider [CITE], the "ghost state" machinery of separation-logic proofs [CITE] — but its role in *cross-assistant refinement proofs specifically* has not been articulated as a named pattern in the literature we are aware of.

### 7.5 Practical consequences

In our proof, grounding eliminated two bridge-invariant axioms and replaced them with:
- 1 field addition to `StoredLock` in Verus (`lease_token: Ghost<nat>`),
- 1 spec-fn addition to `VerifiedLockStorage` (`ghost_next_lease_token`),
- 1 additional `takeover: Ghost<bool>` parameter to `update_if`,
- 1 field projection axiom on the Lean side (`StoredLock.leaseToken`),
- 1 simulation-relation field (`nextToken_counter`).

Total TCB reduction: -2 axioms (from 26 to 24 at top theorem). Total Verus and Lean LOC added: approximately 40. Total new bugs introduced: zero (new tests pass; prior proofs still verify).

---

## 8. Principle 3: soundness regression testing

### 8.1 The failure mode

Consider the pre-grounding axiom set: `rvn_fresh_matches_nextToken` + `heartbeat_bridge_inv` + `SimRelV2.nextToken_coherence`. Each is individually plausible. The contradiction emerges only when all three are combined with the freshness guarantee from the heartbeat contract.

During the project we introduced `rvn_fresh_matches_nextToken` in a "simplification" pass that rewrote the older `acquire_bridge_inv` axiom — scoped to acquire-result contexts — into an unscoped, universally-quantified form. The new axiom looked *weaker* ("for any fresh RVN") but was actually *strictly stronger* (it also applies to heartbeat-generated fresh RVNs, where the ghost-counter semantics would require a different equation). The consolidation passed code review: both forms imply the same statement in the acquire-result context that code review focused on.

### 8.2 The test

A single Lean file attempts to derive `False` from the suspect axiom set:

```lean
-- lean-bridge/DdbLockBridge/SoundnessCheck.lean (abridged)
example
    {n : Nat} (hn : n ≥ 1)
    (rPre : RustState) (mPre : MsgLeaseState n)
    (lockPre lockPost : LockItem) (slPre : StoredLock)
    (hSim : SimRelV2 hn rPre mPre)
    (hRustPre : rustHolder rPre = some slPre)
    (hSlRvn : slPre.rvn = (lockPre.stored).rvn)
    (hFresh : ¬ rPre.usedRvns (lockPost.stored).rvn)
    (hResult : result = HeartbeatResult.ok) :
    False := by
  have h1 := rvn_fresh_matches_nextToken hSim (lockPost.stored).rvn hFresh
  have h2 := hSim.nextToken_coherence slPre hRustPre
  have h3 := heartbeat_bridge_inv hn rPre lockPre lockPost result mPre hSim
  obtain ⟨hRvnEq, _, _⟩ := h3 hResult
  rw [hSlRvn] at h2
  rw [hRvnEq] at h1
  omega
```

The file is **expected to fail to compile**. Under the pre-grounding axiom set it compiled — `omega` closed the arithmetic contradiction. Under the grounded axiom set (Principle 2), the three cited axioms no longer exist; the file fails with unknown-identifier errors.

The file is excluded from `lake build` (the default workspace build). It is run manually:

```bash
lake env lean DdbLockBridge/SoundnessCheck.lean
```

and expected to exit non-zero. We treat this as a negative regression test: any change that makes it compile is a soundness regression.

### 8.3 The principle

For any proof development that axiomatizes cross-layer invariants, maintain a commit-tracked regression test whose job is to fail to compile by attempting to prove `False` from the axiom set under test. The file is expected to fail. If it ever succeeds, an axiom edit has broken the trust boundary.

The test is:

- **Cheap** (one file, ~20 lines).
- **Specific** (one instance per axiom cluster under test).
- **Composable** (multiple `SoundnessCheck_*` files can target different clusters).
- **Not a substitute for verification** — it catches a specific failure mode (joint inconsistency from axiom consolidation), not all kinds of soundness failures.

The generalisation — *negative regression tests* — is not new; negative tests exist in most mature codebases. The novelty is in treating them as *first-class proof artifacts* in the refinement pipeline, alongside the positive proofs they defend. We advocate that any refinement proof with axiomatic bridges include one or more `SoundnessCheck` files, committed and maintained.

---

## 9. Case study: the E1 race

While discharging `heartbeat_refines`, we needed to establish that, on successful heartbeat, the post-state storage row at the held key has `is_released = false`. This was necessary for the simulation-relation field `holder_eq` to fire at the post-state.

The pre-fix Rust `update_if` compare-and-swap checked `(rvn, owner)` only, not `is_released`. The heartbeat proof obligation forced us to articulate — in Lean — exactly what guarantees the stored row's `is_released` matched the caller's view. We initially introduced a bridge axiom (`heartbeat_bridge_inv_residual` conjunct 1) that asserted this match. But the axiom encoded an invariant that *does not hold* in all real executions of the pre-fix Rust code:

```
1.  let lock = acquire(...)?;                      -- handle: {rvn=X, is_released=false}
2.  release(&lock, soft, opts)?;                   -- storage: {rvn=X, is_released=true}
                                                   -- lock handle: UNCHANGED (release takes &LockItem)
3.  let mut lock2 = lock.clone();                  -- lock2: {rvn=X, is_released=false}
4.  heartbeat(&mut lock2, opts)?;                  -- E1 guard: lock2.is_released is false → continues
                                                   -- update_if CAS on (X, owner) matches storage
                                                   -- stored row becomes {rvn=Y, is_released=false}
                                                   -- lock is resurrected
```

Reachable single-threaded via `.clone()`; reachable concurrently via any path where two threads share an `Arc<LockItem>`. The `ddb-lock-client` threaded API masks the race via a mutex held across release and heartbeat, but the `ddb-lock-core::protocol` functions are `pub` and callable directly.

The fix is a five-line modification to `update_if`'s compare-and-swap condition: add `is_released = expect_is_released` (a new parameter). Heartbeat and soft-release pass `false` (the CAS rejects soft-released rows); acquire's takeover path passes `true`. At the Rust level, this is one line added to the DynamoDB `ConditionExpression`, one line added to the `MemStorage` guard, and a signature change on the trait. At the Verus level, the `update_if` ensures gain a conjunct. At the Lean level, the residual axiom's conjunct 1 becomes a derivable consequence, and can be deleted.

### 9.1 What E1 demonstrates

E1 was not found by code review or by testing. It was found by *the proof obligation*. The fix is straightforward; the pre-fix behaviour was documented in the code as the "stale local handle" scenario, but the documentation did not acknowledge that `LockItem: Clone` makes every clone a potential stale handle.

This is the classic "proofs find bugs by forcing you to write down the invariant" outcome. It is worth documenting because:

1. The bug is latent in similar codebases: the same defect appears in the upstream Java DynamoDB lock client.
2. The fix is local and inexpensive: a five-line change at the storage adapter layer, plus corresponding contract updates.
3. The fix *strengthens* the protocol-layer API: previously, the API was a footgun callable only via a sophisticated threaded wrapper; post-fix, the protocol layer is self-defending.

---

## 10. Evaluation

### 10.1 Trusted computing base

The top theorem `ddb_lock_rs_writes_serialized` depends on 24 axioms:

| Category | Count | Notes |
|---|---|---|
| Lean kernel | 3 | `propext`, `Classical.choice`, `Quot.sound` |
| Opaque Rust types | 8 | `LockKey`, `StoredLock`, `LockItem`, `Rvn`, `OwnerName`, `Instant`, `AcquireOptions`, `ReleaseOptions` |
| Field projections | 11 | `StoredLock.{key, owner, rvn, isReleased, leaseToken}`, `LockItem.{stored, acquiredAt, isExpiredSpec}`, `AcquireOptions.key`, `ReleaseOptions.{bestEffort, deleteOnRelease}` |
| Modeling choices | 2 | `ownerToFinN` (owner → principal), `primaryKey` (single-key scope) |

Additionally, outside the top theorem's direct dependency graph but within the refinement pipeline: 3 protocol-contract axioms (`acquire_contract`, `heartbeat_contract`, `release_contract`), restating Verus/Z3-discharged ensures; and 1 DynamoDB `external_body` axiomatization. These are bounded trust edges to Z3 and to AWS respectively, and are discussed in §11.

No cross-layer bridge invariants remain after Principles 1–3 have been applied.

### 10.2 Verification effort

*(Placeholder — measurements pending final cutoff.)*

Approximate lines of code by category:
- `ddb-lock-core`: ~X LOC of Rust (would have been written regardless).
- `ddb-lock-core-verify`: ~X LOC (Verus annotations + shadow types).
- `lean-bridge/DdbLockBridge/`: ~X LOC (Lean refinement).

Approximate person-days:
- Verus annotation + VC discharge: X days.
- Lean refinement proof: X days.
- Soundness discipline + axiom elimination: X days.

### 10.3 Found bugs

Four bugs during the project:

**E1**: heartbeat can resurrect a soft-released lock via a stale `LockItem` clone. Found by the refinement proof. Fixed.

**F1**: `hold_lock_on_service_unavailable = false` ignored by the client layer. Found by pre-Verus code review. Fixed.

**F2**: the upstream Java DynamoDB lock client has a superset of F1 (no self-eviction path at all). Documented, not fixed (out of scope).

**T1**: `cargo verus verify` does not forward `--features` to its internal `cargo metadata` invocation (Principle 1's motivation). Worked around via the sibling-crate pattern. Upstream fix filed.

E1 is the flagship finding: a real bug in production-shaped code, discovered by writing down the invariant, fixable by a five-line code change.

---

## 11. Limitations

**Single `LockKey`**. Our refinement is scoped to one distinguished key (`primaryKey`). Real deployments use many keys. The refinement is compositional across keys (the trait's frame clause guarantees non-interference), but we have not formalised the composition. Adding it is mechanical.

**The threaded client layer is above the cut**. `ddb-lock-client` — the user-facing threaded API — is not verified. Per-call protocol correctness is what transfers through the refinement; the threaded scheduler's correctness is a separate proof obligation that we believe can be discharged in Verus with tokenised state machines but have not attempted.

**Per-call atomicity is axiomatized**. `LockStorage::update_if`'s ensures describes an atomic pre-to-post transition. Real atomicity comes from DynamoDB's `ConditionExpression` for the AWS backend and `Arc<Mutex<HashMap>>` for the in-memory backend. We trust these primitives; a proof of their atomicity from a lower-level concurrency model is out of scope.

**Safety only**. The transferred property is a safety property. Liveness, timing, and fairness are not in scope.

**DynamoDB as trust edge**. `VerifiedDynamoDbStorage` is marked `external_body`. Soundness of the top theorem depends on AWS's documented `ConditionExpression` semantics matching our axiomatisation. If AWS changes the semantics, the trust edge is broken.

---

## 12. Related work

*(Citations pending; section is a sketch.)*

**Distributed protocol verification in Coq**. IronFleet [CITE] verifies a full Paxos-based distributed key-value store in Dafny; Verdi [CITE] verifies Raft in Coq; CertiCoq applications [CITE] have targeted Paxos and other protocols. Our contribution complements this line by showing that the refinement pattern composes *across proof assistants* (Verus + Lean), not only within one.

**Rust-specific verification**. RefinedC [CITE], Aeneas [CITE], and Creusot [CITE] offer alternative Rust-verification approaches. Verus [CITE] is the tool we use; our methodology applies to any Rust verifier that produces contracts consumable as Lean axioms.

**TLA-style refinement**. Lamport's classic work on action-based specifications [CITE] and the TLAPS mechanisation [CITE] underlie our approach. Leslie [CITE] is a Lean 4 framework in that tradition.

**Cross-assistant bridges**. `F* → Low*` [CITE] and `F*→Dafny` [CITE] offer other cross-assistant refinement configurations. Our contribution is methodological: the three principles we present generalise beyond the specific Verus-Lean configuration.

**Ghost state and auxiliary variables**. Ghost state is longstanding [CITE]. Our *grounding* pattern specifically addresses the role of ghost state in eliminating cross-assistant bridge axioms, which we have not seen articulated elsewhere.

**Negative regression testing for soundness**. We are not aware of prior work that promotes `SoundnessCheck.lean`-style expected-to-fail files as first-class CI artifacts for refinement proofs.

---

## 13. Conclusion

Cross-assistant refinement proofs are viable for production-adjacent code provided the trust boundary between assistants is treated as a first-class proof artifact. We identified three methodological principles — the sibling verification crate pattern, ghost-counter grounding, and soundness regression testing — and validated them via an end-to-end refinement of the Amazon DynamoDB distributed lock client from Rust (via Verus) to Leslie's `MsgLeaseLock` (in Lean 4). The resulting proof transfers the specification's safety theorem to real program traces over a 24-axiom trusted computing base with no cross-layer bridge invariants.

The proof surfaced a real data race in the protocol-layer Rust API (E1), which we fixed in the implementation. The methodology is reusable: any proof development that axiomatises cross-layer invariants can apply the three principles directly.

---

## Appendix A: reproducibility

Repository: `github.com/.../ddb-lock-rs`.

Build and verification commands:
```bash
cd ddb-lock-rs
cargo build                                    # production; 0 verifier deps
cargo test --workspace                         # 48 tests
export PATH="$VERUS_REPO/source/target-verus/release:$PATH"
cargo verus verify -p ddb-lock-core-verify     # 18 verified, 0 errors
cd lean-bridge && lake build                   # 0 sorries in DdbLockBridge
lake env lean DdbLockBridge/SoundnessCheck.lean  # expected to fail
```

Axiom inventory:
```bash
lake env lean -e "import DdbLockBridge.Refinement
                  #print axioms DdbLockBridge.Refinement.ddb_lock_rs_writes_serialized"
```

## Appendix B: iteration targets

*(Kept for internal use; strip before submission.)*

- Fill in §10.2 effort measurements.
- Expand related work (§12) with actual citations.
- Consider whether §8 should move to §4 for stronger opening narrative.
- Typeset proofs in Lean pretty-printer output for final.
- Figures: crate-dependency diagram; refinement arrow diagram; ghost-counter flow.
