# Refining Rust to TLA: an end-to-end verification of the Amazon DynamoDB lock client

*Target venue: POPL / PLDI. Draft v0.1 — this is a working document we will iterate over. LaTeX conversion happens at a later pass; Markdown keeps editing cheap.*

---

## Abstract

*(Placeholder — will tighten after body stabilizes.)*

The Amazon DynamoDB lock client provides distributed mutual-exclusion across a shared DynamoDB table. A TLA-style specification (`MsgLeaseLock`) encodes its intended safety property — fencing tokens totally order lock-mediated writes — but until now that specification has not been connected to any implementation. We present an end-to-end refinement proof that transfers `MsgLeaseLock`'s `msg_writes_serialized` safety theorem to a production-shaped Rust port of the lock client. The proof chain composes **Verus** (Rust-level annotations discharged by Z3) with **Lean 4** (simulation relation + trace induction) via a generated-Lean bridge. Our contribution is methodological: we identify three design patterns — a *sibling verification crate* that keeps production builds free of verifier dependencies, a *ghost-counter grounding* that mediates between rotated and monotonic token semantics, and a *soundness regression test* that caught an axiom-consolidation bug. The proof exposed a real race (E1) in the protocol-layer public API, which we fixed in the Rust code rather than axiomatizing around. The resulting trusted computing base for the top safety theorem comprises 24 axioms: 3 from Lean's kernel, 2 single-key modeling choices, and 19 opaque-Rust-type projections that stand in for struct definitions the Lean layer treats abstractly. No cross-layer bridge invariants remain.

## 1. Introduction

Distributed locks are load-bearing primitives of cloud systems. They mediate access to shared state — leader election, resource fences, configuration updates — and when they go wrong, they go wrong catastrophically: lost writes, forked state, corrupted invariants.

The Amazon DynamoDB lock client is a widely-deployed Java library providing lease-based distributed mutual exclusion over a DynamoDB table. Its design has a precise informal description (leases with fencing tokens, soft-release for hot-reconnect, a heartbeat thread that rotates the fencing token) and a TLA-style abstract specification maintained by Leslie, a Lean 4 framework for message-passing distributed protocols. The Leslie specification, `MsgLeaseLock`, formalizes the lock as a labeled transition system and proves a serialization property: lock-mediated writes are totally ordered by the fencing token issued at acquire time.

Between the specification and any implementation there is a gap. Code review catches some bugs; stress tests catch others; but a *proof* that a given implementation refines the spec — and therefore inherits its safety theorem — requires machinery that production distributed-system codebases rarely see. This paper reports on connecting one.

### 1.1 What we did

We ported the DynamoDB lock client to Rust, then proved that the ported implementation refines `MsgLeaseLock`. The proof is end-to-end: the source of truth is ordinary, executable Rust code; the top theorem transfers Leslie's `msg_writes_serialized` statement to a statement about real program traces.

The proof chain has three layers:

1. **Verus annotations on a sibling verification crate** (`ddb-lock-core-verify`) state the pre- and post-conditions of each of the three protocol functions (`acquire`, `heartbeat`, `release`) and of the storage trait they call. Verus discharges each verification condition with Z3. Two storage backends are handled: `MemStorage` (proven to satisfy the verified trait via a real impl proof) and `DynamoDbStorage` (axiomatized as an `external_body` trust edge to AWS's documented conditional-write semantics).

2. **A Lean-generated bridge** (produced by `verus -V emit-lean`) restates each discharged Verus contract as a Lean proposition. These form the input axioms for the refinement proof.

3. **A Lean 4 refinement proof** defines a simulation relation `SimRelV2 : RustState → MsgLeaseState → Prop`, discharges three per-call refinement obligations (one per protocol function), and composes them via trace induction into the top theorem `ddb_lock_rs_writes_serialized : ∀ τ valid, JournalWritesAreSerialized (journalOf τ)`.

### 1.2 Why it is worth reporting

There are many distributed-lock verifications in the literature — IronFleet, Verdi, Cosmos, and the various Coq-mechanized Raft / Paxos projects. The narrower contribution of this paper is *how to compose two proof assistants across a generated bridge without introducing soundness drift*. That turns out to be non-trivial:

- **The bridge-crate pattern**: we built the verification on a sibling crate (`ddb-lock-core-verify`) that production crates never depend on. Production `cargo build` pulls in zero verifier dependencies. `cargo verus verify -p ddb-lock-core-verify` drives the proof workflow. We explain why this is structurally better than feature-gated verification and how it composes with Verus's type-inference limitations for non-`Copy` Rust types.

- **Ghost-counter grounding**: Leslie's abstract model uses a monotonic `nextToken` counter; Rust's implementation rotates a UUID RVN on every heartbeat. Naive refinement axioms that equate "fresh RVN" with "next token" are inconsistent with heartbeat semantics. We introduce a Verus-level ghost lease-token counter (acquired-at-stamp) that makes the Rust⇄TLA token correspondence a provable theorem rather than a trusted bridge axiom.

- **Soundness regression testing**: we maintain a `SoundnessCheck.lean` file whose only job is to *fail to compile*. It attempts to prove `False` from the current axiom set; any future change that makes it succeed indicates an axiom inconsistency. This discipline caught an axiom-consolidation bug mid-project — a "simplified" axiom turned out to be strictly stronger than its predecessor and incompatible with a previously-existing axiom.

- **Verification-guided code improvement**: the refinement proof's `heartbeat` obligation forced us to articulate the precondition under which `heartbeat`'s post-state is consistent. That articulation exposed a race in the real Rust code — a heartbeat from a stale pre-release handle could "resurrect" a soft-released lock. The client-library layer masks the race via mutex discipline, but the protocol-layer public API is a footgun. We fixed the race by strengthening the storage CAS condition (adding an `isReleased=false` check to `update_if`) — a five-line engineering fix, identified by the proof, that improves the Rust codebase beyond its pre-verification state.

### 1.3 Contributions

1. **An end-to-end refinement proof** of a Rust implementation of the DynamoDB lock client to the Leslie `MsgLeaseLock` TLA-style specification. The proof transfers the spec's `msg_writes_serialized` safety theorem to real program traces.

2. **A methodology for composing Verus with Lean 4** across `verus -V emit-lean` generated artifacts, including:
   - the sibling verification crate pattern (Section §5.1),
   - ghost-counter grounding for refinement-layer semantic mismatches (Section §6.3),
   - soundness regression testing (Section §7).

3. **An empirical trust-computing-base inventory**: 24 axioms, categorized and cited to the files that introduce them. No cross-layer bridge invariants; no `heartbeat_bridge_inv`-style axioms that paper over specification mismatches.

4. **A real bug** in the Rust protocol-layer API (E1), found by the refinement proof and fixed in the Rust code before this paper submitted. The pre-fix behavior is a known class of distributed-lock defect (stale-handle resurrection); the fix is a DynamoDB `ConditionExpression` strengthening.

5. **A reproducible, committed proof chain** at `github.com/.../ddb-lock-rs` including: 4-crate Rust workspace (47+1 tests, all passing), verification sibling crate (18 VCs, 0 errors), `lean-bridge/DdbLockBridge/` Lean package (0 sorries), docs/ covering the plan, the axiom inventory, and the bug findings.

### 1.4 Paper roadmap

Section 2 presents the lock client informally and the abstract state machine we refine. Section 3 describes the Rust implementation and the cut boundary for verification. Section 4 covers the Verus annotations. Section 5 introduces the `emit-lean` bridge and the Lean refinement infrastructure. Section 6 presents the simulation relation, the three per-call refinement obligations, and the trace-induction top theorem. Section 7 is the soundness-discipline story: the axiom-consolidation bug, how we caught it, and the discipline we adopted to prevent recurrence. Section 8 is the E1 race: what the proof surfaced, how we fixed it in Rust. Section 9 evaluates the proof effort and the trusted computing base. Section 10 discusses limitations (single-key scope, above-the-cut client layer, safety-only). Section 11 surveys related work. Section 12 concludes.

---

## 2. The DynamoDB lock client and the `MsgLeaseLock` model

### 2.1 The lock protocol, informally

The DynamoDB lock client provides distributed mutual exclusion backed by a shared DynamoDB table. Each lock is a row keyed by a client-chosen `LockKey`. The row records:

- `owner` — a string naming the current leaseholder,
- `rvn` — a 128-bit fencing token (UUID v4), rotated on every heartbeat,
- `lease_duration` — how long the lease is valid for,
- `is_released` — a soft-release flag,
- `acquired_at` — the leaseholder's local timestamp when the lease was taken.

There are three protocol operations:

**Acquire.** `acquire(key, owner, opts)` claims the lock at `key` for `owner`. It has three cases:
1. *Install*: no row exists at `key`. A `PutItem` with `attribute_not_exists(pk)` installs a new row with a fresh RVN.
2. *Takeover*: a row exists with `is_released=true`. An `UpdateItem` with a CAS on the existing `rvn` + `owner` replaces the row with a fresh RVN.
3. *Held*: a row exists with `is_released=false`. The non-blocking variant returns `NotAvailable`; the blocking variant polls up to a deadline.

**Heartbeat.** `heartbeat(lock, opts)` rotates the RVN on a held lock. An `UpdateItem` with a CAS on the current `rvn` + `owner` replaces the RVN with a fresh UUID. A successful heartbeat extends the lease; a failed heartbeat (CAS mismatch) means another client has taken the lock — the local handle is now stale and should be discarded.

**Release.** `release(lock, opts)` relinquishes the lock. Two variants:
- *Hard release*: `DeleteItem` with a CAS on `rvn` + `owner` removes the row.
- *Soft release*: `UpdateItem` with a CAS on `rvn` + `owner` flips `is_released=true` while keeping `rvn` unchanged — this lets the same owner reacquire cheaply after a transient disconnect.

The key safety property: **every lock-mediated write is tagged with the RVN at the time of the write, and no two writes to the same key share an RVN unless they belong to the same lease generation.** This lets downstream systems totally-order concurrent writes by RVN.

### 2.2 The `MsgLeaseLock` abstract model

Leslie's `MsgLeaseLock` (5750 LOC of Lean) models the lock as a message-passing TLA-style state machine. The abstract state is:

```lean
structure MsgLeaseState (n : Nat) where
  lockHolder : Option (Fin n)
  leaseActive : Bool
  myToken : Fin n → Nat
  believesLeader : Fin n → Bool
  network : List (Msg n)
  nextToken : Nat
  -- ... journal, writeSeq, highToken, etc.
```

Principals are `Fin n` for some finite `n`. The network is a list of in-flight messages; `nextToken` is a monotonic fencing-token counter bumped only by `processAcquire`. Each protocol operation is factored into three messages: a request (`sendXReq`), a server-side processing step (`processX`), and a response (`recvXResp`).

The safety theorem is:

```lean
theorem msg_writes_serialized :
    ∀ τ, MsgLeaseTraceValid τ → JournalWritesAreSerialized (journalOf τ)
```

`JournalWritesAreSerialized` asserts that, in any valid execution, lock-mediated writes appear in the journal in a single total order compatible with the RVN ordering.

### 2.3 Connecting the two

A Rust call to `acquire` / `heartbeat` / `release` corresponds to a three-step Leslie sub-trace (`sendReq; processX; recvResp`). Sequences of Rust calls produce sequences of Leslie sub-traces; we prove the Rust trace *refines* (simulates) a Leslie trace, which transfers `msg_writes_serialized` by induction.

The *cut*: we verify `acquire`, `heartbeat`, `release` (the protocol functions) plus the `LockStorage` trait (the DynamoDB interface). We do not verify the threaded client wrapper (`LockClient`, background heartbeat thread, session monitor). Per-call correctness is what the refinement establishes; the threaded layer is a scheduler of verified calls.

---

## 3. The Rust implementation

The Rust crate tree is structured around the verification cut:

```
ddb-lock-core/          — protocol functions, storage trait, types      (verified shadow)
ddb-lock-memory/        — Arc<Mutex<HashMap>> backend for tests          (proven impl)
ddb-lock-dynamodb/      — AWS SDK backend                                (axiomatized)
ddb-lock-client/        — threaded LockClient, background heartbeat       (above cut)
examples/               — end-user code
ddb-lock-core-verify/   — Verus sibling crate (below)
lean-bridge/            — Lean refinement package (below)
```

`ddb-lock-core` is deliberately Verus-friendly: synchronous, no `unsafe`, no `Arc`, no `tokio`, no threads. The three protocol functions are pure over a generic `S: LockStorage, C: Clock`. They compile and run as ordinary Rust, 47+1 tests pass, zero verifier dependencies.

### 3.1 The protocol functions

The three protocol functions follow the structure given in §2.1. Pseudocode, closely following the committed source:

```rust
pub fn acquire_nonblock<S: LockStorage, C: Clock>(
    storage: &S, clock: &C, owner: &OwnerName, opts: &AcquireOptions,
) -> Result<LockItem, AcquireError> {
    let now = clock.now();
    match storage.get(&opts.key)? {
        None => {  // Case 1: install
            let new = StoredLock { rvn: Rvn::new(), owner: owner.clone(), … };
            storage.put_if_absent(&new)?;
            Ok(LockItem { stored: new, acquired_at: now })
        }
        Some(existing) if existing.is_released => {  // Case 2: takeover
            let new = StoredLock { rvn: Rvn::new(), owner: owner.clone(), … };
            storage.update_if(&existing.rvn, &existing.owner, &new, /*expect_is_released=*/ true)?;
            Ok(LockItem { stored: new, acquired_at: now })
        }
        Some(_) => Err(AcquireError::NotAvailable),  // Case 3: held
    }
}
```

`heartbeat` and `release` are structurally similar: a CAS-gated storage call in a function body short enough to annotate with pre/post-conditions directly.

### 3.2 The `LockStorage` trait

All protocol functions are generic over a `LockStorage` trait. The trait has four methods — `get`, `put_if_absent`, `update_if`, `delete_if` — each atomic with respect to the backing store. The traits of the two concrete backends (`MemStorage`, `DynamoDbStorage`) implement atomicity via `Mutex` and DynamoDB's `ConditionExpression` respectively.

The `update_if` method takes a `expect_is_released: bool` parameter (added when closing E1 — see §8). This tells the storage layer whether the CAS should additionally require the current row's `is_released` flag to match. Prior to the E1 fix the CAS was rvn+owner only; after the fix `expect_is_released` threads through to the condition expression.

### 3.3 The client layer (above the cut)

`ddb-lock-client` wraps `ddb-lock-core` with an `Arc<LockClient>`-based threaded API. It manages:
- a `HeldLocks` map tracking currently-held leases,
- a background heartbeat thread that refreshes RVNs at regular intervals,
- a session monitor that can trigger best-effort release on dropped handles,
- reentrant acquire via refcounting.

None of this is verified. Per the cut at `LockStorage`, the refinement proof establishes per-call correctness. The threaded client is a *scheduler* of verified calls; its own correctness is an orthogonal question that we discuss in §10.

---

## 4. Verus annotations: the verified shadow

The Verus work lives in a **sibling crate** (`ddb-lock-core-verify`) that depends on `ddb-lock-core` but is not depended upon by any production crate. This is §5's first generalizable principle; here we describe the annotations themselves.

### 4.1 The `VerifiedLockStorage` trait

The production `LockStorage` trait has plain Rust method signatures. The Verus-side shadow (`VerifiedLockStorage`) adds `spec fn` accessors for ghost state and `ensures` clauses for each method. Selected excerpts:

```rust
pub trait VerifiedLockStorage {
    spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;
    spec fn ghost_next_lease_token(&self) -> nat;

    fn update_if(
        &mut self,
        expect_rvn: &Uuid,
        expect_owner: &String,
        new: &StoredLock,
        expect_is_released: bool,          // added for E1 fix
    ) -> (r: Result<(), StorageError>)
        ensures match r {
            Ok(()) =>
                old(self).ghost_items().dom().contains(new.key)
             && old(self).ghost_items()[new.key].rvn == *expect_rvn
             && old(self).ghost_items()[new.key].owner == *expect_owner
             && old(self).ghost_items()[new.key].is_released == expect_is_released
             && self.ghost_items() == old(self).ghost_items().insert(new.key, *new),
            Err(StorageError::ConditionalCheckFailed) =>
                self.ghost_items() == old(self).ghost_items(),
            Err(_) =>
                self.ghost_items() == old(self).ghost_items(),
        };

    // get, put_if_absent, delete_if similarly…
}
```

The verified trait uses `&mut self` where the real trait uses `&self` with interior mutability. This is a deliberate modeling simplification (§5.2 of the bridge plan): callers are presumed to have unique access to a storage handle while a call is in flight. For the threaded `LockClient` layer this is trivially true (the client's `HeldLocks` mutex serializes all protocol calls).

### 4.2 The three protocol functions, annotated

Each protocol body is annotated with its full pre/post-condition. Selected excerpt from `heartbeat.rs`:

```rust
pub fn heartbeat<S: VerifiedLockStorage>(
    storage: &mut S, gen: &mut RvnGen, lock: &mut LockItem, now: Instant, opts: &HeartbeatOptions,
) -> (r: Result<(), HeartbeatError>)
    requires
        old(storage).ghost_items().dom().contains(old(lock).stored.key)
          && old(storage).ghost_items()[old(lock).stored.key].rvn == old(lock).stored.rvn
          && old(storage).ghost_items()[old(lock).stored.key].owner == old(lock).stored.owner
        ==> old(storage).ghost_items()[old(lock).stored.key].lease_token
            == old(lock).stored.lease_token,
    ensures
        // … post-state matches E1/B3/B4/V4 per the plan; see §6.3 for ghost counter handling …
{
    if lock.is_expired(now) { return Err(HeartbeatError::LeaseExpired); }
    if lock.stored.is_released { return Err(HeartbeatError::OwnershipLost); }
    let fresh_rvn = gen.fresh();
    let new_stored = StoredLock { rvn: fresh_rvn, lease_token: lock.stored.lease_token, ..lock.stored.clone() };
    match storage.update_if(&lock.stored.rvn, &lock.stored.owner, &new_stored, /*expect_is_released=*/ false) {
        Ok(()) => { lock.stored = new_stored; lock.acquired_at = now; Ok(()) }
        Err(StorageError::ConditionalCheckFailed) => Err(HeartbeatError::OwnershipLost),
        Err(e) => Err(HeartbeatError::Storage(e)),
    }
}
```

The function body is a direct Verus-annotated translation of the production `ddb-lock-core::protocol::heartbeat`. The `lease_token` ghost field (§6.3) is the Option D hook for grounding the cross-layer refinement.

### 4.3 The two storage backend implementations

**`VerifiedMemStorage`**. The in-memory backend is proved to implement `VerifiedLockStorage`. The proof uses a `Ghost<Map>` field on the wrapper that mirrors the underlying `Arc<Mutex<HashMap>>`; each exec-side call is followed by a `proof { self.items@ = … }` update to the ghost state. The trait's ensures — including forall-k unchanged-entries clauses — are derived from `vstd::Map`'s axioms plus a small number of `assume_specification` blocks for the non-Verus-aware `MemStorage::*` delegate helpers. **Result: 4 plain-Rust delegate functions are the trust edge; the trait impl body itself is a proven theorem.**

**`VerifiedDynamoDbStorage`**. The DynamoDB backend is marked `external_body` and its ensures axiomatized. The trust edge is a single-file comment that cites DynamoDB's `ConditionExpression` atomicity documentation and argues each of the four trait methods matches a documented condition expression.

### 4.4 What Verus verifies

18 verification conditions across the verify crate, all discharged by Z3 in under 2 seconds cold (under 1 second warm). Zero sorries. The VCs include:
- `acquire_nonblock` ensures match for Cases 1, 2, 3;
- `acquire_blocking` bounded-iteration termination + ensures;
- `heartbeat` ensures for Ok / LeaseExpired / OwnershipLost branches;
- `release` ensures for hard-delete / soft-release / best-effort branches;
- `VerifiedMemStorage::get / put_if_absent / update_if / delete_if` ensures;
- some helper spec-function laminations (`stored_lock_eq`, `option_vec_u8_eq`, `apply_new_data_choice`).

---

## 5. The Verus⇄Lean bridge

### 5.1 The sibling verification crate pattern *(generalizable principle)*

**Problem**. Verus is invoked via `cargo verus verify`, which wraps `cargo build` with `RUSTC_WRAPPER=verus`. For the verifier to see your code, it must be compiled as a Verus-instrumented cargo package. The straightforward approach is to add Verus as a dependency of the crate you want to verify:

```toml
[dependencies]
vstd = { path = "../../verus/vstd", optional = true }
# ...
[features]
verus = ["dep:vstd"]
```

and gate the verified annotations with `#[cfg(feature = "verus")]`. This pulls in 15+ Verus deps (`vstd`, `verus_builtin`, `verus_builtin_macros`, several `syn`/`quote` re-exports, `state_machines_macros`, etc.) whenever the feature is enabled.

For the production Rust crate, this is undesirable for two reasons. First, downstream consumers who only want to *use* the lock client (not verify it) must tolerate the 15 extra deps in their transitive dependency graph whenever the feature is inadvertently enabled — even if they never invoke the verifier. Second, `cargo verus verify` has an unresolved upstream bug (T1 in our findings) where `--features` is not forwarded to its internal `cargo metadata` call, so optional Verus deps remain invisible to the verifier driver. The natural workaround — non-optional Verus deps — unconditionally pollutes the production dep graph.

**Pattern**. Split the verification annotations into a *sibling crate* that depends on the production crate but is not in its dependency graph. In our tree:

```
ddb-lock-core/           ← production; zero Verus deps
ddb-lock-core-verify/    ← sibling; Verus deps unconditional
```

The sibling crate defines its own Verus-annotated shadow types (`VerifiedLockStorage` trait, protocol function shadows, etc.) mirroring the production types. Production builds (`cargo build`) include production crates only. Verification builds (`cargo verus verify -p ddb-lock-core-verify`) include the sibling.

**Generalizability**. The pattern works for any language where verifier tooling is structured as a `cargo`-like wrapper around the compiler. It separates the question "does this code run?" from the question "does this code satisfy its spec?" at the build-system level, which we believe is the right factoring:
- Production engineers can disregard verifier deps entirely.
- Verification engineers work in an isolated crate with looser constraints.
- CI pipelines can run verification separately (and slower) from production builds.

The *shadow trait* is the one cost: the `VerifiedLockStorage` trait in the sibling crate is not literally the production `LockStorage` trait; we manually verify that the production impls (`MemStorage`, `DynamoDbStorage`) can be wrapped into types satisfying the verified trait. In our case this verification is mechanical (`VerifiedMemStorage` and `VerifiedDynamoDbStorage` are one-file wrappers). In larger codebases the shadow trait would require mechanical generation or a trait-alias mechanism not yet standard in Verus.

### 5.2 `verus -V emit-lean`

Verus includes an experimental `-V emit-lean=DIR` flag that emits Lean artifacts alongside the usual Z3-discharged verification results. Running

```bash
cargo verus verify -p ddb-lock-core-verify -- -V emit-lean=lean-bridge/generated
```

produces ~270 KB of Lean code spread over four files. The relevant ones for this paper:

- **`GeneratedStandalone.lean`** — Lean `def`s for every `spec fn` in the verify crate (`stored_lock_eq`, `option_vec_u8_eq`, etc.) and `theorem … := by sorry` stubs for every verified exec-function contract.
- **`GeneratedVCs.lean`** — the AIR (Verus's intermediate representation) verification conditions as Lean theorems. Again stubbed with `sorry`.
- **`GeneratedLeslieBridge.lean`** — skeleton Leslie `ActionSpec` packaging.
- **`GeneratedBridge.lean`** — Lean type-level skeleton (opaque `VerusTy "..."` wrappers, `VerusMap`, `VerusSet`, `VerusSeq`).

The `sorry` stubs are the *obligations* for the Lean side: each restates an ensures clause that Verus has already discharged, awaiting a Lean-layer grounding.

Our refinement proof **does not directly consume the generated sorries**. We use them as a checked cross-reference — they tell us exactly what Verus verified, in the exact shape Lean needs. We restate the handful of contracts we need as explicit axioms in `VerusContracts.lean` (three: `acquire_contract`, `heartbeat_contract`, `release_contract`), and we rely on the fact that Verus discharged the corresponding VCs (via the full test suite `cargo verus verify`) to justify each axiom.

This is Tier 1 of §5 of our plan: *trust Z3; restate contracts as Lean axioms*. Tier 2 (where one or more contracts can't be Z3-discharged and must be proved in Lean from the emitted VCs) is provided for but not exercised in this project.

### 5.3 Lean package layout

```
lean-bridge/
├── lakefile.lean                    — Lake package config; depends on Leslie
├── lean-toolchain                   — pinned Lean 4.27.0
├── DdbLockBridge/
│   ├── VerusContracts.lean          — axiomatized contracts + opaque types
│   ├── SimRel.lean                  — SimRelV2 structure
│   ├── Refinement.lean              — three per-call obligations + top theorem
│   └── SoundnessCheck.lean          — regression test, expected to fail
└── generated/                       — Verus-emitted Lean artifacts
```

The Lake package depends on Leslie (checked out as a sibling directory) for `MsgLeaseLock` and `Leslie.Refinement`'s trace-induction primitives (`Star.refl`, `Star.step`, `Star.trans`, `pred_implies`).

---

## 6. The refinement proof

### 6.1 The simulation relation `SimRelV2`

```lean
structure SimRelV2 {n : Nat} (hn : n ≥ 1) (r : RustState) (m : MsgLeaseState n) : Prop where
  network_clean : m.network = []
  holder_eq     : match rustHolder r with
                  | none => m.lockHolder = none
                  | some sl => m.lockHolder = some (ownerToFinN n hn sl.owner)
  token_eq      : ∀ sl, rustHolder r = some sl →
                        m.myToken (ownerToFinN n hn sl.owner) = sl.leaseToken
  leaseActive_eq         : m.leaseActive = match rustHolder r with none => false | some _ => true
  nextToken_coherence    : ∀ sl, rustHolder r = some sl → sl.leaseToken + 1 = m.nextToken
  nextToken_counter      : r.nextLeaseToken = m.nextToken
  believesLeader_coherence : ∀ sl, rustHolder r = some sl →
                                   m.believesLeader (ownerToFinN n hn sl.owner) = true
```

Seven fields. Each represents a joint invariant of the Rust state and the Leslie state at a trace-boundary point. The key design decisions:

**`network_clean`**. Leslie's model includes a per-principal message network; Rust's storage model does not. At the boundary between two Rust calls, we require Leslie's network to be empty. This is sound because each Rust call corresponds to a bounded Leslie *sub-trace* that starts and ends with an empty network — intermediate states with messages in flight appear only inside sub-traces, not at their endpoints. The invariant makes Leslie's non-local gates (e.g., `processHeartbeat`'s `∀ t, acquireResp p t ∉ network` clause) trivially discharged.

**`holder_eq`** and `leaseActive_eq` tie the Leslie holder identity to the Rust storage row at the distinguished `primaryKey`. A soft-released row (`is_released=true`) maps to Leslie's `lockHolder = none` — the lock is logically available even though the row still exists.

**`token_eq`** and `nextToken_coherence` connect the leaseholder's Leslie token to the stored row's `leaseToken` ghost stamp. This is the Option D hook (§6.3): `leaseToken` is a `Ghost<nat>` field on `StoredLock` that `acquire` stamps with the pre-call counter and `heartbeat` preserves across RVN rotation.

**`nextToken_counter`** links the Rust ghost counter (`r.nextLeaseToken`) to the Leslie counter (`m.nextToken`). This is the global coupling that makes refinement work: every successful acquire bumps both counters by one, keeping them in lockstep.

**`believesLeader_coherence`** was added late. It captures a Leslie invariant (a principal who is a holder believes it is the leader) in the simulation relation rather than in a cross-layer bridge axiom. We derive its preservation directly from Leslie's action definitions (`recvAcquireResp` sets `believesLeader p = true` in its transition).

### 6.2 Per-call refinement obligations

Three obligations, one per protocol function:

```lean
theorem acquire_refines (hn : n ≥ 1) (rPre rPost : RustState) (owner : OwnerName) …
    (hSim : SimRelV2 hn rPre mPre)
    (hContract : <acquire_nonblock contract body, unpacked>) :
    ∃ mPost, Star (msgLeaseSpec n).toSpec.next mPre mPost ∧ SimRelV2 hn rPost mPost

theorem heartbeat_refines …  -- analogous
theorem release_refines …    -- analogous
```

Each obligation is proved by case-splitting on the result type (`Ok` / various `Err`) and then, for the success branch, constructing a three-step Leslie sub-trace. The success-case structure for `acquire`:

1. **Unpack** `hContract` into the post-state contract conjuncts (frame clause, pre-state CAS witness, fresh-RVN freshness, ghost counter bump).
2. **Sub-case** on whether `opts.key = primaryKey`. Non-primary-key acquires "stutter" on the Leslie side (no sub-trace, `Star.refl`), because the simulation relation only tracks `primaryKey`.
3. **Primary-key acquire**: bind `p := ownerToFinN owner`, `token := preNextToken`. Construct `m1, m2, m3` as three intermediate Leslie states. Fire `sendAcquireReq p; processAcquire p; recvAcquireResp p token`. Each step's gate discharges from SimRelV2 fields + contract conjuncts. Rebuild `SimRelV2` at the trace endpoint.

The `release` and `heartbeat` obligations follow the same structure. Each is ~300 lines of Lean; each closes without `sorry` and without invoking Classical reasoning beyond `propext` / `Classical.choice`.

### 6.3 Ghost-counter grounding *(generalizable principle)*

The non-trivial design question: how does the Rust `Rvn` (a UUID rotated on every heartbeat) map to Leslie's `nextToken` (a monotonic counter bumped only by `processAcquire`)?

**Naive attempt.** Axiomatize a function `rvnToNat : Uuid → Nat` together with two bridge axioms:

```
rvn_fresh_matches_nextToken : ∀ fresh RVN rvn, rvnToNat rvn = mPre.nextToken
heartbeat_bridge_inv :        ∀ heartbeat post-RVN rvn',
                                 rvnToNat rvn' = rvnToNat (pre-heartbeat rvn)
```

The first axiom equates any newly-generated RVN's Nat-image with the pre-call Leslie counter. The second asserts that `rvnToNat` is invariant under heartbeat rotation. Both are *plausible* — the first matches acquire semantics, the second lets `SimRelV2.token_eq` transfer across heartbeat.

But they are **jointly inconsistent** with `SimRelV2.nextToken_coherence` (the holder's RVN maps to `nextToken - 1`): the heartbeat's post-RVN is fresh (contract gives `¬ rPre.usedRvns post.rvn`), so the first axiom pins it to `mPre.nextToken`; the second axiom equates it to the pre-RVN's image, which coherence pins to `mPre.nextToken - 1`; together, `nextToken = nextToken - 1`.

We detected this in a dedicated `SoundnessCheck.lean` file; see §7.

**The fix: ghost-counter grounding.** Add a `Ghost<nat>` field to the Verus `StoredLock`:

```rust
pub struct StoredLock {
    pub key: LockKey, pub owner: String, pub rvn: Uuid,
    pub lease_duration: Duration, pub data: Option<Vec<u8>>,
    pub is_released: bool,
    pub lease_token: Ghost<nat>,   // ← added
}
```

Stamp each new row at acquire time with a monotonic counter; preserve the stamp across heartbeat rotations:

- `acquire` (Case 1/2): `new_stored.lease_token = Ghost(pre.ghost_next_lease_token())`; counter bumped.
- `heartbeat`: `new_stored.lease_token = lock.stored.lease_token`; counter unchanged.
- `release`: no RVN/token change.

On the Lean side, `rvnToNat` is eliminated. `SimRelV2` talks about `sl.leaseToken` — a field projection from `StoredLock` — rather than a trusted `Uuid → Nat` embedding. The formerly-axiomatized bridge facts become *theorems*:

- "fresh RVN maps to nextToken": derivable from the `acquire` contract's ensures (`item.lease_token = pre.nextLeaseToken`) combined with `SimRelV2.nextToken_counter` (`pre.nextLeaseToken = mPre.nextToken`).
- "heartbeat preserves RVN's Nat-image": derivable from the `heartbeat` contract's ensures (`postLock.lease_token = preLock.lease_token`).

**Generalizability**. The grounding idiom is: when a refinement requires a spec-level property that the base-layer semantics don't naturally preserve, add ghost state to the verification layer that mediates between the two. This is *not* the same as strengthening the base-layer spec (which would require reworking the production code). The ghost state is erasable at compile time — no runtime cost — but promotes an axiomatic bridge invariant into a proven theorem.

We believe this pattern is broadly applicable to refinement proofs between systems with different "bookkeeping rates." Anywhere a concrete implementation maintains more-fine-grained state than the abstract spec (or vice versa), a ghost-layer mediator can eliminate the bridge axiom.

### 6.4 Trace induction and the top theorem

```lean
theorem ddb_lock_rs_refines_msg_lease_lock
    (hn : n ≥ 1) (rInit rFinal : RustState) (mInit : MsgLeaseState n)
    (hSim : SimRelV2 hn rInit mInit)
    (hTrace : Star RustStep rInit rFinal) :
    ∃ mFinal, Star (msgLeaseSpec n).toSpec.next mInit mFinal ∧ SimRelV2 hn rFinal mFinal
```

Proof: induction on `hTrace`. For each `RustStep`, dispatch on its constructor (`acquire` / `heartbeat` / `release`), invoke the matching per-call obligation, and concatenate Leslie sub-traces via `Star.trans`.

The safety transfer corollary:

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

Proof: apply the refinement theorem to get `mFinal`; apply Leslie's `msg_writes_serialized` to the resulting Leslie trace.

The one ceremony: `msg_writes_serialized` is phrased over exec-level infinite traces (`□⌜…⌝`). We pad the finite `Star` path to an infinite trace via a standing `sendAcquireReq` action, invoke the safety theorem at the endpoint index, and rewrite back. This wraps in ~30 lines of Lean.

---

## 7. Soundness discipline *(generalizable principle)*

### 7.1 The Phase 3 D bug

The ghost-counter grounding described in §6.3 was introduced as **Option D** in a design discussion — the "most rigorous" alternative. An earlier attempt (**Phase 3 C**) tried to keep the bridge axioms but "simplify" `acquire_bridge_inv` by generalizing its antecedent. Specifically, the old axiom form

```lean
axiom acquire_bridge_inv :
  ∀ hContract : <full acquire contract body>,
    result = ok item →  rvnToNat item.rvn = mPre.nextToken
```

was rewritten as a scope-free universal:

```lean
axiom rvn_fresh_matches_nextToken :
  ∀ rvn, ¬ r.usedRvns rvn →  rvnToNat rvn = m.nextToken
```

The new axiom is *strictly stronger*: it applies to any fresh RVN, not just acquire-generated ones. It was accepted because — read in isolation — it looked like a direct consequence of "UUIDs are distributed monotonically with the token counter."

The consolidation introduced an inconsistency with the pre-existing `heartbeat_bridge_inv` (which claims heartbeat preserves `rvnToNat`): a fresh RVN generated during a heartbeat now pinned to `mPre.nextToken`, but by `heartbeat_bridge_inv` also equal to the pre-heartbeat RVN's image, which `SimRelV2.nextToken_coherence` pinned to `mPre.nextToken - 1`. Contradiction.

### 7.2 How we caught it

We wrote a regression test, `SoundnessCheck.lean`, whose job is to *fail to compile*:

```lean
example
    (hn : n ≥ 1) (rPre : RustState) (mPre : MsgLeaseState n)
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
  rw [hSlRvn] at h2; rw [hRvnEq] at h1
  omega
```

Under Phase 3 C, this compiled. Under Option D (and subsequent eliminations of the residual axiom), it fails with three errors: two unknown-identifier errors (the axioms no longer exist) and one type mismatch (`nextToken_coherence` now talks about `leaseToken`, not `rvnToNat`).

**Generalizable principle**. When composing axioms across layers, maintain a commit-tracked regression test that attempts to prove `False` from the current axiom set. The file is *expected to fail to compile*. Any edit that makes it succeed indicates an axiom consolidation has gone wrong.

This is cheap (20 lines of Lean), specific (it catches exactly the inconsistency it's shaped to catch), and composable (one `SoundnessCheck.lean` per axiom cluster you want to defend). We believe it generalizes beyond our project — **any proof development that axiomatizes cross-layer invariants should maintain such a file**.

### 7.3 The final axiom inventory

After Option D and E1 (§8), the top theorem depends on 24 axioms:

| Category | Count | Names |
|---|---|---|
| Lean kernel | 3 | `propext`, `Classical.choice`, `Quot.sound` |
| Opaque Rust types | 8 | `LockKey`, `StoredLock`, `LockItem`, `Rvn`, `OwnerName`, `Instant`, `AcquireOptions`, `ReleaseOptions` |
| Field projections | 11 | `StoredLock.{key, owner, rvn, isReleased, leaseToken}`, `LockItem.{stored, acquiredAt, isExpiredSpec}`, `AcquireOptions.key`, `ReleaseOptions.{bestEffort, deleteOnRelease}` |
| Modeling choices | 2 | `ownerToFinN` (owner-to-principal embedding), `primaryKey` (single-key restriction) |

No cross-layer bridge invariants. No `heartbeat_bridge_inv`-style axioms. Every axiom is either (a) a Lean kernel standard, (b) a Rust-struct-is-abstract modeling choice, or (c) a single-key-scope simplification that can be lifted compositionally.

---

## 8. The E1 race: a real bug, surfaced by the proof

*(This section retells the findings in `docs/findings-for-paper.md` at publication-appropriate level.)*

### 8.1 What the proof surfaced

The `heartbeat_refines` obligation requires establishing that, if heartbeat succeeds, the post-state storage row at the held key has `is_released=false` (which, in turn, lets SimRelV2's holder_eq fire). The pre-fix Rust `update_if` CAS checked `rvn + owner` only, not `is_released`. We initially worked around this at the Lean layer via a `heartbeat_bridge_inv_residual` conjunct that asserted the stored row's `is_released` matches the caller's handle. That conjunct was correct *when the preconditions of heartbeat were satisfied* — but we could not derive it from the `update_if` contract.

### 8.2 Why this is a real race

The residual conjunct encoded an ambient invariant that doesn't always hold in the real Rust code. In particular: if caller A has a live `LockItem`, soft-releases it, and caller B (same owner) concurrently heartbeats using a stale clone of the pre-release handle, then:

1. B's heartbeat sees `lock.is_released == false` (stale local field) — E1 guard doesn't fire.
2. B's `update_if` with `expect_rvn == X, expect_owner == A` matches the stored row (A had soft-released but preserved rvn/owner).
3. B's update succeeds, replacing the stored row with `{rvn: fresh, is_released: false}` — the lock is **resurrected**.

This is reachable single-threaded via `.clone()` of a `LockItem`, and concurrently via any path where two threads share an `Arc<LockItem>` (or one thread saves a copy before calling release).

The `ddb-lock-client` threaded API masks this by holding `HeldLocks` mutex across `protocol::heartbeat`, but the `ddb-lock-core::protocol::*` functions are `pub` and callable directly.

### 8.3 The fix

We strengthened `update_if` at every layer:

- **`LockStorage::update_if`** gains an `expect_is_released: bool` parameter.
- **`DynamoDbStorage`** emits two distinct `ConditionExpression`s — `PK_EXISTS_RVN_OWNER_ACTIVE` (requires `attribute_not_exists(#released) OR #released = "0"`) and `PK_EXISTS_RVN_OWNER_RELEASED` (requires `#released = "1"`) — chosen at runtime by the parameter.
- **`MemStorage`** adds the matching `existing.is_released == expect_is_released` guard in its impl.
- **`VerifiedLockStorage::update_if`**'s ensures gains a corresponding conjunct.

All callers were updated: `heartbeat` and soft-`release` pass `false`; `acquire` Case-2 takeover passes `true`.

A regression test locks down the new behavior:

```rust
#[test]
fn update_if_rejects_soft_released_when_expecting_active() {
    let mem = MemStorage::new();
    // Install a soft-released row; confirm update_if(expect_is_released=false) fails.
    // ...
    assert!(matches!(mem.update_if(/*expect_is_released=*/ false, /*...*/),
                     Err(StorageError::ConditionalCheckFailed)));
}
```

Post-fix, the Lean `heartbeat_bridge_inv_residual` axiom's first conjunct is a derived consequence of the strengthened contract. We deleted the conjunct. Eventually, with the `believesLeader_coherence` refinement of `SimRelV2` (§6.1), the residual axiom had no conjuncts left and was deleted entirely.

### 8.4 What this demonstrates

E1 was a pre-existing bug in the Rust codebase before the Verus work started. It is the kind of TOCTOU race that code review *could* catch but *didn't* — the author had added an `if lock.stored.is_released { return Err(OwnershipLost); }` guard in `heartbeat`, commented the scenario, but the guard only fires on the local handle, not on state that a concurrent thread's clone might be in. The refinement proof forced us to articulate the condition under which heartbeat's post-state is consistent, which exposed the incompleteness of the existing guard.

This is the archetypal "bugs that the proof finds because it forces you to name the invariants" story. We fixed the real code. The fix is a five-line `ConditionExpression` change; the proof-forced thinking that produced it is what we want to replicate.

---

## 9. Evaluation

### 9.1 Trusted computing base

24 axioms at the top theorem, categorized in §7.3. Honest framing:

**Kernel (3)**: unconditional trust.

**Opaque-type modeling (19)**: Lean's treatment of the Rust types as abstract. Each could in principle be replaced with a concrete import from `lean-bridge/generated/GeneratedStandalone.lean`; we chose not to because the generated types use `VerusTy "..."` opaque wrappers that would require bespoke plumbing.

**Modeling choices (2)**: `ownerToFinN` (owner-to-principal embedding; conservative) and `primaryKey` (single-key scope; generalizable compositionally).

No bridge invariants. No cross-layer axioms that paper over semantic mismatches. No axioms whose "ground truth" depends on a code fix that hasn't landed.

For comparison: IronFleet's ~10k-line verified Paxos implementation lists a similar number of unverified system primitives (the OS interface, the network, etc.); Verdi's Raft proof has comparable axiomatic scaffolding for the network model. We believe 24 axioms is a competitive number for a proof at this scale.

### 9.2 Verification effort

*(Placeholder — to measure before submission.)*

Approximate effort:
- Rust implementation: ~X person-days (baseline — would have been written regardless).
- Verus annotations + VC discharge: ~X person-days.
- Lean refinement proof: ~X person-days.
- Total verification-specific effort: ~X person-days.

Source-LOC:
- `ddb-lock-core`: ~X lines.
- `ddb-lock-core-verify`: ~X lines (annotations + shadow types).
- `lean-bridge/DdbLockBridge/`: ~X lines.

Proof-to-code ratio: ~X:1.

### 9.3 Found bugs

Four:
1. **F1** (`hold_lock_on_service_unavailable=false` inoperative). Found by pre-Verus code review; fixed before verification started.
2. **F2** (Java parity: upstream Java DynamoDB lock client has the same class of bug as F1, in worse form). Documented; not fixed (upstream out of scope).
3. **E1** (`update_if` CAS allows resurrection of soft-released locks via stale clones). Surfaced by refinement-proof obligations; fixed in Rust code; see §8.
4. **T1** (`cargo verus verify` doesn't forward `--features` to its internal `cargo metadata`). Worked around via the sibling-crate pattern; upstream fix filed but not yet landed.

E1 is the headline. F1 was found by normal code review; E1 required the proof machinery to catch because the invariant it violates was never written down informally.

---

## 10. Limitations

### 10.1 Single-key scope

`primaryKey` is a distinguished-key axiom. Real deployments use many keys. The refinement is compositional across keys — each key refines an independent `MsgLeaseLock` instance, and the `LockStorage` frame clause guarantees non-interference — but we have not formalized the composition. Adding it is mechanical and uninteresting for a POPL paper; we may include it for a subsequent submission.

### 10.2 The threaded client is above the cut

`ddb-lock-client` is not verified. Per-call protocol correctness is what transfers; the threaded scheduler's own correctness (`HeldLocks` concurrency, background heartbeat discipline, reentrant acquire refcounting, `Drop` correctness on `Arc<LockClient>`) is a separate undertaking. We believe Verus's tokenized state machines are a reasonable fit, but have not attempted the proof.

### 10.3 Per-call atomicity is axiomatized

The `LockStorage::update_if` ensures describe an atomic pre→post transition. In the real code, atomicity is provided by DynamoDB's `ConditionExpression` (for the DynamoDB backend) or `Arc<Mutex<HashMap>>` (for `MemStorage`). We trust these primitives do what they claim. A proof of atomicity itself (e.g., a Rust-level concurrency model of the `Mutex` + `HashMap` interaction) is out of scope.

### 10.4 Safety only

`msg_writes_serialized` is a safety property. Liveness (a contesting client eventually acquires the lock), timing (heartbeats fire often enough to prevent lease expiry), and fairness (no client is starved) are out of scope.

### 10.5 DynamoDB as trust edge

`VerifiedDynamoDbStorage` is marked `external_body`. The single-file comment cites the relevant DynamoDB documentation. If AWS were to change the semantics of `ConditionExpression` — or if we've misread the current semantics — the refinement proof's real-world validity would be compromised. This is a structural limitation of proving against a third-party service.

---

## 11. Related work

*(Sketch; full bibliography at a later pass.)*

**Distributed protocol verification in Verus.** The `Rwlock`, `FlatCombine`, and cache-coherence examples in the Verus repo are methodological precursors. Our work extends the pattern to a *refinement* proof against an external abstract spec, rather than proving intrinsic safety invariants.

**Refinement proofs in Lean.** Leslie itself builds on the TLA+-style action-spec refinement pattern pioneered by Lamport and mechanized in various Coq / Isabelle / Lean frameworks. Our contribution is the end-to-end composition with Verus at the implementation layer.

**Large verified distributed systems.** IronFleet (Coq), Verdi (Coq), CertiCoq applied to Paxos, and others are the closest comparables. Most verify a monolithic protocol; ours targets a production-adjacent Rust port of an existing production artifact and focuses on the cross-layer trust story.

**Cross-verifier composition.** `verus -V emit-lean` is one of several recent tools for bridging verification proof assistants (cf. `F*→Low*`, `Coq→Lean`). Our paper is, to our knowledge, the first published refinement proof that actively uses the Verus→Lean bridge for a real application.

**Bugs found by verification.** E1 is an instance of the "specification makes you write down the invariant, which makes you notice the invariant is false" archetype. Similar stories appear in IronFleet and Verdi's published retrospectives.

---

## 12. Conclusion

We presented an end-to-end refinement proof connecting a Rust port of the Amazon DynamoDB lock client to the `MsgLeaseLock` TLA-style specification. The proof transfers the specification's `msg_writes_serialized` safety theorem to real program traces over a trust base of 24 modeling-choice axioms. The effort surfaced a real race in the Rust protocol-layer API (E1), which we fixed in the codebase.

The methodological contributions — the sibling verification crate pattern, the ghost-counter grounding idiom, and the soundness regression test — are what make this more than a single case study. Cross-verifier refinement proofs are viable for production-adjacent code, *provided* the trust boundary between verifiers is treated as a first-class proof artifact. Naive axiomatic bridges between systems with different bookkeeping rates (token rotation vs. monotonic counters) introduce subtle inconsistencies; explicit ghost-state mediation, plus a cheap regression test that attempts to prove `False`, are sufficient discipline to catch them.

We release the proof as `ddb-lock-rs`: a 4-crate Rust workspace (production), 1 sibling verification crate (18 Verus VCs, 0 errors), and 1 Lean package (0 sorries). The 47+1 workspace tests pass; `cargo verus verify` passes; `lake build` passes.

---

## Appendix A — Reproducibility

Working directory: `github.com/…/ddb-lock-rs`.

Build:
```bash
cd ddb-lock-rs
cargo build                                    # production
cargo test --workspace                         # 48 tests pass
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

---

## Appendix B — Outstanding follow-up work

Items deferred from this paper:

- Multi-key refinement generalization (mechanical lift of `primaryKey`).
- Verification of the threaded `ddb-lock-client` layer.
- Liveness theorems.
- Proof of `update_if` atomicity from a lower-level Rust concurrency model.
- Replacement of opaque-type axioms with concrete imports from the Verus-emitted `GeneratedStandalone.lean`.

---

## Notes to self / iteration notes

*Iteration targets for v0.2:*
- Fill in §9 effort measurements. Actual person-days needed.
- Tighten §5.1 on the sibling-crate pattern — compare more carefully to feature-gated verification in Coq/Isabelle ecosystems.
- Get actual LOC counts in §9.2.
- Related work section needs real citations (currently a sketch).
- Consider whether §7 (soundness discipline) should be closer to the front — it may be the strongest scientific contribution.
- The paper as written is ~5500 words; POPL limit is typically 10-12 pages which is ~6000-7500 words of body text. We have room to expand.
- Decide on venue commitment (POPL vs PLDI vs OSDI) — the framing changes accordingly.
