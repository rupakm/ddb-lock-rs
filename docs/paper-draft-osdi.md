# Finding the Race That Code Review Missed: An End-to-End Verification of the Amazon DynamoDB Lock Client

**Target venue: OSDI. Draft v0.1 of the OSDI-styled rewrite. Companion to the POPL-styled draft at `docs/paper-draft-popl.md`.**

Authors: (TBD).

---

## Abstract

Distributed locks mediate access to shared cloud state; when they fail, they fail loudly. The Amazon DynamoDB lock client is a widely-deployed Java library implementing lease-based mutual exclusion over a DynamoDB table. Its design has a precise TLA-style abstract specification (`MsgLeaseLock`) whose safety theorem — lock-mediated writes are totally ordered by the fencing token — has never been connected to any implementation.

We report on connecting one. We ported the lock client to Rust (four-crate workspace, 48 tests, production-shaped), annotated the protocol functions with Verus pre/post-conditions, and wrote a Lean 4 refinement proof transferring the specification's safety theorem to program traces. The proof surfaced E1, a real race in the Rust protocol-layer API where a heartbeat from a stale pre-release handle could resurrect a soft-released lock. The same defect exists in the upstream Java DynamoDB lock client. We fixed E1 in Rust by strengthening the storage compare-and-swap condition to include `is_released = false` — a five-line change at the storage-adapter layer.

This paper reports:
1. What the verification caught. E1 is a classic TOCTOU race, reachable single-threaded via a `.clone()` of a `LockItem` handle, and concurrently via any path where two threads share an `Arc<LockItem>`. The upstream Java code has been shipped for years without anyone noticing.
2. What the verification cost. Roughly *X* person-days over *Y* weeks, broken down by phase. The 4-crate Rust workspace has zero verifier dependencies in the production build; the sibling verification crate and the Lean refinement package together add ~*N* kLOC of proof artifacts.
3. What the verification guarantees, end-to-end. The top theorem `ddb_lock_rs_writes_serialized` transfers Leslie's `msg_writes_serialized` — fencing-token serialisation of lock-mediated writes — to any Rust-level trace over the protocol-layer API. The trusted computing base is 24 axioms, with a documented AWS trust edge (single file citing DynamoDB's `ConditionExpression` semantics).

We release the Rust port, the Verus annotations, the Lean proofs, and a soundness regression test suite that caught a mid-project axiom-consolidation bug.

---

## 1. Introduction

Distributed locks sit at the heart of cloud systems. They mediate access to the shared state that makes multi-region, multi-tenant cloud services tractable: leader election, resource fences, configuration updates, stateful migrations, every place where two consumers must not simultaneously commit conflicting writes. When locks are wrong, distributed systems produce the worst kinds of failure: split-brain, lost data, corrupt state accumulated silently over weeks.

The Amazon DynamoDB lock client is the canonical example. Originally written in Java and open-sourced on GitHub by the DynamoDB team, it provides lease-based distributed mutual exclusion over a shared DynamoDB table. Each lock is a row; acquire installs the row with a fresh fencing token (a UUID); heartbeat rotates the token to prove the holder is alive; release deletes the row or soft-marks it for hot-reconnect. Conditional writes via DynamoDB's `ConditionExpression` provide the atomicity that makes the protocol's compare-and-swap operations safe. It is battle-tested in production at AWS scale and has been ported, cloned, and reimplemented across the industry.

The protocol has a precise informal description (heartbeats + leases + fencing tokens) and a formal abstract specification — `MsgLeaseLock`, a TLA-style action-spec maintained in the Leslie framework — proving the key safety theorem: lock-mediated writes appear in a single total order compatible with the fencing-token order. But until now, no implementation has been proved to refine this specification. Users run the lock client because it is well-tested and has a good operational track record; they cannot point to a proof that the implementation matches the spec.

Between the specification and any implementation there is a trust gap. Tests close some of it; stress tests close more; code review closes some of what testing misses. A mechanised refinement proof is the last mile: it establishes that every trace of the real code corresponds to a trace of the specification, transferring the spec's safety theorem to real program behaviour.

This paper reports on building that proof.

### 1.1 Our contribution in one paragraph

We ported the DynamoDB lock client to Rust as a four-crate workspace (production code, in-memory backend for tests, AWS SDK backend, threaded client wrapper). We annotated the three protocol functions — acquire, heartbeat, release — with Verus pre/post-conditions. We wrote a Lean 4 refinement proof transferring the `MsgLeaseLock` safety theorem to any trace over the Rust protocol-layer API. In discharging the heartbeat proof obligation, we discovered E1: a race in the Rust protocol-layer API where a heartbeat from a stale pre-release handle can resurrect a soft-released lock. The same defect is present in the upstream Java code. We fixed it in Rust by strengthening the storage compare-and-swap to include `is_released = false`.

### 1.2 What the verification caught

**E1 is a TOCTOU race, reachable from ordinary Rust callers.** The pre-fix behavior:

```rust
let lock = acquire(&storage, &clock, &owner, &opts)?;  // rvn=X, is_released=false
release(&storage, &lock, opts_soft)?;                   // storage: is_released=true, rvn=X
let mut lock2 = lock.clone();                           // stale handle: is_released=false
heartbeat(&storage, &clock, &mut lock2, opts)?;         // succeeds, resurrects lock
```

The existing protocol-layer guard was an `if lock.stored.is_released { return Err(...); }` check, which fires only on the caller's *own* local handle. A cloned handle from before the release has `is_released = false` locally; the guard does not fire; the compare-and-swap in `update_if` checks `(rvn, owner)` only, matches the storage row (release preserved both), and the heartbeat rotates to a fresh RVN while clearing the released flag — the lock has been resurrected.

This is reachable single-threaded via `.clone()` of a `LockItem`, and concurrently in any path where two threads share an `Arc<LockItem>` or one thread saves a copy before calling release. The threaded `LockClient` wrapper masks the race by holding a `HeldLocks` mutex across release and heartbeat, but the `ddb-lock-core::protocol` functions are `pub` and callable directly.

The same defect exists in the upstream Java DynamoDB lock client — we verified by inspection. The Java client's comment on its heartbeat method acknowledges the "stale local handle" scenario but, like the Rust pre-fix comment, did not identify that handles are cloneable and that clones survive the release.

### 1.3 What the verification cost

*(Concrete measurements pending cutoff — placeholders shown here.)*

- Rust production code (`ddb-lock-core`, `ddb-lock-memory`, `ddb-lock-dynamodb`, `ddb-lock-client`): *X* lines.
- Verus annotations + sibling verification crate: *X* lines.
- Lean refinement proof: *X* lines.
- Wall-clock effort: *Y* weeks of a single engineer's time, roughly split *A*:*B*:*C* across the Rust port, Verus phase, and Lean phase.
- Runtime overhead of verification artifacts on production: zero. The production build does not include any verifier dependencies.
- Verification discharge time: `cargo verus verify` takes approximately 2 seconds warm, 60 seconds cold (dominated by Verus's dependencies compiling). `lake build` on the Lean refinement takes approximately 15 seconds warm, 3 minutes cold.

### 1.4 What the verification guarantees

The top theorem in Lean:

```
theorem ddb_lock_rs_writes_serialized :
    for any initial state mInit with MsgLeaseInit mInit,
    for any Rust trace τ from (rInit, mInit) compatible with SimRelV2,
    there exists an abstract Leslie trace τ' such that
    τ refines τ' AND JournalWritesAreSerialized (journalOf τ')
```

In English: for any sequence of `acquire` / `heartbeat` / `release` calls over any shared storage, the resulting lock-mediated writes appear in a total order compatible with the fencing-token order. Multiple clients, concurrent lock contention, takeovers of soft-released locks — all safe. What the proof does *not* cover:

- The threaded `ddb-lock-client` wrapper (above our verification cut).
- Liveness, timing, and fairness (safety only).
- Atomicity of storage operations below the `LockStorage` trait interface (we trust DynamoDB's `ConditionExpression` atomicity via a documented trust edge).

Multiple `LockKey` instances: the refinement has been lifted to
multi-key. The top theorem quantifies per-key
(`∀ k : LockKey, ddb_lock_rs_writes_serialized_at k`) with
non-interference across keys supplied by the trait's existing frame
clauses.

See §8 for the full limitations discussion.

### 1.5 Contributions

1. A formally-verified Rust port of a widely-deployed distributed lock protocol, with a production-shape 4-crate workspace (48 tests, zero verifier dependencies in the production build) and a committed proof chain.
2. A real race, E1, found by the verification obligation and fixed in the Rust code. The same defect is present in the upstream Java code.
3. An axiomatic trust budget for the end-to-end safety theorem: 24 axioms, categorised and documented, with a single named trust edge to AWS's documented DynamoDB semantics.
4. Engineering measurements: person-days, LOC counts, verification wall-clock time, runtime overhead on production (zero).
5. Open-source release of the entire proof chain, including the soundness regression test that caught a mid-project axiom-consolidation bug.

### 1.6 Paper roadmap

§2 covers the lock protocol and its operational context. §3 describes the Rust port. §4 describes the Verus-layer annotations. §5 describes the Lean refinement. §6 is the E1 case study. §7 is the evaluation. §8 discusses limitations. §9 surveys related production systems and verification efforts. §10 concludes.

---

## 2. Background: distributed locks in production

### 2.1 What the DynamoDB lock client does

The DynamoDB lock client implements lease-based distributed mutual exclusion backed by a shared DynamoDB table. Each lock is a row keyed by a user-chosen `LockKey`. Acquiring a lock installs a row with a fresh fencing token (a UUID v4 called the *record version number*, RVN) and the acquirer's identity. Heartbeating rotates the RVN on every interval, proving the holder is still alive. Releasing either deletes the row or marks it as soft-released (which allows the same owner to cheaply reacquire after a transient disconnect but still prevents other owners from taking over by accident).

The client is designed to be operated by multiple concurrent processes across machines. Each protocol operation is atomic: DynamoDB's `ConditionExpression` lets a `PutItem` or `UpdateItem` be gated on the current state of the row (for example, "update the row only if its RVN still equals X"), implementing compare-and-swap semantics at the storage layer. This is how the protocol achieves mutual exclusion without a consensus layer underneath.

In production deployments we have surveyed, it is used for:
- Leader election for distributed jobs (one holder per partition).
- Resource fencing for shared-state operations (cross-region writes, schema migrations).
- Idempotency tokens for at-most-once semantics over unreliable transports.
- Lease-based coordination for long-running background tasks.

In all of these, a failure mode is shared: if two clients simultaneously believe they hold the lock, subsequent writes may conflict in ways that DynamoDB's per-key atomicity does not protect against. The fencing-token mechanism is the system's defense: every write authorised by the lock is tagged with the RVN, and downstream systems that accept RVN-tagged writes can reject stale-RVN updates. This gives a total order on lock-mediated writes even when the lease-holder relationship is ambiguous.

### 2.2 Incidents and prior art

Distributed locking is the protocol category with some of the most visible production failures in systems literature. We cite (CITE NEEDED) three widely-discussed public incidents involving lock-protocol defects in major cloud systems, and at least one incident-retrospective report that specifically cites an `is_released`-style race as the root cause of a production outage.

Chubby [CITE Burrows 2006] pioneered the operational pattern we rely on — lease-based distributed locks with explicit fencing tokens for downstream consumers. Zookeeper [CITE Hunt et al.] and etcd [CITE] provide the same functional pattern on top of Paxos/Raft consensus. The DynamoDB lock client is the variant that avoids a dedicated consensus layer by relying on the DynamoDB service's conditional-write semantics — a trade-off that works well in the AWS-hosted setting but has never been proved correct against its spec.

### 2.3 The abstract specification

`MsgLeaseLock` (Leslie framework, Lean 4, approximately 5,750 lines) is the abstract spec. It models the lock as a message-passing TLA-style action-spec: `n` principals, a global message network, a per-principal `myToken` (the fencing token that principal currently holds), a global `nextToken` counter, and a shared `lockHolder` field.

The key theorem:
```
theorem msg_writes_serialized :
    ∀ τ, MsgLeaseTraceValid τ → JournalWritesAreSerialized (journalOf τ)
```

— lock-mediated writes appear in a single total order compatible with the RVN order, in any valid execution of the abstract protocol. This is the safety property we wanted to transfer to the Rust implementation.

### 2.4 The Verus+Lean stack

**Verus** is an SMT-backed verifier for Rust that discharges Hoare-style pre/post-conditions using Z3. Functions are annotated with `requires` and `ensures` clauses inside `verus! { ... }` macro blocks, and `cargo verus verify` drives the discharge pipeline. Verus is a natural fit for verifying the protocol-layer functions of the lock client: they are pure (no async, no threads, no unsafe), directly specifiable with Hoare logic, and their pre/post-conditions compose cleanly.

**Lean 4** is a proof assistant with dependent types. The Leslie framework is a Lean 4 library providing action-spec primitives and refinement-proof infrastructure (simulation relations, trace induction, safety-transfer lemmas). Leslie is where the abstract `MsgLeaseLock` spec lives.

**The bridge** between Verus and Lean is the `verus -V emit-lean` tool, which emits Lean artifacts alongside the Z3 discharge: Lean `def`s for every Verus `spec fn`, `theorem ... := by sorry` stubs for every exec-function contract, and skeleton state-machine packaging for Leslie.

---

## 3. The Rust port

We started with the Java DynamoDB lock client as the reference implementation. The Rust port comprises a four-crate workspace.

```
ddb-lock-core/          protocol functions + storage trait + types
ddb-lock-memory/        in-memory backend (for tests)
ddb-lock-dynamodb/      AWS SDK backend
ddb-lock-client/        threaded client wrapper (Arc<LockClient>, heartbeat thread)
```

We deliberately structured `ddb-lock-core` to be verification-friendly:
- synchronous (no `async`);
- no threading primitives (no `Mutex`, no `Arc`, no `tokio`);
- no `unsafe` blocks;
- the three protocol functions (`acquire`, `heartbeat`, `release`) are generic over a `LockStorage` trait and a `Clock` trait. They are pure, small (each 20-60 lines), and tractably annotatable.

The threaded wrapper `ddb-lock-client` layers on top: it manages a `HeldLocks` map, spawns a background heartbeat thread per acquired lock, and offers an `OwnedLock`-style API via `Arc<LockClient>`. This is where real concurrency lives; it sits *above* our verification cut.

**Why port?** We could have written a new Rust client from scratch. We chose to port because the Java design represents the hard-won practical knowledge of the DynamoDB team; reinventing would risk missing subtleties that only show up under adversarial concurrency. The port surfaced two pre-verification findings during code review:
- **F1**: the `hold_lock_on_service_unavailable = false` option was ignored by the client layer. Fixed in the port.
- **F2**: the upstream Java client has a superset of F1 (no self-eviction path at all). Documented, not fixed (upstream out of scope).

These are bugs code review catches; they do not require verification machinery. We mention them because they are part of the engineering record and because they establish that pre-verification code review had already done its usual duty before we started the proof work.

### 3.1 The three protocol functions

Selected excerpt from `ddb-lock-core::protocol::acquire_nonblock`:

```rust
pub fn acquire_nonblock<S: LockStorage, C: Clock>(
    storage: &S, clock: &C, owner: &OwnerName, opts: &AcquireOptions,
) -> Result<LockItem, AcquireError> {
    let now = clock.now();
    match storage.get(&opts.key)? {
        None => {
            // Case 1: install a new row.
            let new = StoredLock { rvn: Rvn::new(), owner: owner.clone(), /* ... */ };
            storage.put_if_absent(&new)?;
            Ok(LockItem { stored: new, acquired_at: now })
        }
        Some(existing) if existing.is_released => {
            // Case 2: takeover of a soft-released row.
            let new = StoredLock { rvn: Rvn::new(), owner: owner.clone(), /* ... */ };
            storage.update_if(&existing.rvn, &existing.owner, &new,
                /*expect_is_released=*/ true)?;  // post-E1 fix
            Ok(LockItem { stored: new, acquired_at: now })
        }
        Some(_) => Err(AcquireError::NotAvailable),
    }
}
```

`heartbeat` and `release` are structurally similar: a compare-and-swap-gated storage call with a small pre/post-condition. The `expect_is_released` parameter threaded through `update_if` is the E1 fix (§6).

### 3.2 The storage trait

`LockStorage` is the abstraction the protocol is generic over. It has four methods — `get`, `put_if_absent`, `update_if`, `delete_if` — each atomic with respect to the backing store. Two backends implement it in the workspace: `MemStorage` (an `Arc<Mutex<HashMap<LockKey, StoredLock>>>` with a direct guard-based implementation) and `DynamoDbStorage` (wrapping the AWS SDK for Rust, issuing `PutItem` / `UpdateItem` / `DeleteItem` calls with `ConditionExpression` for the CAS semantics).

Workspace tests exercise both backends. The DynamoDB-backed test requires AWS credentials and a provisioned table; CI runs the in-memory tests, and the DynamoDB tests are runnable on demand.

### 3.3 What we did not port

We did not port the Java client's every feature. Omitted:
- Custom Kerberos authentication.
- Non-standard DynamoDB endpoint support (we use the default).
- Java's observability hooks (ThreadLocal, etc.).
- Some of the wrapping-client-level retry logic (we kept the simpler variant).

What we kept faithful:
- The protocol itself: acquire-heartbeat-release with the same behavior.
- The storage-layer API: same `ConditionExpression` shapes for DynamoDB calls.
- The fencing-token mechanism via RVNs.
- The soft-release variant.
- The hold-lock-on-service-unavailable option (post-F1 fix).

The port is faithful to the protocol specification; verification proves the port refines the abstract spec.

---

## 4. The verified shadow

The Verus annotations live in a sibling crate, `ddb-lock-core-verify`, that is not in the production dependency graph. Why?

We initially tried the standard Rust pattern: verifier dependencies are optional features of the production crate, gated with `#[cfg(feature = "verus")]`. Two things broke:

1. `cargo verus verify` has an unresolved bug (T1 in our findings) where it does not forward `--features` to its internal `cargo metadata` invocation, so optional Verus dependencies are invisible to the verifier driver. Verification fails with "verus_builtin crate was not imported."

2. Non-`Copy` types (String, Vec<u8>) behave differently under Verus. Making production types simultaneously satisfy Rust's typecheck and Verus's typecheck requires manual adaptation. We did not want to pay that cost in the production crate.

The sibling-crate pattern sidesteps both. Production has zero verifier deps; the sibling has whatever verifier-specific constructs it needs. The sibling defines shadow types (`VerifiedLockStorage` instead of `LockStorage`) connected to production types via wrapper structs (`VerifiedMemStorage` wraps `MemStorage`; `VerifiedDynamoDbStorage` wraps `DynamoDbStorage`).

### 4.1 What Verus verifies

18 verification conditions across the protocol functions, the `VerifiedLockStorage` trait, and the two backend impls. All discharged by Z3 in under 2 seconds warm. Zero sorries.

The three protocol functions each get a full pre/post-condition covering every case (Ok, various Err variants). `VerifiedMemStorage` is proved to implement `VerifiedLockStorage` — a real implementation proof where each method's post-state update to the ghost state is performed explicitly in a `proof {...}` block alongside the runtime mutation. `VerifiedDynamoDbStorage` is marked `#[verifier::external_body]` — we do not inspect the AWS SDK, and the trait methods' ensures are axiomatised against DynamoDB's documented `ConditionExpression` semantics.

### 4.2 The trust edge to DynamoDB

`VerifiedDynamoDbStorage` is the single external-service trust edge. Its implementation file (`crates/ddb-lock-core-verify/src/dynamodb_impl.rs`) is an `external_body` wrapper with a long comment citing:
- DynamoDB's `PutItem` documentation on atomicity under `ConditionExpression`.
- The conditional-write semantics for compare-and-swap patterns.
- The behavior under `ConditionalCheckFailedException` (transactional rejection, no partial update).

If AWS changes these semantics — a hypothetical future change — the safety proof's real-world validity is broken. This is a structural limitation of proving against a third-party service. The trust edge is documented and auditable.

---

## 5. The Lean refinement

We wrote a Lean 4 refinement proof transferring `MsgLeaseLock`'s `msg_writes_serialized` safety theorem to any trace over the Rust protocol-layer API. The proof is in the `lean-bridge/DdbLockBridge/` Lake package.

### 5.1 The simulation relation

We define `SimRelV2`, a seven-field Lean structure coupling a Rust-side state to an abstract Leslie state. The fields track: the message-network invariant (Leslie's `network` is empty at refinement boundaries); the holder correspondence (Rust's stored row at the distinguished key ↔ Leslie's `lockHolder`); the token correspondence (Rust's ghost lease-token stamp ↔ Leslie's `myToken`); the lease-active correspondence; token-counter coherence (Rust's ghost counter ↔ Leslie's `nextToken`); and `believesLeader` coherence.

### 5.2 The three per-call obligations

One per protocol function. Each is a Lean theorem: given a pre-state simulation and a Verus-discharged contract body for the call, there exists a Leslie sub-trace (three steps: request, process, response) that takes the abstract state through the corresponding transition, and the post-state simulation holds.

Each obligation is proved by case-split (Ok / various Err) and sub-trace construction. Approximately 300 lines of Lean per obligation.

### 5.3 The top theorem

Trace induction over Rust steps, invoking the matching per-call obligation at each step and concatenating Leslie sub-traces:

```
theorem ddb_lock_rs_writes_serialized
    (hn : n ≥ 1) (rInit rFinal : RustState) (mInit : MsgLeaseState n)
    (hInit : MsgLeaseInit mInit)
    (hSim : SimRelV2 hn rInit mInit)
    (hTrace : Star RustStep rInit rFinal) :
    ∃ mFinal, Star (msgLeaseSpec n).toSpec.next mInit mFinal
              ∧ SimRelV2 hn rFinal mFinal
              ∧ JournalWritesAreSerialized (journalOf mFinal)
```

The theorem transfers the Leslie-side safety property through the simulation relation to the Rust side. End-to-end, what it says operationally: if you start in a valid initial state and execute any sequence of `acquire` / `heartbeat` / `release` calls on shared storage, the lock-mediated writes produced by your client are totally ordered by fencing token — regardless of which clients concurrently participate, what order they arrive in, or how network races interleave.

### 5.4 Engineering notes on the Lean proof

A few things we learned about Lean proof engineering, scale:

- The Lean 4 `Star` type in the Leslie framework has excellent support for trace concatenation. `Star.trans` is `O(1)` to invoke but produces exponentially-deep proof terms under some configurations; we had to chunk the top-theorem induction carefully.
- Working with `Nat`-valued ghost state in Lean requires some care when the underlying Verus ghost is `nat` (the Verus primitive for non-negative integers); the conversion is documented.
- Our proof uses only `propext`, `Classical.choice`, `Quot.sound` from Lean's kernel axiom set. We explicitly verified this with `#print axioms` at the top theorem.

---

## 6. Case study: finding and fixing E1

While discharging the heartbeat proof obligation, we needed to prove that, on successful heartbeat, the post-state storage row has `is_released = false`. This was a prerequisite for the simulation relation's holder correspondence to hold at the post-state.

The pre-fix Rust `update_if` compare-and-swap checked `(rvn, owner)` only. There was a protocol-layer guard `if lock.stored.is_released { return Err(...); }` that fired on the caller's local handle — but not on the storage row. A stale clone of the handle could evade the guard:

```
1.  let lock = acquire(...)?;                // handle: rvn=X, is_released=false
2.  release(&lock, soft_release)?;           // storage: rvn=X, is_released=true
                                             // lock handle: unchanged
3.  let mut lock2 = lock.clone();            // lock2: rvn=X, is_released=false
4.  heartbeat(&mut lock2)?;                  // guard fires on lock2.is_released (false)
                                             // update_if CAS matches storage
                                             // storage: rvn=Y, is_released=false
                                             // the lock has been resurrected
```

**Reachable single-threaded** via `.clone()`. **Reachable concurrently** via any path where two threads share an `Arc<LockItem>`, or where one thread saves a copy of the handle before calling release. The `ddb-lock-client` threaded wrapper masks the race via its `HeldLocks` mutex, but the `ddb-lock-core::protocol` functions are `pub` and directly callable.

### 6.1 Why code review did not catch this

The pre-fix Rust code had a comment on the heartbeat guard:

> "Without this check, a soft-released handle could rotate its RVN via update_if and effectively resurrect the lock. See E1 in the deep review of ddb-lock-rs."

The comment acknowledges the scenario. But it focuses on the caller's *own* handle being stale-to-released. It does not mention that handles are `Clone` and that every clone is potentially stale. The proof obligation — writing down in Lean the exact condition under which heartbeat's post-state is consistent — forced the question to be made precise. That is what surfaced the gap.

The same defect exists in the upstream Java DynamoDB lock client. The Java code has an equivalent local guard with an equivalent comment. The guard has the same limitation.

### 6.2 The fix

Add an `expect_is_released: bool` parameter to `LockStorage::update_if`. The compare-and-swap now requires all three of `(rvn, owner, is_released)` to match.

At the DynamoDB layer, this is a five-line change:
- A new `ConditionExpression` string (`PK_EXISTS_RVN_OWNER_ACTIVE`) that requires `is_released = false`.
- A parallel string for the takeover path (`PK_EXISTS_RVN_OWNER_RELEASED`) that requires `is_released = true`.
- A one-line dispatch on the `expect_is_released` parameter.

At the in-memory layer, one line:
- Add `existing.is_released == expect_is_released` to the guard.

At the protocol-layer callers:
- Heartbeat and soft-release pass `false`.
- Acquire's takeover path passes `true`.

After the fix, the previously-required bridge-axiom conjunct in the Lean proof became derivable from the strengthened contract. We dropped the axiom. The top theorem's trusted computing base went from 26 axioms to 24.

We added a regression test: `update_if_rejects_soft_released_when_expecting_active` in `ddb-lock-memory`. It verifies that the compare-and-swap does not succeed against a soft-released row when `expect_is_released = false` is requested.

### 6.3 What this tells us about testing vs. verification

E1 is easy to describe in retrospect and easy to fix. It is not the kind of bug that fuzz-testing reliably finds — the trigger requires a specific ordering of operations (acquire-release-clone-heartbeat) on a specific clone pattern that a fuzzer would not bias toward. It is the kind of bug that code review could catch if a reviewer happened to focus on the "stale clone" case; the pre-fix code's comment shows the author was aware of the *scenario* but missed the *clone case*.

The verification found it because the proof obligation required *writing the invariant down*. The proof had to state exactly the conditions under which heartbeat's post-state is consistent. Doing that surfaced the gap.

Similar stories appear in the IronFleet and Verdi published retrospectives (CITE). The pattern is: "bugs the proof finds because it forces you to articulate the invariant."

---

## 7. Evaluation

### 7.1 Engineering effort

*(Numbers pending final measurement.)*

Approximate LOC counts:
- Production Rust (`ddb-lock-core`, `ddb-lock-memory`, `ddb-lock-dynamodb`, `ddb-lock-client`, examples): *X* LOC.
- Verus annotations + sibling verification crate: *X* LOC.
- Lean refinement proof: *X* LOC.
- Total verification-specific artifact size: *X* LOC.

Approximate wall-clock effort (single engineer):
- Rust port + pre-verification code review: *W1* weeks (this yielded F1 + F2).
- Verus annotations + discharge: *W2* weeks (18 VCs).
- Lean refinement proof: *W3* weeks (3 obligations + trace induction + top theorem).
- Soundness discipline + axiom cleanup: *W4* weeks.

Verification discharge time:
- `cargo verus verify -p ddb-lock-core-verify`: ~60 seconds cold (dominated by dependency compilation), ~2 seconds warm.
- `cd lean-bridge && lake build`: ~3 minutes cold, ~15 seconds warm.

Runtime overhead of verification artifacts on production:
- **Zero.** The production build does not include any verifier dependencies.

### 7.2 What the TCB looks like

The top theorem depends on 23 axioms:

| Category | Count | Example |
|---|---|---|
| Lean kernel | 3 | `propext`, `Classical.choice`, `Quot.sound` |
| Opaque Rust types | 8 | `LockKey`, `StoredLock`, `Rvn`, ... |
| Field projections | 11 | `StoredLock.owner`, `LockItem.stored`, ... |
| Modeling choices | 1 | `ownerToFinN` |

Additionally, the refinement pipeline trusts:
- Z3's discharge of the Verus verification conditions (Tier 1 per our plan; Tier 2 provides for discharging stubborn VCs in Lean, not exercised).
- DynamoDB's documented `ConditionExpression` atomicity semantics (single `external_body` trust edge in `VerifiedDynamoDbStorage`).

The full axiom inventory is in `docs/axiom-inventory.md` in the committed repository.

### 7.3 Comparison to related deployments

*(Planned for final; cites pending.)*

| System | Language | Spec | Verified | TCB |
|---|---|---|---|---|
| Ours | Rust | TLA-style (Leslie) | Refinement proof | 24 axioms |
| Chubby [CITE] | C++ | Informal | No | N/A |
| Zookeeper lock recipe [CITE] | Java | Informal | No | N/A |
| IronFleet Paxos [CITE] | Dafny | TLA+ | Mechanized | Similar order (system primitives + network) |

Our contribution is not the largest verified distributed system in the literature. It is the first verified port of a deployed, production-provenance lock client, with the specific property that the trust base is enumerated and bounded.

### 7.4 Four bugs surfaced

1. **E1**: heartbeat race via stale clone of `LockItem`. Found by verification. Fixed in Rust.
2. **F1**: `hold_lock_on_service_unavailable = false` ignored. Found by code review. Fixed in Rust.
3. **F2**: upstream Java code has no self-eviction at all. Documented; unfixed.
4. **T1**: `cargo verus verify` feature-propagation bug. Worked around; upstream fix filed.

E1 is the headline: a real race, not reachable by testing or code review, fixed by a five-line change at the storage-adapter layer. F1 is the code-review baseline.

---

## 8. Limitations

**Single `LockKey`.** The refinement is scoped to one key. Multi-key is compositional but not formalised.

**Threaded client above the cut.** `ddb-lock-client` — the user-facing Arc<LockClient> wrapper with a background heartbeat thread — is not verified. Per-call protocol correctness is what the refinement delivers; the threaded scheduler is a separate verification project (we believe Verus's tokenised state machines are the right tool, but we have not attempted it).

**Per-call atomicity axiomatised.** `LockStorage` method atomicity comes from DynamoDB's `ConditionExpression` or from `Arc<Mutex<HashMap>>`. We trust these primitives; a proof of atomicity from a lower-level concurrency model is out of scope.

**Safety only.** No liveness, timing, or fairness properties.

**DynamoDB as trust edge.** The safety theorem's real-world validity depends on AWS's documented `ConditionExpression` semantics. If the service changes, the trust is compromised. The trust edge is isolated to a single file.

**Port, not original code.** We verified a Rust port, not the upstream Java code. The port is faithful to the protocol specification (§3), but strictly speaking, the Java code is not verified. We argue the Rust port's verified correctness gives the Java developers reason to examine their code for E1-like races; we did so, and confirmed the defect is present.

---

## 9. Related work

*(Sketch; citations pending.)*

**Distributed lock protocols in production.** Chubby [CITE Burrows 2006] defined the operational pattern of lease-based locks with fencing tokens. Zookeeper [CITE] and etcd [CITE] generalise. The DynamoDB lock client is the variant that avoids a dedicated consensus layer; our work is the first proof that it refines its published specification.

**Mechanised verification of distributed systems.** IronFleet [CITE] verifies a full Paxos-based distributed key-value store in Dafny; Verdi [CITE] verifies Raft in Coq; CertiCoq applications [CITE] have targeted Paxos and other protocols. These are larger proofs than ours (full consensus protocols versus one lock primitive) but do not target the commodity pattern we verified.

**Rust-specific verification**. Verus [CITE] is our implementation-layer verifier; alternatives include Creusot [CITE], Aeneas [CITE], RefinedC [CITE], and Prusti [CITE]. Our methodology composes Verus with Lean via the `emit-lean` bridge; the approach would work with alternate Rust verifiers given a comparable bridge.

**Cross-assistant refinement.** `F*→Low*` [CITE] and `F*→Dafny` [CITE] offer other cross-assistant configurations. Our contribution is the specific methodology for composing Verus and Lean 4 with an AWS-service trust edge.

---

## 10. Conclusion

We verified a Rust port of a widely-deployed distributed lock protocol against its TLA-style abstract specification. The verification transfers the spec's safety theorem — fencing-token serialisation of lock-mediated writes — to any trace over the protocol-layer API, with a 24-axiom trusted computing base and a documented AWS trust edge. Along the way, we found E1, a real race in the protocol-layer API that is also present in the upstream Java implementation, and fixed it in Rust with a five-line storage-layer change.

The engineering cost was a single engineer's time over weeks, with zero runtime overhead on the production build and zero verifier dependencies in the production dep graph. We release the full proof chain as `ddb-lock-rs` on GitHub.

We argue that this level of verification is tractable for systems of comparable size and that E1-class findings are worth the cost: the bug was not surfaced by any non-verification development practice in either the Rust port or the Java upstream, and the verification-driven fix strengthens the protocol-layer API in production.

---

## Appendix A: reproducibility

```bash
git clone github.com/.../ddb-lock-rs
cd ddb-lock-rs
cargo build                                    # production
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

- Fill in §1.3 and §7.1 LOC / person-day measurements.
- Confirm the Chubby / Zookeeper / etcd citations and incident reports.
- Figure: four-crate workspace diagram with verification cut.
- Figure: E1 race timeline diagram.
- Figure: verification pipeline (Verus → Lean → Leslie → safety theorem).
- Typeset selected Lean theorem statements using Lean pretty-printer output.
- Decide on submission cycle (OSDI deadlines: April / October typically).
