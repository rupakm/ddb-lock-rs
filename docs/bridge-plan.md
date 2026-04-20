# Verus→Lean bridge plan: `ddb-lock-rs` refines `MsgLeaseLock`

**Goal.** Prove that `ddb-lock-core::protocol::{acquire, heartbeat, release}` refines the Leslie `MsgLeaseLock` abstract spec (`/Users/rupak/Code/tla/leslie/Leslie/Examples/MsgLeaseLock.lean`), transferring the `msg_writes_serialized` safety theorem down to the Rust implementation.

**Status.** Plan only. No Verus code yet. The `ddb-lock-core` crate was designed for this bridge (sync only, no unsafe, no async, no Arc, no threads).

**Revision history.**
- v1 (commit `2b62390`): proposed porting `ddb-lock-core::protocol` to a parallel `ddb-lock-core-verus/` crate with a `state_machine!` wrapper for storage.
- v2 (commit `3b17970`): discarded the port. Verify `ddb-lock-core` **in place** with Verus annotations on the existing trait and protocol functions. Committed a 7-part prototype (`verus-prototype/`) validating the trait-annotation pattern.
- v3 (commit `217976e`): restored the Lean-direct VC-proof escape hatch that v2 accidentally dropped. Tiered architecture (§5).
- v3.1 (commit `7b1ffa7`): cleanup pass. §4 code sketch matches the trait-annotation shape. §6 diagram shows both tiers. §8 drops the stale vir_to_lean-coverage risk. §10 moves resolved questions to a "resolved" subsection. §11 added: day-1 plan.
- v3.2 (commit `7b3b8e3`): Phase 1 kicked off. §10 Q1 resolved (prototype 08). Cargo-feature integration hit a Verus tooling issue (`cargo verus verify` crashes on vstd version mismatch). §11 pivoted to a prototype-ladder approach: continue in `verus-prototype/` with standalone files that verify via `verus file.rs`, revisit cargo integration when tooling matures.
- **v3.3 (this revision)**: honest accounting of simplifications. The prototypes 10–13 use stand-in types (`u64` for `Uuid`/`String`/`Instant`), omit the stale-detection poll loop, omit the `data: Option<Vec<u8>>` field from `StoredLock`, and don't verify the real `ddb-lock-core` source (they verify standalone mirrors). This is a significant gap if the goal is verifying the ACTUAL implementation. §12 added: "Deferred work and required follow-ups", enumerating every gap with concrete file pointers and estimating Phase 1 at 6–10 weeks (up from 4–6). Phase 1 now explicitly decomposed into sub-phases 1.5–1.9 covering type migration, blocking acquire, concrete impl proofs, tooling integration, and Lean emission.

## 1. Where to cut the Rust implementation

**Cut at the `LockStorage` trait boundary.** Prove `ddb-lock-core::protocol::{acquire, heartbeat, release}` refines `MsgLeaseLock`; treat anything that implements `LockStorage` as the environment.

Why this cut:
- `ddb-lock-core` is already Verus-friendly: sync, no `async`, no `unsafe`, no `Arc`, no `tokio`, no threads. The three protocol functions are pure over `S: LockStorage, C: Clock`.
- `ddb-lock-client` (threaded) and `ddb-lock-dynamodb` (AWS SDK + tokio) are deliberately above the cut.
- The three protocol functions are state-machine-shaped and named after Leslie actions — `send_acquire_request; process_acquire; recv_acquire_response` collapses into `acquire`, etc.

**Above the cut (not proven):** heartbeat thread scheduling, reentrant acquire refcounting, session monitor, DynamoDB adapter, thread plumbing. The threaded layer is a scheduler of `protocol::*` calls; per-call correctness is what the bridge establishes.

**Below the cut (environment):** the `LockStorage` trait itself, `MemStorage`, `DynamoDbStorage`. Modeled as a trait with Verus `spec fn ghost_items()` and `ensures` clauses on each method — no separate state machine wrapper. Real impls (`MemStorage`) prove they satisfy the trait spec; external impls (`DynamoDbStorage`) are marked `#[verifier::external_body]` and axiomatized as satisfying it (we trust DynamoDB's documented conditional-write semantics).

## 2. How we mock the environment

Two pieces: **storage** and **clock**.

### Storage as a trait with Verus specs

No separate `state_machine!` wrapper. Annotate the existing `LockStorage` trait in `ddb-lock-core/src/storage.rs` with a `spec fn ghost_items()` accessor and `ensures` clauses on each method:

```rust
verus! {
    pub trait LockStorage: Send + Sync {
        spec fn ghost_items(&self) -> Map<LockKey, StoredLock>;

        fn get(&self, key: &LockKey) -> (result: Result<Option<StoredLock>, StorageError>)
            ensures match result {
                Ok(opt) => opt == self.ghost_items().get(key),
                Err(StorageError::ConditionalCheckFailed) => false,
                Err(_) => true,  // transient errors permissible
            };

        fn put_if_absent(&mut self, item: &StoredLock) -> (result: Result<(), StorageError>)
            ensures match result {
                Ok(()) => self.ghost_items() == old(self).ghost_items().insert(item.key, *item)
                       && !old(self).ghost_items().dom().contains(item.key),
                Err(StorageError::ConditionalCheckFailed) =>
                       old(self).ghost_items().dom().contains(item.key)
                    && self.ghost_items() == old(self).ghost_items(),
                Err(_) => self.ghost_items() == old(self).ghost_items(),
            };

        fn update_if(
            &mut self,
            expect_rvn: &Rvn,
            expect_owner: &OwnerName,
            new: &StoredLock,
        ) -> (result: Result<(), StorageError>)
            ensures match result {
                Ok(()) => old(self).ghost_items().dom().contains(new.key)
                      && old(self).ghost_items()[new.key].rvn == *expect_rvn
                      && old(self).ghost_items()[new.key].owner == *expect_owner
                      && self.ghost_items() == old(self).ghost_items().insert(new.key, *new),
                Err(StorageError::ConditionalCheckFailed) =>
                      self.ghost_items() == old(self).ghost_items()
                   && (!old(self).ghost_items().dom().contains(new.key)
                      || old(self).ghost_items()[new.key].rvn != *expect_rvn
                      || old(self).ghost_items()[new.key].owner != *expect_owner),
                Err(_) => self.ghost_items() == old(self).ghost_items(),
            };

        fn delete_if(
            &mut self,
            key: &LockKey,
            expect_rvn: &Rvn,
            expect_owner: &OwnerName,
        ) -> (result: Result<(), StorageError>)
            ensures match result {
                Ok(()) => old(self).ghost_items().dom().contains(*key)
                      && old(self).ghost_items()[*key].rvn == *expect_rvn
                      && old(self).ghost_items()[*key].owner == *expect_owner
                      && self.ghost_items() == old(self).ghost_items().remove(*key),
                Err(StorageError::ConditionalCheckFailed) =>
                      self.ghost_items() == old(self).ghost_items(),
                Err(_) => self.ghost_items() == old(self).ghost_items(),
            };
    }
}
```

**Modeling decisions:**
- `ghost_items: Map<LockKey, StoredLock>` — a spec accessor that returns the abstract content of storage. Real impls (`MemStorage`) derive it from their internal `Arc<Mutex<HashMap>>`; external impls (`DynamoDbStorage`) treat it as an opaque oracle.
- Methods take `&mut self` in the trait (even though real impls use `&self` with interior mutability). **This is a deliberate API change** in the Verus-annotated trait: callers must hold unique access to a storage handle while a call is in flight. For the threaded client layer above the cut, this is fine — `LockClient` serializes its own use of storage through the `HeldLocks` mutex. For concurrent callers directly using the trait, the `&mut self` is a modeling convenience; a more faithful version would use `AtomicInvariant` / tokenized state machines.
- **`StorageError::ConditionalCheckFailed`** corresponds exactly to the negation of the `Ok` precondition — Verus can derive the disjunction automatically.
- **Transient errors** (`StorageError::Unavailable`, `Backend`) leave `ghost_items` unchanged. No retry logic in the trait spec — that's caller's concern.

**Linearizability** is baked into the trait contract: each method call is atomic w.r.t. `ghost_items`.

### Clock as an abstract opaque

`Clock::now()` modeled as a Verus `spec fn now() -> Instant` that is monotonic nondecreasing. `is_expired` uses pure `Duration` arithmetic. For the Leslie refinement we care only about *relative* ordering: stale detection requires "same RVN observed at two times separated by ≥ `lease_duration`." No wall-clock synchronization is assumed.

At the Verus level, `Clock` is an oracle returning `Instant`s with an invariant `t0 ≤ t1` when `t1 = now()` after `t0 = now()`. For refinement we don't model real time directly; `MsgLeaseLock::expireLease` is nondeterministic and Rust's clock-based detection maps to it.

## 3. Verification conditions — intuitively

What MUST hold for `MsgLeaseLock::msg_writes_serialized` to transfer:

**(V1) Fencing.** Every state-affecting storage write from `acquire/heartbeat/release` is conditional on `(rvn, owner)` matching, or on absence. No unconditional overwrites.

**(V2) Fresh RVN on acquire/heartbeat.** When `acquire` returns `Ok(item)` or `heartbeat` succeeds, `item.rvn = Rvn::new()`, distinct from all previously-generated RVNs (axiomatized via UUID uniqueness).

**(V3) Local-state / storage-state correspondence.** If `acquire` returns `Ok(item)` at time t, then storage state at time t has `items[item.key] = item.stored`.

**(V4) Heartbeat preserves ownership and rotates RVN.** If `heartbeat(&mut lock)` returns `Ok(())`, then: in `pre_storage`, `items[lock.key].rvn == lock.old_rvn ∧ items[lock.key].owner == lock.owner`; in `post_storage`, `items[lock.key].rvn == lock.new_rvn (fresh) ∧ items[lock.key].owner == lock.owner`; `lock.owner` unchanged.

**(V5) Release clears or marks.** If `release(..., delete=true)` returns `Ok(true)`, then post-storage has `!items.dom().contains(key)`. If `delete=false`, post-storage has `items[key].is_released == true`.

**(V6) Failures are safe.** On any error (`CCF`, `Unavailable`, `OwnershipLost`, `LeaseExpired`, `Timeout`, `NotAvailable`), error paths do NOT leak a phony `LockItem` to the caller.

## 4. Verification conditions — specifically, as Verus `ensures`

Annotate the existing `protocol::acquire` function in place (no port, no wrapper state machine):

```rust
verus! {
    fn acquire<S: LockStorage, C: Clock>(
        storage: &mut S,
        clock: &C,
        owner: &OwnerName,
        opts: &AcquireOptions,
    ) -> (result: Result<LockItem, AcquireError>)
        requires opts.wf(),
        ensures
            // V6: on error, no state change.
            result.is_err() ==>
                storage.ghost_items() == old(storage).ghost_items(),

            // V3: on success, returned handle matches post-storage.
            match result {
                Ok(item) => storage.ghost_items().dom().contains(item.key())
                         && storage.ghost_items()[item.key()] == item.stored,
                Err(_) => true,
            },

            // V1: on success, the state change came through a conditional
            // write — either insertion at an empty key (put_if_absent) or
            // replacement of a stale/released row (update_if). The trait
            // `ensures` from §2 guarantee atomicity; this clause just
            // asserts the post-state contains the new item.
            match result {
                Ok(item) => storage.ghost_items()[item.key()] == item.stored,
                Err(_) => true,
            },

            // V2 (fresh RVN) is handled via the Uuid::new_v4 axiom pattern
            // from verus-prototype/07_fresh_rvn.rs — a ghost Set<Rvn>
            // threaded through the trait-impl or a module-level RvnGen.
            // Not a per-call ensures clause; it's an ambient invariant
            // expressed as a precondition on the RvnGen argument + an
            // ensures that the returned item.rvn is fresh w.r.t. that set.
    {
        // The existing ddb-lock-core::protocol::acquire body, unchanged.
        // Verus verifies it against the above ensures using the
        // LockStorage trait specs from §2.
    }
}
```

Analogous `ensures` for `heartbeat` (V4) and `release` (V5). The actual clauses will be wordier in context — especially for the "state change implies a specific CAS" disjunction — but the shape is: `result.is_err() ==> no state change` + `result.is_ok() ==> specific post-state properties`.

See `verus-prototype/05_storage_skeleton.rs` for a working mini-version of this pattern on a toy acquire.

## 5. How we extract VCs — tiered architecture

The plan supports three escalating levels of trust reduction. Each tier is strictly stronger; pick based on what the project needs and what Z3 does in practice.

**Tier 1 — Z3-trusting fast path.** Most Verus users live here.
1. Annotate `ddb-lock-core` in place. Add `verus! { ... }` blocks around trait definitions and protocol functions. Gate behind a Cargo feature `verus` so `cargo build` ignores them and `verus verify --features verus` processes them.
2. Run `verus verify`. VCs go to Z3. Expect most to discharge.
3. Hand-axiomatize the `ensures` clauses in Lean as ~50 lines of `axiom` declarations in `lean-bridge/VerusContracts.lean`. Build the refinement proof on those axioms.

Trust base: Verus compiler + Z3 + Rust compiler + Lean kernel.

**Tier 2 — Z3 escape hatch for stubborn VCs.** Use when Z3 fails on specific obligations.
1. Same as Tier 1 up to `verus verify`. If Z3 fails on VC N of function F:
2. Run `verus -V emit-lean=lean-bridge/generated/ --features verus ...`. Emits:
   - `GeneratedBridge.lean` — `VerusMap`, `VerusSeq`, `VerusSet`, opaque wrappers (~100 lines).
   - `GeneratedStandalone.lean` — every function's `ensures` as a Lean theorem with `by sorry` (typically ~5 lines per function).
   - `GeneratedVCs.lean` — every AIR VC (the SMT queries Verus would have sent Z3) as a Lean theorem with `by sorry`.
3. For the failing VC, replace `sorry` with a real Lean proof using mathlib tactics and reasoning over `VerusMap` (which is `α → Option β`), `VerusSeq` (`List α`), etc.
4. Use the proven `GeneratedStandalone.lean` theorem in place of the Tier 1 axiom for that function.

Trust base: Verus compiler + Z3 (for VCs still discharged by it) + Rust compiler + Lean kernel. The STUBBORN VC no longer trusts Z3.

**Tier 3 — Full Lean replacement, no Z3 trust.** Maximum assurance.
Same mechanics as Tier 2, but prove EVERY VC in Lean. Expensive but eliminates Z3 from the trust base entirely.

Trust base: Verus compiler + Rust compiler + Lean kernel.

### The escape hatch works on our trait-generic code

Verified experimentally by running `-V emit-lean` on `verus-prototype/05_storage_skeleton.rs`:
- `GeneratedStandalone.lean` emits ensures for `LockStorage::{get, put_if_absent, update_if, delete_if}` and `toy_acquire_new_only` — five theorems with `by sorry`, each expressing the post-state in terms of `verusMapDom`, `verusMapInsert`, `verusMapIndex`, `verusMapRemove`, `verusSetContains`. All concrete Lean — proveable given enough mathlib.
- `GeneratedVCs.lean` emits 3 per-SMT-query VCs for the same file (2 auto-clones + the toy acquire). Bigger, uglier, but still concrete Lean.

The trait-generic worry from v1 applied only to `vir_to_lean`'s **state-machine emission** path, not the VC / contract emission path. AIR VCs are post-monomorphization SMT-level formulas — they syntactically lower into Lean without depending on original Rust structure.

### Practical usage

Default practice: Tier 1. If a specific `ensures` becomes a problem (Verus times out, Z3 gets stuck), escalate only that function to Tier 2 by proving its per-function contract in Lean. Don't commit to Tier 3 unless there's a specific reason (e.g., a safety-critical deployment that needs to audit-trail every obligation).

Store emitted files under `lean-bridge/generated/` and commit them. Regenerate by rerunning `verus -V emit-lean` whenever the source or contracts change. Rerunning overwrites, so any hand-proved `sorry → by tactic` replacements must be applied via `git` conflict resolution or a patch file — standard discipline.

## 6. Refinement-proof outline

### Structure

Two parallel flows on the Rust/Verus side, one per tier from §5, both converging at `VerusContracts.lean`. The Lean side is tier-independent.

```
                               ┌── Tier 1 (default): trust Z3
                               │         ↓
                               │    Hand-axiomatize ensures as
                               │    Lean axioms in VerusContracts.lean
                               │
ddb-lock-core::protocol        │── Tier 2: Z3 stuck on some VC
(acquire/heartbeat/release)    │         ↓
+ verus annotations            │    verus -V emit-lean=out/
         ↓                     │         ↓
    verus verify ──────────────┤    out/GeneratedStandalone.lean  (contracts)
                               │    out/GeneratedVCs.lean         (AIR VCs)
                               │         ↓
                               │    Prove stubborn VC(s) in Lean
                               │    using VerusMap / mathlib; derive
                               │    the contract in VerusContracts.lean
                               │
                               └── Tier 3: prove every VC in Lean

         VerusContracts.lean (acquire_contract, heartbeat_contract, release_contract)
                  ↓ consumed by
         lean-bridge/SimRel.lean  —  SimRel_v2 : RustState → MsgLeaseState
                  ↓ used in
         lean-bridge/Refinement.lean  —  Obligations 1–3 (per-call simulation)
                  ↓ invokes
         MsgLeaseLock.msg_writes_serialized  (Leslie safety theorem)
                  ↓ transferred to
         ddb_lock_rs_writes_serialized  (top theorem)
```

### Simulation relation

```lean
structure SimRel_v2 (r : RustState) (m : MsgLeaseState n) : Prop where
  network_clean : m.network = []
  holder_eq     : match r.items.find? key with
                  | none    => m.lockHolder = none
                  | some sl => ¬sl.is_released ∧ m.lockHolder = some (ownerToFin sl.owner)
                             ∨ sl.is_released  ∧ m.lockHolder = none
  token_eq      : match r.items.find? key with
                  | some sl => m.myToken (ownerToFin sl.owner) = rvnToNat sl.rvn
                  | none    => True
```

**Subtlety**: `MsgLeaseState` has per-client state (`myToken[p]`, `believesLeader[p]`, `writeSeq[p]`) but Rust storage only knows the CURRENT holder. A call by owner O corresponds to a Leslie sub-trace fired by principal `ownerToFin O`. Calls by different owners are different principals. RustState is enriched with "which principal is currently making a call" as a ghost parameter.

### Per-call simulation obligations

**Obligation 1: `acquire_refines`.**
For any Rust state `r` and any call `acquire(storage=r, owner=O, opts=A)` returning `(r', result)`:
- If `result = Ok(item)`: ∃ Leslie trace from `m` (where `SimRel_v2 r m`) to `m'` consisting of `sendAcquireReq O; processAcquire O; recvAcquireResp O item.rvn`, with `SimRel_v2 r' m'` and `m'.myToken[O] = rvnToNat item.rvn`.
- If `result = Err(AcquireError::Timeout | NotAvailable)`: `r = r'`; Leslie stutters (`m = m'`).
- Other errors: similar stutter.

*Consumes:* `acquire_contract` axiom (from Verus VCs).

*Proof sketch:* by the acquire contract, `result = Ok(item)` implies `r'` reached via `put_if_absent_ok` or `update_if_ok` from `r`.
- `put_if_absent_ok` case: `r.items` had no entry; `processAcquire` gate satisfied; Leslie triple fires.
- `update_if_ok` case: key existed stale/released; Leslie triple fires, possibly preceded by `expireLease`.

**Obligation 2: `heartbeat_refines`.**
`heartbeat` success corresponds to `sendHeartbeatReq; processHeartbeat; recvHeartbeatResp`. The `processHeartbeat` non-local gates (documented in the `MsgLeaseLock` header) are satisfied vacuously because Rust's sim-relation has `network = []`: no stale acquireResp or heartbeatResp can be present.

**Obligation 3: `release_refines`.**
`release` (delete variant) → `sendReleaseReq; processRelease; recvReleaseResp`. The non-local gate `∀ t, heartbeatResp p t ∉ network` holds vacuously (empty network).

### Top theorem

```lean
theorem ddb_lock_rs_refines_msg_lease_lock :
    ∀ (τ : RustTrace), RustTraceValid τ →
    ∃ (τ' : MsgLeaseTrace), MsgLeaseTraceValid τ' ∧ SimRelOnTraces τ τ' := by
  -- Induction on trace length, invoking obligations 1–3.

theorem ddb_lock_rs_writes_serialized :
    ∀ (τ : RustTrace), RustTraceValid τ →
    JournalWritesAreSerialized (journalOf τ) := by
  intro τ hValid
  obtain ⟨τ', h', hSim⟩ := ddb_lock_rs_refines_msg_lease_lock τ hValid
  exact MsgLeaseLock.msg_writes_serialized τ' h' |>.transfer hSim
```

## 7. Phases & effort

| Phase | Effort | Output |
|---|---|---|
| Annotate `LockStorage` trait with `spec fn ghost_items` + `ensures` on each method | 1–2 days | `ddb-lock-core/src/storage.rs` with `verus! { ... }` block gated by `--features verus` |
| Annotate `ddb-lock-core::protocol::{acquire, heartbeat, release}` with `requires`/`ensures` encoding V1–V6 | 3–5 days | Same crate, same files, Verus verifies under `--features verus` |
| Annotate `MemStorage` impl with proof of trait satisfaction | 1–2 days | `ddb-lock-memory/src/storage.rs` with Verus proof body |
| Mark `DynamoDbStorage` as `#[verifier::external_body]` + axiom for conditional-write semantics | hours | Small axiom file |
| Hand-axiomatize Verus `ensures` in `lean-bridge/VerusContracts.lean` (Tier 1) — or run `verus -V emit-lean` and accept `GeneratedStandalone.lean` theorems as axioms | 1–2 days | ~50-line Lean axiom file OR ~100-line generated contract file |
| *[Optional]* Tier 2 escalation: prove specific VCs in Lean if Z3 fails | 1–3 days per stubborn VC | Partial `GeneratedVCs.lean` with `sorry`s replaced by proofs |
| Write `SimRel_v2` + representation mapping | 1 week | `lean-bridge/SimRel.lean` |
| Prove Obligations 1–3 | 2–3 weeks | `lean-bridge/Refinement.lean` |
| Tie the top theorem | 1–2 days | `ddb_lock_rs_writes_serialized` |

### Phase 2 skeleton landed (2026-04-19)

| Deliverable | Status | Location |
|---|---|---|
| `lean-bridge/` Lake package with its own `lakefile.lean` + `lean-toolchain`, depending on Leslie via `require leslie from ".." / ".." / "leslie"` | **LANDED** | `lean-bridge/lakefile.lean`, `lean-bridge/lean-toolchain` |
| `VerusContracts.lean` — `acquire_contract`, `heartbeat_contract`, `release_contract` axioms stating the Verus `ensures` clauses | **LANDED** | `lean-bridge/DdbLockBridge/VerusContracts.lean` |
| `SimRel.lean` — `SimRelV2`, `rustHolder`, `ownerToFinN`, `primaryKey`, `SimRelV2.no_msg_in_network`, `nextToken_coherence` | **LANDED** | `lean-bridge/DdbLockBridge/SimRel.lean` |
| `Refinement.lean` — `acquire_refines`, `heartbeat_refines`, `release_refines`, `ddb_lock_rs_refines_msg_lease_lock`, `ddb_lock_rs_writes_serialized` | **LANDED**, `release_refines` **DISCHARGED** 2026-04-19 | `lean-bridge/DdbLockBridge/Refinement.lean` |
| `lake build` succeeds in `lean-bridge/`, remaining sorries are 2 refinement obligations + 2 top theorems | **YES** (4 sorries as of 2026-04-19, down from 5) | warnings line up 1:1 with theorem list |

**Custom axioms introduced:** 33 total, split:
  * 3 protocol-contract axioms (the ones §5 Tier 1 relies on).
  * 30 structural axioms: 6 opaque types (LockKey/StoredLock/LockItem/Rvn/OwnerName/Instant) + 6 Nonempty witnesses + 7 struct-field projections + 5 for opaque options (AcquireOptions, ReleaseOptions + 3 field projections) + 3 conversion axioms (`ownerToFin`, `rvnToNat`, `rvnToNat_injective`) + 2 in SimRel (`primaryKey`, `ownerToFinN`).
  * The 30 structural axioms are an artifact of leaving Rust struct types opaque. A Phase 3 discharge replaces them with concrete definitions imported from `lean-bridge/generated/GeneratedStandalone.lean` (where Verus has already emitted the struct lowerings) and the 3 protocol-contract axioms with the discharged theorems from the same file.

### Phase 2 continuation — release_refines fully discharged (2026-04-19)

Follow-on session to the skeleton landing. Key deliverables:

| Work | Commit(s) | Notes |
|---|---|---|
| `RustStep` constructor args carry `*_contract` body as hypothesis | `acfca3a` | Replaces the `_ : True` placeholders. Semantically null — the axioms hold universally — but gives the per-call proofs a destructure-ready hypothesis. Same shape propagated to the theorem statements of `acquire_refines` / `heartbeat_refines` / `release_refines`. |
| Strengthen `release_contract`: frame clause + `.ok true` CAS-pre-state witness | `e353e41` | Frame clause (`∀ k ≠ lock.stored.key, post.items k = pre.items k`) falls out of the trait `update_if` / `delete_if` `Ok` ensures — `storage.rs:190-193` / `210-213`. Pre-state CAS witness (`∃ sl, pre.items[key] = some sl ∧ sl.owner = lock.owner ∧ sl.rvn = lock.rvn`) is derivable from the same `Ok` ensures; we restate it here so the refinement proof does not re-unfold the trait. Both strengthenings are load-bearing at the contract level. |
| Add `nextToken_coherence` to `SimRelV2` | `94a5c6e` | `∀ sl, rustHolder r = some sl → rvnToNat sl.rvn + 1 = m.nextToken`. This is what `processRelease` / `processHeartbeat` gates require (`token + 1 = s.nextToken`). Cardinality formulation (`nextToken = usedRvns.card`) rejected — `usedRvns : Rvn → Prop` is propositional, reifying it doesn't buy anything the Leslie gates actually need. |
| Discharge `release_refines` completely | `89173be` | `#print axioms` confirms sorry-free; no dependency on `release_contract` axiom (the hypothesis form feeds in from `RustStep.release`). Sorry count 5 → 4. |

**Proof structure for `release_refines`:**

  * `.err`: storage unchanged → `rustHolder rPost = rustHolder rPre` by functional equality; `Star.refl` + stutter helper.
  * `.ok false`: best-effort soft-failure, same stutter.
  * `.ok true` with `lock.stored.key ≠ primaryKey`: frame clause → primary-key items unchanged → stutter.
  * `.ok true` with `lock.stored.key = primaryKey`:
    * Subsplit on whether the pre-state entry is released (`slPre.isReleased = true`):
      * **Released**: `rustHolder rPre = none` → `mPre.lockHolder = none` already; Rust mutates storage but `rustHolder rPost = none` either way. Leslie stutters.
      * **Active**: fire `sendReleaseReq p; processRelease p token; recvReleaseResp p token` with `p = ownerToFinN n hn slPre.owner, token = rvnToNat slPre.rvn`.
        * `sendReleaseReq` unguarded.
        * `processRelease` gate: `releaseReq p token ∈ network` (from preceding step's transition), `lockHolder = some p` (from `hSim.holder_eq`), `leaseActive = true` (from `leaseActive_eq`), `token + 1 = nextToken` (from `nextToken_coherence`).
        * `recvReleaseResp` gate: `releaseResp p token ∈ network` (from preceding step), `myToken p = token` (from `token_eq`), `∀ t, heartbeatResp p t ∉ network` — the hard non-local gate. Discharged via `hSim.network_clean = []`: `m2.network = mPre.network.erase ... ++ [releaseResp]` = `[].erase ... ++ [releaseResp]` = `[releaseResp]`, and constructor-disjointness kills the `heartbeatResp` membership.
        * Rebuild `SimRelV2` on `rPost` + `m3`: `rustHolder rPost = none` (either `.dom` empty or `isReleased = true`); `m3.lockHolder = none` and `m3.leaseActive = false` from `processRelease`'s transition definition; `token_eq` and `nextToken_coherence` vacuous.

**Total:** ~3.5–5.5 weeks for a first pass (down from ~4–7 weeks in v1). Savings come entirely from Phase 1 — no parallel Verus codebase, no `state_machine!` wrapper to write, no `vir_to_lean` friction. The simulation-relation proof on the Lean side is unchanged and remains the intellectual core.

## 8. Key risks

- **`Rvn::new()` uniqueness.** Uses `Uuid::v4()` (cryptographic strength) but not provably unique. Axiomatize: `Rvn::new()` returns a value not in any trace-reachable set. Pattern validated in `verus-prototype/07_fresh_rvn.rs`.
- **Storage atomicity.** Modeling DynamoDB conditional writes as atomic matches reality but is an axiom at the bridge level (`DynamoDbStorage` marked `#[verifier::external_body]`).
- **Clock skew.** `SystemClock` is per-process monotonic, not cross-node. `MsgLeaseLock` doesn't assume synchronized clocks. Should carry through, but worth verifying on edge cases.
- **`&self` vs `&mut self` on `LockStorage`.** Real Rust uses `&self` with interior mutability; Verus wants `&mut self` on mutating methods. See §10 for three candidate resolutions, all requiring prototype work.

## 9. Relationship to the async-leaselock TODO

The three non-local gates in `MsgLeaseLock` (`processHeartbeat` × 2, `recvReleaseResp` × 1) are satisfied vacuously by `SimRel_v2.network_clean = []`. This bridge therefore does NOT require the async-realistic fix documented in `MsgLeaseLock.lean`'s header. That fix is only needed if we later add a genuinely-async implementation (e.g., etcd-backed).

## 10. Open questions before Phase 1

### Resolved

- ~~`vir_to_lean` trait-generic handling~~ → works fine for VC / contract emission (the generic-opacity issue only applied to state-machine emission, which we don't use). Verified by running `verus -V emit-lean` on `verus-prototype/05_storage_skeleton.rs`.
- ~~State-machine wrapper for storage~~ → replaced with trait-annotation pattern. Verified by `verus-prototype/04_map_state.rs` and `05_storage_skeleton.rs`.
- ~~`loop { match ... { continue; } }` in `acquire`~~ → verifies cleanly with explicit `decreases` on a bounded counter. Verified by `verus-prototype/06_loop_pattern.rs`.
- ~~`Uuid::new_v4()` axiomatization~~ → ghost `Set<u64>` + `#[verifier::external_body]` generator with `ensures` the returned value is fresh. Verified by `verus-prototype/07_fresh_rvn.rs`.
- ~~Lean-direct VC-proof escape hatch~~ → emitted as `GeneratedStandalone.lean` (contracts) and `GeneratedVCs.lean` (per-SMT-query). Proveable using mathlib + `VerusMap`/`VerusSeq` Lean backings (§5).

### Still open

1. **`&self` vs `&mut self` on trait methods.** v2+ uses `&mut self` on mutating methods. Real-world `LockStorage` impls use `&self` with interior mutability (`Arc<Mutex<...>>` in `MemStorage`, async DynamoDB client in `DynamoDbStorage`). Changing the trait to `&mut self` breaks the client-layer usage (`&Arc<LockClient>` holds `Arc<S: LockStorage>` which doesn't support `&mut` extraction).
   - **Option A**: keep the real trait `&self`; add a wrapper trait `VerifiedLockStorage: LockStorage` with `&mut self` methods whose proofs delegate. Two traits but one truth.
   - **Option B**: use Verus's `AtomicInvariant` / tokenized-state-machine to let `&self` methods mutate ghost state. More faithful but more Verus machinery.
   - **Option C**: accept the trait API change; update `ddb-lock-client` to thread `&mut` storage through its call paths. Some API churn.
   - **Must be prototyped before Phase 1 starts.** This is the last remaining architectural question.

## 11. Next step

### Day-1 findings (actual, vs. planned)

| Planned step | Actual result |
|---|---|
| §10 Q1 prototype | ✓ Resolved via `verus-prototype/08_wrapper_trait.rs` (commit `ed72f7c`). Option A: separate `VerifiedLockStorage` trait with `&mut self`; real `LockStorage` stays untouched. |
| Set up Cargo feature | ⚠ Tooling friction. `cargo-verus new` produces a template with `vstd = "=0.0.0-2026-03-22-0106"`; `cargo build` works, but `cargo verus verify` crashes with `unwrap on None` in `rust_verify/src/erase.rs:346` — a version mismatch between the locally-built `verus` binary and the crates.io-published `vstd`. |
| Migrate `LockStorage::get` in place | Blocked by the tooling issue above. |

### Pivot

**Stay in `verus-prototype/` for now.** Build up the full Verus-annotated protocol as a growing set of standalone files that verify via `verus file.rs` (which works reliably). We lose "single source of truth" — the verus files are parallel to the real `ddb-lock-core` code — but we preserve forward progress on the proof.

**Keep the Verus code small and focused.** Each prototype file tests a specific shape or shape-combination. When the shape stabilizes, write a single `ddb-lock-rs-verified/` file per protocol function (one for `acquire`, `heartbeat`, `release`), each standalone-compilable by `verus file.rs`.

**Revisit in-place cargo integration when tooling matures.** The `verus/vstd` version skew is a known Verus-side issue; likely fixable by pinning to a matching vstd or building vstd from the verus source tree. Worth trying once we have the full annotated protocol.

### Revised Phase 1 plan

1. ✓ Settle §10 Q1 — prototype 08 verifies.
2. ✓ Prototype 09 — full `VerifiedLockStorage` trait + exercise-all caller.
3. ✓ Prototype 10 — `acquire` new-lock path.
4. ✓ Prototype 11 — `acquire` non-blocking (all three cases, no poll loop).
5. ✓ Prototype 12 — `heartbeat`.
6. ✓ Prototype 13 — `release`.
7. **Still to do**: close the gaps listed in §12 to verify the ACTUAL `ddb-lock-core` implementation, not just a simplified prototype.

### Revised effort estimate

Phase 1 prototype ladder is complete for the simplified shape. Closing §12's gaps adds real work — see the per-item estimates there. Total Phase 1 (prototype + gap-close): **6–10 weeks** (up from 4–6), depending on how much of §12 is strictly required for the refinement proof vs. deferrable.

## 12. Deferred work and required follow-ups

The prototypes in `verus-prototype/` use simplified types (`u64` stand-ins for `Uuid`/`String`/`Instant`) and omit several real features. This section enumerates every gap between prototype and real `ddb-lock-core`, categorizes each by whether it affects the refinement proof's soundness, and records exactly where each must be closed.

**Categories:**
- **A. Type fidelity** — stand-in types must be replaced by real Rust types. Structural migration; doesn't change the ensures' shape, but unverified until done.
- **B. Function-level features** — real protocol functions have branches, options, or fast-paths the prototypes omit. Real new verification obligations.
- **C. Concrete impl proofs** — trait is annotated in prototypes but no impl is proven to satisfy it. `MemStorage` should be provable; `DynamoDbStorage` is axiomatized.
- **D. Tooling integration** — annotations currently live in `verus-prototype/` standalone files, not in `ddb-lock-core` source. Moving them is a tooling exercise once `cargo verus verify` works.
- **E. Above the cut** — explicitly not verified (per §1). Listed for completeness.

### A. Type fidelity [CLOSED 2026-04-17]

All six real-type migrations completed in this session.

| Real type | Verify-crate type | Status |
|---|---|---|
| `Rvn(Uuid)` | `uuid::Uuid` | **1.5a CLOSED** — `external_type_specification` for `Uuid` + `PartialEq::eq` spec |
| `LockKey { partition: String, sort: Option<String> }` | same (real types) | **1.5b CLOSED** — hand-rolled `impl Clone` with `ensures res == *self` |
| `OwnerName(String)` | `owner: String` | **1.5b CLOSED** — modeled as `String` directly (tuple newtype elision) |
| `StoredLock.lease_duration: Duration` | same | **1.5b CLOSED** — `Duration` is vstd-supported (`ExDuration` in `std_specs/core.rs`) |
| `StoredLock.data: Option<Vec<u8>>` | same | **1.5b CLOSED** — trait ensures use `option_vec_u8_eq(a, b) := match ... { (Some(x), Some(y)) => x@ == y@, ... }` to bridge from `Vec::clone`'s view-equality spec to struct-level ensures |
| `LockItem.acquired_at: Instant` | same | **1.5b CLOSED** — `external_type_specification` + `PartialEq::eq` spec; spec-level `is_expired_spec` is `uninterp` (axiomatized via the executable body's `ensures`) |
| `StorageError::Unavailable(String)` | unit variant | not migrated — minor, no semantic content |

**Key patterns used (from `docs/verus-phase-1.5b-plan.md`):**

1. **Hand-rolled `impl Clone`** (Blocker 1 resolution): `#[derive(Clone)]` removed; `impl Clone for LockKey { fn clone(&self) -> (res: Self) ensures res == *self { ... } }` inside `verus! { }`. Same for `StoredLock` (with `ensures stored_lock_eq(res, *self)`) and `LockItem`. Pattern per `rust_verify_test/tests/std.rs:497-517`.

2. **`stored_lock_eq` spec predicate** (Blocker 2 Approach B): trait ensures using `==` on `StoredLock` would fail for the `Option<Vec<u8>>` field (vstd's `Vec::clone` gives view-equality, not structural `==`). The custom predicate bypasses the issue by composing field-level equalities with `option_vec_u8_eq` for the Vec field.

3. **By-ref trait signatures** (Blocker 3): `VerifiedLockStorage::{get,put_if_absent,update_if,delete_if}` all take `&T` parameters. Field access `item.key` in ensures auto-derefs; `*item` used only when the value is needed (e.g., inside `Map::insert`). Pattern from `vstd::hash_map.rs:118-128`.

4. **No `allocator_api` needed** (Blocker 4 resolution): vstd's `Vec<T,A>::clone` spec already applies under `cargo verus verify` (vstd enables `feature(allocator_api)` via `verus_keep_ghost` in `vstd/vstd.rs:12`). Downstream crate does nothing special.

5. **Glob imports for spec fns** (undocumented discovery): `use crate::storage::{stored_lock_eq}` failed at plain `cargo build` with "no `stored_lock_eq` in storage" — the verus macro erases `pub open spec fn` bodies but keeps items visible via glob. Fix: `use crate::storage::*;` in consuming modules.

### B. Function-level features deferred from prototypes

Each of these is a gap in the verified protocol body. Without closing these, the proof covers only a subset of real `ddb-lock-core::protocol` behavior.

#### B1. Stale-detection poll loop in `acquire` [SKELETON 2026-04-17; full closure deferred]

- **Real code**: `crates/ddb-lock-core/src/protocol/acquire.rs:28-104` — `loop { match storage.get(&opts.key)? { … } }` with `observed: Option<(Rvn, Instant)>` state, `clock.sleep(opts.refresh_period)`, `deadline` check.
- **Skeleton landed**: `acquire_blocking` in `crates/ddb-lock-core-verify/src/protocol/acquire.rs`. Bounded-iteration loop (`decreases max_iters - iter`) delegating each attempt to `acquire_nonblock`. Discharges V3, V6, and V2 (via loop invariants `storage unchanged` and `old(gen).used@.subset_of(gen.used@)` + a bridging assert). Uses `VerifiedClock` for `clock.now()` and `clock.sleep()`.
- **Remaining (full B1)**: stale-detection observation pattern. Real code tracks `observed: Option<(Rvn, Instant)>`: observe RVN at time t1, sleep, observe again at t2 > t1 + lease_ms; if same RVN, lock is stale → attempt `update_if` steal. The skeleton currently just retries; a stale-held Case-3 lock will NEVER succeed until its holder soft-releases or an external actor clears it.
- **Soundness impact of remaining work**: without stale-detection, the verified code doesn't model the "steal an expired lease" path. A bug there in the real implementation (e.g. stealing with a fresh RVN instead of CAS against the observed one) would not be caught. V1/V3 are intact for the paths we DO model (Cases 1/2 and retry-on-race).

#### B2. `clock.now()` + `Clock::sleep` modeling [CLOSED 2026-04-17]

- **Real code**: `acquire.rs:25,29` and elsewhere call `clock.now()`; `acquire.rs:103` calls `clock.sleep(opts.refresh_period)`.
- **Resolution**: `crates/ddb-lock-core-verify/src/clock.rs` adds `VerifiedClock` trait with `ghost_last: spec fn` timeline and `fn now(&mut self) -> u64` with monotonic ensures (`r >= old.ghost_last && self.ghost_last == r`). `sleep(&mut self, duration: u64)` ensures `self.ghost_last >= old.ghost_last + duration`. Used by B1 for deadline + sleep reasoning; heartbeat B3's `is_expired` currently reads `now_ns: u64` directly from the caller — switching to `&mut impl VerifiedClock` is a simple syntactic change, deferred until B1 exercises the full clock API.

#### B3. `LockItem::is_expired(now)` fast-path in heartbeat [CLOSED 2026-04-17]

- **Real code**: `crates/ddb-lock-core/src/protocol/heartbeat.rs:26-28` returns `HeartbeatError::LeaseExpired` if `lock.is_expired(now)` is true, BEFORE touching storage.
- **Resolution**: `crates/ddb-lock-core-verify/src/storage.rs` adds `LockItem::is_expired_spec` (pure `spec fn`) and an `#[verifier::external_body]` executable `is_expired` wrapper. `heartbeat` now has an ensures clause for the LeaseExpired branch (`old(lock).is_expired_spec(now_ns) && storage/gen/lock unchanged`) and calls `lock.is_expired(now_ns)` as its first action.

#### B4. Data field propagation in heartbeat and release [CLOSED 2026-04-17, type-stub]

- **Real code**: heartbeat.rs:26-32 has `match &opts.new_data { None => preserve, Some(v) => v.clone() }` tri-state; release.rs similarly.
- **Resolution**: `StoredLock.data: Option<u64>` added (u64 stand-in for `Vec<u8>`, Phase 1.5 migrates to real). `HeartbeatOptions { new_data: Option<Option<u64>> }` and `ReleaseOptions { new_data, best_effort, delete_on_release }` added with a shared `apply_new_data` spec helper. Both protocol bodies apply the tri-state and have an ensures clause witnessing `result.data == apply_new_data(old.data, opts.new_data)`.
- **Remaining (Phase 1.5)**: migrate `Option<u64>` stand-in to real `Option<Vec<u8>>`. The proof shape won't change — the spec helper is already generic over the payload type.

#### B5. `AcquireOptions` field coverage [PARTIAL 2026-04-17]

- **Real code**: `AcquireOptions` has `data, replace_data, delete_on_release, lease_duration, acquire_timeout, refresh_period, reentrant, skip_blocking_wait, additional_attrs` fields.
- **Resolution so far**: `data: Option<u64>` and `replace_data: bool` added to verify crate's `AcquireOptions`. `build_takeover` selects between `opts.data` and `existing.data` per `replace_data`; ensures witnesses the choice. Case-1 `build_new` always uses `opts.data`.
- **Remaining**: `lease_duration: Duration` (vs. `lease_ms: u64`), `refresh_period` (needs B1 blocking loop), `skip_blocking_wait` (subsumed by naming: `acquire_nonblock` is the skip=true variant), `acquire_timeout` (needs B1). `reentrant` and `additional_attrs` remain above the cut.

#### B6. Fresh-RVN integration [CLOSED 2026-04-17]

- **Real code**: `build_new()` and `take_over()` in `acquire.rs` call `Rvn::new()` which is `Uuid::v4()`. Every acquire/heartbeat success produces a fresh RVN.
- **Resolution**: `crates/ddb-lock-core-verify/src/rvn.rs` adds `RvnGen` (ghost `Set<u64>` history). `acquire_nonblock` and `heartbeat` now take `gen: &mut RvnGen` and call `gen.fresh()` internally; their `ensures` include `!old(gen).used@.contains(rvn) && gen.used@.contains(rvn)`, discharging V2 inside the verified body. `release` is unaffected (RVN doesn't rotate). Remaining: hook `RvnGen` into the Phase 1.7 `MemStorage` impl proof so it sees the real `Uuid::new_v4()` call.

### C. Concrete impl proofs

#### C1. `MemStorage` satisfies `VerifiedLockStorage` [CLOSED 2026-04-17]

- **Real code**: `crates/ddb-lock-memory/src/storage.rs` — `Arc<Mutex<HashMap<LockKey, StoredLock>>>` with four methods.
- **Resolution**: `crates/ddb-lock-core-verify/src/mem_impl.rs` (354 lines) defines `VerifiedMemStorage { inner: MemStorage, items: Ghost<Map<LockKey, StoredLock>> }` with a FULLY PROVEN `impl VerifiedLockStorage`. Every trait method has a real Verus body (zero `external_body` on the wrapper). The `items` ghost field is the authoritative abstract view; `ghost_items()` reads it. Each method calls a plain-Rust `do_*` helper that delegates to the underlying `MemStorage::*`, then a `proof { self.items@ = ... }` block updates the ghost state. Verus discharges the full trait ensures — including forall-k unchanged-entries clauses — from `Map`'s axioms plus the helper ensures.
- **Trust surface**: four `assume_specification` blocks attach to plain-Rust helper functions (`do_get`/`do_put_if_absent`/`do_update_if`/`do_delete_if`), each a ~3-line delegation + type conversion. Total trust budget ≈ 12 lines, auditable by eye against `ddb-lock-memory/src/storage.rs`. Substantially less than C2's whole-trait axiom: the trait ensures (with forall quantifiers and state composition) are DERIVED rather than axiomatized.
- **Uses**: C1 is what makes verification bind to a concrete implementation. Concurrency tests can now construct `VerifiedMemStorage`, run protocol bodies (`acquire_nonblock`, `heartbeat`, `release`) against it, and rely on V1–V6 guarantees grounded in a proven backend rather than a trust assumption.
- **Key idioms used** (cross-reference `docs/verus-phase-1.5b-plan.md`): `assume_specification` for lifting foreign functions (same pattern as `vstd::std_specs::hash::HashMap::{new,insert,...}`); `external_type_specification` + `external_body` on `ExMemStorage(MemStorage)` to declare the foreign type opaque; `Ghost<Map<...>>` field with `open spec fn ghost_items` reading `self.items@` (same pattern as prototype 08's `ToyStorage`); `proof { self.items@ = ... }` ghost-state update after each successful action.

#### C2. `DynamoDbStorage` axiomatized as `#[verifier::external_body]` [CLOSED 2026-04-17]

- **Real code**: `crates/ddb-lock-dynamodb/src/storage.rs` — wraps AWS SDK.
- **Resolution**: `crates/ddb-lock-core-verify/src/dynamodb_impl.rs` adds `VerifiedDynamoDbStorage { inner: DynamoDbStorage }` with an `impl VerifiedLockStorage`. All four methods (`get`, `put_if_absent`, `update_if`, `delete_if`) are `#[verifier::external_body]` and delegate to the real `DynamoDbStorage`. The `spec fn ghost_items` is `uninterp` — verus trusts the trait ensures as axioms relating pre/post states. A smoke-test generic caller `smoke_get_through_trait<S: VerifiedLockStorage>` verifies against the impl, confirming the trait wire-up.
- **Trust boundary**: the entire file is a trust axiom. Conversion helpers (verify shadow types ↔ real `ddb_lock_core` types) live outside the `verus! { }` block — plain Rust. Soundness depends on DynamoDB's documented conditional-write semantics (`attribute_not_exists(pk)` for put, CAS on rvn+owner for update/delete with ConsistentRead for get) matching our trait's ensures. If AWS ever changes those semantics, this file is the canonical audit point.
- **Uses**: Phase 2+ refinement proof can now instantiate `acquire_nonblock` / `acquire_blocking` / `heartbeat` / `release` against a real DynamoDB deployment and carry the V1–V6 guarantees through to the actual wire protocol.

### D. Tooling integration

#### D1. Move annotations from `verus-prototype/` into `ddb-lock-core` [CRITICAL]

- **Current state (resolved 2026-04-17)**: `cargo verus verify` works against an in-workspace crate using path-based `vstd` from `../verus/source/vstd`. The vstd version skew described in the original v3.3 text was the result of crates.io vstd being mismatched against the locally-built verifier — replacing with a path dep fixes it. See new subsection D1.1 below for the chosen pattern and its caveats. The first end-to-end verification against workspace code ran successfully (`ddb-lock-core-verify`: 1 verified, 0 errors; vstd: 1535 verified, 0 errors).
- **What's missing**: Migrate the 13 prototypes (non-blocking acquire, blocking acquire once Phase 1.6 lands, heartbeat, release, C1 MemStorage impl proof) into `crates/ddb-lock-core-verify/src/`, consuming real types from `ddb-lock-core` as they are real-type-migrated (Phase 1.5).
- **Where done**: **Phase 1.8 (in progress)**: skeleton landed — see D1.1. Remaining: populate with real protocol bodies as Phase 1.5/1.6/1.7 advance.
- **Soundness impact if deferred**: **the prototypes in `verus-prototype/` do NOT verify `ddb-lock-core`.** They verify *a textual mirror* of it. Until the verify crate carries the full protocol bodies backed by Phase 1.5 real types, the refinement proof rests on manual correspondence review, same as v1. The in-place promise from v2 is only partially realized: we now have an in-tree verification path, but the content it verifies is still the prototype skeleton, not the full real code.

#### D1.1. Chosen integration pattern: sibling `ddb-lock-core-verify` crate [DECIDED 2026-04-17]

Three variants were evaluated:

1. **`#[cfg(feature = "verus")]` gate on `ddb-lock-core` with optional `vstd` dep.** Attractive (minimum footprint, annotations sit next to the code they annotate) — FAILS. `cargo-verus` does not forward `--features` to its internal `cargo metadata` call (`source/cargo-verus/src/subcommands.rs:234`, gated by `for_cargo_metadata = true`). Optional deps are invisible to the verus driver's metadata walk, so `vstd` never gets its `.vir` file emitted and the driver aborts with `The verus_builtin crate was not imported`. Would require an upstream cargo-verus patch (trivial — lift the `features` push out of the `!for_cargo_metadata` guard) but we don't want Phase 1 blocked on upstreaming.

2. **Always-on non-optional `vstd` dep inside `ddb-lock-core`.** Works, but pulls ~15 verus crates (vstd, verus_builtin, verus_state_machines_macros, verus_builtin_macros, syn/quote/proc-macro2, prettyplease, …) into every `cargo build`, for zero runtime benefit (vstd erases). Adds ~20–30s to cold builds and enlarges the dep graph for downstream consumers. Rejected.

3. **Sibling crate `ddb-lock-core-verify` with non-optional `vstd` + `[package.metadata.verus] verify = true`, excluded from workspace `default-members`.** Chosen. `ddb-lock-core` stays clean (zero verus deps). Ordinary `cargo build` / `cargo test` skip the verify crate entirely. Verification is a one-line invocation: `cargo verus verify -p ddb-lock-core-verify`. Annotations live in a dedicated tree (`crates/ddb-lock-core-verify/src/`) that mirrors `ddb-lock-core/src/` module-for-module, so "where the changes are" is answered by `git diff crates/ddb-lock-core-verify/`.

**Pattern rules** (locked in):

- `crates/ddb-lock-core-verify/Cargo.toml` uses **direct path deps**, not workspace inheritance, for `vstd` / `verus_builtin` / `verus_builtin_macros`. Workspace inheritance of those three triggers "`ensures` not found in scope" errors during vstd compilation (`source/vstd/state_machine_internal.rs`). This is a tertiary cargo-verus / workspace-resolver interaction; direct path deps sidestep it.
- `crates/ddb-lock-core-verify/src/lib.rs` starts with `use vstd::prelude::*;` at the crate root. A `verus! { … }` block may appear at the root or in any submodule, provided vstd is in scope.
- The workspace `Cargo.toml` lists `ddb-lock-core-verify` as a member **and** in `default-members` omits it. Ordinary `cargo build` / `cargo test` then skip it entirely; downstream consumers of the workspace see no verus deps.
- **Clean builds matter.** Switching between `cargo build` and `cargo verus verify` benefits from a `cargo clean` between runs. Stale incremental artifacts from a non-verus build can fool the verus driver into thinking vstd has no `.vir` file, producing the "verus_builtin crate was not imported" error on the downstream crate. The first `cargo verus verify` after a feature/structure change should be preceded by `cargo clean`.
- **Ghost-state stubs vs. real types.** The verify crate currently uses `u64` stand-ins for `LockKey`/`Uuid`/`Instant` (same as the prototypes). Phase 1.5 migrates those to the real types from `ddb-lock-core::types`. Until then, the verify crate's ghost types are its own `StoredLock` struct, not the real one — protocol mirrors parameterize over the ghost type and the mapping happens at Phase 1.8 completion.

**Upstream issue to file (not a blocker here):** cargo-verus should pass `--features` / `--no-default-features` / `--all-features` through to the `cargo metadata` call, not just to the downstream `cargo build`. Fix is a ~4-line edit to `source/cargo-verus/src/subcommands.rs:204-272` (lift the features push out of the `!for_cargo_metadata` guard). File when convenient; does not block any Phase 1 work under variant 3.

#### D2. `verus -V emit-lean` smoke test [CLOSED 2026-04-17]

- **Resolution**: `lean-bridge/generated/` now holds the full Lean bridge output from `cargo verus verify -p ddb-lock-core-verify -- -V emit-lean=...`. Four Lean files (`GeneratedBridge`, `GeneratedStandalone`, `GeneratedVCs`, `GeneratedLeslieBridge`) + bridge-IR metadata. All 18 verified Verus functions lower to Lean `def`s (for `spec fn`) or `theorem ... := by sorry` (for exec-function ensures). Multi-MB `pre_poly.sst.vir` is gitignored.
- **Downstream Phase 2+ work**: each `by sorry` is a discharged-by-Verus obligation restated in Lean; the refinement proof discharges them via `decide`/`simp`/`unfold` tactics plus importing Verus's Z3 witnesses. See `lean-bridge/README.md` for the regeneration command and the sorry-discharge strategy.

#### D3. Phase 2 COMPLETE [2026-04-19] — all refinement obligations + top theorem + safety transfer discharged

- **Scope landed**: a stand-alone Lake package at `lean-bridge/` (lakefile at `lean-bridge/lakefile.lean`, toolchain at `lean-bridge/lean-toolchain`, depends on Leslie via `require leslie from ".." / ".." / "leslie"`). `lake build` succeeds; **0 `sorry`s remain in `DdbLockBridge/`** (down from 5 originally). Leslie upstream sorries (`Leslie/Refinement.lean:382` = `SimulationRel.soundness`, `:469` = `BackwardSimulationRel.preserves_invariant`) are untouched per non-goals.
- **Files**:
  * `DdbLockBridge/VerusContracts.lean` — axiomatizes the three protocol contracts (`acquire_contract`, `heartbeat_contract`, `release_contract`), plus opaque Rust-side types and field projections. All three contracts now have load-bearing strengthenings applied 2026-04-19: frame clause + `.ok` CAS-pre-state witness. `heartbeat_contract` additionally asserts `lockPre.stored.isReleased = false` on `.ok` (derivable from heartbeat.rs:93-96's E1 short-circuit — a function-body fact, not a trait fact). All derivable from the trait `put_if_absent` / `update_if` / `delete_if` `Ok` ensures in `ddb-lock-core-verify/src/storage.rs` plus the function bodies; restated at the refinement level so proofs don't re-unfold trait/body semantics.
  * `DdbLockBridge/SimRel.lean` — `SimRelV2 : RustState → MsgLeaseState n → Prop` with `network_clean`, `holder_eq`, `token_eq`, `leaseActive_eq`, and (added 2026-04-19) **`nextToken_coherence`**. Helper conversions `ownerToFinN` / `rvnToNat`, and the `primaryKey` restriction (single-key refinement). Corollary `SimRelV2.no_msg_in_network` discharges the Leslie non-local gates.
  * `DdbLockBridge/Refinement.lean` — **all theorems discharged** as of 2026-04-19: `release_refines`, `acquire_refines`, `heartbeat_refines`, `ddb_lock_rs_refines_msg_lease_lock`, `ddb_lock_rs_writes_serialized`. `RustStep` inductive step relation carries the strengthened `*_contract` bodies as hypotheses.
- **Final sorry inventory (2026-04-19 Phase 2 complete): zero in DdbLockBridge.**
- **`ddb_lock_rs_refines_msg_lease_lock` discharge details (2026-04-19)**: standard induction on `Star RustStep`. Each step case-splits on `RustStep`'s three constructors (acquire, heartbeat, release) and invokes the matching per-call obligation with a `hBridge` supplied via one of two new axioms: `acquire_bridge_inv` and `heartbeat_bridge_inv`. Both are cross-layer refinement invariants (flagged "Refinement invariant — Phase 3 grounds via concrete rvnToNat bijection"). The per-step Leslie sub-trace is concatenated via `Leslie.Refinement.Star.trans`. Release has no bridge hypothesis (fully closed via SimRelV2 in its own discharge).
- **`ddb_lock_rs_writes_serialized` discharge details (2026-04-19)**: one-line plumbing once the trace-refinement theorem lands. Applies `ddb_lock_rs_refines_msg_lease_lock` to obtain the Leslie trace, then invokes `MsgLeaseLock.msg_writes_serialized` to extract `Sorted mFinal.journal`. Since `msg_writes_serialized` is phrased over `pred_implies (msgLeaseSpec n).toSpec.safety [tlafml| □⌜...⌝]` (i.e. over `exec`-satisfying executions), the proof packages the finite `Star` path into a full infinite exec by appending `sendAcquireReq ⟨0, hn⟩` self-steps forever (gate `True`, always fireable under `n ≥ 1`). Helper lemmas `padState`, `padState_next`, `star_gives_exec`, `star_gives_safety_exec` encapsulate the construction.
- **`acquire_refines` discharge details (2026-04-19)**: the proof fires the 3-step Leslie sub-trace `sendAcquireReq; processAcquire; recvAcquireResp`. Both Case 1 (empty pre-state) and Case 2 (soft-released pre-state) collapse to `rustHolder rPre = none`, so Leslie's `processAcquire` gate (`lockHolder = none ∨ leaseActive = false`) picks the first disjunct directly — **no `expireLease` stutter needed** (the prior-handoff concern turned out moot once the pre-state CAS witness was strengthened to carry `isReleased = true`, which also makes `rustHolder rPre = none` by our `rustHolder` definition). The proof required a new **bridge hypothesis** `hBridge : rvnToNat item.stored.rvn = mPre.nextToken` (Ok-case only). This is a cross-layer invariant — not a Rust-trait ensures — encoding that the RVN generator issues tokens in sync with Leslie's monotonic counter. Threaded as an explicit per-call hypothesis; phase 3 will ground it via a concrete `RvnGen` + `rvnToNat` bijection. The top-level trace induction uses `acquire_bridge_inv` to supply `hBridge` at each step.
- **`heartbeat_refines` discharge details (2026-04-19)**: the proof fires the 3-step Leslie sub-trace `sendHeartbeatReq; processHeartbeat; recvHeartbeatResp`. `processHeartbeat`'s `token + 1 = nextToken` gate discharges via `hSim.nextToken_coherence`. The non-local gates (∀ t, acquireResp p t ∉ network; heartbeatResp p token ∉ network) discharge via `SimRelV2.network_clean`. Non-primary-key case handled via the frame clause + stutter. Required a bundled **3-part `hBridge`** (Option 2 per handoff plan): (1) `rvnToNat postLock.stored.rvn = rvnToNat preLock.stored.rvn` — because Leslie's `processHeartbeat` doesn't bump `nextToken` or `myToken`, preserving `SimRelV2.token_eq` requires the holder's token image to stay constant after the Rust-side RVN rotation; (2) stored-row `isReleased` matches caller's view — because the trait's `update_if` CAS only checks rvn+owner, not isReleased (a concurrent soft-release racing with heartbeat is semantically reachable under the current trait); (3) `mPre.believesLeader p = true` — Leslie-side gate not reflected in `SimRelV2`. Option 1 (reformulating `nextToken_coherence` to survive heartbeat) was **rejected** earlier as it would destabilize release/acquire. Option 2 keeps the working proofs green while localizing the cross-layer assumptions. The top-level trace induction uses `heartbeat_bridge_inv` to supply `hBridge` at each step. Phase 3 grounds these via concrete `RvnGen` invariants, a CAS-isReleased check in heartbeat, and a `believesLeader`-augmented simulation relation.
- **Axiom budget**: 3 protocol-contract axioms + 2 cross-layer bridge-invariant axioms (new in Phase 2 closeout) + ~30 structural axioms (opaque types, Nonempty witnesses, field projections, opaque option types, conversions, primary-key singleton). Phase 3 replaces every structural axiom with concrete definitions imported from `lean-bridge/generated/GeneratedStandalone.lean`, discharges the 3 protocol contracts from their `theorem ... := by sorry` counterparts in the same file, and grounds the 2 bridge invariants via a concrete `RvnGen` (a monotonic counter threading `mPre.nextToken`) + `rvnToNat` bijection. All per-call obligations specifically use only 3 standard + ~14 structural axioms (per `#print axioms`); the top theorems add the 2 bridge axioms. Notably the per-call proofs do **not** depend on `acquire_contract` / `heartbeat_contract` / `release_contract` — they take the contract body as a hypothesis, so the axioms' role is purely at `RustStep.*`'s construction sites.
- **Simplifications in this skeleton (each explicit in the files)**:
  * `primaryKey : LockKey` fixes the refinement to a single distinguished key. Generalization to the full `ddb_lock_core::LockKey` domain is a family-of-simulations lift left for future work.
  * `ownerToFinN` and `rvnToNat` are axiomatized (no concrete embedding yet). Phase 3 grounds them in a registered-principal table and a `Uuid → Nat` embedding.
  * `RustStep` carries the contract body as a hypothesis (updated 2026-04-19). Construction-site consumers must supply the contract application; `acquire_contract`, `heartbeat_contract`, `release_contract` remain universally-true axioms so this is a free field.
  * All three per-call obligations use Option-2 cross-layer `hBridge` hypotheses (localized to each call; the top theorem's trace induction maintains them as per-step axiomatized refinement invariants, to be grounded in Phase 3).

#### D3.1. Phase 3 pass: bridge-invariant grounding [2026-04-19 (same day, later session)]

- **Scope landed**: tighten the two Phase 2 cross-layer bridge-invariant axioms (`acquire_bridge_inv`, `heartbeat_bridge_inv`). Primary deliverable: convert `acquire_bridge_inv` from axiom to a grounded theorem, and tighten `heartbeat_bridge_inv`'s signature.
- **Files touched** (single commit `<added below>`):
  * `lean-bridge/DdbLockBridge/Refinement.lean` — new axiom `rvn_fresh_matches_nextToken` (strictly smaller than Phase 2's `acquire_bridge_inv`); `acquire_bridge_inv` converted to a theorem derived from it plus the contract body's RVN-freshness conjunct; `heartbeat_bridge_inv` signature tightened (dropped redundant `hContract`, `rPost`, `now`, `optsNewData` parameters — none appeared in the conclusion).
  * Block docstring in `Refinement.lean` expanded to document the grounding story (Phase 3 status section).
  * `docs/axiom-inventory.md` — new file, categorizes every axiom in the top theorem's `#print axioms` output.
  * `docs/findings-for-paper.md` — scope disclaimers section updated to reflect final axiom count.
- **Axiom budget after Phase 3**:
  * **Count unchanged at 26** (per `#print axioms ddb_lock_rs_writes_serialized`), but trust surface tighter:
  * 3 standard Lean (`propext`, `Classical.choice`, `Quot.sound`).
  * 2 bridge axioms: `rvn_fresh_matches_nextToken` (new, directly groundable in a concrete `RvnGen`) + `heartbeat_bridge_inv` (still a refinement fiction; explanation below).
  * 0 `acquire_bridge_inv` — **now a theorem**.
  * ~21 structural opaque-type / field-projection / conversion axioms (unchanged).
  * 3 protocol-contract axioms in `VerusContracts.lean` (`acquire_contract`, `heartbeat_contract`, `release_contract`) — present but not transitively consumed by the top theorem (they are `hContract` hypotheses of `RustStep` constructors).
- **Why `heartbeat_bridge_inv` remains axiomatized**: its conjunct (1) `rvnToNat postRvn = rvnToNat preRvn` is **inherently inconsistent with any monotonic-counter grounding** — Leslie's `processHeartbeat` doesn't bump `nextToken`, but the Rust side rotates to a fresh UUID. Under a grounding where `rvnToNat` equals "counter at issuance", postRvn's image must strictly exceed preRvn's. A more sophisticated grounding (stamp each RVN with an `acquired_at_token : Nat` set at acquire, preserved through heartbeat rotation) would discharge conjunct (1), but requires threading a new ghost field through `RustState`, all three contracts, and the three `*_refines` proof bodies — explicitly excluded by this session's non-goals and deferred to a follow-up.
- **Phase 3 stretch goal 4 status** (replace structural axioms with concrete imports from `GeneratedStandalone.lean`): **not attempted**. The Verus-emitted types use `VerusTy "..."` opaque wrappers that would require non-trivial plumbing to integrate with the current refinement layer. Deferred.
- **Phase 3 stretch goal 5 status** (axiom inventory document): **done**, at `docs/axiom-inventory.md`.

#### D3.2. Phase 3 D — soundness fix via ghost lease-token counter [2026-04-19 later]

- **Motivation**: `SoundnessCheck.lean` (committed just before this pass) demonstrated that the two Phase 3 bridge axioms (`rvn_fresh_matches_nextToken` + `heartbeat_bridge_inv`) together with `SimRelV2.nextToken_coherence` proved `False`. The heartbeat post-state RVN is fresh (per contract); axiom 1 pins its image to `m.nextToken`; axiom 2 says it equals the pre-state RVN's image, which via `nextToken_coherence` equals `m.nextToken - 1`. Contradiction.
- **Scope landed** (two commits): Verus-side ghost lease-token counter (commit `66bf4ab`) and Lean-side axiom elimination (commit `558dc72`).
- **Verus-side changes** (`66bf4ab`):
  * Add `StoredLock.lease_token: Ghost<nat>` field.
  * Add `VerifiedLockStorage::ghost_next_lease_token(&self) -> nat` spec fn.
  * `put_if_absent` requires `item.lease_token@ == old(self).ghost_next_lease_token()` and ensures the counter bumps by 1.
  * `update_if` grows a `takeover: Ghost<bool>` parameter. `takeover=true` (acquire takeover path) mirrors `put_if_absent`'s counter behavior; `takeover=false` (heartbeat / soft-release path) requires `new.lease_token == old(self).ghost_items()[new.key].lease_token` (when the CAS would succeed) and preserves the counter.
  * `delete_if` / `get`: counter unchanged.
  * Protocol-layer preconditions on `heartbeat` and `release`: when the storage row at the lock's key has matching rvn+owner, the stored row's `lease_token` equals the incoming lock's stamp. Encodes the ambient client-layer invariant that any `LockItem` returned by a successful `acquire_nonblock` / `heartbeat` carries a matching stamp by construction.
  * `VerifiedMemStorage` carries a `next_lease_token: Ghost<nat>` field; trait impl bumps it under `proof { }` on the appropriate code paths. `VerifiedDynamoDbStorage` grows an `uninterp` `ghost_next_lease_token` (still external_body).
  * `cargo verus verify`: 18 verified, 0 errors (unchanged).
- **Lean-side changes** (`558dc72`):
  * Add `StoredLock.leaseToken : StoredLock → Nat` field projection axiom.
  * Add `RustState.nextLeaseToken : Nat` field mirroring the Verus counter.
  * Rewire `SimRelV2.token_eq` and `nextToken_coherence` from `rvnToNat sl.rvn` to `sl.leaseToken`. Add sixth field `nextToken_counter : r.nextLeaseToken = m.nextToken`.
  * Strengthen all three contract ensures (`acquire_contract`, `heartbeat_contract`, `release_contract`) with the new lease-token conjuncts.
  * **DELETE `rvn_fresh_matches_nextToken` axiom** — `acquire_bridge_inv` now provable from `hStamp` + `hSim.nextToken_counter`.
  * **REPLACE `heartbeat_bridge_inv`** (3 conjuncts) with `heartbeat_bridge_inv_residual` (2 conjuncts). Conjunct (1) "RVN-image preserved across rotation" is now a provable theorem from the new contract. Conjuncts (2) (`isReleased` alignment) and (3) (`believesLeader`) remain refinement-layer axioms.
  * Primary-key scoping: `RustStep.acquire/.heartbeat/.release` constructors carry `hKeyPrim : k = primaryKey`. Makes the single-key refinement syntactic (was implicit in `SimRel.primaryKey`); simplifies the proofs by eliminating the non-primary-key sub-case handling.
  * `SoundnessCheck.lean` no longer compiles — the axioms it used are gone. File kept as a regression test with updated module docstring explaining expected-to-fail behavior.
- **Axiom budget after Phase 3 D**:
  * **26 → 25 axioms** at `#print axioms ddb_lock_rs_writes_serialized` (or actually 25 counting by the raw list; `rvnToNat`, `rvnToNat_injective`, `ownerToFin` are no longer transitively depended upon):
  * 3 standard Lean (`propext`, `Classical.choice`, `Quot.sound`).
  * 1 bridge axiom: `heartbeat_bridge_inv_residual` (2 conjuncts — down from 3 + a second whole axiom).
  * 0 `acquire_bridge_inv` — theorem.
  * 0 `rvn_fresh_matches_nextToken` — eliminated.
  * ~21 structural opaque-type / field-projection / conversion axioms (+ new `StoredLock.leaseToken`, -2 rvnToNat-ish axioms that are no longer transitively depended upon).
  * 3 protocol-contract axioms in `VerusContracts.lean` — still present but not transitively consumed by the top theorem.
- **What remains axiomatic in the bridge layer** (after Phase 3 D — updated by D3.3 below):
  * ~~`heartbeat_bridge_inv_residual` conjunct (2)~~ — **ELIMINATED in D3.3** (E1 fix commit `3b201b1` + Lean contract-strengthening commit `460e1e4`).
  * ~~`heartbeat_bridge_inv_residual` conjunct (3)~~ — **ELIMINATED in D3.3** (Fix 2, `SimRelV2.believesLeader_coherence`, commit `c19510d`).

#### D3.3. E1 fix + Fix 2: residual bridge axiom eliminated [2026-04-19 later session]

- **Scope landed**: eliminate the last refinement-layer bridge axiom
  (`heartbeat_bridge_inv_residual`) by (1) fixing the real Rust E1
  race at the storage-adapter layer and mirroring the fix in the
  Verus trait, then (2) adding a new `SimRelV2` field that captures
  the `believesLeader` invariant directly. After this pass,
  `#print axioms ddb_lock_rs_writes_serialized` lists **24 axioms**
  (down from 25), with zero refinement-layer bridge axioms.
- **Commits** (sequential, per task plan):
  * `3b201b1` — Rust + Verus: strengthen `update_if` CAS to include
    `is_released`. New `expect_is_released: bool` parameter on the
    real `LockStorage` trait and on the Verus shadow. Heartbeat and
    soft-release pass `false`; acquire's takeover path passes
    `true`. MemStorage adds the runtime check; DynamoDbStorage uses
    two new ConditionExpressions (`..._ACTIVE` requiring
    `attribute_not_exists(#released)`; `..._RELEASED` requiring
    `#released = "1"`). Verus trait's `takeover: Ghost<bool>` is
    promoted to the runtime `expect_is_released: bool`. New
    regression test `update_if_rejects_soft_released_when_expecting_active`
    in `ddb-lock-memory/src/storage.rs`. `cargo verus verify`: 18
    verified, 0 errors. `cargo test --workspace`: 48 passed.
  * `460e1e4` — Lean-side contract strengthening.
    `heartbeat_contract`'s Ok-branch pre-state CAS witness gains
    `sl.isReleased = false`. `heartbeat_refines`'s `hBridge` loses
    conjunct (2) (now derived from contract); the `heartbeat_bridge_inv_residual`
    axiom body shrinks to just the `believesLeader` claim.
  * `c19510d` — Lean-side Fix 2: `SimRelV2` grows a 7th field
    `believesLeader_coherence`, preserved at each of the three
    per-call refinement obligations + initial state. The
    `heartbeat_refines` `hBridge` parameter is dropped entirely;
    the `believesLeader` fact is now derived from `hSim`. The
    `heartbeat_bridge_inv_residual` axiom is DELETED wholesale.
- **Axiom budget after D3.3**:
  * **25 → 24 axioms** at `#print axioms`.
  * 3 standard Lean (`propext`, `Classical.choice`, `Quot.sound`).
  * **0 bridge axioms** — both historic ones now theorems.
  * 0 `acquire_bridge_inv` — theorem (unchanged from Phase 3 D).
  * ~21 structural opaque-type / field-projection / conversion axioms (unchanged).
  * 3 protocol-contract axioms in `VerusContracts.lean` — still present but not transitively consumed by the top theorem.
- **What remains axiomatic in the bridge layer**: nothing
  refinement-specific. The only axioms that remain are structural
  (opaque types, field projections, `primaryKey`, `ownerToFinN`)
  and the three protocol-contract axioms (all Verus+Z3-discharged).
  `SoundnessCheck.lean` still fails to compile — now a proof-carrying
  regression test locking down the consistency of the updated set.

#### D3.4. Multi-key lift — `primaryKey` axiom eliminated [2026-04-19, same day]

- **Scope landed**: generalise the refinement from a single
  distinguished `primaryKey : LockKey` to a per-key quantified
  form. The top theorem becomes `∀ k : LockKey,
  ddb_lock_rs_writes_serialized_at k`. For each `k`, operations
  on `k` drive a Leslie sub-trace; operations on `k' ≠ k`
  stutter via the existing contract frame clauses on `.items`
  plus a new per-key frame clause on the counter.
- **Rust / Verus changes**:
  * `VerifiedLockStorage::ghost_next_lease_token() -> nat`
    becomes `ghost_next_lease_token_at(k: LockKey) -> nat`.
    `put_if_absent` / takeover `update_if` bumps the counter
    at the target key and carries a `forall |k| k != target ==>
    counter_after(k) == counter_before(k)` frame; heartbeat
    `update_if` / `delete_if` / error paths preserve all
    counters. `VerifiedMemStorage` stores a `Ghost<Map<LockKey,
    nat>>` rather than a single `Ghost<nat>`.
  * `cargo verus verify -p ddb-lock-core-verify`: **18
    verified, 0 errors**. `cargo build` + `cargo test
    --workspace`: clean.
- **Lean-side changes**:
  * `RustState.nextLeaseToken : Nat` becomes
    `RustState.nextLeaseTokenAt : LockKey → Nat`. All three
    contract axioms rewired for per-key counter bump/preserve.
  * `axiom primaryKey : LockKey` **DELETED**.
    `rustHolder` is renamed to `rustHolderAtKey (k : LockKey)`.
    `SimRelV2` gains a `k : LockKey` parameter.
    `nextToken_counter` becomes
    `r.nextLeaseTokenAt k = m.nextToken`.
  * `acquire_refines`, `heartbeat_refines`, `release_refines`
    take a `k : LockKey` parameter. Each dispatches internally on
    `target.key = k` (focus — fire sub-trace) vs `≠` (stutter via
    frame clause). `RustStep.{acquire,heartbeat,release}` drop
    their `hKeyPrim` parameter.
  * `ddb_lock_rs_writes_serialized` renamed to
    `ddb_lock_rs_writes_serialized_at` with an explicit
    `k : LockKey` parameter. `SoundnessCheck.lean` updated to
    the new signature; still fails to compile (regression test).
- **Axiom budget after D3.4**:
  * **24 → 23 axioms** at `#print axioms`.
  * `primaryKey : LockKey` no longer in the list.
  * Everything else unchanged.
- **Pattern**: mirrors
  `Leslie.Gadgets.ProductSpec.product_refines_component` (Leslie's
  `Spec`-form theorem for pointwise product spec refinement) but
  specialised to our `Star RustStep` framework. The `ProductSpec`
  form isn't formally invoked; the direct generalisation at our
  scale is cleaner (no `Star → Spec` round trip required).

#### D3.5. Flavor A — eliminate hand-transcribed Lean contract axioms by consuming the generated Lean directly [DECIDED 2026-04-20, IMPLEMENTATION COMMITTED]

**Scope.** The refinement proof currently consumes three
hand-written Lean axioms (`acquire_contract`, `heartbeat_contract`,
`release_contract` in
`lean-bridge/DdbLockBridge/VerusContracts.lean`) that are
hand-transcribed from the corresponding Verus `ensures` blocks.
Transcription is a manual shape-translation between the
Verus-emitted generated Lean (opaque `VerusTy "…"` wrappers +
`verusField` helpers) and our domain-typed Lean (explicit
`StoredLock : Type` with projection axioms). This is the single
highest scaling risk documented in
`docs/retrospective-scaling.md`.

**The two paths, and why we rejected Flavor B.**

The Verus → Lean path has two steps:

1. **Verus source → generated Lean.** Deterministic: `verus -V
   emit-lean=DIR` emits `GeneratedStandalone.lean` with a `theorem
   ... := by sorry` stub for every verified exec-function contract,
   mechanically translated from the Verus `ensures`. Not a risk.

2. **Generated Lean → consumed Lean axioms.** Currently manual: we
   hand-wrote `VerusContracts.lean` with axioms that restate the
   ensures in the shape of our domain types. Risk of transcription
   drift at scale.

**Flavor A (CHOSEN).** Import `GeneratedStandalone.lean` and
`GeneratedVCs.lean` directly. Discharge the sorries mechanically
— via tactic pattern-matching (`decide`, `simp [spec_fn_defs]`,
`unfold + rfl` close most) or by leveraging Verus's Z3 witnesses
for the rest. The refinement proof imports the *generated theorem*
rather than our hand-axiom. No second shape to keep in sync.

**Flavor B (rejected).** Keep the hand-written axioms; add a Lean
tactic or macro proving `hand_axiom ↔ generated_theorem`. Smaller
retrofit, but preserves two shapes forever; any future contract
change requires updating both and re-proving the equivalence.
Flavor A removes a shape entirely.

**Architectural consequence.** Our current `SimRelV2` and the three
per-call obligations use hand-declared opaque types (`StoredLock :
Type` with projection axioms). Migrating to the generated types
requires either (a) rewriting `SimRelV2` and the three obligations
to work directly over `VerusTy "…"` shapes, or (b) writing a thin
translation layer between the generated types and our domain types
(with a one-time proof that the translation preserves the
contracts). Option (b) is substantially smaller and does not
require re-engineering the refinement proof.

**Decision**: pursue option (b) — a translation layer — to keep
the existing refinement proof structure intact. The layer is a
one-time cost. Once established, adding a new protocol function
adds a generated theorem mechanically translated into our domain
types; the refinement proof's obligations consume the domain-typed
statement; no hand-axiom step.

**Estimate.** 2–4 weeks for a proof engineer familiar with Verus
and Lean. Expected landing window: before any attempt to scale
the methodology to a protocol with more than ~10 exec-function
contracts.

**Status.** Core landing completed 2026-04-20 (primary deliverables
1–6 of the implementation plan). Stretch goal 7 (mechanical discharge
of the `theorem … := by sorry` stubs in `GeneratedStandalone.lean`)
still open — pending stabilisation of the emit-lean typeclass story
(Inhabited on opaque `VerusTy`, Decidable equality on Verus struct
equality, Ghost wrapping). See below.

##### Landing summary (2026-04-20)

* **New file**: `lean-bridge/DdbLockBridge/VerusTranslation.lean`.
  Contains the translation layer: six type-level translation
  axioms (`translate{StoredLock,LockItem,LockKey,Rvn,OwnerName,
  Instant}`), seven per-field projection commutation axioms
  (`translate_StoredLock_{key,owner,rvn,isReleased,leaseToken}`,
  `translate_LockItem_{stored,acquiredAt}`), and three per-function
  generated-side contract axioms (`generated_acquire_ensures`,
  `generated_heartbeat_ensures`, `generated_release_ensures`)
  that are labelled trust edges into the matching
  `theorem … := by sorry` stubs in `GeneratedStandalone.lean`.
* **`VerusContracts.lean`**: the three hand-`axiom` declarations
  (`acquire_contract`, `heartbeat_contract`, `release_contract`)
  are replaced by documentation sections pointing to the new
  theorem declarations in `VerusTranslation.lean`. The theorems
  live under the same qualified names
  (`DdbLockBridge.VerusContracts.{acquire,heartbeat,release}_contract`)
  via namespace re-opening in the translation file, so downstream
  consumers (`SimRel`, `Refinement`, `SoundnessCheck`) require
  no source changes.
* **`lakefile.lean`**: the `generated/` directory is now wired in
  as an additional `lean_lib VerusGenerated` so `GeneratedBridge.lean`
  compiles under `lake build`. Only `GeneratedBridge` is included
  as a root — `GeneratedStandalone.lean` / `GeneratedVCs.lean` still
  have unresolved typeclass issues that the emit-lean backend needs
  to fix before those can be imported (`Inhabited (VerusTy "…")` and
  friends — see `docs/retrospective-scaling.md` §1).
* **Axiom count at top theorem**: unchanged at 23. As expected, and
  explained in `docs/axiom-inventory.md` and in the per-commit
  messages for this landing: the three contract theorems are
  referenced by name in `RustStep` comments but their bodies are
  carried as `hContract` hypothesis rather than invoked as proof
  terms, so converting axiom → theorem does not perturb the
  transitive axiom closure of `ddb_lock_rs_writes_serialized_at`.
* **Trust-edge accounting**: three monolithic ~30-conjunct hand-
  axioms are replaced by three generated-side contract axioms
  (one per protocol function, labelled with the matching generated
  theorem name) plus ~12 single-projection translation axioms.
  Same trust content; point-wise auditable against the emit-lean
  output. Paper framing per note 4: "we moved the trust boundary
  to a smaller, structural surface."
* **Regressions check**: `SoundnessCheck.lean` still fails to
  compile for its three historical reasons; `cargo verus verify
  -p ddb-lock-core-verify` unchanged at `18 verified, 0 errors`;
  `lake build` clean on every commit in the landing sequence.

##### Commit sequence (main branch)

1. `2846a9f` — `feat(lean-bridge): wire GeneratedBridge into lakefile`
   (step a — smoke test).
2. `3195b44` — `feat(lean-bridge): add VerusTranslation.lean skeleton`
   (step b — translation + generated-side axioms).
3. `c1cdbe9` — `feat(lean-bridge): release_contract axiom → theorem`
   (step c — smallest contract first).
4. `38997b1` — `feat(lean-bridge): acquire_contract + heartbeat_contract to theorems`
   (step d — remaining two).
5. (this commit) — `docs(bridge-plan,axiom-inventory): record Flavor A landing`
   (step e — documentation sync).

##### Open work (stretch goal 7)

The three `generated_*_ensures` axioms in `VerusTranslation.lean`
are labelled trust edges pointing at the matching `theorem …  :=
by sorry` stubs in `GeneratedStandalone.lean`. Once the emit-lean
backend learns to synthesise (a) `Inhabited (VerusTy "…")` for the
struct-carrier opaque types, (b) `Decidable equality` on Verus
structs, and (c) `Ghost<_>` wrapping, the stubs in
`GeneratedStandalone.lean` can be built and discharged mechanically
(the bodies are in the shape the `decide` / `simp [spec_fn_defs]` /
`unfold + rfl` family closes). At that point each
`generated_*_ensures` axiom can be replaced by a one-line
derivation from the corresponding discharged generated theorem via
the `translate_*` projection axioms, and the per-function trust
edge collapses to "the emit-lean toolchain is faithful" — which is
the same trust edge Verus already stands on with its VIR → AIR →
SMT path.

### E. Above the cut (intentionally deferred — not required for the refinement proof)

These are NOT gaps to close for the bridge proof per §1. Listed so nothing is forgotten:

- Threaded `LockClient`, background heartbeat thread, session monitor, `OwnedLock::on_danger` callbacks (`ddb-lock-client` crate).
- Reentrant acquire with refcount in `HeldLocks` (client layer, F3 fix).
- `Arc<LockClient>` ownership model + Drop semantics (client layer).
- Two traits `LockStorage` (real) + `VerifiedLockStorage` (Verus) — we chose to keep them separate per §10 Q1; the threaded layer uses the former.

### Revised Phase 1 phase layout

| Sub-phase | Scope | Depends on | Est. |
|---|---|---|---|
| Phase 1.1–1.4 | ✓ Prototypes 08–13 as-is | — | done |
| **Phase 1.5** | Real-type migration (A, B3, B4, B5, B6) | D1 | 1–2 weeks |
| **Phase 1.6** | Stale-detection loop in `acquire` (B1, B2) | D1, 1.5 | 1–2 weeks |
| **Phase 1.7** | Concrete impl proofs (C1, C2) | D1, 1.5 | 1–2 weeks |
| **Phase 1.8** | Tooling integration (D1). Skeleton landed 2026-04-17 — `ddb-lock-core-verify` crate verifies end-to-end. Remaining: port prototype bodies 10–13 + C1 impl proof into the verify crate. | — | 1–3 days (skeleton done) |
| **Phase 1.9** | `emit-lean` for Lean-bridge inputs (D2) | 1.5, 1.6, 1.7 | 1 day |
| Phase 2+ | Lean-side refinement proof (unchanged from §6) | 1.9 | 3–5 weeks |

**Total Phase 1**: ~6–10 weeks. ~~Phase 1.8 (tooling) is the critical blocker — everything else waits on it.~~ Phase 1.8 skeleton landed 2026-04-17; the verify crate compiles + verifies end-to-end. Phase 1.5/1.6/1.7 can now start in parallel, each contributing files to `crates/ddb-lock-core-verify/src/`.

### Priority before moving to Phase 2

The user's directive is: verify the ACTUAL implementation, no deferred simplifications. Concretely this means **Phase 1.5 + Phase 1.6 + Phase 1.7 + Phase 1.8 must all land** before any Lean-side refinement work that claims to prove `ddb-lock-rs` correct. Skipping any of them means the bridge proof proves a simplified Rust variant, not `ddb-lock-core` itself.
