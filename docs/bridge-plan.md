# Verus→Lean bridge plan: `ddb-lock-rs` refines `MsgLeaseLock`

**Goal.** Prove that `ddb-lock-core::protocol::{acquire, heartbeat, release}` refines the Leslie `MsgLeaseLock` abstract spec (`/Users/rupak/Code/tla/leslie/Leslie/Examples/MsgLeaseLock.lean`), transferring the `msg_writes_serialized` safety theorem down to the Rust implementation.

**Status.** Plan only. No Verus code yet. The `ddb-lock-core` crate was designed for this bridge (sync only, no unsafe, no async, no Arc, no threads).

**Revision history.**
- v1 (commit `2b62390`): proposed porting `ddb-lock-core::protocol` to a parallel `ddb-lock-core-verus/` crate with a `state_machine!` wrapper for storage.
- v2 (commit `3b17970`): discarded the port. Verify `ddb-lock-core` **in place** with Verus annotations on the existing trait and protocol functions. Committed a 7-part prototype (`verus-prototype/`) validating the trait-annotation pattern.
- v3 (commit `217976e`): restored the Lean-direct VC-proof escape hatch that v2 accidentally dropped. Tiered architecture (§5).
- v3.1 (commit `7b1ffa7`): cleanup pass. §4 code sketch matches the trait-annotation shape. §6 diagram shows both tiers. §8 drops the stale vir_to_lean-coverage risk. §10 moves resolved questions to a "resolved" subsection. §11 added: day-1 plan.
- **v3.2 (this revision)**: Phase 1 kicked off. §10 Q1 resolved (prototype 08). Cargo-feature integration hit a Verus tooling issue (`cargo verus verify` crashes on vstd version mismatch). §11 pivoted to a prototype-ladder approach: continue in `verus-prototype/` with standalone files that verify via `verus file.rs`, revisit cargo integration when tooling matures.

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
2. **Prototype 09**: full `VerifiedLockStorage` trait mirroring all four methods of `ddb-lock-core::LockStorage` (get, put_if_absent, update_if, delete_if), with complete ensures clauses matching §2. Validate that a generic caller using all four verifies.
3. **Prototype 10**: first real protocol function — port `ddb-lock-core::protocol::acquire` body (just the new-lock path; §4 V1+V3+V6) into a Verus file that takes `&mut impl VerifiedLockStorage`. Verify.
4. **Prototype 11**: acquire's stale-detection path.
5. **Prototype 12**: heartbeat (§4 V4).
6. **Prototype 13**: release (§4 V5).
7. Once all four verify and discharge their ensures, regenerate `-V emit-lean=` outputs and start the Lean refinement proof.

### Revised effort estimate

Adding the tooling friction and explicit prototype ladder: **4–6 weeks** for Phase 1 instead of 3.5–5.5. The "in-place" savings from v2 are partially back on the table until tooling catches up.
