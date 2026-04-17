# Verus→Lean bridge plan: `ddb-lock-rs` refines `MsgLeaseLock`

**Goal.** Prove that `ddb-lock-core::protocol::{acquire, heartbeat, release}` refines the Leslie `MsgLeaseLock` abstract spec (`/Users/rupak/Code/tla/leslie/Leslie/Examples/MsgLeaseLock.lean`), transferring the `msg_writes_serialized` safety theorem down to the Rust implementation.

**Status.** Plan only. No Verus code yet. The `ddb-lock-core` crate was designed for this bridge (sync only, no unsafe, no async, no Arc, no threads).

## 1. Where to cut the Rust implementation

**Cut at the `LockStorage` trait boundary.** Prove `ddb-lock-core::protocol::{acquire, heartbeat, release}` refines `MsgLeaseLock`; treat anything that implements `LockStorage` as the environment.

Why this cut:
- `ddb-lock-core` is already Verus-friendly: sync, no `async`, no `unsafe`, no `Arc`, no `tokio`, no threads. The three protocol functions are pure over `S: LockStorage, C: Clock`.
- `ddb-lock-client` (threaded) and `ddb-lock-dynamodb` (AWS SDK + tokio) are deliberately above the cut.
- The three protocol functions are state-machine-shaped and named after Leslie actions — `send_acquire_request; process_acquire; recv_acquire_response` collapses into `acquire`, etc.

**Above the cut (not proven):** heartbeat thread scheduling, reentrant acquire refcounting, session monitor, DynamoDB adapter, thread plumbing. The threaded layer is a scheduler of `protocol::*` calls; per-call correctness is what the bridge establishes.

**Below the cut (environment):** the `LockStorage` trait itself, `MemStorage`, `DynamoDbStorage`. These are modeled as a Verus state machine that serves `get` / `put_if_absent` / `update_if` / `delete_if` atomically and linearizably.

## 2. How we mock the environment

Two pieces: **storage** and **clock**.

### Storage as a Verus state machine

```rust
state_machine! {
    LockStorageMachine {
        fields {
            #[sharding(variable)] items: Map<LockKey, StoredLock>,
        }

        transition! {
            get_ok(key: LockKey, result: Option<StoredLock>) {
                require(pre.items.dom().contains(key) ==> result === Some(pre.items[key]));
                require(!pre.items.dom().contains(key) ==> result === None);
            }

            put_if_absent_ok(item: StoredLock) {
                require(!pre.items.dom().contains(item.key));
                update items = pre.items.insert(item.key, item);
            }
            put_if_absent_ccf(item: StoredLock) {
                require(pre.items.dom().contains(item.key));
                // no state change — Rust observes StorageError::ConditionalCheckFailed
            }

            update_if_ok(expect_rvn: Rvn, expect_owner: OwnerName, new: StoredLock) {
                require(pre.items.dom().contains(new.key));
                require(pre.items[new.key].rvn === expect_rvn);
                require(pre.items[new.key].owner === expect_owner);
                update items = pre.items.insert(new.key, new);
            }
            update_if_ccf(expect_rvn: Rvn, expect_owner: OwnerName, new: StoredLock) {
                require(!pre.items.dom().contains(new.key)
                        || pre.items[new.key].rvn !== expect_rvn
                        || pre.items[new.key].owner !== expect_owner);
            }

            delete_if_ok(key: LockKey, expect_rvn: Rvn, expect_owner: OwnerName) {
                require(pre.items.dom().contains(key));
                require(pre.items[key].rvn === expect_rvn);
                require(pre.items[key].owner === expect_owner);
                update items = pre.items.remove(key);
            }
            delete_if_ccf(key: LockKey, expect_rvn: Rvn, expect_owner: OwnerName) {
                require(!pre.items.dom().contains(key)
                        || pre.items[key].rvn !== expect_rvn
                        || pre.items[key].owner !== expect_owner);
            }

            // Transient failure — explicit nondet outcome, no state change.
            storage_unavailable(op: LockStorageOp) { }
        }
    }
}
```

**Modeling decisions:**
- `items: Map<LockKey, StoredLock>` — mirrors DynamoDB's row-at-key semantics.
- Each DynamoDB operation has both an `_ok` transition (with CAS preconditions in `require`) and a `_ccf` transition (with negated preconditions, no state change). Choice is nondeterministic from the Rust caller's perspective but deterministic given storage state.
- A `storage_unavailable` transition models transient errors; no state change; Rust observes `StorageError::Unavailable`.
- Linearizability is built in: each transition is atomic; no interleaving at the storage level.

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

```rust
fn acquire_verus(pre: LockStorageMachine::State, owner: OwnerName, opts: AcquireOptions)
    -> (post: LockStorageMachine::State, result: Result<LockItem, AcquireError>)
    requires opts.wf(), pre.storage_wf(),
    ensures
        post.storage_wf(),
        // V1: state change iff success, and only through a valid transition
        result.is_ok() ==> (exists|tr: LockStorageMachine::Step|
            tr.applies(pre, post)
              && (tr.is_put_if_absent_ok() || tr.is_update_if_ok())),
        // V3: returned handle matches post-storage
        forall|item| result === Ok(item)
            ==> post.items.dom().contains(item.key())
              && post.items[item.key()] === item.stored,
        // V2: fresh RVN on reacquire
        forall|item| result === Ok(item) && pre.items.dom().contains(item.key())
            ==> item.stored.rvn !== pre.items[item.key()].rvn,
        // V6: no state change on error
        result.is_err() ==> post === pre,
{
    // Port of ddb-lock-core/src/protocol/acquire.rs
}
```

Analogous `ensures` for `heartbeat_verus` (with V4) and `release_verus` (with V5). These are exactly the clauses Verus hands to Z3 to discharge.

## 5. How we extract VCs

Pipeline, following `e2e-demo`'s pattern:

1. **Port `ddb-lock-core::protocol` to Verus**. Create `ddb-lock-core-verus/` with `state_machine!` wrapper for storage and Verus `fn`s for acquire/heartbeat/release. Add `requires`/`ensures` from §4.
2. **Run `verus verify`**. Verus: Rust AST → VIR → pre-poly VIR-SST → AIR → SMT (Z3). Either all VCs discharge or we debug.
3. **Run `vir_to_lean::emit_pre_poly_snapshot`**. Emits three Lean files into `ddb-lock-rs/lean-bridge/`:
   - `GeneratedBridge.lean` — Lean types for `LockKey`, `OwnerName`, `Rvn`, `StoredLock`, plus `LockStorageMachine` as `inductive Step` + step relation.
   - `GeneratedLeslieBridge.lean` — Leslie `ActionSpec (State) (Step)` skeleton for `LockStorageMachine`, plus invariant/refinement helpers (`mkActionSpecRefinementInv`, `actionSpec_refines_via_of`).
   - `GeneratedVCs.lean` — loop-free AIR VCs as Lean theorems with `sorry`. Estimated ~15–20 for acquire, ~5 for heartbeat, ~5–10 for release.
4. **Hand-write `ddb-lock-rs/lean-bridge/Refinement.lean`** — the analog of `e2e-demo/05_refinement.lean`.

## 6. Refinement-proof outline

### Structure

```
Lean proof                  |  Rust/Verus side
────────────────────────────┼─────────────────────────
msg_writes_serialized       |  (abstract, no code)
       ↓ consumes           |
SimRel_v2 ∷ LockStorageMachine.State → MsgLeaseState
       ↓ proves SimRel_v2
         preserved by each
         Rust transition    |
                            |   ensures clauses on acquire/heartbeat/release
                            |         ↓ discharged by
                            |   Verus + Z3
                            |         ↓ lowered by vir_to_lean
                            |   GeneratedVCs.lean
                            |         ↓ axiomatized into
Verus-contract axioms  ─────┘
(acquire_contract, heartbeat_contract, release_contract)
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
| Port `ddb-lock-core::protocol` to Verus with `state_machine!` wrapper | 1–2 weeks | `ddb-lock-core-verus/` crate that passes `verus verify` |
| Add `requires`/`ensures` encoding V1–V6 | included above | Verus contracts |
| Run `vir_to_lean::emit_pre_poly_snapshot` | scripted | `GeneratedBridge.lean`, `GeneratedLeslieBridge.lean`, `GeneratedVCs.lean` |
| Write `SimRel_v2` + representation mapping | 1 week | `lean-bridge/SimRel.lean` |
| Prove Obligations 1–3 | 2–3 weeks | `lean-bridge/Refinement.lean` |
| Tie the top theorem | 1–2 days | `ddb_lock_rs_writes_serialized` |

**Total:** ~4–7 weeks for a first pass. First two phases mechanical once Verus syntax is picked up; the simulation-relation proof is the intellectual core.

## 8. Key risks

- **`Rvn::new()` uniqueness.** Uses `Uuid::v4()` (cryptographic strength) but not provably unique. Axiomatize: `Rvn::new()` returns a value not in any trace-reachable set.
- **Storage atomicity.** Modeling DynamoDB conditional writes as atomic matches reality but is an axiom at the bridge level.
- **Clock skew.** `SystemClock` is per-process monotonic, not cross-node. `MsgLeaseLock` doesn't assume synchronized clocks. Should carry through, but worth verifying on edge cases.
- **`vir_to_lean` coverage.** The package handles pre-poly VIR-SST (post-monomorphization). `ddb-lock-core` uses generics heavily (`<S: LockStorage, C: Clock>`). We need monomorphization to resolve cleanly; `e2e-demo` used concrete types. **Risk: the port to Verus may need to pick concrete S and C, rather than leave them generic.** This should be de-risked before Phase 1 by running `vir_to_lean` on a small generic example.

## 9. Relationship to the async-leaselock TODO

The three non-local gates in `MsgLeaseLock` (`processHeartbeat` × 2, `recvReleaseResp` × 1) are satisfied vacuously by `SimRel_v2.network_clean = []`. This bridge therefore does NOT require the async-realistic fix documented in `MsgLeaseLock.lean`'s header. That fix is only needed if we later add a genuinely-async implementation (e.g., etcd-backed).

## 10. Open questions before Phase 1

1. Can `vir_to_lean` translate a trait-generic function, or do we need to specialize `S: LockStorage` to a concrete type for the Verus port? (Most likely specialize.)
2. Does `vir_to_lean` handle `Result<T, E>` return types cleanly, or do we need intermediate wrappers?
3. Can we specify `LockStorageMachine` transitions using a trait-object pattern, or does `state_machine!` require all transitions to be materialized up-front?

These are exactly what the "(c) de-risk vir_to_lean on a minimal example" step should answer before we commit to the port.
