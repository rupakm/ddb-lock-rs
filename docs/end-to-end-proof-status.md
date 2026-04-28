# End-to-End Proof Status

> **Purpose.** Living status doc for the Rust → Verus → Lean refinement chain
> against the Leslie `MsgLeaseLock` abstract spec. Updated as work lands.
> Companion to `bridge-plan.md` (which is design / target architecture);
> this file is current state and outstanding work.

**Last updated:** 2026-04-28 (post verus-side commit `90ed5fd3`; Track B discovered already committed on a feature branch — see § Outstanding work)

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
- ✅ Four emit-lean generator blockers closed (verus commit `90ed5fd3`,
  ddb-lock-rs regenerated artifacts in commit `7b69b05`):
  - **F1** noncomputable `Inhabited (VerusTy s)` + classical
    `DecidableEq (VerusTy s)` instances.
  - **F2** `Ghost<T>` / `Tracked<T>` unwrap to inner `T`.
  - **F3** qualified-name sanitisation in `write_standalone_functions_lean`.
  - **F4** type-substitution propagation through `try_inline_spec_fn`
    (callee `typ_params` × call-site `typs` → `subst_exp` over body).
- ✅ `GeneratedStandalone.lean` now compiles end-to-end under
  `lake build` — only the expected `declaration uses 'sorry'` warnings.
- ✅ `GeneratedVCs.lean` compiles cleanly (qualified naming by
  construction).
- ⏳ The `:= by sorry` stubs in `GeneratedStandalone.lean` are **not yet
  discharged**. This is stretch goal 7; now unblocked. Most should fall
  to `simp` / `rfl` / `decide` over the prelude helpers.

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
| **T2** | Verus VCs ↔ generated Lean | Shrinks as Layer 4 derives from Layer 3 theorems instead of asserting hand-transcribed axioms; F1–F4 closed the *generator-side* blockers | Mitigation underway; Layer 3 sorry-discharge is the last step |
| **T3** | `DynamoDbStorage` adapter | Axiomatised against DynamoDB's conditional-write API docs; single audit point at `ddb-lock-core-verify/src/dynamodb_impl.rs` | Documented in paper; not closable without an AWS spec |

Total axioms at top theorem: **23** (per `axiom-inventory.md`,
2026-04-19 multi-key lift). Zero refinement-layer bridge axioms; the
remaining ~21 are structural opaque-type axioms.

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
5. 🔄 **Discharge `GeneratedStandalone.lean` sorries** (stretch goal 7
   proper) — mostly mechanical now that the file compiles. Independent
   of leslie branch state (`VerusGenerated` lib doesn't import
   `MsgLeaseLock`).
6. ⏳ **Rewire `VerusContracts.lean`** to derive Layer-4 conjuncts from
   the now-proven Layer-3 `GeneratedStandalone` theorems instead of
   per-conjunct generated-side axioms. Closes T2 to the maximum extent
   possible without changing the Verus emitter contract. Independent of
   leslie branch state until linked into `Refinement.lean`.
7. ⏳ **Resolve leslie branch alignment** — pick one: (a) switch main
   leslie to `feat/paxos-message-passing`, (b) add a leslie worktree
   on that branch and re-point `lean-bridge/lakefile.lean`'s
   `require leslie` path at the worktree, or (c) merge
   `feat/paxos-message-passing` into the branch where ddb-lock-rs
   should consume it. Required before step 8.
8. ⏳ **Fill `SimRel.lean` / `Refinement.lean`** against the extended
   `MsgLeaseLock`. May also include async-mode revisit per
   `async_leaselock_todo.md` and the `6f2d997` doc commit.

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
