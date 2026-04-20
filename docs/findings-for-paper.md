# Findings for Research Paper

**Scope note.** This file is a structured log of what the verification project
surfaced, intended for later use when writing the experience report / research
paper. Maintained by hand; not regenerated. Last synced after Phase 2
completion (commit `686d4ab`).

## Summary table

| # | Finding | Layer | Surfaced by | Status |
|---|---|---|---|---|
| F1 | `hold_lock_on_service_unavailable=false` inoperative | Rust client | Track A code review (pre-Verus) | Fixed in Rust before Verus work started |
| F2 | Java version has same class as F1, in worse form (no self-eviction path at all) | Java parity | Same review | Documented; not fixed (upstream) |
| E1 | `update_if` CAS checks rvn+owner only, not `is_released`; stale handle can resurrect soft-released lock | Rust protocol | Phase 2 refinement proof (heartbeat_refines discharge) | **Fixed in commit `3b201b1`** (storage-adapter CAS strengthening, both MemStorage + DynamoDbStorage). Refinement-layer axiom for the same claim dropped in commits `460e1e4` + `c19510d`. |
| T1 | `cargo verus verify` doesn't forward `--features` to `cargo metadata` | Verus tooling | Phase 1.8 integration attempt | Worked around via sibling-crate pattern; upstream fix trivial |

## F1 — `hold_lock_on_service_unavailable=false` inoperative

**Where**: pre-Verus Track A review. Rust client layer (`ddb-lock-client`).

**Details**: option was exposed publicly but the code paths that consume it
ignored the flag. Fixed in-repo before Verus annotations started.

**Paper angle**: found by eyes-on-code review, not by verification. A baseline
for the value-added claim: "some bugs are catchable without a proof system;
others require the proof obligation to force you to articulate why a
postcondition holds." See E1 for the latter.

## F2 — Java parity check

**Where**: same review.

**Details**: the Java DynamoDB lock client has the same class of bug as F1, in
a worse form — the upstream code has no self-eviction path at all. Documented
in PLAN.md; not fixed (Java is upstream, out of our modification scope).

**Paper angle**: the Rust port caught the bug that the Java original shipped
with. A useful data point for "why port to a verification-friendly language."

## E1 — heartbeat can resurrect a soft-released lock  **[FIXED — commit `3b201b1`]**

**Status**: eliminated in commit `3b201b1` (Rust + Verus layer CAS
strengthening) and the matching refinement-layer axiom was dropped
entirely across commits `460e1e4` + `c19510d`. Historical write-up
below retained for paper-drafting purposes.

**Where**: `ddb-lock-core/src/protocol/heartbeat.rs:27` has a local guard:
```rust
if lock.stored.is_released {
    return Err(HeartbeatError::OwnershipLost);
}
```
Comment at line 22-26 says: "This can only be observed when the caller bypasses
the normal release() path and heartbeats a stale local handle." The original
author was aware of the scenario but documented only the simplest case.

**Mechanism the refinement proof surfaced**:

1. `let lock = protocol::acquire(...)?;` — handle is `{owner=A, rvn=X, is_released=false}`
2. `protocol::release(&lock, soft, opts)?;` — storage transitions to `{..., is_released=true}`. **`lock` handle is unchanged** (release takes `&LockItem`).
3. `let mut lock2 = lock.clone();` — `lock2.stored.is_released = false`
4. `protocol::heartbeat(&mut lock2, ...)?;`
   - E1 check: `lock2.stored.is_released` is **false** (local copy from before release). Guard doesn't fire.
   - `update_if(expect_rvn=X, expect_owner=A, new={rvn=Y, is_released=false})` — storage matches rvn+owner, CAS succeeds.
   - Storage becomes `{owner=A, rvn=Y, is_released=false}`. **Resurrected.**

Reachable single-threaded with a `.clone()` of the pre-release handle. Also
reachable via two threads sharing an Arc<LockItem> where one releases and the
other heartbeats.

**Why the existing E1 comment is incomplete**:

E1 catches only the case where the caller's local handle is itself stale-to-
released. It does NOT catch the case where any *copy* of the pre-release handle
survives. Because `LockItem` is `Clone`, every clone is a potential stale copy.

**Why `LockClient` is safe**:

`ddb-lock-client/src/tracking.rs:92-104` holds the `HeldLocks` mutex across
`protocol::heartbeat`. `client.rs:131-143` calls `held.release_one(key)` (same
mutex) before the storage write. Release removes the key from `HeldLocks`
before any storage mutation; concurrent heartbeat attempts fail at the lookup
and return `OwnershipLost` without reaching the protocol layer.

**Classification**: latent bug in the protocol-level public API, worked around
at the client layer by mutex discipline. Not a modeling artifact — the proof
surfaced a scenario the existing E1 comment acknowledges but doesn't fully
handle.

**Possible fixes**:

1. **Strengthen the CAS in `update_if`** — include `is_released=false` in the
   DynamoDB condition expression. Matches real-world lock-client best practice.
   Makes the protocol layer self-defending.
2. **Make `LockItem` non-`Clone`** — ownership-based prevention. Requires
   `release` to consume the item (`self` not `&self`).
3. **Demote the protocol module's visibility** — `pub(crate)` instead of
   `pub`, force use via `LockClient`.

Option (1) is cheapest and least invasive. Preserves the public API.

**Fix landed (commit `3b201b1`)**: option (1) taken. `LockStorage::update_if`
grew an `expect_is_released: bool` parameter; heartbeat and soft-release pass
`false`, acquire's soft-released-takeover path passes `true`. MemStorage
implements the extra check directly; DynamoDbStorage uses two new
`ConditionExpression` variants (`PK_EXISTS_RVN_OWNER_ACTIVE` requiring
`attribute_not_exists(#released)`, `PK_EXISTS_RVN_OWNER_RELEASED` requiring
`#released = "1"`). Added a regression test
`update_if_rejects_soft_released_when_expecting_active` in
`ddb-lock-memory/src/storage.rs`. `cargo test --workspace` still passes (48
tests, up from 47). `cargo verus verify -p ddb-lock-core-verify` still
reports `18 verified, 0 errors`.

**Paper angle**: the refinement proof's `heartbeat_refines` obligation forced
us to articulate the precondition under which heartbeat's post-state is
consistent. That articulation exposed a case the existing E1 comment handles
informally but not completely. This is the "hard to catch without a proof
obligation" archetype — you need to write down *why* the post-condition holds
to notice that the *why* is conditional on something the code doesn't enforce.

## T1 — `cargo verus verify` `--features` propagation

**Where**: `source/cargo-verus/src/subcommands.rs:204-272`. The `for_cargo_metadata=true` path skips feature flags entirely.

**Mechanism**: when `cargo verus verify` runs, it calls `cargo metadata` to
discover the dep graph, then invokes the verus driver on each crate. The
metadata call doesn't receive `--features`, so optional deps are invisible.
If you gate `vstd` behind a feature (the natural way to make it optional),
the verus driver never sees it and aborts with "The verus_builtin crate was
not imported."

**Workaround we used**: sibling-crate pattern (`ddb-lock-core-verify`) with
non-optional `vstd` dep. Documented in `docs/bridge-plan.md` §12 D1.1.

**Upstream fix**: lift the feature-flag push out of the `!for_cargo_metadata`
guard. ~4 lines. Not filed yet.

**Paper angle**: a real-world gotcha for adopters of `cargo verus verify`.
Worth mentioning as a tooling friction point in a "lessons from integration"
section.

## What the verification catches that testing doesn't

**F1**: testability was moderate — a test would need to construct the exact
`Unavailable` error sequence; achievable. Caught by code review.

**E1**: difficult to catch by testing. Requires two ordered protocol calls on
a cloned handle with the soft-release variant. Not among standard lock-client
test cases because the `LockClient` API doesn't expose this pattern. The
refinement proof forced articulation of heartbeat's postcondition, and the
proof obligation made the gap visible.

## What the verification didn't catch

- **No performance bugs** (safety only).
- **No liveness gaps** — `acquire_blocking` uses a bounded iteration counter;
  termination is guaranteed but stale-detection observation is not. Full B1
  remains open.
- **Phase 3 D (2026-04-19 later session)**: the Phase 3 axiom set was
  **jointly inconsistent**. `SoundnessCheck.lean` derived `False` from
  `rvn_fresh_matches_nextToken` + `heartbeat_bridge_inv` +
  `SimRelV2.nextToken_coherence`. The fix: add a Verus-side ghost
  lease-token counter (`StoredLock.lease_token: Ghost<nat>` +
  `VerifiedLockStorage::ghost_next_lease_token() -> nat`) so that both
  fresh-RVN and heartbeat-RVN preservation claims become provable
  theorems. After the fix:
  - `rvn_fresh_matches_nextToken` — **eliminated**.
  - `heartbeat_bridge_inv` — **replaced** by a leaner residual axiom
    (`heartbeat_bridge_inv_residual`) with only 2 of its 3 original
    conjuncts. Conjunct (1) "RVN-image preserved" is now a theorem.
  - `rvnToNat` / `rvnToNat_injective` / `ownerToFin` — **no longer
    transitively depended upon** (SimRelV2 switched from
    `rvnToNat sl.rvn` to the new `sl.leaseToken` field projection).
  - `SoundnessCheck.lean` retained as a regression test; now fails to
    compile (desired).
- **Zero residual refinement-layer bridge axioms** (after commits
  `3b201b1` + `460e1e4` + `c19510d`). The former
  `heartbeat_bridge_inv_residual` axiom has been eliminated entirely:
  - Stored-row `isReleased` aligned with caller's view — now a
    theorem-from-contract via the E1 CAS-on-isReleased strengthening
    landed in `3b201b1`.
  - `believesLeader` — now a theorem-from-SimRel via the new
    `SimRelV2.believesLeader_coherence` field introduced in `c19510d`;
    preservation is discharged at each of the three per-call refinement
    obligations plus the initial state (`rustHolder = none` is
    vacuously true).
- **`acquire_bridge_inv` is a grounded THEOREM** (Phase 3 D delivery,
  strengthening Phase 3's earlier partial grounding). Derived directly
  from the updated acquire contract + `SimRelV2.nextToken_counter`.

## Honest scope disclaimers for the paper

- **Multi-key refinement landed** (2026-04-19). The top theorem is
  now `∀ k : LockKey, ddb_lock_rs_writes_serialized_at k`; each `k`
  gets its own Leslie state image, and operations on keys other
  than `k` stutter via the contract frame clauses. The
  `primaryKey : LockKey` axiom is deleted.
- **`DynamoDbStorage` axiomatized, not proven**. Trust edge is the DynamoDB
  conditional-write API docs (single audit point at
  `ddb-lock-core-verify/src/dynamodb_impl.rs`).
- **Client layer above the cut**. `msg_writes_serialized` transfers to the
  protocol layer, not the threaded `LockClient`. The client is a scheduler of
  protocol calls; per-call correctness is what the refinement establishes.
- **Zero bridge-level refinement axioms** at the Lean layer after the
  E1 + Fix 2 landing (commits `3b201b1`, `460e1e4`, `c19510d`). The
  former `heartbeat_bridge_inv_residual` axiom is deleted entirely;
  both its conjuncts are now theorems (contract-strengthening for
  `isReleased`-alignment, `SimRelV2.believesLeader_coherence` for
  the leader claim). `acquire_bridge_inv` is also a theorem.
- **~21 structural opaque-type axioms** at the Lean layer (includes the
  new `StoredLock.leaseToken` field projection — the Lean-side mirror
  of the Verus ghost counter stamp). Phase 3+ may replace them with
  concrete imports from `lean-bridge/generated/`. See
  `docs/axiom-inventory.md` for a categorized breakdown.
- **Total axiom count** at the top theorem (`#print axioms
  ddb_lock_rs_writes_serialized_at`): **23** (down from 24 after the
  multi-key lift; down from 25 at E1 + Fix 2; down from 26 at
  Phase 3 D; down from 26 + jointly inconsistent pair at Phase 3).
  The multi-key lift eliminated the `primaryKey : LockKey` axiom.
  The E1 fix + Fix 2 eliminated the residual
  `heartbeat_bridge_inv_residual` axiom wholesale;
  Phase 3 D earlier eliminated `rvn_fresh_matches_nextToken` and
  three type-conversion axioms (`rvnToNat`, `rvnToNat_injective`,
  `ownerToFin`) while adding one field projection
  (`StoredLock.leaseToken`) — net -4 axioms from Phase 3, all
  consistent.

## Session commit arc (for the methodology section)

```
Phase 1.8 tooling        — verify crate compiles + verifies in workspace
Phase 1.5a rvn            — uuid::Uuid (Copy-preserving)
Phase 1.5b full types     — String, Vec<u8>, Instant, Duration (breaks Copy)
Phase 1.6 acquire         — bounded poll-loop skeleton (V2/V3/V6)
Phase 1.7 C1              — VerifiedMemStorage PROVEN (not axiomatized)
Phase 1.7 C2              — VerifiedDynamoDbStorage external_body axiom
Phase 1.9 emit-lean       — ~270 KB of Lean artifacts committed
Phase 2 scaffold          — VerusContracts + SimRelV2 + 5 sorries
Phase 2 release           — release_refines discharged  (5→4 sorries)
Phase 2 acquire           — acquire_refines discharged  (4→3 sorries)
Phase 2 heartbeat         — heartbeat_refines discharged (3→2 sorries) ← E1 surfaced
Phase 2 top               — top theorem + safety transfer (2→0 sorries)
```

Total: 18 Verus VCs verified, 0 errors; 0 sorries in `DdbLockBridge`;
`msg_writes_serialized` transfers end-to-end to the Rust implementation.

## File pointers (for paper citations)

- Protocol source: `crates/ddb-lock-core/src/protocol/{acquire,heartbeat,release}.rs`
- E1 site: `crates/ddb-lock-core/src/protocol/heartbeat.rs:27` with comment at lines 22-26
- Verus verify crate: `crates/ddb-lock-core-verify/src/` (storage, protocol/, mem_impl, dynamodb_impl, rvn, clock, real_types)
- Lean refinement: `lean-bridge/DdbLockBridge/{VerusContracts,SimRel,Refinement}.lean`
- Generated Lean: `lean-bridge/generated/{GeneratedBridge,GeneratedStandalone,GeneratedVCs,GeneratedLeslieBridge}.lean`
- Bridge plan: `docs/bridge-plan.md` (especially §5 tiers, §6 refinement outline, §12 D3 Phase 2/3 status)
- Previous research: `docs/verus-phase-1.5b-plan.md` (Verus idioms for non-Copy types)
