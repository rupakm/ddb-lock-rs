/-!
# Verus protocol contracts, axiomatized for the refinement proof.

This file restates the `ensures` clauses of the three Verus-verified
protocol functions — `acquire_nonblock`, `heartbeat`, `release` — as Lean
axioms. The axioms are the Tier-1 trust edge from `docs/bridge-plan.md`
§5: we trust Verus + Z3 to have discharged the VCs that establish these
contracts against the function bodies in
`crates/ddb-lock-core-verify/src/protocol/*.rs`.

Each axiom cites the source function it restates and the matching
`ensures` clause lines. Phase 3 (§12 D2 downstream work) may later
replace these axioms with the `theorem ... := by sorry` stubs in
`lean-bridge/generated/GeneratedStandalone.lean` once those sorries are
discharged. Until then, these three are trusted.

### Abstract domain

We model the Rust storage state as a finite map `LockKey → Option StoredLock`
(matching `VerifiedLockStorage::ghost_items()` from the verify crate,
which Verus materializes as a `Map<LockKey, StoredLock>`). Keys and values
are opaque: the refinement proof never looks inside them, only at
domain / lookup / field-level projections that the contract axioms
mention. Same treatment for RVNs and owner names.
-/

namespace DdbLockBridge
namespace VerusContracts

/-! ## Opaque Rust-side value types

Shadows of the types in `crates/ddb-lock-core-verify/src/storage.rs`
declared inside `verus! { }`. They stay opaque at the Lean level — the
refinement proof treats them as abstract data. We record a
nonemptiness axiom for each (witness existence) so we can quantify.
-/

/-- Shadow of `ddb_lock_core_verify::storage::LockKey`. -/
axiom LockKey : Type
/-- Shadow of `ddb_lock_core_verify::storage::StoredLock`. -/
axiom StoredLock : Type
/-- Shadow of `ddb_lock_core_verify::storage::LockItem`. -/
axiom LockItem : Type
/-- Shadow of `uuid::Uuid`, used as the fencing-token `rvn`. -/
axiom Rvn : Type
/-- Shadow of `String` used for `owner` in the verify crate. -/
axiom OwnerName : Type
/-- Shadow of `std::time::Instant`. -/
axiom Instant : Type

axiom LockKey.nonempty : Nonempty LockKey
axiom StoredLock.nonempty : Nonempty StoredLock
axiom LockItem.nonempty : Nonempty LockItem
axiom Rvn.nonempty : Nonempty Rvn
axiom OwnerName.nonempty : Nonempty OwnerName
axiom Instant.nonempty : Nonempty Instant

attribute [instance] LockKey.nonempty StoredLock.nonempty LockItem.nonempty
                     Rvn.nonempty OwnerName.nonempty Instant.nonempty

/-! ## Field projections on `StoredLock` / `LockItem`

Match the struct fields used by the Verus `ensures` clauses in
`crates/ddb-lock-core-verify/src/storage.rs` (StoredLock: lines 64–72;
LockItem: 114–118) and the protocol files.
-/

axiom StoredLock.key : StoredLock → LockKey
axiom StoredLock.owner : StoredLock → OwnerName
axiom StoredLock.rvn : StoredLock → Rvn
axiom StoredLock.isReleased : StoredLock → Bool

/-- Ghost lease-token stamp written by `acquire_nonblock` /
    `heartbeat` at the Verus layer (see
    `ddb-lock-core-verify/src/storage.rs`'s `StoredLock.lease_token:
    Ghost<nat>`). Acquire stamps a new row with the pre-acquire value of
    `RustState.nextLeaseToken`; heartbeat preserves the pre-lock row's
    stamp under RVN rotation. This is the field projection that lets
    `SimRelV2` bind its token/next-token coherence fields to a concrete
    nat rather than a trusted `rvnToNat` axiom. -/
axiom StoredLock.leaseToken : StoredLock → Nat

axiom LockItem.stored : LockItem → StoredLock
axiom LockItem.acquiredAt : LockItem → Instant

/-- Spec-level expiration predicate. Corresponds to
    `LockItem::is_expired_spec` in `storage.rs:137`. -/
axiom LockItem.isExpiredSpec : LockItem → Instant → Prop

/-! ## Abstract storage map

The Verus trait method `ghost_items()` returns a `Map<LockKey, StoredLock>`.
In Lean we use the pointwise-`Option` model that matches `verusMapDom` /
`verusMapIndex` from `lean-bridge/generated/GeneratedBridge.lean`: the
domain predicate is `(m k).isSome`, lookup is `m k` (`some x` ⇒ present).
-/

abbrev StorageMap := LockKey → Option StoredLock

def StorageMap.dom (m : StorageMap) (k : LockKey) : Prop := (m k).isSome = true

/-! ## Rust-state snapshot

The refinement relation (`SimRel_v2`) lives over the paired Rust/Leslie
state. On the Rust side, we track:
  * storage contents (`items`),
  * the generator of fresh RVNs (`usedRvns`),
  * the identity of the principal whose call is currently in flight
    (§6: "RustState is enriched with 'which principal is currently
    making a call' as a ghost parameter").
-/

structure RustState where
  items : StorageMap
  usedRvns : Rvn → Prop
  -- Ghost: principal (caller) identity threaded through per-call reasoning.
  -- Kept as `Nat` for now (principal indices in MsgLeaseLock are `Fin n`;
  -- the conversion happens in `SimRel.lean`).
  currentPrincipal : Nat
  -- Per-key ghost lease-token counter. Mirror of the Verus trait spec fn
  -- `VerifiedLockStorage::ghost_next_lease_token_at(k: LockKey) -> nat`
  -- (`ddb-lock-core-verify/src/storage.rs`). Every successful
  -- `acquire_nonblock` / takeover `update_if` on key `k` bumps the
  -- counter at `k` by one and stamps the new row with the pre-bump
  -- value; non-target keys' counters are preserved. Heartbeat /
  -- soft-release / delete leave every key's counter unchanged.
  --
  -- This per-key shape (added 2026-04-19 in the multi-key lift)
  -- replaces the earlier global `nextLeaseToken : Nat`. It lets the
  -- simulation relation be parameterised by a `k : LockKey`, with
  -- `SimRelV2 hn k r m` binding `r.nextLeaseTokenAt k` to the
  -- per-key Leslie state's `m.nextToken`.
  nextLeaseTokenAt : LockKey → Nat

/-! ## `acquire_nonblock` contract

Mirror of
`crates/ddb-lock-core-verify/src/protocol/acquire.rs::acquire_nonblock`,
lines 89–153 (ensures 95–116). One-shot attempt: on `Ok(item)` the
storage grows with a fresh entry at `item.stored.key`; on `Err(_)`
storage is unchanged. `usedRvns` monotone in all cases; fresh RVN on
`Ok` path.

`AcquireResult` is either `Ok` carrying a `LockItem` or `Err` (we don't
need to distinguish the error variants — `NotAvailable`, `Timeout`,
`Storage _` — here; the refinement proof pattern-matches on `Ok` vs
`Err` only).
-/

inductive AcquireResult
  | ok (item : LockItem)
  | err

/-- Axiom form of the `ensures` block for `acquire_nonblock`.
    Source: `crates/ddb-lock-core-verify/src/protocol/acquire.rs:89-116`.

    Parameters:
      * `pre`  : Rust state before the call,
      * `post` : Rust state after the call,
      * `owner`: the owner making the call (matches the `&String owner` param),
      * `now`  : the `Instant` passed to the call,
      * `opts` : the acquire options (treated opaquely; we pull `opts.key`
                 out via `opts.key`),
      * `r`    : the return value.

    The axiom asserts: these two states together with the returned
    result satisfy every `ensures` clause the verified function carries. -/
axiom AcquireOptions : Type
axiom AcquireOptions.key : AcquireOptions → LockKey
axiom AcquireOptions.leaseDuration : AcquireOptions → Nat  -- opaque stand-in

/-! ### `acquire_contract`

Post step-6-deep (§12 D3.5 + step-6-deep rewire): the universal-form
`acquire_contract` hand-axiom and its `generated_acquire_ensures`
trust-edge axiom are both **deleted**. The contract body now lives
in `VerusTranslation.acquire_contract_via_F5F6` as an existential-
form theorem keyed by F5+F6+F7 call inputs, with trust closure
F5+F6+F7 `_call` axiom + per-projection translation axioms + a
small audit-edge inventory.

See `VerusTranslation.lean` for `acquire_contract_via_F5F6`. The
F7 `_call` axiom mirrors `VerusStandalone.acquire_nonblock` at
`lean-bridge/generated/GeneratedStandalone.lean:548`.

Source mapping (unchanged from the pre-Flavor-A axiom):
`crates/ddb-lock-core-verify/src/protocol/acquire.rs:89-153` (ensures
95-116), including:

* Err case: storage unchanged; per-key counters unchanged.
* Ok case: storage grows with a fresh entry at `item.stored.key`;
  `item.stored` fields match `opts + owner + now + fresh_rvn`;
  `item.stored.is_released = false`; RVN freshness; pre-state CAS
  witness (absent or soft-released); per-key lease-token stamp &
  counter bump (only at `opts.key`).
* All cases: `usedRvns` monotone; frame clause (non-target keys
  unchanged).
-/

/-! ## `heartbeat` contract

Mirror of
`crates/ddb-lock-core-verify/src/protocol/heartbeat.rs::heartbeat`,
lines 42–123 (ensures 49–87). Preserves ownership, rotates RVN,
requires pre-state `items[key].rvn == lock.rvn ∧ items[key].owner == lock.owner`.
-/

inductive HeartbeatResult
  | ok
  | leaseExpired
  | err   -- OwnershipLost | Storage _

/-! ### `heartbeat_contract`

Post step-6-deep: the universal-form `heartbeat_contract` hand-axiom
and its `generated_heartbeat_ensures` trust-edge axiom are both
**deleted**. The contract body now lives in
`VerusTranslation.heartbeat_contract_via_F5F6` as an existential-
form theorem keyed by F5+F6 call inputs (with `h_req_0` threaded
via `lock_hold_h_req_0_type`), with trust closure F5+F6 `_call`
axiom + per-projection translation axioms + 6 audit-edges.

See `VerusTranslation.lean` for `heartbeat_contract_via_F5F6`.

Source mapping (unchanged from the pre-Flavor-A axiom):
`crates/ddb-lock-core-verify/src/protocol/heartbeat.rs:42-123` (ensures
49-87). Ownership preserved, RVN rotated, lease-token stamp preserved,
per-key counters all unchanged.

Notes on the Ok-branch conjuncts (kept in the theorem body for
refinement-proof transparency):

* Pre-state CAS witness: the `update_if` Ok ensures give the pre-state
  entry's `rvn + owner` equal to the caller-held witnesses, AND (E1
  fix, 2026-04-19 later session) `sl.isReleased = false`.
* `preLock.stored.isReleased = false` is a function-body fact
  (derivable from heartbeat.rs:93-96's E1 short-circuit) — a
  legitimate ensures strengthening that Verus infers.
* `sl.leaseToken = (preLock.stored).leaseToken`: the strengthened CAS
  witness that makes SimRelV2's `token_eq` / `nextToken_coherence`
  transfer across a heartbeat rotation without a bridge axiom
  (Phase 3 D landing).
-/

/-! ## `release` contract

Mirror of
`crates/ddb-lock-core-verify/src/protocol/release.rs::release`,
lines 36–101 (ensures 41–70).

`delete_on_release = true` ⇒ on `Ok(true)` the key is removed.
`delete_on_release = false` ⇒ on `Ok(true)` the row is marked `is_released=true`,
  keys + owner + rvn preserved.
-/

inductive ReleaseResult
  | ok (didAct : Bool)  -- Ok(true) / Ok(false)
  | err

axiom ReleaseOptions : Type
axiom ReleaseOptions.deleteOnRelease : ReleaseOptions → Bool
axiom ReleaseOptions.bestEffort : ReleaseOptions → Bool

/-! ### `release_contract`

Post step-6-deep: the universal-form `release_contract` hand-axiom
and its `generated_release_ensures` trust-edge axiom are both
**deleted**. The contract body now lives in
`VerusTranslation.release_contract_via_F5F6` as an existential-
form theorem keyed by F5+F6 call inputs (sharing
`lock_hold_h_req_0_type` with heartbeat), with trust closure F5+F6
`_call` axiom + per-projection translation axioms + 4 audit-edges
+ Bool excluded-middle audit.

See `VerusTranslation.lean` for `release_contract_via_F5F6`.

Source mapping (unchanged from the pre-Flavor-A axiom):
`crates/ddb-lock-core-verify/src/protocol/release.rs:36-101` (ensures
41-70) + the frame clause falling out of `delete_if` / `update_if`
(storage.rs:190-193 / 210-213).
-/

/-! ## Conversion axioms

Rust names (`OwnerName`, `Rvn`) are opaque here; the Leslie abstract
model uses `Fin n` for principals and `Nat` for tokens. The `SimRel_v2`
definition in `DdbLockBridge.SimRel` uses the two conversions below.
They are **trusted**: `ownerToFin` needs an injection between the
(unbounded) owner set and the `Fin n` principal space, and `rvnToNat`
picks a representative `Nat` identity per `Rvn`. In Phase 3, these
conversions should be grounded in a concrete `Uuid → Nat` embedding
plus a registered-principal table. For the refinement skeleton they
remain axioms.

The `n` here is the `Nat` parameter of `MsgLeaseState n` in
`/Users/rupak/Code/tla/leslie/Leslie/Examples/MsgLeaseLock.lean`.
-/

/-- Map an opaque `OwnerName` to a Leslie principal index.
    Depends on an upper bound `n` coming from the Leslie abstract state. -/
axiom ownerToFin : (n : Nat) → OwnerName → Fin (n + 1)
/-- Map an opaque `Rvn` (UUID) to an integer token identity. -/
axiom rvnToNat : Rvn → Nat

/-- `rvnToNat` is injective. Without injectivity, distinct RVNs could
    collapse and the Leslie token-freshness claim would be weaker than
    the Verus RVN-freshness claim. -/
axiom rvnToNat_injective : Function.Injective rvnToNat

end VerusContracts
end DdbLockBridge
