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

axiom acquire_contract
    (pre post : RustState)
    (owner : OwnerName)
    (now : Instant)
    (opts : AcquireOptions)
    (r : AcquireResult) :
    -- Ensures, lines 96-116 of acquire.rs:
    --   * Err case: storage unchanged.
    --   * Ok case: storage contains item.stored.key mapped to item.stored;
    --              item.stored fields match opts + owner + now + fresh_rvn;
    --              item.stored.is_released = false.
    --   * Ok case: RVN freshness (!old(gen).used.contains(rvn) ∧ used.contains(rvn)).
    --   * All cases: old(gen).used ⊆ gen.used.
    --   * Frame clause (added 2026-04-19, stretch goal 4 per §12 D3):
    --     non-target keys unchanged. Derived from the trait
    --     `put_if_absent` / `update_if` `Ok` ensures in
    --     `ddb-lock-core-verify/src/storage.rs:168-171` and `:190-193`
    --     (the `forall |k| ... k == item.key ∨ (old.dom(k) ∧ self[k] = old[k])`
    --     clauses). The Err branches either leave storage unchanged
    --     (trait `Err(_) => post = pre`) or never fire (put_if_absent's
    --     `ConditionalCheckFailed` keeps storage equal per the trait);
    --     in the `AcquireError::NotAvailable` case of `acquire.rs:151`,
    --     no storage mutation happens. So in every branch, non-target
    --     keys are preserved.
    (match r with
      | .err =>
          post.items = pre.items ∧
          (∀ k, post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k)
      | .ok item =>
          post.items.dom item.stored.key ∧
          post.items item.stored.key = some item.stored ∧
          item.stored.key = opts.key ∧
          item.stored.owner = owner ∧
          item.stored.isReleased = false ∧
          item.acquiredAt = now ∧
          ¬ pre.usedRvns item.stored.rvn ∧
          post.usedRvns item.stored.rvn ∧
          -- Pre-state CAS witness (added 2026-04-19, stretch goal 4 per §12 D3):
          -- `acquire` succeeds only if the pre-state at the target key is
          -- either absent (Case 1 via `put_if_absent`) or soft-released
          -- (Case 2 via `update_if` after the Rust-level `is_released`
          -- runtime check). Derived from `acquire.rs:121,136` (the
          -- `Ok(None)` and `Ok(Some(existing)) if existing.is_released`
          -- match arms) plus the trait's `put_if_absent` Ok ensures
          -- `!old(self).dom().contains(item.key)` (storage.rs:165) and
          -- `update_if` Ok ensures `old(self).dom().contains(new.key)`
          -- (storage.rs:185). The `Ok(Some(_))` active-lock arm (acquire.rs:151)
          -- returns `Err`, so it cannot reach this branch.
          (pre.items item.stored.key = none ∨
           ∃ sl, pre.items item.stored.key = some sl ∧ sl.isReleased = true) ∧
          -- Per-key ghost lease-token stamp & counter bump (multi-key lift
          -- 2026-04-19; Phase 3 D soundness fix; see `docs/bridge-plan.md`
          -- §12 D3). Mirror of the `acquire_nonblock` Ok-branch ensures in
          -- `ddb-lock-core-verify/src/protocol/acquire.rs`:
          --   item.stored.lease_token@ == old(storage).ghost_next_lease_token_at(opts.key)
          --   storage.ghost_next_lease_token_at(opts.key) == old + 1
          --   ∀ k ≠ opts.key, storage.ghost_next_lease_token_at(k) == old
          item.stored.leaseToken = pre.nextLeaseTokenAt opts.key ∧
          post.nextLeaseTokenAt opts.key = pre.nextLeaseTokenAt opts.key + 1 ∧
          (∀ k, k ≠ opts.key → post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k)) ∧
    -- Frame clause: non-target keys preserved. For `.err` this is
    -- implied by `post.items = pre.items` above; we restate it so the
    -- refinement proof has a uniform handle on frame regardless of result.
    (∀ k, k ≠ opts.key → post.items k = pre.items k) ∧
    (∀ x, pre.usedRvns x → post.usedRvns x)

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

/-- The `lock` parameter is `&mut LockItem`; we model it as a transition
    over the lock value itself (`preLock → postLock`).

    Frame clause and pre-state CAS witness (added 2026-04-19 alongside
    `heartbeat_refines`' discharge — stretch goal 4 per §12 D3, mirroring
    the analogous strengthenings on `acquire_contract` and
    `release_contract`): derivable from the trait `update_if` Ok ensures
    in `ddb-lock-core-verify/src/storage.rs:185-193` (pre-state row owner
    + rvn equal to the expected witnesses; non-target keys unchanged).
    Heartbeat's body only calls `update_if` on success (the E1 / B3
    fast-paths short-circuit without touching storage), and the `Err`
    branch either comes from an `update_if` `ConditionalCheckFailed`
    (storage unchanged per trait) or a transient `Storage` error (likewise
    unchanged in the trait's `Err(_)` ensures). So in every branch,
    non-target keys are preserved; we restate the frame clause here so
    the refinement proof has a uniform handle. -/
axiom heartbeat_contract
    (preStorage postStorage : RustState)
    (preLock postLock : LockItem)
    (now : Instant)
    (optsNewData : Option (Option (List Nat)))  -- `Option<Option<Vec<u8>>>`, opaque
    (r : HeartbeatResult) :
    -- Source: heartbeat.rs:49-87.
    (match r with
      | .err =>
          postStorage.items = preStorage.items ∧
          (∀ k, postStorage.nextLeaseTokenAt k = preStorage.nextLeaseTokenAt k) ∧
          postLock = preLock
      | .leaseExpired =>
          preLock.isExpiredSpec now ∧
          postStorage.items = preStorage.items ∧
          (∀ k, postStorage.nextLeaseTokenAt k = preStorage.nextLeaseTokenAt k) ∧
          postLock = preLock
      | .ok =>
          -- V4: ownership preserved, RVN rotated, lease timestamp refreshed.
          (postLock.stored).key = (preLock.stored).key ∧
          (postLock.stored).owner = (preLock.stored).owner ∧
          (postLock.stored).isReleased = (preLock.stored).isReleased ∧
          -- Caller's pre-state isReleased = false (added 2026-04-19):
          -- derivable from heartbeat.rs:93-96's E1 short-circuit — the
          -- `.ok` branch only fires after `if lock.stored.is_released`
          -- returned Err. This is a function-body fact, not a trait fact,
          -- so it's a legitimate ensures-strengthening (Verus would
          -- infer it directly from the body).
          (preLock.stored).isReleased = false ∧
          postLock.acquiredAt = now ∧
          -- RVN freshness.
          ¬ preStorage.usedRvns (postLock.stored).rvn ∧
          postStorage.usedRvns (postLock.stored).rvn ∧
          -- Pre-storage witnessed the old row.
          preStorage.items.dom (preLock.stored).key ∧
          -- Pre-state CAS witness (added 2026-04-19): the `update_if`
          -- Ok ensures gives us the entry's rvn + owner at the pre-state.
          -- Source: `ddb-lock-core-verify/src/storage.rs:185-189` via
          -- `heartbeat.rs:112` call site. Load-bearing for the Leslie
          -- sub-trace's `processHeartbeat` / `recvHeartbeatResp` gates.
          --
          -- Phase 3 D (2026-04-19): the CAS witness is strengthened to
          -- also expose the pre-state row's `leaseToken`. This is the
          -- Verus-side protocol-level precondition: when the domain
          -- contains the key and rvn+owner match, the stored row's
          -- lease_token stamp equals `preLock.stored.leaseToken` — see
          -- `heartbeat.rs`'s `requires` clause. Load-bearing for the
          -- Lean proof that SimRelV2's `token_eq` / `nextToken_coherence`
          -- transfer across a heartbeat rotation without a bridge axiom.
          --
          -- E1 fix (2026-04-19 later session): the CAS witness also
          -- includes `sl.isReleased = false`. Heartbeat is now wired to
          -- `update_if(..., expect_is_released=false, ...)` in the Rust
          -- protocol layer; the trait's strengthened ensures guarantee
          -- `old(self).ghost_items()[new.key].is_released == false` on
          -- `Ok(())`. This eliminates the refinement-layer invariant
          -- `heartbeat_bridge_inv_residual` conjunct (2) (storage
          -- `isReleased` alignment) — it's now a theorem-from-contract.
          (∃ sl, preStorage.items (preLock.stored).key = some sl ∧
                 sl.owner = (preLock.stored).owner ∧
                 sl.rvn = (preLock.stored).rvn ∧
                 sl.isReleased = false ∧
                 sl.leaseToken = (preLock.stored).leaseToken) ∧
          -- Post-storage contains the new stored value at the same key.
          postStorage.items.dom (postLock.stored).key ∧
          postStorage.items (postLock.stored).key = some (postLock.stored) ∧
          -- Ghost lease-token preservation (Phase 3 D + multi-key lift):
          -- heartbeat rotates RVN but preserves the lease_token stamp
          -- AND every key's `nextLeaseTokenAt` counter. Mirror of the
          -- `heartbeat` Ok-branch ensures in
          -- `ddb-lock-core-verify/src/protocol/heartbeat.rs`:
          --   lock.stored.lease_token == old(lock).stored.lease_token
          --   ∀ k, storage.ghost_next_lease_token_at(k)
          --       == old(storage).ghost_next_lease_token_at(k)
          (postLock.stored).leaseToken = (preLock.stored).leaseToken ∧
          (∀ k, postStorage.nextLeaseTokenAt k = preStorage.nextLeaseTokenAt k)) ∧
    -- Frame clause (added 2026-04-19): non-target keys unchanged.
    (∀ k, k ≠ (preLock.stored).key → postStorage.items k = preStorage.items k) ∧
    (∀ x, preStorage.usedRvns x → postStorage.usedRvns x)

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

axiom release_contract
    (pre post : RustState)
    (lock : LockItem)
    (opts : ReleaseOptions)
    (r : ReleaseResult) :
    -- Source: release.rs:41-70 (point-specific ensures) plus the
    -- *frame clause* that falls out of `delete_if` / `update_if`
    -- (storage.rs:190-193 for update_if, 210-213 for delete_if): keys
    -- other than `lock.stored.key` are preserved verbatim. This is
    -- implicit in the Rust `release` body (no other keys are touched)
    -- and explicit in the trait ensures; we restate it here as a
    -- top-level conjunct so the refinement proof does not need to
    -- re-unfold the Verus trait semantics.
    (match r with
      | .err => post.items = pre.items
      | .ok false =>
          -- best-effort soft-failure: storage unchanged.
          opts.bestEffort = true ∧ post.items = pre.items
      | .ok true =>
          -- Pre-state CAS witness: `release` succeeds only through a
          -- `delete_if` or `update_if` whose `Ok` ensures include:
          -- `pre.items.dom(lock.stored.key) ∧
          --  pre.items[lock.stored.key].rvn = lock.stored.rvn ∧
          --  pre.items[lock.stored.key].owner = lock.stored.owner`
          -- (storage.rs:185-189 for update_if, 206-209 for delete_if).
          -- This is not an explicit release.rs ensures clause but is a
          -- load-bearing consequence of the trait CAS semantics; we
          -- restate it here so the refinement proof does not need to
          -- re-derive it. Note: `isReleased` is NOT checked by the CAS,
          -- so the pre-state entry may already be soft-released.
          (∃ sl, pre.items (lock.stored).key = some sl ∧
                 sl.owner = (lock.stored).owner ∧
                 sl.rvn = (lock.stored).rvn) ∧
          (if opts.deleteOnRelease = true then
            -- V5 hard-delete: key removed.
            ¬ post.items.dom (lock.stored).key
          else
            -- V5 soft-release: row marked `is_released=true`, owner+rvn preserved.
            post.items.dom (lock.stored).key ∧
            (∃ sl, post.items (lock.stored).key = some sl ∧
                   sl.isReleased = true ∧
                   sl.owner = (lock.stored).owner ∧
                   sl.rvn = (lock.stored).rvn))) ∧
    -- Frame clause: non-target keys unchanged.
    (∀ k, k ≠ (lock.stored).key → post.items k = pre.items k) ∧
    -- Per-key ghost counter preservation (Phase 3 D + multi-key lift):
    -- release never bumps the lease-token counter at any key (delete_if
    -- and soft-release update_if both preserve it per the trait ensures).
    (∀ k, post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k)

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
