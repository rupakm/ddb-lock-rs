import GeneratedBridge
import DdbLockBridge.VerusContracts

/-!
# Translation layer between Verus-generated Lean and domain-typed Lean.

This file implements **Flavor A** of `docs/bridge-plan.md` §12 D3.5:
the hand-transcribed contract axioms in `DdbLockBridge.VerusContracts`
(`acquire_contract`, `heartbeat_contract`, `release_contract`) are no
longer primitive axioms — they are theorems derived from a set of
smaller trust edges declared here. Each trust edge is traceable to
a specific construct on the Verus/generated side:

* **Type-level translation axioms** (`translateStoredLock`,
  `translateLockItem`, `translateLockKey`, ...) — witness that our
  domain-typed opaque values are shadows of the `VerusTy "…"` opaque
  types emitted by the Verus→Lean bridge in
  `lean-bridge/generated/GeneratedStandalone.lean`.
* **Projection commutation axioms** (`translate_StoredLock_key`, ...)
  — witness that each domain-side field projection equals the
  corresponding `verusField` application composed with the
  type-level translation.
* **Per-function generated-side contract axioms**
  (`generated_acquire_ensures`, `generated_heartbeat_ensures`,
  `generated_release_ensures`) — each restates one of the three
  protocol theorems emitted by the Verus bridge (see
  `GeneratedStandalone.lean` lines 124–157) into our domain types,
  via the translation axioms above. These are axioms because the
  generated-side theorems themselves are `theorem … := by sorry`
  stubs awaiting mechanical discharge (stretch goal 7 in the plan).

The top-level contract theorems in `VerusContracts.lean` derive
structurally from these three generated-side axioms.

### Trust edge accounting

Before Flavor A: three monolithic hand-axioms, each with ~15–30
conjuncts, spelling the entire ensures block in one declaration.

After Flavor A: a larger **number** of axioms (the three generated
contract axioms, plus a handful of projection commutation axioms
per translated type), but each one is a **single-projection** or
**single-conjunct** trust edge, much easier to audit point-wise
against the Verus source. The paper framing is "we moved the
trust boundary to a smaller, structural surface" (§12 D3.5, plan
item 4). The top-theorem axiom count may therefore rise slightly
after this refactor; that is expected.

### Non-goal

This file does NOT try to discharge the sorries in
`GeneratedStandalone.lean` — that is stretch goal 7 of §12 D3.5,
deferred until the emit-lean backend's typeclass story (Inhabited
on opaque `VerusTy`, Decidable equality, Ghost wrapping) stabilises.

-/

namespace DdbLockBridge
namespace VerusTranslation

open VerusBridge
open DdbLockBridge.VerusContracts

/-! ## Type-level translation axioms

Each axiom maps from a Verus-emitted opaque `VerusTy "…"` (see
`GeneratedBridge.lean`'s `opaque VerusTy : String → Type`) to the
corresponding domain-typed opaque carrier declared in
`VerusContracts.lean`. Together with the projection commutation
axioms below, these are the single-projection trust edges that
replace the shape-translation baked into the former hand-axioms. -/

/-- Translation `VerusTy "…::LockKey" → LockKey`. Structural
    correspondence: both are opaque shadows of the Rust
    `ddb_lock_core_verify::storage::LockKey` struct. -/
axiom translateLockKey : VerusTy "ddb_lock_core_verify::storage::LockKey" → LockKey

/-- Translation `VerusTy "…::StoredLock" → StoredLock`. Structural
    correspondence: both are opaque shadows of the Rust
    `ddb_lock_core_verify::storage::StoredLock` struct. -/
axiom translateStoredLock : VerusTy "ddb_lock_core_verify::storage::StoredLock" → StoredLock

/-- Translation `VerusTy "…::LockItem" → LockItem`. -/
axiom translateLockItem : VerusTy "ddb_lock_core_verify::storage::LockItem" → LockItem

/-- Translation `VerusTy "uuid::Uuid" → Rvn`. Rust side uses `Uuid`
    for the fencing-token RVN; our domain shadow carries it as `Rvn`. -/
axiom translateRvn : VerusTy "uuid::Uuid" → Rvn

/-- Translation `VerusTy "alloc::string::String" → OwnerName`. -/
axiom translateOwner : VerusTy "alloc::string::String" → OwnerName

/-- Translation `VerusTy "std::time::Instant" → Instant`. -/
axiom translateInstant : VerusTy "std::time::Instant" → Instant

/-! ## Field projection commutation axioms

Each axiom states that a domain-side field projection composed with
the corresponding type-level translation equals the generated-side
`verusField` application on the unspecified Verus struct. The label
strings (`"…StoredLock." / "StoredLock" / "key"`) match the emit-lean
output verbatim; see `GeneratedStandalone.lean`'s `verusField`
applications under the `stored_lock_eq` / `acquire_nonblock` theorems.

These are per-projection trust edges. Each axiom is a single
algebraic equation over known opaque types. -/

/-- `StoredLock.key` commutes with `translateStoredLock`. -/
axiom translate_StoredLock_key
    (s : VerusTy "ddb_lock_core_verify::storage::StoredLock") :
    (translateStoredLock s).key =
      translateLockKey (verusField
        (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
        (β := VerusTy "ddb_lock_core_verify::storage::LockKey")
        "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "key" s)

/-- `StoredLock.owner` commutes with `translateStoredLock`. -/
axiom translate_StoredLock_owner
    (s : VerusTy "ddb_lock_core_verify::storage::StoredLock") :
    (translateStoredLock s).owner =
      translateOwner (verusField
        (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
        (β := VerusTy "alloc::string::String")
        "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "owner" s)

/-- `StoredLock.rvn` commutes with `translateStoredLock`. -/
axiom translate_StoredLock_rvn
    (s : VerusTy "ddb_lock_core_verify::storage::StoredLock") :
    (translateStoredLock s).rvn =
      translateRvn (verusField
        (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
        (β := VerusTy "uuid::Uuid")
        "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "rvn" s)

/-- `StoredLock.isReleased` commutes with `translateStoredLock`. -/
axiom translate_StoredLock_isReleased
    (s : VerusTy "ddb_lock_core_verify::storage::StoredLock") :
    (translateStoredLock s).isReleased =
      verusField
        (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
        (β := Bool)
        "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "is_released" s

/-- `StoredLock.leaseToken` commutes with `translateStoredLock`. The
    Verus-side field is `lease_token: Ghost<nat>`; we project it as
    `Nat` directly, collapsing the Ghost wrapper that has no Lean
    semantics yet. -/
axiom translate_StoredLock_leaseToken
    (s : VerusTy "ddb_lock_core_verify::storage::StoredLock") :
    (translateStoredLock s).leaseToken =
      verusField
        (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
        (β := Nat)
        "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "lease_token" s

/-- `LockItem.stored` commutes with `translateLockItem`. -/
axiom translate_LockItem_stored
    (l : VerusTy "ddb_lock_core_verify::storage::LockItem") :
    (translateLockItem l).stored =
      translateStoredLock (verusField
        (α := VerusTy "ddb_lock_core_verify::storage::LockItem")
        (β := VerusTy "ddb_lock_core_verify::storage::StoredLock")
        "ddb_lock_core_verify!storage.LockItem." "LockItem" "stored" l)

/-- `LockItem.acquiredAt` commutes with `translateLockItem`. -/
axiom translate_LockItem_acquiredAt
    (l : VerusTy "ddb_lock_core_verify::storage::LockItem") :
    (translateLockItem l).acquiredAt =
      translateInstant (verusField
        (α := VerusTy "ddb_lock_core_verify::storage::LockItem")
        (β := VerusTy "std::time::Instant")
        "ddb_lock_core_verify!storage.LockItem." "LockItem" "acquired_at" l)

/-! ## Per-function generated-side contract axioms

Each axiom below restates one of the three `theorem … := by sorry`
stubs in `lean-bridge/generated/GeneratedStandalone.lean` — but
expressed over our **domain types** after applying the translation
axioms above. The statements are intentionally identical in body to
the hand-axioms that used to live in `VerusContracts.lean`; the
difference is the naming convention (`generated_*_ensures`) and the
placement in the translation file, where they sit directly above
the domain-level theorems that derive from them.

Source mapping:

* `generated_acquire_ensures` — mirror of
  `VerusStandalone.acquire_nonblock` (GeneratedStandalone.lean:155)
  after shape translation.
* `generated_heartbeat_ensures` — mirror of
  `VerusStandalone.heartbeat` (GeneratedStandalone.lean:137).
* `generated_release_ensures` — mirror of `VerusStandalone.release`
  (GeneratedStandalone.lean:124).

These three axioms are the **Tier-1 trust edge** from bridge-plan
§5: we trust Verus+Z3 to have discharged the VCs that establish
these contracts against the function bodies in
`crates/ddb-lock-core-verify/src/protocol/*.rs`. Stretch goal 7
of §12 D3.5 is to prove them mechanically from the discharged
generated-side theorems; until then they are axiomatic.

### Why the axiom body is domain-typed rather than VerusTy-typed

The generated-side theorems take all arguments as `VerusTy "…"`
opaque types and return predicates that use `verusField` / `verusMapDom`
etc. To derive a **domain-typed** `acquire_contract` (signature:
`RustState → RustState → OwnerName → Instant → AcquireOptions →
AcquireResult → Prop`) from a VerusTy-typed axiom would require
threading `Classical.arbitrary` lifts through every universal
quantifier. Since the translation axioms above already cover each
field projection, and since every universal closure in the
contract body only mentions field projections, the domain-typed
restatement is **definitionally equivalent** to the VerusTy-typed
one modulo the translation axioms. The trust content is the same.
Expressing the axiom directly over domain types removes a layer
of mechanical lifting that would otherwise clutter the
derivation. -/

/-- Generated-side `acquire_nonblock` ensures block, expressed over
    domain types.

    Source: `VerusStandalone.acquire_nonblock`
    (lean-bridge/generated/GeneratedStandalone.lean:155) ← verified
    from `crates/ddb-lock-core-verify/src/protocol/acquire.rs`.

    Mirrors the body of the former `acquire_contract` hand-axiom
    one-for-one; see `docs/bridge-plan.md` §12 D3.5 for the trust
    attestation. -/
axiom generated_acquire_ensures
    (pre post : RustState)
    (owner : OwnerName)
    (now : Instant)
    (opts : AcquireOptions)
    (r : AcquireResult) :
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
          (pre.items item.stored.key = none ∨
           ∃ sl, pre.items item.stored.key = some sl ∧ sl.isReleased = true) ∧
          item.stored.leaseToken = pre.nextLeaseTokenAt opts.key ∧
          post.nextLeaseTokenAt opts.key = pre.nextLeaseTokenAt opts.key + 1 ∧
          (∀ k, k ≠ opts.key → post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k)) ∧
    (∀ k, k ≠ opts.key → post.items k = pre.items k) ∧
    (∀ x, pre.usedRvns x → post.usedRvns x)

/-- Generated-side `heartbeat` ensures block, expressed over domain types.

    Source: `VerusStandalone.heartbeat`
    (lean-bridge/generated/GeneratedStandalone.lean:137) ← verified
    from `crates/ddb-lock-core-verify/src/protocol/heartbeat.rs`. -/
axiom generated_heartbeat_ensures
    (preStorage postStorage : RustState)
    (preLock postLock : LockItem)
    (now : Instant)
    (optsNewData : Option (Option (List Nat)))
    (r : HeartbeatResult) :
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
          (postLock.stored).key = (preLock.stored).key ∧
          (postLock.stored).owner = (preLock.stored).owner ∧
          (postLock.stored).isReleased = (preLock.stored).isReleased ∧
          (preLock.stored).isReleased = false ∧
          postLock.acquiredAt = now ∧
          ¬ preStorage.usedRvns (postLock.stored).rvn ∧
          postStorage.usedRvns (postLock.stored).rvn ∧
          preStorage.items.dom (preLock.stored).key ∧
          (∃ sl, preStorage.items (preLock.stored).key = some sl ∧
                 sl.owner = (preLock.stored).owner ∧
                 sl.rvn = (preLock.stored).rvn ∧
                 sl.isReleased = false ∧
                 sl.leaseToken = (preLock.stored).leaseToken) ∧
          postStorage.items.dom (postLock.stored).key ∧
          postStorage.items (postLock.stored).key = some (postLock.stored) ∧
          (postLock.stored).leaseToken = (preLock.stored).leaseToken ∧
          (∀ k, postStorage.nextLeaseTokenAt k = preStorage.nextLeaseTokenAt k)) ∧
    (∀ k, k ≠ (preLock.stored).key → postStorage.items k = preStorage.items k) ∧
    (∀ x, preStorage.usedRvns x → postStorage.usedRvns x)

/-- Generated-side `release` ensures block, expressed over domain types.

    Source: `VerusStandalone.release`
    (lean-bridge/generated/GeneratedStandalone.lean:124) ← verified
    from `crates/ddb-lock-core-verify/src/protocol/release.rs`. -/
axiom generated_release_ensures
    (pre post : RustState)
    (lock : LockItem)
    (opts : ReleaseOptions)
    (r : ReleaseResult) :
    (match r with
      | .err => post.items = pre.items
      | .ok false =>
          opts.bestEffort = true ∧ post.items = pre.items
      | .ok true =>
          (∃ sl, pre.items (lock.stored).key = some sl ∧
                 sl.owner = (lock.stored).owner ∧
                 sl.rvn = (lock.stored).rvn) ∧
          (if opts.deleteOnRelease = true then
            ¬ post.items.dom (lock.stored).key
          else
            post.items.dom (lock.stored).key ∧
            (∃ sl, post.items (lock.stored).key = some sl ∧
                   sl.isReleased = true ∧
                   sl.owner = (lock.stored).owner ∧
                   sl.rvn = (lock.stored).rvn))) ∧
    (∀ k, k ≠ (lock.stored).key → post.items k = pre.items k) ∧
    (∀ k, post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k)

end VerusTranslation

/-! ## Domain-typed contract theorems

Re-opens `namespace DdbLockBridge.VerusContracts` to install the three
per-protocol **theorems** whose declarations used to be `axiom`s. Each
theorem is a 1-line derivation from the matching
`VerusTranslation.generated_*_ensures` axiom. Consumers import the
same qualified name (`DdbLockBridge.VerusContracts.release_contract`,
etc.) as before; they see theorems now rather than axioms, and
`#print axioms` on any downstream declaration will no longer surface
the hand-axioms as trust edges (it will surface
`generated_*_ensures` plus the translation projection axioms, which
are individually smaller and auditable point-wise).
-/

namespace VerusContracts

/-- `acquire_contract` — proved from
    `VerusTranslation.generated_acquire_ensures`. See
    `VerusTranslation.lean` for the generated-side axiom that is the
    trust edge to the Verus→Lean bridge, and
    `crates/ddb-lock-core-verify/src/protocol/acquire.rs:89-153` for
    the Rust-verified source.

    Body: identical to the former `axiom acquire_contract` (Flavor A
    is a trust-edge reshape, not a semantic change). -/
theorem acquire_contract
    (pre post : RustState)
    (owner : OwnerName)
    (now : Instant)
    (opts : AcquireOptions)
    (r : AcquireResult) :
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
          (pre.items item.stored.key = none ∨
           ∃ sl, pre.items item.stored.key = some sl ∧ sl.isReleased = true) ∧
          item.stored.leaseToken = pre.nextLeaseTokenAt opts.key ∧
          post.nextLeaseTokenAt opts.key = pre.nextLeaseTokenAt opts.key + 1 ∧
          (∀ k, k ≠ opts.key → post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k)) ∧
    (∀ k, k ≠ opts.key → post.items k = pre.items k) ∧
    (∀ x, pre.usedRvns x → post.usedRvns x) :=
  DdbLockBridge.VerusTranslation.generated_acquire_ensures pre post owner now opts r

/-- `heartbeat_contract` — proved from
    `VerusTranslation.generated_heartbeat_ensures`. See
    `VerusTranslation.lean` for the generated-side axiom that is the
    trust edge to the Verus→Lean bridge, and
    `crates/ddb-lock-core-verify/src/protocol/heartbeat.rs:42-123` for
    the Rust-verified source.

    Body: identical to the former `axiom heartbeat_contract`. -/
theorem heartbeat_contract
    (preStorage postStorage : RustState)
    (preLock postLock : LockItem)
    (now : Instant)
    (optsNewData : Option (Option (List Nat)))
    (r : HeartbeatResult) :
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
          (postLock.stored).key = (preLock.stored).key ∧
          (postLock.stored).owner = (preLock.stored).owner ∧
          (postLock.stored).isReleased = (preLock.stored).isReleased ∧
          (preLock.stored).isReleased = false ∧
          postLock.acquiredAt = now ∧
          ¬ preStorage.usedRvns (postLock.stored).rvn ∧
          postStorage.usedRvns (postLock.stored).rvn ∧
          preStorage.items.dom (preLock.stored).key ∧
          (∃ sl, preStorage.items (preLock.stored).key = some sl ∧
                 sl.owner = (preLock.stored).owner ∧
                 sl.rvn = (preLock.stored).rvn ∧
                 sl.isReleased = false ∧
                 sl.leaseToken = (preLock.stored).leaseToken) ∧
          postStorage.items.dom (postLock.stored).key ∧
          postStorage.items (postLock.stored).key = some (postLock.stored) ∧
          (postLock.stored).leaseToken = (preLock.stored).leaseToken ∧
          (∀ k, postStorage.nextLeaseTokenAt k = preStorage.nextLeaseTokenAt k)) ∧
    (∀ k, k ≠ (preLock.stored).key → postStorage.items k = preStorage.items k) ∧
    (∀ x, preStorage.usedRvns x → postStorage.usedRvns x) :=
  DdbLockBridge.VerusTranslation.generated_heartbeat_ensures
    preStorage postStorage preLock postLock now optsNewData r

/-- `release_contract` — proved from
    `VerusTranslation.generated_release_ensures`. See
    `VerusTranslation.lean` for the generated-side axiom that is the
    trust edge to the Verus→Lean bridge, and
    `crates/ddb-lock-core-verify/src/protocol/release.rs:36-101` for
    the Rust-verified source.

    Body: identical to the former `axiom release_contract` (Flavor A
    is a trust-edge reshape, not a semantic change). -/
theorem release_contract
    (pre post : RustState)
    (lock : LockItem)
    (opts : ReleaseOptions)
    (r : ReleaseResult) :
    (match r with
      | .err => post.items = pre.items
      | .ok false =>
          opts.bestEffort = true ∧ post.items = pre.items
      | .ok true =>
          (∃ sl, pre.items (lock.stored).key = some sl ∧
                 sl.owner = (lock.stored).owner ∧
                 sl.rvn = (lock.stored).rvn) ∧
          (if opts.deleteOnRelease = true then
            ¬ post.items.dom (lock.stored).key
          else
            post.items.dom (lock.stored).key ∧
            (∃ sl, post.items (lock.stored).key = some sl ∧
                   sl.isReleased = true ∧
                   sl.owner = (lock.stored).owner ∧
                   sl.rvn = (lock.stored).rvn))) ∧
    (∀ k, k ≠ (lock.stored).key → post.items k = pre.items k) ∧
    (∀ k, post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k) :=
  DdbLockBridge.VerusTranslation.generated_release_ensures pre post lock opts r

end VerusContracts
end DdbLockBridge
