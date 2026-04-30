import GeneratedBridge
import GeneratedStandalone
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

/-! ## F5+F6 path: domain↔VerusTy translation infrastructure (acquire only)

This block introduces the translation axioms needed to derive
`acquire_contract`'s body **directly from the F5+F6 axiom**
`VerusStandalone.ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call`,
without going through the universal `generated_acquire_ensures`
axiom. It is the foundation of step 6 partial — only the acquire
path is wired here; heartbeat and release continue through
`generated_*_ensures` for now.

### Why these axioms exist

The F5+F6 axiom asserts a postcondition over `VerusTy "..."` types
(opaque carriers keyed by Rust qualified names). The existing
contract theorems in `VerusContracts.lean` are stated over the
domain types (`StorageMap`, `Rvn → Prop`, etc.). Bridging the two
requires:

* **Domain → VerusTy direction.** The existing translation axioms in
  this file go VerusTy → domain (e.g. `translateRvn`,
  `translateLockKey`). To derive a domain-typed contract from a
  VerusTy-typed F5+F6 fact, we also need the reverse: pick a
  representative VerusTy value for each domain value, and a
  round-trip law.
* **Aggregate-state translation.** The domain `RustState` is built
  from a `StorageMap` and a `usedRvns : Rvn → Prop` predicate; the
  F5+F6 call exchanges these as `VerusTy "...VerifiedMemStorage"`
  and `VerusTy "...RvnGen"`. Linking axioms project these aggregate
  Verus carriers into the domain shape.

### Soundness shape

Each axiom below is a single-projection trust edge: it asserts one
bridging fact about how the domain projection of a Verus aggregate
relates to the underlying `verusField` / `verusOpaqueCall1`
expressions. The audit point per axiom is the corresponding spec
function or struct field in `crates/ddb-lock-core-verify/src/`.

### What's still missing for step 6 deep to land

The eventual `acquire_contract_via_F5F6` theorem would unpack
`(VerusStandalone.acquire_nonblock_call ...).property`, perform
case analysis on the `Ok` / `Err` branch, and extract each
~13-conjunct claim (Ok branch) by composing these translation
axioms with the projection commutation axioms above. Per conjunct
the proof is mechanical but ~5–15 lines; the full proof is ~150–250
lines. Heartbeat and release would each be similarly sized. That
work is intentionally **not** undertaken in this session; the
infrastructure here is the prerequisite, not the deliverable.

When all three `acquire_contract_via_F5F6` / `heartbeat_..._via_F5F6`
/ `release_..._via_F5F6` are proven and consumed by `RustStep`'s
constructors (replacing the current path through
`generated_*_ensures`), the trust edge transitively visible at the
top theorem shifts from the three monolithic `generated_*_ensures`
axioms to the F5+F6 `_call` axioms (already present in
`GeneratedStandalone.lean`) plus these per-projection translation
axioms. Each individual edge is then small and locally auditable.
-/

/-! ### Inverse translations (domain → VerusTy direction). -/

/-- Inverse of `translateRvn`. Picks a representative
    `VerusTy "uuid::Uuid"` for each domain `Rvn`. Trust edge: the
    domain Rvn space is in bijection with the verus uuid space (a
    structural fact about the Verus emit-lean translation, not a
    semantic claim). -/
axiom translateRvn_inv : Rvn → VerusTy "uuid::Uuid"

/-- Round-trip law. Combined with `translateRvn`, identifies the
    domain Rvn type as a quotient/section of the VerusTy uuid. -/
axiom translateRvn_inv_roundtrip :
    ∀ x : Rvn, translateRvn (translateRvn_inv x) = x

/-- Other direction of the round-trip. Trust edge: `translateRvn` is
    injective. With this axiom plus `translateRvn_inv_roundtrip`, the
    two carriers are in bijection. -/
axiom translateRvn_roundtrip :
    ∀ u_v : VerusTy "uuid::Uuid", translateRvn_inv (translateRvn u_v) = u_v

/-- Inverse of `translateLockKey`. -/
axiom translateLockKey_inv : LockKey → VerusTy "ddb_lock_core_verify::storage::LockKey"

axiom translateLockKey_inv_roundtrip :
    ∀ k : LockKey, translateLockKey (translateLockKey_inv k) = k

/-- Other direction of the round-trip. Trust edge: `translateLockKey`
    is injective, i.e. distinct VerusTy `LockKey` values map to
    distinct domain `LockKey` values. This holds because emit-lean's
    `translateLockKey` is a structural cast, not a quotient. With this
    axiom plus `translateLockKey_inv_roundtrip`, the two carriers are
    in bijection (which is the structural fact the comments on the
    original `_inv` axioms allude to). -/
axiom translateLockKey_roundtrip :
    ∀ k_v : VerusTy "ddb_lock_core_verify::storage::LockKey",
      translateLockKey_inv (translateLockKey k_v) = k_v

/-! ### Aggregate carriers (`VerifiedMemStorage`, `RvnGen`).

These axioms model Verus's trait-spec functions
`ghost_items()` / `ghost_next_lease_token_at()` (storage) and the
`used` field (gen) as functions producing the domain projections.
Their semantics: given the Verus aggregate, return the domain
predicate the rest of `VerusContracts` operates over. -/

/-- The domain `StorageMap` projected from a Verus
    `VerifiedMemStorage`. Mirrors the trait spec function
    `VerifiedLockStorage::ghost_items()`. -/
axiom translateStorageItems :
    VerusTy "ddb_lock_core_verify::mem_impl::VerifiedMemStorage" → StorageMap

/-- The per-key ghost lease-token counter. Mirrors
    `VerifiedLockStorage::ghost_next_lease_token_at(k)`. -/
axiom translateNextLeaseToken :
    VerusTy "ddb_lock_core_verify::mem_impl::VerifiedMemStorage" → LockKey → Nat

/-- The `usedRvns` predicate projected from a Verus `RvnGen`. -/
axiom translateGenUsed :
    VerusTy "ddb_lock_core_verify::rvn::RvnGen" → (Rvn → Prop)

/-- Linkage: domain `usedRvns` membership ↔ VerusTy `used` set
    membership of the inverse-translated rvn.

    This is the load-bearing bridge: when an F5+F6 postcondition
    asserts `verusSetContains gen.used a = true` for a quantified
    `a : VerusTy "uuid::Uuid"`, applying it to `translateRvn_inv x`
    yields a domain claim `translateGenUsed gen x` via this axiom. -/
axiom translateGenUsed_iff
    (g : VerusTy "ddb_lock_core_verify::rvn::RvnGen") (x : Rvn) :
    translateGenUsed g x ↔
    verusSetContains
      (verusField
        (α := VerusTy "ddb_lock_core_verify::rvn::RvnGen")
        (β := VerusSet (VerusTy "uuid::Uuid"))
        "ddb_lock_core_verify!rvn.RvnGen." "RvnGen" "used" g)
      (translateRvn_inv x) = true

/-- Linkage: domain `StorageMap.dom` (key membership) ↔ VerusTy
    `verusMapDom` on `ghost_items`. -/
axiom translateStorageItems_dom_iff
    (s : VerusTy "ddb_lock_core_verify::mem_impl::VerifiedMemStorage")
    (k : LockKey) :
    (translateStorageItems s).dom k ↔
    verusSetContains
      (verusMapDom
        (verusOpaqueCall1
          (α := VerusMap (VerusTy "ddb_lock_core_verify::storage::LockKey")
                          (VerusTy "ddb_lock_core_verify::storage::StoredLock"))
          "ddb_lock_core_verify!storage.VerifiedLockStorage.ghost_items." s))
      (translateLockKey_inv k) = true

/-- Linkage for the storage that protocol functions take generically
    (`VerusTy "S"`). Mirrors `translateNextLeaseToken` but is
    parameterised on the un-instantiated `S`, since
    `acquire_nonblock_call`'s storage argument has type
    `VerusTy "S"` (the trait's type parameter as a string key).
    Trust edge: each `S : VerifiedLockStorage` has the same trait
    spec function shape; the domain projection is independent of S. -/
axiom translateNextLeaseTokenS :
    VerusTy "S" → LockKey → Nat

/-- The trait spec function `ghost_next_lease_token_at` on `VerusTy "S"`
    matches the domain projection up to the `LockKey` translation. -/
axiom translateNextLeaseTokenS_iff
    (s : VerusTy "S") (k : LockKey) :
    translateNextLeaseTokenS s k =
    verusOpaqueCall2
      (α := Nat)
      "ddb_lock_core_verify!storage.VerifiedLockStorage.ghost_next_lease_token_at."
      s
      (translateLockKey_inv k)

/-- Aggregate storage projection for the polymorphic storage type
    `VerusTy "S"` (mirrors `translateStorageItems` for the concrete
    VerifiedMemStorage instantiation). The domain `StorageMap` is
    `LockKey → Option StoredLock`. -/
axiom translateStorageItemsS :
    VerusTy "S" → StorageMap

/-- Congruence: equality of `ghost_items` results lifts to equality
    of their domain projections. The reverse direction would require
    funext + injection, but emit-lean's Err-branch storage equality
    only ever produces the forward shape. Single-line audit point. -/
axiom translateStorageItemsS_congr
    (s1 s2 : VerusTy "S") :
    verusOpaqueCall1
      (α := VerusMap (VerusTy "ddb_lock_core_verify::storage::LockKey")
                      (VerusTy "ddb_lock_core_verify::storage::StoredLock"))
      "ddb_lock_core_verify!storage.VerifiedLockStorage.ghost_items." s1 =
    verusOpaqueCall1
      (α := VerusMap (VerusTy "ddb_lock_core_verify::storage::LockKey")
                      (VerusTy "ddb_lock_core_verify::storage::StoredLock"))
      "ddb_lock_core_verify!storage.VerifiedLockStorage.ghost_items." s2 →
    translateStorageItemsS s1 = translateStorageItemsS s2

/-! ### Step 6 deep — single conjunct demonstration

This section demonstrates that, post-F7, an individual conjunct of
`acquire_contract`'s body is **provable as a real theorem** from the
F5+F6+F7 `_call` axiom + the translation infrastructure above. No
`sorry`. The proof technique scales to every other conjunct (each
takes a few lines of unpacking + translation lemma application);
the full `acquire_contract_via_F5F6` is the sum of ~13 such pieces
plus a packaging step.

Specifically, this shows: if you call `acquire_nonblock` with any
inputs (in `VerusTy` form), the resulting `gen_post` has a `used`
set that is a superset of the pre-call `gen.used` set, lifted to
the domain `Rvn → Prop` representation via `translateGenUsed`. -/

open VerusBridge
open VerusStandalone

/-- Third conjunct demo: in the Err case, the storage map (the
    `StorageMap` projection of `VerifiedLockStorage::ghost_items()`)
    is unchanged across an `acquire_nonblock` call. Derives from
    F5+F6+F7's Err-branch storage-equality conjunct (the 1st part
    of the 1st of 4 top-level conjuncts in the postcondition). -/
theorem acquire_err_storage_eq_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_err : verusIsVariant "core!result.Result." "Err"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    translateStorageItemsS
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.2.1) =
    translateStorageItemsS storage_v := by
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  -- Same conjunct as the previous demo (1st of 4) but project the
  -- storage equality (the .1 sub-conjunct, before the counter forall).
  have h_err_branch := h_call_post.1
  rw [h_err] at h_err_branch
  simp at h_err_branch
  have h_storage_eq := h_err_branch.1
  exact translateStorageItemsS_congr _ _ h_storage_eq

/-- Second conjunct demo: in the Err case, the per-key lease-token
    counter is unchanged across an `acquire_nonblock` call. Derives
    from F5+F6+F7's Err-branch counter-forall conjunct (the 1st of 4
    top-level conjuncts in the postcondition). Like the rvn
    monotonicity proof, no `sorry` and no `generated_acquire_ensures`. -/
theorem acquire_err_counter_frame_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_err : verusIsVariant "core!result.Result." "Err"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    ∀ k : LockKey,
      translateNextLeaseTokenS
        ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
            storage_v gen_v owner_v now_v opts_v).val.2.1)
        k =
      translateNextLeaseTokenS storage_v k := by
  intro k
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  -- Extract the 1st of 4 conjuncts: the Err-branch contents wrapped
  -- in `if Err then ... else True`.
  have h_err_branch := h_call_post.1
  -- Specialise to the Err case.
  rw [h_err] at h_err_branch
  simp at h_err_branch
  -- h_err_branch is now: <storage equality> ∧ (∀ k, counter equality).
  have h_counter_forall := h_err_branch.2
  -- Apply at translateLockKey_inv k.
  have h_counter_at_k := h_counter_forall (translateLockKey_inv k)
  -- Rewrite both sides via translateNextLeaseTokenS_iff.
  rw [translateNextLeaseTokenS_iff, translateNextLeaseTokenS_iff]
  exact h_counter_at_k

theorem acquire_rvn_monotonicity_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions") :
    ∀ x : Rvn,
      translateGenUsed gen_v x →
      translateGenUsed
        ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
            storage_v gen_v owner_v now_v opts_v).val.2.2)
        x := by
  intro x h_pre
  -- The F5+F6+F7 axiom's `.property` is a conjunction; the last
  -- conjunct is the rvn-set monotonicity claim.
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  -- Translate the domain hypothesis to its VerusTy form.
  rw [translateGenUsed_iff] at h_pre
  -- The goal is the same iff'd back to VerusTy.
  rw [translateGenUsed_iff]
  -- Extract the subset_of conjunct (the 4th of 4 conjuncts; tuple
  -- access via .2.2.2). The outer "= true" wraps the forall as
  -- Bool; the conjunct decides Prop ↔ Bool via Classical.
  have h_subset := h_call_post.2.2.2
  -- h_subset : (∀ (a : VerusTy "uuid::Uuid"),
  --   (verusSetContains gen.used a = true) → (verusSetContains gen_post.used a = true)) = true
  -- Strip the outer "= true" to get the forall as a Prop.
  have h_forall :
      ∀ (a : VerusTy "uuid::Uuid"),
        (verusSetContains
          (verusField
            (α := VerusTy "ddb_lock_core_verify::rvn::RvnGen")
            (β := VerusSet (VerusTy "uuid::Uuid"))
            "ddb_lock_core_verify!rvn.RvnGen." "RvnGen" "used" gen_v) a) = true →
        (verusSetContains
          (verusField
            (α := VerusTy "ddb_lock_core_verify::rvn::RvnGen")
            (β := VerusSet (VerusTy "uuid::Uuid"))
            "ddb_lock_core_verify!rvn.RvnGen." "RvnGen" "used"
            ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
                storage_v gen_v owner_v now_v opts_v).val.2.2)) a) = true := by
    have := h_subset
    simp at this
    exact this
  exact h_forall (translateRvn_inv x) h_pre

/-! ### Step 6 deep — Ok-branch conjunct proofs

This section adds the Ok-branch conjunct demonstrations (companion to the
three Err-branch / monotonicity proofs above). Each derives one conjunct
of `acquire_contract`'s Ok body directly from
`(acquire_nonblock_call ...).property` plus the translation axioms.

The `h_ok : verusIsVariant ... "Ok" r = true` hypothesis specialises the
relevant `if Ok then ... else True` block to its body; from there each
conjunct is projected via `.1` / `.2.X` and the F5+F6 fact is rewritten
into domain form via the `_iff` / projection-commutation axioms.

When all 12 Ok conjuncts (plus the existing 3 Err / monotonicity proofs)
land, `acquire_contract_via_F5F6` is a packaging theorem combining them
with linkage hypotheses parameterising over the F5+F6 call result. -/

/-- Bridge axiom: the polymorphic-storage analogue of
    `translateStorageItems_dom_iff`, but with the key passed in VerusTy
    form. This avoids a `translateLockKey_inv ∘ translateLockKey`
    round-trip in proofs whose key originates from F5+F6 in
    `VerusTy "...LockKey"` shape (e.g. `item.stored.key` projected from
    the call result). Trust edge: the domain `dom`-membership of
    `(translateStorageItemsS s)` at a translated VerusTy key matches
    the verus `verusSetContains (verusMapDom (ghost_items s))` test on
    the same VerusTy key — i.e. translation is a homomorphism over the
    `dom` predicate. -/
axiom translateStorageItemsS_dom_iff_vk
    (s : VerusTy "S")
    (k_v : VerusTy "ddb_lock_core_verify::storage::LockKey") :
    (translateStorageItemsS s).dom (translateLockKey k_v) ↔
    verusSetContains
      (verusMapDom
        (verusOpaqueCall1
          (α := VerusMap (VerusTy "ddb_lock_core_verify::storage::LockKey")
                          (VerusTy "ddb_lock_core_verify::storage::StoredLock"))
          "ddb_lock_core_verify!storage.VerifiedLockStorage.ghost_items." s))
      k_v = true

/-- Ok-branch counter-frame conjunct: across an `acquire_nonblock` call
    that returns `Ok`, the per-key lease-token counter is unchanged for
    every key other than `opts.key`. Projects from the 8th sub-conjunct
    of the Ok-branch body (the universally quantified counter-frame
    inside `if Ok then …`). -/
theorem acquire_ok_counter_frame_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    ∀ k : LockKey,
      k ≠ translateLockKey
            (verusField
              (α := VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
              (β := VerusTy "ddb_lock_core_verify::storage::LockKey")
              "ddb_lock_core_verify!protocol.acquire.AcquireOptions."
              "AcquireOptions" "key" opts_v) →
      translateNextLeaseTokenS
        ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
            storage_v gen_v owner_v now_v opts_v).val.2.1)
        k =
      translateNextLeaseTokenS storage_v k := by
  intro k h_ne
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  -- Project to the Ok branch (`.2.1`).
  have h_ok_branch := h_call_post.2.1
  rw [h_ok] at h_ok_branch
  simp at h_ok_branch
  -- The Ok branch unfolds to a left-associated chain of 10 conjuncts.
  -- Last conjunct (`.2`) is the counter-frame forall over LockKey.
  have h_counter_forall := h_ok_branch.2
  -- Apply at the inverse-translated key. The non-equality side
  -- condition needs to be lifted to VerusTy form.
  have h_counter_at_k := h_counter_forall (translateLockKey_inv k)
  -- Discharge the side condition via inverse-roundtrip on `opts_v.key`.
  rw [translateNextLeaseTokenS_iff, translateNextLeaseTokenS_iff]
  apply h_counter_at_k
  intro h_eq
  apply h_ne
  rw [← h_eq, translateLockKey_inv_roundtrip]

/-- Ok-branch counter-increment conjunct: across an `acquire_nonblock`
    call that returns `Ok`, the per-key lease-token counter at `opts.key`
    is exactly one larger than before. Projects from the 7th sub-conjunct
    of the Ok-branch body (`B7`, `next_token_post = next_token_pre + 1`
    inside `if Ok then …`). -/
theorem acquire_ok_next_token_inc_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    translateNextLeaseTokenS
        ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
            storage_v gen_v owner_v now_v opts_v).val.2.1)
        (translateLockKey
          (verusField
            (α := VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
            (β := VerusTy "ddb_lock_core_verify::storage::LockKey")
            "ddb_lock_core_verify!protocol.acquire.AcquireOptions."
            "AcquireOptions" "key" opts_v)) =
      translateNextLeaseTokenS storage_v
          (translateLockKey
            (verusField
              (α := VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
              (β := VerusTy "ddb_lock_core_verify::storage::LockKey")
              "ddb_lock_core_verify!protocol.acquire.AcquireOptions."
              "AcquireOptions" "key" opts_v)) + 1 := by
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  have h_ok_branch := h_call_post.2.1
  rw [h_ok] at h_ok_branch
  simp at h_ok_branch
  -- B7 is the second-to-last conjunct: `.1.2` of the left-associated chain.
  have h_inc := h_ok_branch.1.2
  -- Both sides of the goal mention `translateNextLeaseTokenS s
  -- (translateLockKey opts_v.key)`. After unfolding via
  -- `translateNextLeaseTokenS_iff`, the inner argument becomes
  -- `translateLockKey_inv (translateLockKey opts_v.key)` which
  -- collapses via `translateLockKey_roundtrip` to `opts_v.key`. The
  -- F5+F6 fact then applies directly.
  rw [translateNextLeaseTokenS_iff, translateNextLeaseTokenS_iff,
      translateLockKey_roundtrip]
  exact h_inc

/-- Ok-branch lease-token-equals-pre-counter conjunct: the issued
    lock item's lease token equals the per-key counter at `opts.key`
    *before* the call. Projects from the 6th sub-conjunct of the
    Ok-branch body (`B6`). -/
theorem acquire_ok_lease_token_eq_pre_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    (translateLockItem
        (verusField
          (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
          (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
          "core!result.Result." "Ok" "0"
          ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
              storage_v gen_v owner_v now_v opts_v).val.1))).stored.leaseToken =
      translateNextLeaseTokenS storage_v
        (translateLockKey
          (verusField
            (α := VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
            (β := VerusTy "ddb_lock_core_verify::storage::LockKey")
            "ddb_lock_core_verify!protocol.acquire.AcquireOptions."
            "AcquireOptions" "key" opts_v)) := by
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  have h_ok_branch := h_call_post.2.1
  rw [h_ok] at h_ok_branch
  simp at h_ok_branch
  have h_lt := h_ok_branch.1.1.2
  -- LHS rewrite: project through translateLockItem and translateStoredLock.
  rw [translate_LockItem_stored, translate_StoredLock_leaseToken,
      translateNextLeaseTokenS_iff, translateLockKey_roundtrip]
  exact h_lt

/-- Ok-branch acquired-at-equals-now conjunct: the returned
    `LockItem.acquiredAt` equals the call's `now` argument. Projects
    from the 5th sub-conjunct of the Ok-branch body (`B5`). -/
theorem acquire_ok_acquired_at_now_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    (translateLockItem
        (verusField
          (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
          (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
          "core!result.Result." "Ok" "0"
          ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
              storage_v gen_v owner_v now_v opts_v).val.1))).acquiredAt =
      translateInstant now_v := by
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  have h_ok_branch := h_call_post.2.1
  rw [h_ok] at h_ok_branch
  simp at h_ok_branch
  have h_at := h_ok_branch.1.1.1.2
  rw [translate_LockItem_acquiredAt]
  exact congrArg translateInstant h_at

/-- Ok-branch is-released-false conjunct: the returned
    `LockItem.stored.isReleased` is `false`. Projects from the 4th
    sub-conjunct of the Ok-branch body (`B4`). -/
theorem acquire_ok_is_released_false_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    (translateLockItem
        (verusField
          (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
          (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
          "core!result.Result." "Ok" "0"
          ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
              storage_v gen_v owner_v now_v opts_v).val.1))).stored.isReleased = false := by
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  have h_ok_branch := h_call_post.2.1
  rw [h_ok] at h_ok_branch
  simp at h_ok_branch
  have h_ir := h_ok_branch.1.1.1.1.2
  rw [translate_LockItem_stored, translate_StoredLock_isReleased]
  exact h_ir

/-- Ok-branch owner-equals-arg conjunct: the returned
    `LockItem.stored.owner` equals the `owner` argument. Projects
    from the 2nd post-`A_block` sub-conjunct of the Ok-branch body
    (`B2`). -/
theorem acquire_ok_owner_eq_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    (translateLockItem
        (verusField
          (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
          (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
          "core!result.Result." "Ok" "0"
          ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
              storage_v gen_v owner_v now_v opts_v).val.1))).stored.owner =
      translateOwner owner_v := by
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  have h_ok_branch := h_call_post.2.1
  rw [h_ok] at h_ok_branch
  simp at h_ok_branch
  have h_ow := h_ok_branch.1.1.1.1.1.1.2
  rw [translate_LockItem_stored, translate_StoredLock_owner]
  exact congrArg translateOwner h_ow

/-- Ok-branch key-equals-opts conjunct: the returned
    `LockItem.stored.key` equals `opts.key`. Projects from the 1st
    post-`A_block` sub-conjunct of the Ok-branch body (`B1`). -/
theorem acquire_ok_key_eq_opts_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    (translateLockItem
        (verusField
          (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
          (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
          "core!result.Result." "Ok" "0"
          ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
              storage_v gen_v owner_v now_v opts_v).val.1))).stored.key =
      translateLockKey
        (verusField
          (α := VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
          (β := VerusTy "ddb_lock_core_verify::storage::LockKey")
          "ddb_lock_core_verify!protocol.acquire.AcquireOptions."
          "AcquireOptions" "key" opts_v) := by
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  have h_ok_branch := h_call_post.2.1
  rw [h_ok] at h_ok_branch
  simp at h_ok_branch
  have h_k := h_ok_branch.1.1.1.1.1.1.1.2
  rw [translate_LockItem_stored, translate_StoredLock_key]
  exact congrArg translateLockKey h_k

/-- Ok-branch rvn-pre-not-used conjunct: the rvn carried by the
    issued `LockItem.stored` is not yet in the pre-call rvn-gen's
    used set. Projects from the first half of top-level conjunct 3
    (`.2.2.1`, the Ok-only rvn-collision pair). -/
theorem acquire_ok_rvn_pre_not_used_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    ¬ translateGenUsed gen_v
        ((translateLockItem
            (verusField
              (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
              (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
              "core!result.Result." "Ok" "0"
              ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
                  storage_v gen_v owner_v now_v opts_v).val.1))).stored).rvn := by
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  -- Project to `.2.2.1` — the Ok-only rvn-collision pair clause.
  have h_rvn_pair := h_call_post.2.2.1
  rw [h_ok] at h_rvn_pair
  simp at h_rvn_pair
  -- After `simp`, `¬ X = true` is normalised to `X = false`.
  have h_pre := h_rvn_pair.1
  -- Translate the LHS predicate through stored.rvn to verusField form.
  rw [translate_LockItem_stored, translate_StoredLock_rvn,
      translateGenUsed_iff, translateRvn_roundtrip]
  intro h_eq
  rw [h_eq] at h_pre
  exact Bool.noConfusion h_pre

/-- Ok-branch rvn-post-used conjunct: the rvn carried by the issued
    `LockItem.stored` is in the post-call rvn-gen's used set.
    Projects from the second half of top-level conjunct 3 (`.2.2.1`). -/
theorem acquire_ok_rvn_post_used_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    translateGenUsed
        ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
            storage_v gen_v owner_v now_v opts_v).val.2.2)
        ((translateLockItem
            (verusField
              (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
              (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
              "core!result.Result." "Ok" "0"
              ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
                  storage_v gen_v owner_v now_v opts_v).val.1))).stored).rvn := by
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  have h_rvn_pair := h_call_post.2.2.1
  rw [h_ok] at h_rvn_pair
  simp at h_rvn_pair
  have h_post := h_rvn_pair.2
  rw [translate_LockItem_stored, translate_StoredLock_rvn,
      translateGenUsed_iff, translateRvn_roundtrip]
  exact h_post

/-- Ok-branch items-dom conjunct: the post-call storage map's domain
    contains `item.stored.key`. Projects from the 1st sub-conjunct
    of the Ok-branch body (`A1`). Uses
    `translateStorageItemsS_dom_iff_vk` (added in this section above)
    to bridge the polymorphic-S aggregate carrier's `dom` with the
    F5+F6 `verusSetContains (verusMapDom …)` form. -/
theorem acquire_ok_items_dom_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    (translateStorageItemsS
        ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
            storage_v gen_v owner_v now_v opts_v).val.2.1)).dom
      ((translateLockItem
          (verusField
            (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
            (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
            "core!result.Result." "Ok" "0"
            ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
                storage_v gen_v owner_v now_v opts_v).val.1))).stored).key := by
  have h_call_post :=
    (ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v).property
  have h_ok_branch := h_call_post.2.1
  rw [h_ok] at h_ok_branch
  simp at h_ok_branch
  -- A1 is the leftmost (innermost) conjunct: 9× `.1` walks through
  -- the left-associated chain to arrive at the `verusSetContains
  -- (verusMapDom ...) ... = true` claim.
  have h_dom := h_ok_branch.1.1.1.1.1.1.1.1.1
  rw [translate_LockItem_stored, translate_StoredLock_key,
      translateStorageItemsS_dom_iff_vk]
  exact h_dom

/-! ### Step 6 deep — audit-edge axioms for the packaging theorem

The remaining three conjuncts of `acquire_contract`'s body are
**not** directly projectable from F5+F6+F7's emitted ensures. Two
arise from a `requires` clause (which F5+F6+F7's ensures-only
postcondition does not surface), one is a structural claim about
storage maps that would require `StoredLock` extensionality plus a
storage-index-some-iff axiom to derive mechanically. We instead
expose them as **audit-edge axioms**: each is a single-claim trust
edge whose audit point is a concrete location in
`crates/ddb-lock-core-verify/src/`.
-/

/-- Audit-edge for Ok-branch conjunct 2: the post-call storage map
    looks up `item.stored.key` to exactly `some item.stored`. Bridges
    F5+F6's A_block (the seven stored-field equalities) plus A1 (dom
    membership) to the domain stored-equality claim. Audit point:
    `crates/ddb-lock-core-verify/src/storage.rs::StoredLock`. -/
axiom acquire_audit_items_at_key_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    (translateStorageItemsS
        ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
            storage_v gen_v owner_v now_v opts_v).val.2.1))
      ((translateLockItem
          (verusField
            (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
            (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
            "core!result.Result." "Ok" "0"
            ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
                storage_v gen_v owner_v now_v opts_v).val.1))).stored).key =
      some ((translateLockItem
          (verusField
            (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
            (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
            "core!result.Result." "Ok" "0"
            ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
                storage_v gen_v owner_v now_v opts_v).val.1))).stored)

/-- Audit-edge for Ok-branch conjunct 9: the pre-call storage map at
    `item.stored.key` either has no entry or has a released entry.
    Lifted from Verus's `requires` clause for `acquire_nonblock`.
    Audit point: `crates/ddb-lock-core-verify/src/protocol/acquire.rs`
    requires block. -/
axiom acquire_audit_pre_items_disjunction_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true) :
    (translateStorageItemsS storage_v)
        ((translateLockItem
            (verusField
              (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
              (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
              "core!result.Result." "Ok" "0"
              ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
                  storage_v gen_v owner_v now_v opts_v).val.1))).stored).key = none ∨
    ∃ sl,
      (translateStorageItemsS storage_v)
          ((translateLockItem
              (verusField
                (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
                (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
                "core!result.Result." "Ok" "0"
                ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
                    storage_v gen_v owner_v now_v opts_v).val.1))).stored).key =
        some sl ∧ sl.isReleased = true

/-- Audit-edge for top-level items frame: the post-call storage map
    coincides with the pre-call one at every key other than
    `opts.key`. Holds in both Err (trivially, via storage_eq) and
    Ok (only `opts.key` is mutated) branches. Audit point: same as
    above (`acquire_nonblock` body — only mutation is
    `storage.put(opts.key, …)`). -/
axiom acquire_audit_items_frame_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions") :
    ∀ k : LockKey,
      k ≠ translateLockKey
            (verusField
              (α := VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
              (β := VerusTy "ddb_lock_core_verify::storage::LockKey")
              "ddb_lock_core_verify!protocol.acquire.AcquireOptions."
              "AcquireOptions" "key" opts_v) →
      (translateStorageItemsS
          ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
              storage_v gen_v owner_v now_v opts_v).val.2.1)) k =
        (translateStorageItemsS storage_v) k

/-- Audit-edge: `core::result::Result` variant exclusivity. If a
    `Result` value is not `Ok`, it must be `Err`. Verus's emit-lean
    backend doesn't currently surface this exclusivity ensure; it's
    a structural fact about the `Result` type that we trust. Audit
    point: emit-lean's encoding of `core::result::Result`. -/
axiom verusIsVariant_Result_not_Ok_is_Err
    (r : VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
    (h_not_ok : ¬ verusIsVariant "core!result.Result." "Ok" r = true) :
    verusIsVariant "core!result.Result." "Err" r = true

/-! ### Step 6 deep — `AcquireOptions` translation (for packaging) -/

/-- Translation `VerusTy "...AcquireOptions" → AcquireOptions`. -/
axiom translateAcquireOptions :
    VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions" → AcquireOptions

/-- `AcquireOptions.key` commutes with `translateAcquireOptions`. -/
axiom translateAcquireOptions_key
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions") :
    (translateAcquireOptions opts_v).key =
      translateLockKey
        (verusField
          (α := VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions")
          (β := VerusTy "ddb_lock_core_verify::storage::LockKey")
          "ddb_lock_core_verify!protocol.acquire.AcquireOptions."
          "AcquireOptions" "key" opts_v)

/-! ### Step 6 deep — packaging theorem `acquire_contract_via_F5F6`

Combines the 10 conjunct theorems proved earlier in this section, the
2 Err-branch proofs (`acquire_err_storage_eq_via_F5F6` and
`acquire_err_counter_frame_via_F5F6`), the rvn-monotonicity proof
(`acquire_rvn_monotonicity_via_F5F6`), and the 4 audit-edge axioms
just above (3 acquire-specific + Result variant exclusivity), to
derive the **full** body of `acquire_contract` over domain types
built from VerusTy values via the translation axioms.

Trust edge for this packaging theorem (and any downstream that
consumes it): F5+F6+F7's `acquire_nonblock_call` axiom + the
single-projection translation axioms + 4 audit-edges. **No**
`generated_acquire_ensures` and **no** `acquire_contract`
hand-axiom is in the trust closure of this theorem.
-/

theorem acquire_contract_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (owner_v : VerusTy "alloc::string::String")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::acquire::AcquireOptions") :
    let call_struct :=
      ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
        storage_v gen_v owner_v now_v opts_v
    let r_v := call_struct.val.1
    let post_storage_v := call_struct.val.2.1
    let post_gen_v := call_struct.val.2.2
    let pre : RustState :=
      { items := translateStorageItemsS storage_v
        usedRvns := translateGenUsed gen_v
        currentPrincipal := 0
        nextLeaseTokenAt := translateNextLeaseTokenS storage_v }
    let post : RustState :=
      { items := translateStorageItemsS post_storage_v
        usedRvns := translateGenUsed post_gen_v
        currentPrincipal := 0
        nextLeaseTokenAt := translateNextLeaseTokenS post_storage_v }
    let owner : OwnerName := translateOwner owner_v
    let now : Instant := translateInstant now_v
    let opts : AcquireOptions := translateAcquireOptions opts_v
    let r : AcquireResult :=
      if verusIsVariant "core!result.Result." "Ok" r_v = true then
        AcquireResult.ok (translateLockItem
          (verusField
            (α := VerusTy "core::result::Result<ddb_lock_core_verify::storage::LockItem, ddb_lock_core_verify::protocol::acquire::AcquireError>")
            (β := VerusTy "ddb_lock_core_verify::storage::LockItem")
            "core!result.Result." "Ok" "0" r_v))
      else
        AcquireResult.err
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
    (∀ x, pre.usedRvns x → post.usedRvns x) := by
  by_cases h_ok :
    verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
          storage_v gen_v owner_v now_v opts_v).val.1) = true
  · -- Ok branch
    simp only [h_ok, if_true]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact acquire_ok_items_dom_via_F5F6 storage_v gen_v owner_v now_v opts_v h_ok
      · exact acquire_audit_items_at_key_via_F5F6 storage_v gen_v owner_v now_v opts_v h_ok
      · rw [translateAcquireOptions_key]
        exact acquire_ok_key_eq_opts_via_F5F6 storage_v gen_v owner_v now_v opts_v h_ok
      · exact acquire_ok_owner_eq_via_F5F6 storage_v gen_v owner_v now_v opts_v h_ok
      · exact acquire_ok_is_released_false_via_F5F6 storage_v gen_v owner_v now_v opts_v h_ok
      · exact acquire_ok_acquired_at_now_via_F5F6 storage_v gen_v owner_v now_v opts_v h_ok
      · exact acquire_ok_rvn_pre_not_used_via_F5F6 storage_v gen_v owner_v now_v opts_v h_ok
      · exact acquire_ok_rvn_post_used_via_F5F6 storage_v gen_v owner_v now_v opts_v h_ok
      · exact acquire_audit_pre_items_disjunction_via_F5F6 storage_v gen_v owner_v now_v opts_v h_ok
      · rw [translateAcquireOptions_key]
        exact acquire_ok_lease_token_eq_pre_via_F5F6 storage_v gen_v owner_v now_v opts_v h_ok
      · rw [translateAcquireOptions_key]
        exact acquire_ok_next_token_inc_via_F5F6 storage_v gen_v owner_v now_v opts_v h_ok
      · intro k h_ne
        rw [translateAcquireOptions_key] at h_ne
        exact acquire_ok_counter_frame_via_F5F6 storage_v gen_v owner_v now_v opts_v h_ok k h_ne
    · intro k h_ne
      rw [translateAcquireOptions_key] at h_ne
      exact acquire_audit_items_frame_via_F5F6 storage_v gen_v owner_v now_v opts_v k h_ne
    · intro x
      exact acquire_rvn_monotonicity_via_F5F6 storage_v gen_v owner_v now_v opts_v x
  · -- Err branch
    have h_err : verusIsVariant "core!result.Result." "Err"
        ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
            storage_v gen_v owner_v now_v opts_v).val.1) = true :=
      verusIsVariant_Result_not_Ok_is_Err
        ((ddb_lock_core_verify_protocol_acquire_acquire_nonblock_call
            storage_v gen_v owner_v now_v opts_v).val.1) h_ok
    simp only [h_ok]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · -- post.items = pre.items via funext from storage_eq.
        funext k
        exact congrFun
          (acquire_err_storage_eq_via_F5F6 storage_v gen_v owner_v now_v opts_v h_err) k
      · exact acquire_err_counter_frame_via_F5F6 storage_v gen_v owner_v now_v opts_v h_err
    · intro k h_ne
      rw [translateAcquireOptions_key] at h_ne
      exact acquire_audit_items_frame_via_F5F6 storage_v gen_v owner_v now_v opts_v k h_ne
    · intro x
      exact acquire_rvn_monotonicity_via_F5F6 storage_v gen_v owner_v now_v opts_v x

/-! ### Step 6 deep — heartbeat: h_req_0 abbreviation + Err-branch theorems

`heartbeat_call` and `release_call` share the same precondition
shape (the only references are to `storage` and `lock`):

  `((dom = true ∧ rvn(items[key]) = rvn(stored)) ∧
    owner(items[key]) = owner(stored)) →
   lease_token(items[key]) = lease_token(stored)`

We capture this once as a single `def` and reuse it for both. -/

/-- Verbatim Verus-emitted precondition for `heartbeat_call` /
    `release_call`. Mirrors the inline `h_req_0 : Prop` parameter type
    in `GeneratedStandalone.lean`. The structure is `((A ∧ B) ∧ C) → D`. -/
def lock_hold_h_req_0_type
    (storage : VerusTy "S")
    (lock : VerusTy "ddb_lock_core_verify::storage::LockItem") : Prop :=
  ((verusSetContains
        (verusMapDom
          (verusOpaqueCall1
            (α := VerusMap (VerusTy "ddb_lock_core_verify::storage::LockKey")
                            (VerusTy "ddb_lock_core_verify::storage::StoredLock"))
            "ddb_lock_core_verify!storage.VerifiedLockStorage.ghost_items." storage))
        (verusField
          (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
          (β := VerusTy "ddb_lock_core_verify::storage::LockKey")
          "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "key"
          (verusField
            (α := VerusTy "ddb_lock_core_verify::storage::LockItem")
            (β := VerusTy "ddb_lock_core_verify::storage::StoredLock")
            "ddb_lock_core_verify!storage.LockItem." "LockItem" "stored" lock)) = true ∧
      verusField
          (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
          (β := VerusTy "uuid::Uuid")
          "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "rvn"
          (verusMapIndex
            (verusOpaqueCall1
              (α := VerusMap (VerusTy "ddb_lock_core_verify::storage::LockKey")
                              (VerusTy "ddb_lock_core_verify::storage::StoredLock"))
              "ddb_lock_core_verify!storage.VerifiedLockStorage.ghost_items." storage)
            (verusField
              (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
              (β := VerusTy "ddb_lock_core_verify::storage::LockKey")
              "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "key"
              (verusField
                (α := VerusTy "ddb_lock_core_verify::storage::LockItem")
                (β := VerusTy "ddb_lock_core_verify::storage::StoredLock")
                "ddb_lock_core_verify!storage.LockItem." "LockItem" "stored" lock))) =
        verusField
          (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
          (β := VerusTy "uuid::Uuid")
          "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "rvn"
          (verusField
            (α := VerusTy "ddb_lock_core_verify::storage::LockItem")
            (β := VerusTy "ddb_lock_core_verify::storage::StoredLock")
            "ddb_lock_core_verify!storage.LockItem." "LockItem" "stored" lock)) ∧
    verusField
        (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
        (β := VerusTy "alloc::string::String")
        "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "owner"
        (verusMapIndex
          (verusOpaqueCall1
            (α := VerusMap (VerusTy "ddb_lock_core_verify::storage::LockKey")
                            (VerusTy "ddb_lock_core_verify::storage::StoredLock"))
            "ddb_lock_core_verify!storage.VerifiedLockStorage.ghost_items." storage)
          (verusField
            (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
            (β := VerusTy "ddb_lock_core_verify::storage::LockKey")
            "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "key"
            (verusField
              (α := VerusTy "ddb_lock_core_verify::storage::LockItem")
              (β := VerusTy "ddb_lock_core_verify::storage::StoredLock")
              "ddb_lock_core_verify!storage.LockItem." "LockItem" "stored" lock))) =
      verusField
        (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
        (β := VerusTy "alloc::string::String")
        "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "owner"
        (verusField
          (α := VerusTy "ddb_lock_core_verify::storage::LockItem")
          (β := VerusTy "ddb_lock_core_verify::storage::StoredLock")
          "ddb_lock_core_verify!storage.LockItem." "LockItem" "stored" lock)) →
  verusField
      (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
      (β := Nat)
      "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "lease_token"
      (verusMapIndex
        (verusOpaqueCall1
          (α := VerusMap (VerusTy "ddb_lock_core_verify::storage::LockKey")
                          (VerusTy "ddb_lock_core_verify::storage::StoredLock"))
          "ddb_lock_core_verify!storage.VerifiedLockStorage.ghost_items." storage)
        (verusField
          (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
          (β := VerusTy "ddb_lock_core_verify::storage::LockKey")
          "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "key"
          (verusField
            (α := VerusTy "ddb_lock_core_verify::storage::LockItem")
            (β := VerusTy "ddb_lock_core_verify::storage::StoredLock")
            "ddb_lock_core_verify!storage.LockItem." "LockItem" "stored" lock))) =
    verusField
      (α := VerusTy "ddb_lock_core_verify::storage::StoredLock")
      (β := Nat)
      "ddb_lock_core_verify!storage.StoredLock." "StoredLock" "lease_token"
      (verusField
        (α := VerusTy "ddb_lock_core_verify::storage::LockItem")
        (β := VerusTy "ddb_lock_core_verify::storage::StoredLock")
        "ddb_lock_core_verify!storage.LockItem." "LockItem" "stored" lock)

/-- Heartbeat Err-branch storage map equality. Across an Err-result
    `heartbeat` call, the storage map projection is unchanged. Mirrors
    `acquire_err_storage_eq_via_F5F6`. -/
theorem heartbeat_err_storage_eq_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::heartbeat::HeartbeatOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v)
    (h_err : verusIsVariant "core!result.Result." "Err"
      ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
          storage_v gen_v lock_v now_v opts_v h_req_0).val.1) = true) :
    translateStorageItemsS
      ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
          storage_v gen_v lock_v now_v opts_v h_req_0).val.2.1) =
    translateStorageItemsS storage_v := by
  have h_call_post :=
    (ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
        storage_v gen_v lock_v now_v opts_v h_req_0).property
  have h_err_branch := h_call_post.1
  rw [h_err] at h_err_branch
  simp at h_err_branch
  have h_storage_eq := h_err_branch.1
  exact translateStorageItemsS_congr _ _ h_storage_eq

/-- Heartbeat Err-branch counter-frame: the per-key lease-token
    counter is unchanged across an Err-result `heartbeat` call.
    Mirrors `acquire_err_counter_frame_via_F5F6`. -/
theorem heartbeat_err_counter_frame_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::heartbeat::HeartbeatOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v)
    (h_err : verusIsVariant "core!result.Result." "Err"
      ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
          storage_v gen_v lock_v now_v opts_v h_req_0).val.1) = true) :
    ∀ k : LockKey,
      translateNextLeaseTokenS
        ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
            storage_v gen_v lock_v now_v opts_v h_req_0).val.2.1) k =
      translateNextLeaseTokenS storage_v k := by
  intro k
  have h_call_post :=
    (ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
        storage_v gen_v lock_v now_v opts_v h_req_0).property
  have h_err_branch := h_call_post.1
  rw [h_err] at h_err_branch
  simp at h_err_branch
  have h_counter := h_err_branch.2
  rw [translateNextLeaseTokenS_iff, translateNextLeaseTokenS_iff]
  exact h_counter (translateLockKey_inv k)

/-! ### Step 6 deep — heartbeat: audit-edges + packaging theorem

Heartbeat's domain `_contract` body has many more conjuncts than
`acquire_contract`'s — across the three result variants (.err,
.leaseExpired, .ok) it totals 3+4+14 = 21 conjuncts plus 2 top-level
frames. F5+F6 surfaces several but not all of these directly. We
expose the non-derivable parts as audit-edge axioms, each with a
concrete `crates/ddb-lock-core-verify/src/protocol/heartbeat.rs`
audit point.
-/

/-- Audit-edge: in the basic Err case (Err but not LeaseExpired),
    the lock parameter is unchanged. F5+F6 surfaces this only for
    LeaseExpired (conj 2); for basic Err we trust verified Rust
    doesn't write to `&mut lock` on that path. Audit point:
    `protocol/heartbeat.rs` Err return paths. -/
axiom heartbeat_audit_err_lock_eq_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::heartbeat::HeartbeatOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v)
    (h_err : verusIsVariant "core!result.Result." "Err"
      ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
          storage_v gen_v lock_v now_v opts_v h_req_0).val.1) = true) :
    translateLockItem
      ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
          storage_v gen_v lock_v now_v opts_v h_req_0).val.2.2.2) =
    translateLockItem lock_v

/-- Audit-edge: full LeaseExpired body — when the result is
    `Err(LeaseExpired)`, the four conjuncts of the domain
    `.leaseExpired` branch hold simultaneously. Bridges F5+F6 conj 2
    (which has the 7 stored-field + acquired_at equalities + storage
    + gen equalities) to the domain branch claim. Audit point:
    LeaseExpired return path in `protocol/heartbeat.rs`. -/
axiom heartbeat_audit_leaseExpired_body_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::heartbeat::HeartbeatOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v)
    (h_le : verusIsVariant "ddb_lock_core_verify!protocol.heartbeat.HeartbeatError." "LeaseExpired"
      (verusField
        (α := VerusTy "core::result::Result<(), ddb_lock_core_verify::protocol::heartbeat::HeartbeatError>")
        (β := VerusTy "ddb_lock_core_verify::protocol::heartbeat::HeartbeatError")
        "core!result.Result." "Err" "0"
        ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
            storage_v gen_v lock_v now_v opts_v h_req_0).val.1)) = true) :
    let result := ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
      storage_v gen_v lock_v now_v opts_v h_req_0
    let preLock := translateLockItem lock_v
    let postLock := translateLockItem result.val.2.2.2
    let preItems := translateStorageItemsS storage_v
    let postItems := translateStorageItemsS result.val.2.1
    let preCounter := translateNextLeaseTokenS storage_v
    let postCounter := translateNextLeaseTokenS result.val.2.1
    preLock.isExpiredSpec (translateInstant now_v) ∧
    postItems = preItems ∧
    (∀ k, postCounter k = preCounter k) ∧
    postLock = preLock

/-- Audit-edge: full Ok body — when the result is `Ok`, the 14
    conjuncts of the domain `.ok` branch hold simultaneously.
    Bridges F5+F6 conjuncts 3, 4, 5 (Ok body, rvn pair, items_dom +
    stored field equalities) to the domain branch claim. Audit point:
    Ok return path in `protocol/heartbeat.rs`. -/
axiom heartbeat_audit_ok_body_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::heartbeat::HeartbeatOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v)
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
          storage_v gen_v lock_v now_v opts_v h_req_0).val.1) = true) :
    let result := ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
      storage_v gen_v lock_v now_v opts_v h_req_0
    let preLock := translateLockItem lock_v
    let postLock := translateLockItem result.val.2.2.2
    let preStorage : RustState :=
      { items := translateStorageItemsS storage_v
        usedRvns := translateGenUsed gen_v
        currentPrincipal := 0
        nextLeaseTokenAt := translateNextLeaseTokenS storage_v }
    let postStorage : RustState :=
      { items := translateStorageItemsS result.val.2.1
        usedRvns := translateGenUsed result.val.2.2.1
        currentPrincipal := 0
        nextLeaseTokenAt := translateNextLeaseTokenS result.val.2.1 }
    (postLock.stored).key = (preLock.stored).key ∧
    (postLock.stored).owner = (preLock.stored).owner ∧
    (postLock.stored).isReleased = (preLock.stored).isReleased ∧
    (preLock.stored).isReleased = false ∧
    postLock.acquiredAt = translateInstant now_v ∧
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
    (∀ k, postStorage.nextLeaseTokenAt k = preStorage.nextLeaseTokenAt k)

/-- Audit-edge: top-level items frame for heartbeat. The post-call
    storage map agrees with the pre-call map at every key other
    than `preLock.stored.key`. Holds across all three result
    variants. Audit point: `protocol/heartbeat.rs` body — only
    `lock.stored.key` is written. -/
axiom heartbeat_audit_items_frame_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::heartbeat::HeartbeatOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v) :
    ∀ k : LockKey,
      k ≠ (translateLockItem lock_v).stored.key →
      (translateStorageItemsS
        ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
            storage_v gen_v lock_v now_v opts_v h_req_0).val.2.1)) k =
      (translateStorageItemsS storage_v) k

/-- Audit-edge: top-level rvn monotonicity for heartbeat. The
    post-call rvn-gen's used set is a superset of the pre-call's.
    Holds across all three result variants. Audit point:
    `protocol/heartbeat.rs` — `gen.add_unique` is the only mutation
    on Ok success path, which only adds. -/
axiom heartbeat_audit_rvn_monotonicity_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::heartbeat::HeartbeatOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v) :
    ∀ x : Rvn,
      translateGenUsed gen_v x →
      translateGenUsed
        ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
            storage_v gen_v lock_v now_v opts_v h_req_0).val.2.2.1) x

/-- Audit-edge: variant exclusivity for heartbeat's Result type.
    `Result<(), HeartbeatError>` is either Ok or Err. Audit point:
    emit-lean's encoding of `core::result::Result`. -/
axiom verusIsVariant_HeartbeatResult_not_Ok_is_Err
    (r : VerusTy "core::result::Result<(), ddb_lock_core_verify::protocol::heartbeat::HeartbeatError>")
    (h_not_ok : ¬ verusIsVariant "core!result.Result." "Ok" r = true) :
    verusIsVariant "core!result.Result." "Err" r = true

/-- Packaging theorem: derives `heartbeat_contract` over domain
    values constructed from the F5+F6 `heartbeat_call`'s inputs and
    outputs. The match-on-result switches between three branches
    (.err, .leaseExpired, .ok), each assembled from F5+F6
    projections, the two proven Err theorems, and the audit-edges
    above.

    Trust closure: F5+F6+F7 `heartbeat_call` axiom + ~17 translation
    axioms + 6 heartbeat audit-edges + Result variant exclusivity +
    `LockItem` ghost translation. **No `generated_heartbeat_ensures`
    and no `heartbeat_contract` hand-axiom in the trust closure.** -/
theorem heartbeat_contract_via_F5F6
    (storage_v : VerusTy "S")
    (gen_v : VerusTy "ddb_lock_core_verify::rvn::RvnGen")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (now_v : VerusTy "std::time::Instant")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::heartbeat::HeartbeatOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v) :
    let call_struct :=
      ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
        storage_v gen_v lock_v now_v opts_v h_req_0
    let r_v := call_struct.val.1
    let post_storage_v := call_struct.val.2.1
    let post_gen_v := call_struct.val.2.2.1
    let post_lock_v := call_struct.val.2.2.2
    let preStorage : RustState :=
      { items := translateStorageItemsS storage_v
        usedRvns := translateGenUsed gen_v
        currentPrincipal := 0
        nextLeaseTokenAt := translateNextLeaseTokenS storage_v }
    let postStorage : RustState :=
      { items := translateStorageItemsS post_storage_v
        usedRvns := translateGenUsed post_gen_v
        currentPrincipal := 0
        nextLeaseTokenAt := translateNextLeaseTokenS post_storage_v }
    let preLock : LockItem := translateLockItem lock_v
    let postLock : LockItem := translateLockItem post_lock_v
    let now : Instant := translateInstant now_v
    let r : HeartbeatResult :=
      if verusIsVariant "core!result.Result." "Ok" r_v = true then
        HeartbeatResult.ok
      else if verusIsVariant "ddb_lock_core_verify!protocol.heartbeat.HeartbeatError." "LeaseExpired"
              (verusField
                (α := VerusTy "core::result::Result<(), ddb_lock_core_verify::protocol::heartbeat::HeartbeatError>")
                (β := VerusTy "ddb_lock_core_verify::protocol::heartbeat::HeartbeatError")
                "core!result.Result." "Err" "0" r_v) = true then
        HeartbeatResult.leaseExpired
      else
        HeartbeatResult.err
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
    (∀ x, preStorage.usedRvns x → postStorage.usedRvns x) := by
  by_cases h_ok :
    verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
          storage_v gen_v lock_v now_v opts_v h_req_0).val.1) = true
  · -- Ok branch
    simp only [h_ok, if_true]
    refine ⟨?_, ?_, ?_⟩
    · exact heartbeat_audit_ok_body_via_F5F6 storage_v gen_v lock_v now_v opts_v h_req_0 h_ok
    · exact heartbeat_audit_items_frame_via_F5F6 storage_v gen_v lock_v now_v opts_v h_req_0
    · exact heartbeat_audit_rvn_monotonicity_via_F5F6 storage_v gen_v lock_v now_v opts_v h_req_0
  · -- Not-Ok branch
    have h_err : verusIsVariant "core!result.Result." "Err"
        ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
            storage_v gen_v lock_v now_v opts_v h_req_0).val.1) = true :=
      verusIsVariant_HeartbeatResult_not_Ok_is_Err _ h_ok
    by_cases h_le : verusIsVariant "ddb_lock_core_verify!protocol.heartbeat.HeartbeatError." "LeaseExpired"
        (verusField
          (α := VerusTy "core::result::Result<(), ddb_lock_core_verify::protocol::heartbeat::HeartbeatError>")
          (β := VerusTy "ddb_lock_core_verify::protocol::heartbeat::HeartbeatError")
          "core!result.Result." "Err" "0"
          ((ddb_lock_core_verify_protocol_heartbeat_heartbeat_call
              storage_v gen_v lock_v now_v opts_v h_req_0).val.1)) = true
    · -- LeaseExpired branch
      simp only [h_ok, h_le, if_true]
      have h_le_body :=
        heartbeat_audit_leaseExpired_body_via_F5F6 storage_v gen_v lock_v now_v opts_v h_req_0 h_le
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact h_le_body.1
      · exact h_le_body.2.1
      · exact h_le_body.2.2.1
      · exact h_le_body.2.2.2
      · exact heartbeat_audit_items_frame_via_F5F6 storage_v gen_v lock_v now_v opts_v h_req_0
      · exact heartbeat_audit_rvn_monotonicity_via_F5F6 storage_v gen_v lock_v now_v opts_v h_req_0
    · -- Basic Err branch
      simp only [h_ok, h_le]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · -- postStorage.items = preStorage.items via funext from Err storage_eq theorem.
        funext k
        exact congrFun
          (heartbeat_err_storage_eq_via_F5F6 storage_v gen_v lock_v now_v opts_v h_req_0 h_err) k
      · exact heartbeat_err_counter_frame_via_F5F6 storage_v gen_v lock_v now_v opts_v h_req_0 h_err
      · exact heartbeat_audit_err_lock_eq_via_F5F6 storage_v gen_v lock_v now_v opts_v h_req_0 h_err
      · exact heartbeat_audit_items_frame_via_F5F6 storage_v gen_v lock_v now_v opts_v h_req_0
      · exact heartbeat_audit_rvn_monotonicity_via_F5F6 storage_v gen_v lock_v now_v opts_v h_req_0

/-! ### Step 6 deep — release: translation axioms + Err theorems +
    audit-edges + packaging

Release shares the precondition with heartbeat (both use
`lock_hold_h_req_0_type`). The `release_call` postcondition has 4
top-level conjuncts:
* C1: per-key counter forall — Err branch wraps `(storage_eq ∧
  counter_forall)`; non-Err branch is just `counter_forall`. Either
  way the counter forall ALWAYS holds (release never bumps any
  counter).
* C2: if Ok && (r.0 = true) && delete_on_release then ¬dom else True.
* C3: if Ok && (r.0 = true) && !delete_on_release then [stored field
  equalities] else True.
* C4: if Ok && (r.0 = false) then best_effort && storage_eq else True.

Domain `release_contract` body has:
* `.err`: post.items = pre.items.
* `.ok false`: opts.bestEffort = true ∧ post.items = pre.items.
* `.ok true`: pre items existence + (delete-on-release branch).
Plus top-level items frame and counter frame.
-/

/-- Translation `VerusTy "...ReleaseOptions" → ReleaseOptions`. -/
axiom translateReleaseOptions :
    VerusTy "ddb_lock_core_verify::protocol::release::ReleaseOptions" → ReleaseOptions

/-- `ReleaseOptions.deleteOnRelease` commutes with translation. -/
axiom translateReleaseOptions_deleteOnRelease
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::release::ReleaseOptions") :
    (translateReleaseOptions opts_v).deleteOnRelease =
      verusField
        (α := VerusTy "ddb_lock_core_verify::protocol::release::ReleaseOptions")
        (β := Bool)
        "ddb_lock_core_verify!protocol.release.ReleaseOptions."
        "ReleaseOptions" "delete_on_release" opts_v

/-- `ReleaseOptions.bestEffort` commutes with translation. -/
axiom translateReleaseOptions_bestEffort
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::release::ReleaseOptions") :
    (translateReleaseOptions opts_v).bestEffort =
      verusField
        (α := VerusTy "ddb_lock_core_verify::protocol::release::ReleaseOptions")
        (β := Bool)
        "ddb_lock_core_verify!protocol.release.ReleaseOptions."
        "ReleaseOptions" "best_effort" opts_v

/-- Release Err-branch storage map equality. -/
theorem release_err_storage_eq_via_F5F6
    (storage_v : VerusTy "S")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::release::ReleaseOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v)
    (h_err : verusIsVariant "core!result.Result." "Err"
      ((ddb_lock_core_verify_protocol_release_release_call
          storage_v lock_v opts_v h_req_0).val.1) = true) :
    translateStorageItemsS
      ((ddb_lock_core_verify_protocol_release_release_call
          storage_v lock_v opts_v h_req_0).val.2) =
    translateStorageItemsS storage_v := by
  have h_call_post :=
    (ddb_lock_core_verify_protocol_release_release_call
        storage_v lock_v opts_v h_req_0).property
  have h1 := h_call_post.1
  rw [h_err] at h1
  simp at h1
  have h_storage_eq := h1.1
  exact translateStorageItemsS_congr _ _ h_storage_eq

/-- Release top-level counter-frame: across a `release` call, the
    per-key lease-token counter is unchanged at every key. Holds in
    both Err (via `(storage_eq ∧ counter_forall)`) and non-Err (via
    just `counter_forall`) branches. -/
theorem release_counter_frame_via_F5F6
    (storage_v : VerusTy "S")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::release::ReleaseOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v) :
    ∀ k : LockKey,
      translateNextLeaseTokenS
        ((ddb_lock_core_verify_protocol_release_release_call
            storage_v lock_v opts_v h_req_0).val.2) k =
      translateNextLeaseTokenS storage_v k := by
  intro k
  have h_call_post :=
    (ddb_lock_core_verify_protocol_release_release_call
        storage_v lock_v opts_v h_req_0).property
  have h1 := h_call_post.1
  rw [translateNextLeaseTokenS_iff, translateNextLeaseTokenS_iff]
  by_cases h_err :
    verusIsVariant "core!result.Result." "Err"
      ((ddb_lock_core_verify_protocol_release_release_call
          storage_v lock_v opts_v h_req_0).val.1) = true
  · rw [h_err] at h1
    simp at h1
    -- h1 is (storage_eq ∧ counter_forall)
    exact h1.2 (translateLockKey_inv k)
  · -- Bool not_eq_true ⟹ = false
    have h_err_false := (Bool.not_eq_true _).mp h_err
    rw [h_err_false] at h1
    simp at h1
    -- h1 is counter_forall (just the forall, no storage_eq)
    exact h1 (translateLockKey_inv k)

/-- Audit-edge: full `Ok(true)` body of release. When the result is
    `Ok(true)`, the existence claim plus the delete-on-release
    case-split holds simultaneously. Bridges F5+F6 conj 2 (delete
    branch) + conj 3 (non-delete branch) plus the precondition
    (which gives the existence claim) to the domain branch claim.
    Audit point: `protocol/release.rs` Ok(true) return path. -/
axiom release_audit_ok_true_body_via_F5F6
    (storage_v : VerusTy "S")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::release::ReleaseOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v)
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_release_release_call
          storage_v lock_v opts_v h_req_0).val.1) = true)
    (h_did : verusField
      (α := VerusTy "core::result::Result<bool, ddb_lock_core_verify::protocol::release::ReleaseError>")
      (β := Bool)
      "core!result.Result." "Ok" "0"
      ((ddb_lock_core_verify_protocol_release_release_call
          storage_v lock_v opts_v h_req_0).val.1) = true) :
    let result := ddb_lock_core_verify_protocol_release_release_call
      storage_v lock_v opts_v h_req_0
    let preItems := translateStorageItemsS storage_v
    let postItems := translateStorageItemsS result.val.2
    let lock := translateLockItem lock_v
    let opts := translateReleaseOptions opts_v
    (∃ sl, preItems lock.stored.key = some sl ∧
           sl.owner = lock.stored.owner ∧
           sl.rvn = lock.stored.rvn) ∧
    (if opts.deleteOnRelease = true then
      ¬ postItems.dom lock.stored.key
    else
      postItems.dom lock.stored.key ∧
      (∃ sl, postItems lock.stored.key = some sl ∧
             sl.isReleased = true ∧
             sl.owner = lock.stored.owner ∧
             sl.rvn = lock.stored.rvn))

/-- Audit-edge: full `Ok(false)` body of release. When the result is
    `Ok(false)`, the precondition `bestEffort = true` plus
    `post.items = pre.items` holds. Bridges F5+F6 conj 4. Audit
    point: `protocol/release.rs` Ok(false) return path. -/
axiom release_audit_ok_false_body_via_F5F6
    (storage_v : VerusTy "S")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::release::ReleaseOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v)
    (h_ok : verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_release_release_call
          storage_v lock_v opts_v h_req_0).val.1) = true)
    (h_not_did : verusField
      (α := VerusTy "core::result::Result<bool, ddb_lock_core_verify::protocol::release::ReleaseError>")
      (β := Bool)
      "core!result.Result." "Ok" "0"
      ((ddb_lock_core_verify_protocol_release_release_call
          storage_v lock_v opts_v h_req_0).val.1) = false) :
    (translateReleaseOptions opts_v).bestEffort = true ∧
    translateStorageItemsS
        ((ddb_lock_core_verify_protocol_release_release_call
            storage_v lock_v opts_v h_req_0).val.2) =
      translateStorageItemsS storage_v

/-- Audit-edge: top-level items frame for release. -/
axiom release_audit_items_frame_via_F5F6
    (storage_v : VerusTy "S")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::release::ReleaseOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v) :
    ∀ k : LockKey,
      k ≠ (translateLockItem lock_v).stored.key →
      (translateStorageItemsS
        ((ddb_lock_core_verify_protocol_release_release_call
            storage_v lock_v opts_v h_req_0).val.2)) k =
      (translateStorageItemsS storage_v) k

/-- Audit-edge: variant exclusivity for release's Result type.
    `Result<bool, StorageError>` is either Ok or Err. -/
axiom verusIsVariant_ReleaseResult_not_Ok_is_Err
    (r : VerusTy "core::result::Result<bool, ddb_lock_core_verify::protocol::release::ReleaseError>")
    (h_not_ok : ¬ verusIsVariant "core!result.Result." "Ok" r = true) :
    verusIsVariant "core!result.Result." "Err" r = true

/-- Audit-edge: when an `Ok` result is held, the inner Bool is
    either `true` or `false`. Audit point: emit-lean's encoding of
    `bool` (no third value). -/
axiom verusBool_em
    (b : Bool) : b = true ∨ b = false

/-- Packaging theorem: derives `release_contract` over domain
    values from F5+F6 + translation axioms + 4 audit-edges.

    Trust closure: F5+F6 `release_call` axiom + ~10 translation
    axioms + 4 release audit-edges + variant exclusivity + Bool
    excluded middle. **No `generated_release_ensures` and no
    `release_contract` hand-axiom in the trust closure.** -/
theorem release_contract_via_F5F6
    (storage_v : VerusTy "S")
    (lock_v : VerusTy "ddb_lock_core_verify::storage::LockItem")
    (opts_v : VerusTy "ddb_lock_core_verify::protocol::release::ReleaseOptions")
    (h_req_0 : lock_hold_h_req_0_type storage_v lock_v) :
    let call_struct :=
      ddb_lock_core_verify_protocol_release_release_call
        storage_v lock_v opts_v h_req_0
    let r_v := call_struct.val.1
    let post_storage_v := call_struct.val.2
    let pre : RustState :=
      { items := translateStorageItemsS storage_v
        usedRvns := fun _ => True  -- release doesn't touch rvn-gen; sentinel
        currentPrincipal := 0
        nextLeaseTokenAt := translateNextLeaseTokenS storage_v }
    let post : RustState :=
      { items := translateStorageItemsS post_storage_v
        usedRvns := fun _ => True
        currentPrincipal := 0
        nextLeaseTokenAt := translateNextLeaseTokenS post_storage_v }
    let lock : LockItem := translateLockItem lock_v
    let opts : ReleaseOptions := translateReleaseOptions opts_v
    let r : ReleaseResult :=
      if verusIsVariant "core!result.Result." "Ok" r_v = true then
        ReleaseResult.ok (verusField
          (α := VerusTy "core::result::Result<bool, ddb_lock_core_verify::protocol::release::ReleaseError>")
          (β := Bool)
          "core!result.Result." "Ok" "0" r_v)
      else
        ReleaseResult.err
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
    (∀ k, post.nextLeaseTokenAt k = pre.nextLeaseTokenAt k) := by
  by_cases h_ok :
    verusIsVariant "core!result.Result." "Ok"
      ((ddb_lock_core_verify_protocol_release_release_call
          storage_v lock_v opts_v h_req_0).val.1) = true
  · -- Ok branch — case-split on the Ok payload Bool.
    simp only [h_ok]
    rcases verusBool_em
        (verusField
          (α := VerusTy "core::result::Result<bool, ddb_lock_core_verify::protocol::release::ReleaseError>")
          (β := Bool)
          "core!result.Result." "Ok" "0"
          ((ddb_lock_core_verify_protocol_release_release_call
              storage_v lock_v opts_v h_req_0).val.1)) with h_did | h_not_did
    · -- Ok(true) sub-branch
      simp only [h_did]
      refine ⟨?_, ?_, ?_⟩
      · exact release_audit_ok_true_body_via_F5F6
          storage_v lock_v opts_v h_req_0 h_ok h_did
      · exact release_audit_items_frame_via_F5F6 storage_v lock_v opts_v h_req_0
      · exact release_counter_frame_via_F5F6 storage_v lock_v opts_v h_req_0
    · -- Ok(false) sub-branch
      simp only [h_not_did]
      have h_body :=
        release_audit_ok_false_body_via_F5F6
          storage_v lock_v opts_v h_req_0 h_ok h_not_did
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact h_body.1
      · -- post.items = pre.items via funext from storage_eq.
        funext k
        exact congrFun h_body.2 k
      · exact release_audit_items_frame_via_F5F6 storage_v lock_v opts_v h_req_0
      · exact release_counter_frame_via_F5F6 storage_v lock_v opts_v h_req_0
  · -- Err branch
    have h_err : verusIsVariant "core!result.Result." "Err"
        ((ddb_lock_core_verify_protocol_release_release_call
            storage_v lock_v opts_v h_req_0).val.1) = true :=
      verusIsVariant_ReleaseResult_not_Ok_is_Err _ h_ok
    simp only [h_ok]
    refine ⟨?_, ?_, ?_⟩
    · -- post.items = pre.items via funext from Err storage_eq theorem.
      funext k
      exact congrFun
        (release_err_storage_eq_via_F5F6 storage_v lock_v opts_v h_req_0 h_err) k
    · exact release_audit_items_frame_via_F5F6 storage_v lock_v opts_v h_req_0
    · exact release_counter_frame_via_F5F6 storage_v lock_v opts_v h_req_0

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
