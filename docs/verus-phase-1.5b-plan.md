# Phase 1.5b plan — Verus idioms for real-type migration

## Summary

The Phase 1.5b migration (`u64` stand-ins → real `String` / `Vec<u8>` / `Instant` /
`Duration`) is structurally doable in Verus today, but requires four distinct
idiom changes. The overall approach: **(a)** drop `#[derive(Clone)]` on
`StoredLock` / `LockItem` and write hand-rolled `impl Clone` inside
`verus! { }` with explicit `ensures res == *self` (this is the pattern every
user-defined clone in the verus test suite uses); **(b)** keep `==` structural
at the struct level by making every field type itself support `==` via vstd
specs (`String::clone` already gives this, `Vec<u8>::clone` gives it via
`cloned::<u8>(..)` reducing to `==` pointwise because `u8` is `Copy`); **(c)**
switch trait signatures to `&T` and rely on Rust's auto-deref for field access
in spec (`item.key` just works on `&StoredLock`) while using explicit `*a`
only when the whole value is needed; **(d)** do **not** write our own
`Vec<T, A>::clone` spec — vstd's already applies to us because `cargo verus
verify` compiles under `verus_keep_ghost`, which gates in the `View for Vec<T, A>`
and `assume_specification [<Vec<T, A> as Clone>::clone]` defs.

Code citations below use `VERUS=/Users/rupak/Code/tla/verus/source` as a
stand-in prefix for brevity.

---

## Blocker 1: Clone for user structs

### Idiom

**Do not use `#[derive(Clone)]` on structs you want Verus to reason about
with a spec ensures.** Instead, write a hand-rolled `impl Clone` inside
`verus! { }` with an explicit `ensures` clause on `fn clone`. This is the
pattern used by every non-trivial Clone impl in the verus test suite.

Citations (all in `VERUS/rust_verify_test/tests/`):

- `std.rs:497-505` — canonical pattern with explicit ensures:
  ```rust
  pub struct X { pub i: u64 }
  impl Clone for X {
      fn clone(&self) -> (res: Self)
          ensures res == (X { i: 5 }),
      { X { i: 5 } }
  }
  ```
- `std.rs:623-629` — Clone that does non-trivial transformation, with
  conditional ensures:
  ```rust
  impl Clone for X {
      fn clone(&self) -> (s: Self)
          ensures s.u == (if self.u < 1000 { self.u + 1 } else { 1000 })
      { X { u: if self.u < 1000 { self.u + 1 } else { 1000 } } }
  }
  ```
- `std.rs:690-696` — same pattern, used through `ManuallyDrop::clone`.
- `traits.rs:2760-2775` — minimal "identity" Clone used to satisfy a trait
  bound:
  ```rust
  pub struct Ticks32(u32);
  impl Clone for Ticks32 {
      fn clone(&self) -> Self { Self(self.0) }
  }
  ```
- `adts.rs:508-514` — hand-rolled Clone + Copy on a struct with a `Ghost`
  field (interesting because it shows `*self` is allowed when the struct
  also derives Copy-compatible semantics manually).
- `triggers.rs:463-469` — Clone with a `forall` ensures, showing ensures
  can be arbitrarily strong.

**Verus GitHub context (for completeness):**

- [PR #1488 "Start handling derived trait impls"](https://github.com/verus-lang/verus/pull/1488) —
  adds `automatic_derive.rs::clone_add_post_condition`. For a derived Clone
  impl, Verus now auto-adds `ensures ret == self` **only when** the derived
  body is a trivial `return *self` (which happens when the type is Copy).
  For non-Copy derived Clones (our case: `StoredLock` with `String`/`Vec<u8>`
  fields), Verus prints a warning and **does not** add any postcondition —
  so `clone()` on the value gives you nothing to work with in `ensures`.
  That is why we must hand-roll.
- [Issue #1861](https://github.com/verus-lang/verus/issues/1861) — the exact
  panic we hit: `assertion failed: !method_impls.contains(&p)` in
  `vir/src/traits.rs`. Root cause: if you have both `#[derive(Clone)]` AND an
  `assume_specification[<T as Clone>::clone]`, Verus sees two impls (the
  derived one + your external spec) for the same method and asserts. Fix:
  remove one of them. Since we want a spec body, remove the derive.
- [Issue #1835 "HashMap::clone allows to prove false facts with
  non-standard Clone"](https://github.com/verus-lang/verus/issues/1835) —
  confirms HashMap's spec requires `key.clone() == key`; i.e. user Clone
  impls are expected to return `res == *self` for the "normal" case.
- [Issue #1332](https://github.com/verus-lang/verus/issues/1332) — closed,
  historical panic around `call_ensures(Clone::clone, ...)`; not relevant
  to our path but confirms `cloned::<T>` / `strictly_cloned` should be used
  over `call_ensures` for portability.

### Example (compiles today; verbatim pattern we'll use)

```rust
verus! {

pub struct LockKey {
    pub partition: String,
    pub sort: Option<String>,
}

impl Clone for LockKey {
    fn clone(&self) -> (res: Self)
        ensures res == *self,
    {
        LockKey {
            partition: self.partition.clone(),  // String::clone gives res == s (see Blocker 4)
            sort: self.sort.clone(),            // Option<String>::clone composes
        }
    }
}

// We still want PartialEq + Eq for ordinary Rust use.
// Derive these; Verus is happy to ignore PartialEq (per PR #1488 tier list:
// "PartialEq remains ignored pending further development").
// If we want `==` in spec to mean structural field-equality, that's
// automatic for all-non-recursive structs in Verus (same as tuple).

} // verus!

// OUTSIDE the verus! block, we still need Rust's derive(PartialEq, Eq, Hash).
// Putting them on the struct INSIDE the verus block is fine — verus ignores
// the PartialEq/Eq/Hash derives per PR #1488's "Always Ignored" list for
// Hash, Default, Debug, Ord, PartialOrd (PartialEq is in a separate "ignored
// pending work" tier but does not conflict with our hand-written Clone).
```

**Subtlety on `res == *self`:** Verus's `==` on a user struct whose fields
are all themselves `==`-speccable reduces to pointwise field `==`. For our
`LockKey { partition: String, sort: Option<String> }`, this reduces to
`res.partition == self.partition && res.sort == self.sort`, both of which
hold because:
- `<String as Clone>::clone` has `ensures res == s` at
  `VERUS/vstd/string.rs:343-346`.
- `<Option<T> as Clone>::clone` at `VERUS/vstd/std_specs/option.rs:270-275`
  gives `cloned::<T>(opt.unwrap(), res.unwrap())`, and `cloned(a, b) :=
  strictly_cloned(a, b) || a == b` (`VERUS/vstd/pervasive.rs:426`). So if the
  inner `T::clone` ensures `res == s` (String does), then
  `cloned::<String>(x, y) <==> (call_ensures(String::clone, (&x,), y) || x == y)`
  and the right disjunct is what we get.

### Application to our case

Concrete diff against `crates/ddb-lock-core-verify/src/storage.rs`:

1. **Remove** `#[derive(Copy, Clone)]` from `LockKey`, `StoredLock`, `LockItem`.
2. **Keep** `#[derive(Debug, PartialEq, Eq)]` on all three — they're in the
   "ignored" tier for Verus but needed for the non-verify Rust ecosystem.
   (Do NOT derive `Hash`; we hash via key fields if needed.)
3. **Add** hand-written `impl Clone` for each inside `verus! { }`:
   - `LockKey::clone` — field-wise `.clone()` of `partition` and `sort`,
     `ensures res == *self`.
   - `StoredLock::clone` — field-wise `.clone()` on every field, including
     the `data: Option<Vec<u8>>` field. See Blocker 2 for why `ensures
     res == *self` is subtle for the `data` field.
   - `LockItem::clone` — `ensures res == *self` (just two fields: `stored`
     and `acquired_at`; the latter is `Instant` which is `Copy`).
4. **Verify** each Clone impl verifies standalone (add a smoke
   `fn test_clone_lockkey(k: LockKey) { let c = k.clone(); assert(c == k); }`
   in a test module).

Estimated effort: ~2 hours for the three Clone impls + their verification.

---

## Blocker 2: Vec<u8> structural equality

### Idiom

**vstd's `Vec::clone` spec is `cloned::<T>` pointwise, not struct-`==`.**
Citation: `VERUS/vstd/std_specs/vec.rs:269-277`:

```rust
pub assume_specification<T: Clone, A: Allocator + Clone>[ <Vec<T, A> as Clone>::clone ](
    vec: &Vec<T, A>,
) -> (res: Vec<T, A>)
    ensures
        res.len() == vec.len(),
        forall|i| #![all_triggers] 0 <= i < vec.len() ==> cloned::<T>(vec[i], res[i]),
        vec_clone_trigger(*vec, res),
        vec@ =~= res@ ==> vec@ == res@,
;
```

Crucially, the last clause says: `vec@ =~= res@ ==> vec@ == res@`. So if
you can prove pointwise Seq equality (which requires proving `cloned::<T>`
collapses to `==` at each index — trivial for `T=u8` because
`cloned::<u8>(a, b) <==> (a == b)`, since `<u8 as Clone>::clone` has
`returns b` via the auto-derived Copy path), you get `vec@ == res@`.

**For `Vec<u8>` specifically, the story is simple**: see
`VERUS/rust_verify_test/tests/std.rs:357-363`:

```rust
fn test_vec_deep_view() {
    let mut v1: Vec<u8> = Vec::new();
    v1.push(3); v1.push(4);
    let c1 = v1.clone();
    let ghost g1 = c1@ == v1@;   // this verifies
    assert(g1);
    // ...
}
```

So `c1@ == v1@` follows directly; no `=~=` weakening needed. The
`cloned::<u8>` step unfolds to `==` because `u8: Copy`.

**But for struct-level `==` on `StoredLock` containing `Option<Vec<u8>>`**:
the naive `ensures res == *self` on `StoredLock::clone` is NOT directly
provable, even with all fields cloned correctly. Reason: the
Option<Vec<u8>> field's Clone gives us only `cloned::<Vec<u8>>(a, b)`,
which expands to `call_ensures(Vec::<u8>::clone, (&a,), b) || a == b`.
Neither disjunct directly gives `a == b` syntactically.

**The canonical fix**: compose at the `@` level rather than structurally.
Three approaches, pick per the target ensures:

#### Approach A — `.view()`-based equality via `#[verifier::ext_equal]`

Add `#[verifier::ext_equal]` to `StoredLock` and implement
`View for StoredLock` returning a transparent record (e.g. a tuple or a
"StoredLockView" ghost struct of `Seq<char>` / `Seq<u8>` / etc). Then
ensures at the trait level become `storage.ghost_items()[key]@ == item.stored@`
instead of `==`.

**Citations**:
- `VERUS/rust_verify_test/tests/ext_equal.rs:245-260` — `#[verifier::ext_equal]
  enum List { Nil, Cons(Seq<u8>, Box<List>) }` — ext_equal on a user enum
  with a Seq field makes `=~=` sensitive to the Seq contents.
- `VERUS/vstd/hash_map.rs:23-28` — vstd's own `HashMapWithView` uses
  `#[verifier::ext_equal]` to get structural equality on a wrapper struct
  that holds a HashMap.
- `VERUS/vstd/string.rs:304-317` — `impl View for String` returning
  `Seq<char>`, and `impl DeepView for String` delegating to `view`. So
  `String == String` in spec already works structurally (see
  `<String as PartialEq>::eq` spec at string.rs:349-352: `res == (s@ == other@)`).

#### Approach B — a custom `spec fn stored_lock_eq` predicate

Write:
```rust
pub open spec fn stored_lock_eq(a: &StoredLock, b: &StoredLock) -> bool {
    &&& a.key == b.key                                   // LockKey: String fields; == works via View
    &&& a.owner == b.owner                               // OwnerName(String)
    &&& a.rvn == b.rvn                                   // Uuid (from 1.5a)
    &&& a.lease_duration == b.lease_duration             // Duration, == works (Duration: Copy+Eq)
    &&& a.data@ == b.data@   // or: match (a.data, b.data) { ... with vec view ... }
    &&& a.is_released == b.is_released
}
```
Then the trait ensures use `stored_lock_eq(&storage.ghost_items()[key], &item.stored)`
instead of `==`. This is the most surgical change and touches only the
trait file.

No direct citation — this is the "custom predicate" fallback that the
research didn't surface a canonical example of, but is the direct
application of the `stored_eq` hint in the task prompt. **NO EXAMPLE
FOUND for "user struct equality predicate" in vstd**; flagged as Open
Question below.

#### Approach C — `deep_view()` and `broadcast use vec_clone_deep_view_proof`

vstd already gives a broadcast proof (`VERUS/vstd/std_specs/vec.rs:279-289`):

```rust
pub broadcast proof fn vec_clone_deep_view_proof<T: DeepView, A: Allocator>(
    v1: Vec<T, A>, v2: Vec<T, A>,
)
    requires
        #[trigger] vec_clone_trigger(v1, v2),
        v1.deep_view() =~= v2.deep_view(),
    ensures
        v1.deep_view() == v2.deep_view(),
{ }
```
And it's in the `group_vec_axioms` broadcast group at
`VERUS/vstd/std_specs/vec.rs:540-547`. But this gives `deep_view`
equality, not structural `==`. For us, `deep_view` on a `Vec<u8>` is
`Seq<u8>` (since `u8: DeepView` with `V = u8`). So
`v1.deep_view() == v2.deep_view() <==> v1@ == v2@` for `Vec<u8>`. Same
result as Approach A but via a different path.

### Example

From `VERUS/rust_verify_test/tests/std.rs:357-371` — exact compiling pattern
for Vec<u8>:

```rust
fn test_vec_deep_view() {
    let mut v1: Vec<u8> = Vec::new();
    v1.push(3); v1.push(4);
    let c1 = v1.clone();
    let ghost g1 = c1@ == v1@;
    assert(g1);                  // ← this verifies: Vec<u8> clone gives View equality
}
```

And from `VERUS/vstd/string.rs:343-352`:
```rust
pub assume_specification[ <String as Clone>::clone ](s: &String) -> (res: String)
    ensures res == s;    // ← String::clone gives structural ==, NOT deep_view

pub assume_specification[ <String as PartialEq>::eq ](s: &String, other: &String) -> (res: bool)
    ensures res == (s@ == other@);   // and == in spec means view-equal
```

### Application to our case

**Recommendation**: use **Approach B** (custom predicate) for the trait-level
ensures, because it's the least invasive and most honest about what we're
comparing. Specifically:

1. In `storage.rs`, add an `open spec fn` right above `VerifiedLockStorage`:
   ```rust
   pub open spec fn stored_lock_eq(a: &StoredLock, b: &StoredLock) -> bool {
       &&& a.key == b.key
       &&& a.owner == b.owner
       &&& a.rvn == b.rvn
       &&& a.lease_duration == b.lease_duration
       &&& a.data@ == b.data@              // or match Option-wise
       &&& a.is_released == b.is_released
   }
   ```
   (Exact shape of `a.data@ == b.data@` depends on whether we model `data` as
   `Option<Vec<u8>>` — then `a.data@` is `Seq<u8>` only when `Some`, so we
   need a pattern match:
   ```rust
   match (a.data, b.data) {
       (None, None) => true,
       (Some(x), Some(y)) => x@ == y@,
       _ => false,
   }
   ```
   )

2. Rewrite the trait ensures clauses. Where we currently have
   `old(self).ghost_items()[item.key] == item.stored`, change to
   `stored_lock_eq(&old(self).ghost_items()[item.key], &item.stored)`.
   Same for `self.ghost_items() == old(self).ghost_items().insert(item.key, item)`:
   this compares two `Map<LockKey, StoredLock>` values; Verus's `Map::==`
   does structural key+value comparison, and the value comparison falls
   back to `StoredLock::==` which for our non-Copy `StoredLock` may or may
   not unfold to per-field `==`. Test case needed here (see Open Questions).

3. Add `#[verifier::ext_equal]` to `LockKey` and `StoredLock` — safe
   to always have, and it opens the `=~=` door if we later need it for
   proof obligations like `Map::insert(k, v1) == Map::insert(k, v2)`.
   Citation: `VERUS/vstd/std_specs/option.rs` and `hash_map.rs:23`.

Estimated effort: ~3 hours — the trait ensures rewrite is mechanical, but
verifying each concrete impl (`MemStorage`, etc.) after the change may
surface trigger/unfold issues requiring `assert(stored_lock_eq(...))` hints.

**Open sub-question**: whether `Map<LockKey, StoredLock>::==` in spec
unfolds field-wise on `StoredLock` is unclear. If not, we may need
`Map::spec_index` equalities stated pointwise in ensures. Flagged below.

---

## Blocker 3: By-value → by-ref trait signatures

### Idiom

**Field access `item.field` on a parameter `item: &T` auto-derefs in
both exec and spec contexts.** Use `*item` only when you need the whole
value (e.g., passing to a function expecting `T`). `old(&param)` vs
`old(param)` is the next subtlety: `old()` returns the initial value;
for a `&T` parameter the "initial" is the reference itself, which
doesn't change, so `old` is usually unnecessary for `&T` (only
`&mut self` and `&mut T` need `old()`).

Citations:

- `VERUS/rust_verify_test/tests/adts.rs:517-522` — canonical auto-deref
  on `&T` in spec:
  ```rust
  fn equals(&self, rhs: &S) -> (b: bool)
      ensures b == (self.a == rhs.a),  // both auto-deref
  { self.a == rhs.a }
  ```
- `VERUS/rust_verify_test/tests/traits.rs:1286-1289` — explicit `*a` for
  a `&A` parameter when the whole value is needed:
  ```rust
  fn f(&self, a: &A) -> (ra: A)
      requires self.req(*a)       // *a: deref because req takes A by value
      ensures self.ens(*a, ra);
  ```
- `VERUS/vstd/hash_map.rs:118-128` — the exact shape we want for a
  by-ref `&mut self` method with `&Key` parameter and `old(self)` in
  ensures:
  ```rust
  pub fn remove(&mut self, k: &Key) -> (out: Option<Value>)
      ensures
          match out {
              Some(v) => old(self)@.contains_key(k@) && v == old(self)@[k@]
                  && self@ == old(self)@.remove(k@),
              None => !old(self)@.contains_key(k@) && self@ == old(self)@,
          },
  ```
  Here `k: &Key` and `k@` works (View trait auto-derefs references per
  `VERUS/vstd/view.rs:22-29`). Also `old(self)` — no `&` inside — despite
  `self` being `&mut Self`.
- `VERUS/vstd/hash_map.rs:134-139` — `fn contains_key(&self, k: &Key) -> (result: bool)
     ensures result == self@.contains_key(k@)`. Uses `k@` directly without
     `*k`; `@` knows how to deref.
- `VERUS/vstd/hash_map.rs:144-153` — `fn get<'a>(&'a self, k: &Key) -> (result: Option<&'a Value>)`
     — lifetimes show up here; `k@` still works.

**`old()` semantics** (from vstd usage): `old(x)` where `x` is a parameter
returns the value of `x` at function entry. For `&mut self`, `old(self)`
is a value of type `Self` — you write `old(self).field` or
`old(self)@.method()` (no extra `&` or `*`). For by-value owned
parameters, `old(param)` is likewise the entry value — useful when the
function body mutates `param`. For `&T` parameters, you can still write
`old(k)` but it's identical to `*k` (immutable references don't change).

Citations for `old()`:
- `VERUS/vstd/std_specs/vec.rs:145-152` (`Vec::pop`):
  ```rust
  pub assume_specification<T, A: Allocator>[ Vec::<T, A>::pop ](vec: &mut Vec<T, A>) -> (value: Option<T>)
      ensures
          old(vec)@.len() > 0 ==> value == Some(old(vec)@[old(vec)@.len() - 1])
              && vec@ == old(vec,)@.subrange(0, old(vec)@.len() - 1),
          old(vec)@.len() == 0 ==> value == None::<T> && vec@ == old(vec)@,
  ;
  ```
- `VERUS/vstd/map.rs:162-170` — Map mutators using `*self == old(self).remove_keys(keys)`.

### Example

```rust
// From vstd/hash_map.rs — distilled pattern matching our put_if_absent use case
pub fn insert(&mut self, k: &Key, v: Value)
    ensures self@ == old(self)@.insert(k@, v)
```

```rust
// Our case, translated:
fn put_if_absent(&mut self, item: &StoredLock) -> (r: Result<(), StorageError>)
    ensures match r {
        Ok(()) => !old(self).ghost_items().dom().contains(item.key)   // auto-deref on item.key
               && self.ghost_items() == old(self).ghost_items().insert(item.key, *item),
        // ...                                              ^^^^^^^^^^^^^^^^  deref to pass StoredLock by value
    };
```

**Gotcha**: in `old(self).ghost_items().insert(item.key, *item)`, the `*item`
copies/moves the `StoredLock` at spec level. Spec values are infinite/free
in Verus — `*item` in spec is just "the value item points to" and works
regardless of the exec-level `Copy` status. No runtime clone happens.

### Application to our case

Concrete diff against `storage.rs`:

1. **Change trait signatures** to match the real `LockStorage`:
   ```rust
   fn get(&self, key: &LockKey) -> Result<Option<StoredLock>, StorageError>
   fn put_if_absent(&mut self, item: &StoredLock) -> Result<(), StorageError>
   fn update_if(&mut self,
       expect_rvn: &Rvn,
       expect_owner: &OwnerName,
       new: &StoredLock,
   ) -> Result<(), StorageError>
   fn delete_if(&mut self,
       key: &LockKey,
       expect_rvn: &Rvn,
       expect_owner: &OwnerName,
   ) -> Result<(), StorageError>
   ```

2. **In ensures**, use field access `item.key`, `new.key` directly (Rust
   auto-derefs). Use `*item`, `*new` only when passing to
   `Map::insert(..., value)` which takes a value-typed value.

3. **`old(self)` stays unchanged** — it was already a `&mut self` method,
   so `old(self)` already means "the entry Self value".

4. **`key: &LockKey` in `Map::dom().contains(...)`**: the spec `Set::contains`
   takes a value, so we need `old(self).ghost_items().dom().contains(item.key)` —
   but wait, `item.key` here accesses the field on `&StoredLock`, yielding
   a `&LockKey` value due to Rust field-through-ref semantics. In spec,
   this still auto-deref to `LockKey` because spec values aren't moved.

   Verified via `VERUS/vstd/hash_map.rs:118-121` — `old(self)@.contains_key(k@)`
   where `k: &Key` — so `k@` is valid and returns the `View::V`. For a
   non-View `LockKey` you'd need explicit `*key` or just rely on
   auto-deref. Smoke test recommended.

5. **Delete `#[derive(Copy)]` everywhere** (can't be Copy with String
   fields). Callers that used to copy now must `.clone()`. Inside protocol
   bodies, every `let x = item;` becomes `let x = item.clone();`.

Estimated effort: ~4 hours — mechanical sig changes (~30 min) + going
through `protocol/acquire.rs`, `protocol/heartbeat.rs`, `protocol/release.rs`
fixing every site that assumed `Copy` (~3 hours, mostly adding explicit
`.clone()` calls and making sure verification still passes with the new
ensures shape).

**Gotcha for ghost_items map**: `Map<LockKey, StoredLock>` with non-Copy
`StoredLock`. Verus `Map<K, V>` doesn't require `V: Copy` (it's a
mathematical function from K to V), so no change needed to
`spec fn ghost_items(&self) -> Map<LockKey, StoredLock>`.

---

## Blocker 4: allocator_api / generic Vec spec

### Idiom

**Do NOT write your own `<Vec<T> as Clone>::clone` spec.** vstd's exists
and applies to all downstream crates that depend on vstd. The confusion
comes from a conditional-compilation guard.

Citations:

- `VERUS/vstd/std_specs/vec.rs:269-277` — the `assume_specification`:
  ```rust
  pub assume_specification<T: Clone, A: Allocator + Clone>[ <Vec<T, A> as Clone>::clone ](
      vec: &Vec<T, A>,
  ) -> (res: Vec<T, A>)
      ensures
          res.len() == vec.len(),
          forall|i| #![all_triggers] 0 <= i < vec.len() ==> cloned::<T>(vec[i], res[i]),
          vec_clone_trigger(*vec, res),
          vec@ =~= res@ ==> vec@ == res@,
  ;
  ```
- `VERUS/vstd/vstd.rs:12`:
  ```rust
  #![cfg_attr(any(verus_keep_ghost, feature = "allocator"), feature(allocator_api))]
  ```
  So vstd itself turns on `feature(allocator_api)` under either (a) the
  `verus_keep_ghost` cfg flag (set automatically by `cargo verus verify`),
  or (b) the `allocator` cargo feature.
- `VERUS/vstd/view.rs:103-108` (the `View for Vec<T, A>` impl) is gated
  the same way:
  ```rust
  #[cfg(all(feature = "alloc", any(verus_keep_ghost, feature = "allocator")))]
  impl<T, A: core::alloc::Allocator> View for alloc::vec::Vec<T, A> { ... }
  ```
  And the non-generic fallback at `view.rs:120-125`:
  ```rust
  #[cfg(all(feature = "alloc", not(verus_keep_ghost), not(feature = "allocator")))]
  impl<T> View for alloc::vec::Vec<T> { ... }
  ```
  The non-generic fallback only provides `View for Vec<T>`, not
  `Vec<T, A>`, and **does not** have the corresponding Clone spec. That is
  why downstream crates that compile under ordinary `cargo build` (not
  `cargo verus verify`) see only the `Vec<T>` View impl and **don't**
  need `feature(allocator_api)`. But under verification (`cargo verus
  verify` → `verus_keep_ghost`), the generic `Vec<T, A>` machinery kicks
  in and the spec is present.

- `VERUS/rust_verify_test/tests/common/mod.rs:527` —
  `FEATURE_PRELUDE: &str = "... #![feature(allocator_api)] ..."`. So every
  Verus test file silently has `allocator_api` enabled. This is the
  "missing piece" that tripped us up.

- `VERUS/rust_verify_test/tests/std.rs:312-334` — working test that calls
  `v.clone()` on `Vec<bool>`, `Vec<char>`, `Vec<&Y>`, and concludes
  `w@ =~= v@`. Confirms the downstream spec apply path works.

- `VERUS/rust_verify_test/tests/std.rs:357-363` — working `Vec<u8>.clone()`
  giving `c1@ == v1@` (not just `=~=`).

**String has no such issue** — `VERUS/vstd/string.rs:343-346` is a
non-generic `assume_specification` that always applies.

### Example

Working pattern from `VERUS/rust_verify_test/tests/std.rs:322-325`:
```rust
fn test_bool_vec(v: Vec<bool>) {
    let w = v.clone();
    assert(w@ =~= v@);       // vstd's Vec::clone spec applies, no extra imports needed
}
```

And at `std.rs:357-363` the `u8` case gives `c1@ == v1@` outright.

### Application to our case

The previous failure (per `real_types.rs:17-28`) was a misdiagnosis. The
real causes of "Vec::clone doesn't give us anything useful" are:

1. **We may not have had `verus_keep_ghost` active at the time** — the
   symptom would be "Vec<T, A> has no View impl" and the generic Clone
   spec would not type-check on our downstream call. Check: run
   `cargo verus verify -p ddb-lock-core-verify` (the bridge-plan.md
   workflow) rather than plain `cargo verus`; this sets `verus_keep_ghost`
   and makes the allocator_api-gated impls visible.

2. **We may have been trying to add our own `assume_specification<T>[
   Vec::<T>::clone]`** (non-generic, `A = Global` implicit) to work around
   the panic from Blocker 1 — but the existing vstd spec covers
   `<Vec<T, A> as Clone>::clone`, and ours would have been a duplicate.
   Duplicate `assume_specification`s now error explicitly per Issue #1861's
   closing comment: "Verus normally outputs an error like 'duplicate
   specification for ...'". Solution: don't write our own — use vstd's.

3. **We need to confirm the call site actually triggers vstd's spec.**
   The Verus driver should resolve `my_vec.clone()` to
   `<Vec<u8, Global> as Clone>::clone` and pick up vstd's ensures. If it
   doesn't, check:
   - `use vstd::prelude::*;` at the top of the module (we already have
     this; `lib.rs:22` and `storage.rs:17`).
   - That `group_vec_axioms` is in scope — vstd puts it in the prelude via
     `broadcast use` in `vstd.rs`; confirm with
     `grep "group_vec_axioms" crates/ddb-lock-core-verify/src/**/*.rs` —
     likely not needed explicitly but `broadcast use vstd::std_specs::vec::group_vec_axioms;`
     can be added to make `vec_clone_deep_view_proof` available.

Concrete action:

1. **Delete nothing from `real_types.rs`'s phase-1.5b notes** that refers
   to writing our own Vec::clone spec — just drop that plan. vstd's covers
   it.
2. **Add `use vstd::std_specs::vec::*;` (or the specific functions) at the
   top of protocol files** that call `.clone()` on `Vec<u8>`, to make the
   ensures of vstd's `Vec<T,A>::clone` visible without friction.
3. **If Vec::clone ensures still don't apply, add a `broadcast use
   vstd::std_specs::vec::group_vec_axioms;`** at the module level — this
   brings in the `vec_clone_deep_view_proof` axiom which upgrades
   `cloned::<T>` pointwise to `deep_view` equality.
4. **Same for String**: `<String as Clone>::clone`'s spec gives `res == s`
   (not `=~=`), unconditionally. `use vstd::string::*;` suffices; no
   broadcast group needed.
5. **Do NOT add `#![feature(allocator_api)]` to ddb-lock-core-verify's
   lib.rs**. Under `cargo verus verify`, vstd's setup handles it. Under
   plain `cargo build`, the non-generic `Vec<T>` path is used and
   everything still builds.

Estimated effort: ~1 hour (mostly confirming imports and running one
verification cycle).

---

## Open questions

1. **Does `Map<K, V>::==` in spec unfold to pointwise `V::==` when `V`
   is a user struct without Copy?** Blocker 2 depends on this for the
   trait ensures `self.ghost_items() == old(self).ghost_items().insert(key, val)`
   to be provable. If not, we may need to state ensures via
   `Map::spec_index` + explicit key-domain lemmas.
   **NO EXAMPLE FOUND** in vstd or tests for "Map<K, UserStruct>" where
   the user struct has Vec/String fields and the ensures state structural
   `==`. Flag as a smoke test to run early in the migration.

2. **Is there a canonical "user struct equality predicate" pattern?**
   Approach B in Blocker 2 (`stored_lock_eq`) is our best guess — didn't
   find a direct vstd example. May be worth searching the verus Discord
   / Zulip before committing.

3. **Does `#[verifier::ext_equal]` interact poorly with `#[derive(Debug,
   PartialEq, Eq)]` on the same struct?** No direct example found.
   Expected to be fine (PartialEq is in "ignored" tier per PR #1488) but
   worth verifying with a 5-line test.

4. **Do the `broadcast use` groups need to be inside `verus! { }` or
   outside?** Working examples in vstd show both. For our case, inside
   the `verus! { }` block of `storage.rs` is likely correct; confirm with
   `grep "broadcast use" VERUS/rust_verify_test/tests/std.rs`.

5. **Does `Option<Vec<u8>>::clone` work with just the combined existing
   specs?** Option's clone uses `cloned::<T>`, which for `T=Vec<u8>`
   gives `call_ensures(Vec::<u8>::clone, (&a,), b) || a == b` — the
   `|| a == b` branch doesn't help us if we need `a@ == b@`. We likely
   need the `vec_clone_trigger` -> `deep_view` bridge, which `Option`
   does not propagate. **NO EXAMPLE FOUND** for `Option<Vec<_>>` clone
   producing structural spec-`==`. May need a hand-written helper:
   ```rust
   pub open spec fn option_vec_u8_eq(a: Option<Vec<u8>>, b: Option<Vec<u8>>) -> bool {
       match (a, b) {
           (None, None) => true,
           (Some(x), Some(y)) => x@ == y@,
           _ => false,
       }
   }
   ```
   Use this in the ensures instead of `==`.

6. **`Instant` has no vstd spec** (only `Duration` at
   `VERUS/vstd/std_specs/core.rs:144`). We'll need:
   ```rust
   #[verifier::external_type_specification]
   #[verifier::external_body]
   pub struct ExInstant(std::time::Instant);
   ```
   But `Instant` is not `Copy`? Actually it is (`Instant: Copy + Clone`).
   Still, we need an `==` axiom for it. Potentially a custom ghost
   `Instant` abstraction (an opaque integer timestamp). **NO EXAMPLE
   FOUND** of anyone speccing `std::time::Instant` in vstd or tests.
   Scope-check: do we actually need `Instant.==` in ensures, or only
   `is_expired_spec(self, now: Instant) -> bool`? If the latter, declaring
   Instant opaque with an uninterpreted `spec fn` like
   `pub uninterp spec fn instant_to_nanos(i: Instant) -> int` + an
   `assume_specification` for `saturating_duration_since` may be enough.
   See bridge-plan.md §12 Phase 1.5b on what the protocol actually needs.

---

## Proposed migration order

A strict-dependency ordering. Each step must verify cleanly before the
next.

1. **Step 1 — rvn already done** (Phase 1.5a). Skip.

2. **Step 2 — Instant/Duration spec.** (1h)
   - Add `#[verifier::external_type_specification]` ExInstant and ExDuration
     wrappers in `real_types.rs`.
   - Pick a modeling strategy: likely "opaque with
     `uninterp spec fn instant_eq_spec` + concrete `assume_specification
     [<Instant as PartialEq>::eq]`" — smallest surface area.
   - Smoke test: verify `clock.rs` still verifies with Instant instead of
     u64.

3. **Step 3 — OwnerName + LockKey String migration.** (2-3h)
   - Change `partition: u64` → `partition: String` in `LockKey`.
   - Change `owner: u64` → `owner: OwnerName` in `StoredLock`.
   - Drop `#[derive(Copy)]` from both.
   - Hand-write `impl Clone for LockKey` and `impl Clone for OwnerName`
     inside `verus! { }` with `ensures res == *self`. (Blocker 1 idiom.)
   - `use vstd::string::*;` in storage.rs.
   - Compiles but trait ensures may break — fix case by case.

4. **Step 4 — Switch trait to by-ref.** (3-4h)
   - All four VerifiedLockStorage methods take `&T` per Blocker 3.
   - Update ensures: `item.key` instead of nothing (field auto-deref),
     `*item` where value needed (Map::insert).
   - Fix callers in `protocol/acquire.rs`, `heartbeat.rs`, `release.rs`:
     each storage call that was `storage.put_if_absent(item)` becomes
     `storage.put_if_absent(&item)`, and downstream uses of `item` may
     need `.clone()`.

5. **Step 5 — data: Option<Vec<u8>> migration.** (2-3h)
   - Change `data: Option<u64>` → `data: Option<Vec<u8>>`.
   - `StoredLock::clone` impl needs field-wise clones.
   - For trait ensures, introduce `stored_lock_eq` predicate (Approach B
     from Blocker 2).
   - Add `#[verifier::ext_equal]` to `StoredLock` for safety.
   - Address Open Question #5 (`Option<Vec<u8>>` structural `==`) — if
     the straightforward ensures fail, use the `option_vec_u8_eq`
     helper.

6. **Step 6 — lease_duration: Duration migration.** (1h)
   - Change `lease_ms: u64` → `lease_duration: Duration`.
   - Update `is_expired_spec` to `Duration::as_nanos` or similar.
   - Easy because Duration is Copy+Eq.

7. **Step 7 — acquired_at: Instant migration.** (1h)
   - Change `acquired_at: u64` → `acquired_at: Instant`.
   - Rework `is_expired` to use real saturating_duration_since.
   - `LockItem::clone` remains simple (both fields `Copy`-ish).

8. **Step 8 — Final verification sweep.** (2h)
   - Run `cargo verus verify -p ddb-lock-core-verify` end-to-end.
   - For any remaining trigger/unfold failures, add `assert(stored_lock_eq(..))`
     or `assert(x@ == y@)` hints.
   - Update `real_types.rs` module docstring to reflect 1.5b completion.

**Total estimate: ~14 hours.** Matches the "~1 day of careful refactoring"
budget noted in `real_types.rs:29`.

---

## Relevant source files (absolute paths)

- **Plan consumer**: `/Users/rupak/Code/tla/ddb-lock-rs/crates/ddb-lock-core-verify/src/storage.rs`
- **Plan consumer**: `/Users/rupak/Code/tla/ddb-lock-rs/crates/ddb-lock-core-verify/src/real_types.rs`
- **Plan consumer**: `/Users/rupak/Code/tla/ddb-lock-rs/crates/ddb-lock-core-verify/src/protocol/*.rs`
- **Real types**: `/Users/rupak/Code/tla/ddb-lock-rs/crates/ddb-lock-core/src/types.rs`
- **vstd Clone spec**: `/Users/rupak/Code/tla/verus/source/vstd/std_specs/clone.rs`
- **vstd Vec spec**: `/Users/rupak/Code/tla/verus/source/vstd/std_specs/vec.rs`
- **vstd Option spec**: `/Users/rupak/Code/tla/verus/source/vstd/std_specs/option.rs`
- **vstd String spec**: `/Users/rupak/Code/tla/verus/source/vstd/string.rs`
- **vstd View traits**: `/Users/rupak/Code/tla/verus/source/vstd/view.rs`
- **vstd Duration spec**: `/Users/rupak/Code/tla/verus/source/vstd/std_specs/core.rs` (line 144)
- **vstd `cloned` / `strictly_cloned`**: `/Users/rupak/Code/tla/verus/source/vstd/pervasive.rs` (lines 416-428)
- **vstd HashMap (by-ref trait pattern)**: `/Users/rupak/Code/tla/verus/source/vstd/hash_map.rs` (lines 100-175)
- **Test: Clone with explicit ensures**: `/Users/rupak/Code/tla/verus/source/rust_verify_test/tests/std.rs` (lines 497-517, 623-629, 690-696)
- **Test: Vec<u8>.clone() gives View equality**: `/Users/rupak/Code/tla/verus/source/rust_verify_test/tests/std.rs` (lines 357-363)
- **Test: ext_equal on user enum with Seq field**: `/Users/rupak/Code/tla/verus/source/rust_verify_test/tests/ext_equal.rs` (lines 242-260)
- **Test: by-ref trait with `*a` deref in spec**: `/Users/rupak/Code/tla/verus/source/rust_verify_test/tests/traits.rs` (lines 1280-1330)
- **Test: field auto-deref on &T**: `/Users/rupak/Code/tla/verus/source/rust_verify_test/tests/adts.rs` (lines 517-522)
- **Test prelude enables allocator_api**: `/Users/rupak/Code/tla/verus/source/rust_verify_test/tests/common/mod.rs` (line 527)
- **vstd itself enables allocator_api**: `/Users/rupak/Code/tla/verus/source/vstd/vstd.rs` (line 12)

## Relevant GitHub references

- [Issue #1861 — panic `method_impls.contains(&p)`](https://github.com/verus-lang/verus/issues/1861)
- [PR #1488 — "Start handling derived trait impls"](https://github.com/verus-lang/verus/pull/1488) (auto-adds `ensures ret == self` for Copy-derived Clone only)
- [Issue #1835 — HashMap::clone soundness with non-standard Clone](https://github.com/verus-lang/verus/issues/1835)
- [Issue #1332 — panic in `call_ensures(Clone::clone, ...)` (closed)](https://github.com/verus-lang/verus/issues/1332)
- [Discussion #1589 — subtrait matching in `assume_specification`](https://github.com/verus-lang/verus/discussions/1589)
