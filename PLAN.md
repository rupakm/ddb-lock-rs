# ddb-lock-rs Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** A Rust reimplementation of the Amazon DynamoDB lock client (lease-based distributed lock) with a clean storage-layer abstraction, in-memory mock for integration/concurrency testing, parity with the Java client's public surface, and Leslie-model extensions so the implementation can later be proved correct via the Verus→Lean bridge.

**Architecture:**
- Two-crate workspace at `/Users/rupak/Code/tla/ddb-lock-rs/`: `ddb-lock-core` (pure protocol, no I/O) + `ddb-lock-client` (threaded client built on core). Plus two adapters: `ddb-lock-memory` (in-memory `LockStorage`) and `ddb-lock-dynamodb` (AWS SDK impl).
- `LockStorage` trait is low-level DynamoDB-shaped CRUD-with-conditions; protocol logic is generic over `S: LockStorage, C: Clock`. High-level trait (e.g. `try_acquire`) is deferred as a future extension.
- Sync-only in core (matches Java model, keeps Verus port tractable). Async wrapper is a later concern.
- State-machine-shaped protocol functions named to match Leslie's `MsgLeaseLock` actions so the Verus→Lean bridge has a 1-to-1 mapping when we port later.

**Tech Stack:** Rust stable (edition 2021), `uuid`, `thiserror`, `bytes`, `parking_lot`, `tokio` (in DynamoDB adapter only), `aws-sdk-dynamodb`, `testcontainers` (DynamoDB Local). Lean 4 v4.27 with mathlib for Track B.

**Scope note — two independent tracks:**
- **Track A** (Tasks A0–A26): Rust crate `ddb-lock-rs`. Independently executable.
- **Track B** (Tasks B1–B8): Leslie `MsgLeaseLock` extension adding `processHeartbeat` and reproving `MsgNetInv` + forward simulation. Independently executable; touches `/Users/rupak/Code/tla/leslie/` only.

Tracks can be executed in parallel. Track A does not depend on Track B landing, and vice versa.

---

# Implementation Status (updated 2026-04-17)

## Track A — complete (A0–A26)

**Done:** all 27 Track A tasks landed on branch `main` at `/Users/rupak/Code/tla/ddb-lock-rs/`. **43 tests green** in `cargo test --workspace` (plus 2 `#[ignore]`d DynamoDB Local tests + 3 extra under `--features trace`). `cargo fmt --check` and `cargo clippy --workspace --all-targets -- -D warnings` both clean. Zero `unsafe`. Four-crate workspace + `examples/` member.

| # | Task | Commit | Notes |
|---|------|--------|-------|
| A0 | Workspace scaffolding | `25f1c78` | |
| A1 | Core types | `706d052` | |
| A2 | Clock trait | `d94a3f9` | |
| A3 | LockStorage trait | `3f9a1b6` | |
| — | Trim lib.rs forward-refs | `8cbfd27` | Drops per-task comment/restore dance; each task now grows lib.rs. |
| A4 | MemStorage | `acc1e60` | |
| A5 | MockClock | `61f4faa` | |
| A6 | Options | `8580b88` | |
| A7 | Errors | `7cc9b99` | |
| A8 | `protocol::acquire` new + soft-released | `7ce0c26` | |
| A9 | `protocol::acquire` stale + poll | `d286e57` | |
| A10 | `protocol::heartbeat` | `96bb46d` | |
| A11 | `protocol::release` | `0d505f5` | |
| — | `cargo fmt` + RVN-preservation assertion | `823590d` | |
| A12 | `LockClient` scaffold + `OwnedLock` | `99ceea1` | See design delta #1. |
| — | Remove sentinel inheritance | `1505ff1` | See design delta #2. |
| A13 | Background heartbeat thread | `e209e13` | |
| A14 | Reentrant acquire with refcount | `0f17e95` | |
| A15 | SessionMonitor (`on_danger`) | `b9b8dfd` | |
| A16 | N-owner contention + crashed-owner tests | `b01a3c2` | |
| A17 | Proptest interleavings | `d417d06` | 200 cases, 3 clients, single key. |
| — | Gitignore proptest-regressions | `7d39eb5` | |
| A18 | DynamoDB attribute mapping | `fba417e` | 4 round-trip tests. |
| A19 | DynamoDB condition constants | `cc9d0a6` | No tests (exercised by A21). |
| A20 | `DynamoDbStorage` `LockStorage` impl | `4bd4a9e` | Sync API over aws-sdk-dynamodb via caller-supplied `Handle`. |
| — | DynamoDB storage doc warnings | `ea39ccf` | Lock-only table + async-context block_on panic. |
| A21 | DynamoDB Local integration tests | `3b1dd17` | 2 `#[ignore]`d tests. |
| A22 | `trace` feature | `d144176` | `ProtocolEvent` + `TraceSink` + `MemTrace` + `NullTrace`, 3 tests. Not yet wired into protocol functions (deferred to bridge work). |
| A23 | Bridge-prep docs on `protocol/mod.rs` | `c6a3d21` | Leslie action mapping table. |
| A24 | `single_writer` example binary | `8c150f8` | `examples/` workspace member. |
| A26 | `get_lock` + `close` parity tests | `afb9585` | 2 new tests in `tests/basic.rs`. |
| A25 | README + CI | `b8d7eb2` | 5-job GitHub Actions workflow. |

**Test shape summary (default features):** 43 tests total — 4 core unit (types/clock), 6 memory unit (storage/clock), 4 dynamodb unit (attrs round-trips), 5 acquire integration, 4 heartbeat integration, 5 release integration, 5 basic client (+`get_lock` + `close`), 2 heartbeat-thread, 3 reentrant, 2 session monitor, 1 contention, 1 lease expiry, 1 proptest (×200 cases). Plus 2 `#[ignore]`d DynamoDB Local tests and 3 additional tests under `--features trace` (`MemTrace`/`NullTrace`).

## Design deltas from original plan text

These superseded the code shown in task bodies below. Task descriptions still read as-written; the adjustments are documented here:

1. **`OwnedLock` uses `Arc<LockClient>`, not raw pointers.** The plan's original `client: *const LockClient<S, C>` with `unsafe impl Send` was replaced with `Arc<LockClient<S, C>>`. `LockClient::new` returns `Arc<Self>`; `acquire` takes `self: &Arc<Self>` and `Arc::clone`s into the returned `OwnedLock`. Zero unsafe anywhere in the crate. Verus-port-friendly. (User-approved design change during A12 dispatch.)

2. **`LockClient` does NOT inherit `lease_duration` from `ClientOptions` automatically.** The original sentinel-based check (`if opts.lease_duration == Duration::from_secs(20) { opts.lease_duration = self.options.lease_duration; }`) silently overrode callers who actually wanted 20s. Replaced with an explicit `pub fn options(&self) -> &ClientOptions` accessor — callers write `opts.lease_duration = client.options().lease_duration;` when they want inheritance. (Review-driven fix in `1505ff1`.)

3. **Tests live in `crates/ddb-lock-core/tests/<name>.rs` and `crates/ddb-lock-client/tests/<name>.rs`, not inline `#[cfg(test)] mod tests`.** When a crate's inline test module uses a `dev-dep` that itself depends on that crate, cargo builds two versions of the crate in the test graph and trait identity breaks (`MemStorage: LockStorage` fails because `LockStorage` from each graph copy is a different type). Integration tests are separate binary crates that don't have this issue. Applied consistently A8–A17.

4. **Generic bounds carry `+ 'static` on struct declarations.** `LockClient<S: LockStorage + 'static, C: Clock + 'static>` and `OwnedLock<S, C>` with the same. Required because `Drop` impl bounds must match struct bounds, and `Arc<T>` storage transitively needs `'static`. All real backend types (`MemStorage`, `SystemClock`, `MockClock`, future `DynamoDbStorage`) satisfy this.

5. **`LockClient::release` is lenient on unknown keys.** The original plan returned `Err(ReleaseError::OwnershipLost)` when releasing a key not in `held`. Refcounted-handles (A14) changed this to `Ok(true)` for the "refcount still positive OR never held" case — matches the expected semantics where `OwnedLock::Drop` always calls release and shouldn't panic on double-drop races.

6. **`SessionMonitor` callback attaches via `OwnedLock::on_danger(safe_time, cb)`**, not via `AcquireOptions`. `FnOnce` can't be `Clone`'d and therefore can't live in a `Clone`-able options struct. Attach-post-acquire is cleaner anyway. (User-approved during planning.)

7. **`lib.rs` grows module-by-module, not all-at-once.** The plan originally declared `pub mod clock; pub mod errors; ... pub mod trace;` in A0's `lib.rs`, which forced every A1–A11 task to do a "temporarily comment out the missing modules, run tests, restore" dance. Commit `8cbfd27` trimmed `lib.rs` to only declare existing modules; each subsequent task adds its own `pub mod X;` line.

## Differences from the Java implementation

The Rust port is semantically compatible with `amazon-dynamodb-lock-client` on the wire (same attribute names, same conditional-write idiom, same fencing-token RVN protocol). But several observable behaviors differ — some because the post-audit fixes hardened a latent Java issue, some by choice. This section enumerates them so a reader coming from the Java client knows what to expect.

### 1. Heartbeat-failure semantics (`hold_lock_on_service_unavailable=false`)

This was the review's Critical finding F1. Java's behavior turns out to have the same underlying issue, in a more severe form — we ended up stricter than Java, deliberately.

**Java** (`amazon-dynamodb-lock-client/AmazonDynamoDBLockClient.java`, `sendHeartbeat` ~L1225 and `run` ~L1243):

```java
// In sendHeartbeat:
catch (AwsServiceException awsServiceException) {
    if (holdLockOnServiceUnavailable
            && awsServiceException.awsErrorDetails().sdkHttpResponse().statusCode() == HttpStatusCode.SERVICE_UNAVAILABLE) {
        logger.info("DynamoDB Service Unavailable. Holding the lock.");
        lockItem.updateLookUpTime(LockClientUtils.INSTANCE.millisecondTime());
    } else {
        throw awsServiceException;
    }
}

// In run() (background heartbeat thread):
catch (RuntimeException x) {
    logger.warn("Exception sending heartbeat for " + lockEntry, x);
}
```

When `holdLockOnServiceUnavailable=false` and DynamoDB returns 503: `sendHeartbeat` throws; the background thread catches and logs but **does not remove the lock from its local `locks` map**. Java has no local-lease-expiry fast-check, so the only path that removes from `locks` is a subsequent `ConditionalCheckFailedException` — which requires the backend to recover AND another client to steal first. If either doesn't happen, Java's local state claims ownership indefinitely while another client may hold the real lease.

**Three-way comparison:**

| Impl | `hold=false`, persistent 503 |
|------|------------------------------|
| **Java** | Local map keeps the lock forever until a later CCF arrives. No self-eviction path. |
| **Rust, pre-F1-fix** (commits A13–`74e783a`) | Map keeps the lock until the next heartbeat attempt after `lease_duration` of continuous failures, at which point `LockItem::is_expired` fast-check triggers `LeaseExpired` and the thread evicts. Self-heals in one lease period. Flag value didn't actually distinguish `true` from `false`. |
| **Rust, post-F1-fix** (commit `c69c077`) | Map evicts on the first `Unavailable` when `hold=false`. Most conservative. |

**Why strict?** The user who sets `hold_lock_on_service_unavailable=false` is asking for safety over liveness — "if I can't confirm I own the lock, don't assume I do." Java's behavior quietly violates that request; the pre-fix Rust honored it only after a full lease period elapsed. Our post-fix behavior honors it immediately. The tradeoff: transient 503s (retriable in seconds) now revoke the lock rather than letting the client ride out the outage. Workloads that prefer liveness should set `hold_lock_on_service_unavailable=true`.

A midpoint closer to Java-intent — refreshing `acquired_at` only when `hold=true`, letting `is_expired` eventually evict for `hold=false` — is documented as a possible future relaxation but not implemented.

### 2. Heartbeat fast-path on local lease expiry

Java's `sendHeartbeat` has no local-lease-expiry check; it always dispatches to DynamoDB. Rust's `protocol::heartbeat` guards with `lock.is_expired(now)` before touching storage and returns `HeartbeatError::LeaseExpired` if the local lease is already stale. This avoids a wasted network round-trip on an already-lost lock and provides a second eviction path (see the table above).

### 3. Heartbeat rejects a soft-released lock (review finding E1)

Java's `sendHeartbeat` on a soft-released `LockItem` would succeed (same RVN/owner match DynamoDB's conditional write) and resurrect `is_released=false`. Our Rust `protocol::heartbeat` (commit `360f11b`) explicitly rejects with `HeartbeatError::OwnershipLost` when `lock.stored.is_released`, preventing this resurrection. The client API prevented this in practice on both sides (released locks aren't tracked), but direct-core users on Rust are protected; Java's equivalent path is exposed.

### 4. Ownership / handle lifetime

Java: `LockItem` is a plain Java object; garbage-collected; safe to share across threads via the GC. `LockItem.close()` releases.

Rust: `LockClient::new` returns `Arc<Self>`. `OwnedLock` holds an `Arc<LockClient>` clone so the client cannot be dropped while locks are outstanding. `Drop` on `OwnedLock` does best-effort release; `Drop` on the last `Arc<LockClient>` cleans up held locks and shuts down background threads. Zero `unsafe`. No reference cycles by construction — except one trap: user callbacks in `OwnedLock::on_danger` that capture a strong `Arc<LockClient>` WILL create a cycle. Documented in `on_danger`'s rustdoc (commit `e28b1a3`).

### 5. `OwnedLock::Drop` honors `delete_on_release` (review finding F3)

Java's `LockItem.close()` honors the acquire-time `deleteLockItemOnClose` flag. Our initial Rust port hardcoded `delete=true` in `OwnedLock::Drop`, silently ignoring the user's `AcquireOptions::delete_on_release`. Fixed in `00ab749` — `OwnedLock` now stores the flag from acquire time and Drop uses it. Now matches Java's intent.

### 6. `close()` with outstanding `OwnedLock`s

Java's `close()` on the client is synchronous and iterates the `locks` map, releasing each. Outstanding `LockItem` handles in user code become stale; their subsequent `LockItem.sendHeartbeat()` calls throw.

Rust: because `OwnedLock` holds an `Arc<LockClient>`, calling `client.close()` while `OwnedLock`s exist does NOT drop the client — it just revokes all held locks. Outstanding `OwnedLock`s silently become no-ops on their next `heartbeat` or `release` (via the lenient-release path from F3's refcount design). Documented in `close()`'s rustdoc (commit `029dbf3`). Behavioral parity with Java except for the "stays alive via Arc" detail.

### 7. `LockClient::release` is lenient (review-era choice)

Java's `releaseLock` on a lock the client doesn't hold (not in `locks` map) returns `false` quietly. Rust originally returned `Err(ReleaseError::OwnershipLost)`, but A14's refcount work changed it to `Ok(true)` — the `OwnedLock::Drop` path should never panic/error even under double-drop / close-then-drop races. Matches Java's quiet-return spirit but with different typing. Documented in plan §"Design deltas" #5.

### 8. `SessionMonitor` callback attachment

Java: `SessionMonitor` is passed as part of `AcquireLockOptions`, cloned into the acquired `LockItem`.

Rust: the callback attaches AFTER acquire via `OwnedLock::on_danger(safe_time, cb)`. Rationale: `FnOnce` can't be `Clone`'d and therefore can't live in a `Clone`-able `AcquireOptions`. Post-acquire attachment is cleaner. Documented in plan §"Design deltas" #6.

### 9. Default polling interval

Java defaults: lease 20 s, heartbeat period 5 s, refresh/acquire-poll 5 s.

Rust defaults: lease 20 s, heartbeat period 5 s, refresh period **1 s**. Deliberate: the 1 s default makes unit-test turnaround faster and most modern DynamoDB workloads tolerate the slightly higher poll rate. Users contending against production-sized tables can override.

### 10. DynamoDB adapter uses PutItem, not UpdateItem

Java's `sendHeartbeat` issues an `UpdateItem` with per-attribute SET expressions.

Rust's `DynamoDbStorage::update_if` issues `PutItem` with a whole-item overwrite guarded by `attribute_exists(#pk) AND #rvn = :rvn AND #owner = :owner`. Simpler — `StoredLock` IS the item — but requires the table to be lock-client-exclusive (no non-lock attributes on the row would survive). Documented in `DynamoDbStorage` rustdoc (commit `ea39ccf`).

### 11. Sync-only core

Java's client is threaded but the API is synchronous (blocking calls). Rust mirrors this: `ddb-lock-core` has no `async fn`. The DynamoDB adapter wraps the async AWS SDK via `tokio::runtime::Handle::block_on`. Callers supply the runtime; this avoids forcing a runtime flavor on the user. Consequence: calling `LockStorage` methods from inside a task on the SAME runtime panics (nested `block_on`). Async users must `spawn_blocking` or use a dedicated runtime. Documented in `DynamoDbStorage` rustdoc.

### 12. Additional differences, minor

- **`skip_blocking_wait` can't detect stale leases** (scenario 17 of the deep review) — inherent to "single observation" semantics; documented on `AcquireOptions::skip_blocking_wait` in commit `fc0620d`.
- **HeldLocks mutex held across storage I/O (F5)** — a performance concern not present in Java, which uses per-LockItem synchronization. Deferred as a post-v0.1 refactor; documented on `heartbeat_in_place`.
- **No `CreateDynamoDBTableOptions` helper** — callers create the table themselves or use `DynamoDbClient::create_table` directly. Not in scope for v0.1.
- **No paginated lock iteration** — Java exposes `getAllLocksFromDynamoDB`; Rust does not. Not in scope for v0.1.

## What's in the repo now

```
ddb-lock-rs/
├── Cargo.toml                  # workspace with 4 members + proptest workspace dep
├── rustfmt.toml
├── .gitignore                  # ignores target/, Cargo.lock, proptest-regressions/
└── crates/
    ├── ddb-lock-core/          # pure protocol, types, options, errors; dev-dep on ddb-lock-memory for integration tests
    │   ├── src/
    │   │   ├── lib.rs          # pub mod clock, errors, options, protocol, storage, types + re-exports
    │   │   ├── types.rs        # LockKey, OwnerName, Rvn, StoredLock, LockItem  (A1)
    │   │   ├── clock.rs        # Clock trait + SystemClock  (A2)
    │   │   ├── storage.rs      # LockStorage trait + StorageError  (A3)
    │   │   ├── options.rs      # AcquireOptions, HeartbeatOptions, ReleaseOptions  (A6)
    │   │   ├── errors.rs       # AcquireError, HeartbeatError, ReleaseError  (A7)
    │   │   └── protocol/
    │   │       ├── mod.rs
    │   │       ├── acquire.rs  # A8+A9
    │   │       ├── heartbeat.rs # A10
    │   │       └── release.rs  # A11
    │   └── tests/
    │       ├── acquire.rs      # 5 tests (A8+A9)
    │       ├── heartbeat.rs    # 4 tests (A10)
    │       └── release.rs      # 5 tests (A11)
    ├── ddb-lock-memory/
    │   └── src/
    │       ├── lib.rs
    │       ├── storage.rs      # MemStorage (A4), 4 unit tests
    │       └── clock.rs        # MockClock (A5), 2 unit tests
    ├── ddb-lock-client/        # threaded wrapper
    │   ├── src/
    │   │   ├── lib.rs          # pub mod client, heartbeat_thread, session_monitor, tracking
    │   │   ├── client.rs       # ClientOptions, LockClient, OwnedLock  (A12+A14+A15 merges)
    │   │   ├── tracking.rs     # HeldLocks with refcounted values  (A12→A14)
    │   │   ├── heartbeat_thread.rs  # HeartbeatHandle + spawn()  (A13+A15 wiring)
    │   │   └── session_monitor.rs   # SessionMonitor + SessionMonitorRegistry  (A15)
    │   └── tests/
    │       ├── basic.rs                    # 3 tests  (A12)
    │       ├── heartbeat_thread.rs         # 2 tests  (A13)
    │       ├── reentrant.rs                # 3 tests  (A14)
    │       ├── session_monitor.rs          # 2 tests  (A15)
    │       ├── contention.rs               # 1 test, 8 workers  (A16)
    │       ├── lease_expiry.rs             # 1 test, crashed owner  (A16)
    │       └── proptest_interleavings.rs   # 1 proptest × 200 cases  (A17)
    └── ddb-lock-dynamodb/      # stub, filled in A18–A20
        └── src/lib.rs
```

---

# Track A — ddb-lock-rs (Rust)

## File Structure

```
ddb-lock-rs/
├── Cargo.toml                                # workspace
├── README.md
├── rustfmt.toml
├── .github/workflows/ci.yml
├── crates/
│   ├── ddb-lock-core/
│   │   ├── Cargo.toml
│   │   └── src/
│   │       ├── lib.rs                        # re-exports
│   │       ├── types.rs                      # LockKey, OwnerName, Rvn, StoredLock, LockItem
│   │       ├── clock.rs                      # Clock trait + SystemClock
│   │       ├── storage.rs                    # LockStorage trait + StorageError
│   │       ├── options.rs                    # AcquireOptions, HeartbeatOptions, ReleaseOptions, ClientOptions
│   │       ├── errors.rs                     # AcquireError, HeartbeatError, ReleaseError
│   │       ├── protocol/
│   │       │   ├── mod.rs
│   │       │   ├── acquire.rs                # acquire(): send_acquire_req + process_acquire + recv_acquire_resp
│   │       │   ├── heartbeat.rs              # heartbeat(): send_heartbeat_req + process_heartbeat + recv_heartbeat_resp
│   │       │   └── release.rs                # release(): send_release_req + process_release + recv_release_resp
│   │       └── trace.rs                      # ProtocolEvent + TraceSink (feature = "trace")
│   ├── ddb-lock-memory/
│   │   ├── Cargo.toml
│   │   └── src/
│   │       ├── lib.rs                        # MemStorage, MockClock
│   │       └── storage.rs
│   ├── ddb-lock-client/
│   │   ├── Cargo.toml
│   │   └── src/
│   │       ├── lib.rs
│   │       ├── client.rs                     # LockClient
│   │       ├── heartbeat_thread.rs
│   │       ├── session_monitor.rs
│   │       └── tracking.rs                   # held-locks map, not-my-locks cache
│   └── ddb-lock-dynamodb/
│       ├── Cargo.toml
│       └── src/
│           ├── lib.rs
│           ├── attrs.rs                      # StoredLock ⇌ AttributeValue
│           ├── conditions.rs                 # conditional expression strings
│           └── storage.rs                    # DynamoDbStorage
├── examples/
│   └── single_writer.rs
└── tests/                                    # cross-crate integration tests
    ├── golden_path.rs
    ├── contention.rs
    └── lease_expiry.rs
```

**Responsibility split**
- `ddb-lock-core`: No threads, no I/O, no async. Pure state-transition functions parameterized by `LockStorage` and `Clock`. This is what a future Verus port consumes.
- `ddb-lock-memory`: `Arc<Mutex<HashMap<…>>>`-backed `LockStorage` + `MockClock` with manual `advance()`. Used for both unit and concurrency tests.
- `ddb-lock-client`: Threaded wrapper. Holds the held-locks map, spawns the heartbeat thread, hosts `SessionMonitor` callbacks, offers `Drop` release.
- `ddb-lock-dynamodb`: AWS SDK adapter. Internally uses a tokio runtime to call async DynamoDB APIs from a sync `LockStorage`.

---

## Task A0: Workspace scaffolding ✅ (commit `25f1c78`)

**Files:**
- Create: `ddb-lock-rs/Cargo.toml`
- Create: `ddb-lock-rs/rustfmt.toml`
- Create: `ddb-lock-rs/.gitignore`
- Create: `ddb-lock-rs/crates/ddb-lock-core/Cargo.toml`
- Create: `ddb-lock-rs/crates/ddb-lock-core/src/lib.rs`
- Create: `ddb-lock-rs/crates/ddb-lock-memory/Cargo.toml`
- Create: `ddb-lock-rs/crates/ddb-lock-memory/src/lib.rs`
- Create: `ddb-lock-rs/crates/ddb-lock-client/Cargo.toml`
- Create: `ddb-lock-rs/crates/ddb-lock-client/src/lib.rs`
- Create: `ddb-lock-rs/crates/ddb-lock-dynamodb/Cargo.toml`
- Create: `ddb-lock-rs/crates/ddb-lock-dynamodb/src/lib.rs`

- [ ] **Step 1: Create the workspace `Cargo.toml`**

```toml
# ddb-lock-rs/Cargo.toml
[workspace]
resolver = "2"
members = [
    "crates/ddb-lock-core",
    "crates/ddb-lock-memory",
    "crates/ddb-lock-client",
    "crates/ddb-lock-dynamodb",
]

[workspace.package]
version = "0.1.0"
edition = "2021"
rust-version = "1.75"
license = "Apache-2.0"

[workspace.dependencies]
uuid = { version = "1", features = ["v4"] }
thiserror = "1"
parking_lot = "0.12"
bytes = "1"
tracing = "0.1"

# Dev
proptest = "1"
```

- [ ] **Step 2: Create `rustfmt.toml` and `.gitignore`**

```toml
# rustfmt.toml
edition = "2021"
max_width = 100
```

```gitignore
# .gitignore
/target
Cargo.lock
.DS_Store
```

- [ ] **Step 3: Create `ddb-lock-core/Cargo.toml`**

```toml
[package]
name = "ddb-lock-core"
version.workspace = true
edition.workspace = true
rust-version.workspace = true
license.workspace = true

[features]
default = []
trace = []

[dependencies]
uuid.workspace = true
thiserror.workspace = true
bytes.workspace = true
tracing.workspace = true
```

- [ ] **Step 4: Create minimal `ddb-lock-core/src/lib.rs`**

```rust
//! Protocol core for a lease-based distributed lock, parameterized by a
//! `LockStorage` backend and a `Clock`. No threads or I/O live in this crate.

pub mod clock;
pub mod errors;
pub mod options;
pub mod protocol;
pub mod storage;
pub mod types;

#[cfg(feature = "trace")]
pub mod trace;

pub use clock::Clock;
pub use errors::{AcquireError, HeartbeatError, ReleaseError};
pub use options::{AcquireOptions, HeartbeatOptions, ReleaseOptions};
pub use storage::{LockStorage, StorageError};
pub use types::{LockItem, LockKey, OwnerName, Rvn, StoredLock};
```

*Note: each `pub mod` will fail to resolve until later tasks create it. That's expected; a later task re-enables `cargo check`.*

- [ ] **Step 5: Create `ddb-lock-memory/Cargo.toml`**

```toml
[package]
name = "ddb-lock-memory"
version.workspace = true
edition.workspace = true

[dependencies]
ddb-lock-core = { path = "../ddb-lock-core" }
parking_lot.workspace = true
```

- [ ] **Step 6: Create `ddb-lock-memory/src/lib.rs`**

```rust
//! In-memory `LockStorage` and `MockClock` implementations for testing.

pub mod clock;
pub mod storage;

pub use clock::MockClock;
pub use storage::MemStorage;
```

- [ ] **Step 7: Create `ddb-lock-client/Cargo.toml`**

```toml
[package]
name = "ddb-lock-client"
version.workspace = true
edition.workspace = true

[dependencies]
ddb-lock-core = { path = "../ddb-lock-core" }
parking_lot.workspace = true
tracing.workspace = true
```

- [ ] **Step 8: Create placeholder `ddb-lock-client/src/lib.rs`**

```rust
//! Threaded lock client built on top of `ddb-lock-core`.
```

- [ ] **Step 9: Create `ddb-lock-dynamodb/Cargo.toml`**

```toml
[package]
name = "ddb-lock-dynamodb"
version.workspace = true
edition.workspace = true

[dependencies]
ddb-lock-core = { path = "../ddb-lock-core" }
aws-config = "1"
aws-sdk-dynamodb = "1"
tokio = { version = "1", features = ["rt", "rt-multi-thread"] }
thiserror.workspace = true
uuid.workspace = true
bytes.workspace = true
```

- [ ] **Step 10: Create placeholder `ddb-lock-dynamodb/src/lib.rs`**

```rust
//! AWS DynamoDB adapter for `ddb-lock-core::LockStorage`.
```

- [ ] **Step 11: Verify workspace structure compiles (modules empty — expect errors)**

Run: `cd ddb-lock-rs && cargo check --workspace`
Expected: Errors about missing modules (`clock`, `errors`, etc. in `ddb-lock-core`). This confirms the workspace is wired; the errors are resolved by Tasks A1+.

- [ ] **Step 12: Commit**

```bash
cd /Users/rupak/Code/tla/ddb-lock-rs
git init
git add .
git commit -m "chore: workspace scaffolding for ddb-lock-rs"
```

---

## Task A1: Core types — `LockKey`, `OwnerName`, `Rvn`, `StoredLock`, `LockItem` ✅ (commit `706d052`)

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-core/src/types.rs`

- [ ] **Step 1: Write the failing test**

Create `ddb-lock-rs/crates/ddb-lock-core/src/types.rs`:

```rust
use std::time::{Duration, Instant};
use uuid::Uuid;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LockKey {
    pub partition: String,
    pub sort: Option<String>,
}

impl LockKey {
    pub fn new(partition: impl Into<String>) -> Self {
        Self { partition: partition.into(), sort: None }
    }

    pub fn with_sort(partition: impl Into<String>, sort: impl Into<String>) -> Self {
        Self { partition: partition.into(), sort: Some(sort.into()) }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct OwnerName(pub String);

impl OwnerName {
    pub fn new(name: impl Into<String>) -> Self { Self(name.into()) }
    pub fn as_str(&self) -> &str { &self.0 }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rvn(pub Uuid);

impl Rvn {
    pub fn new() -> Self { Self(Uuid::new_v4()) }
}

impl Default for Rvn {
    fn default() -> Self { Self::new() }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredLock {
    pub key: LockKey,
    pub owner: OwnerName,
    pub rvn: Rvn,
    pub lease_duration: Duration,
    pub data: Option<Vec<u8>>,
    pub is_released: bool,
}

#[derive(Debug, Clone)]
pub struct LockItem {
    pub stored: StoredLock,
    pub acquired_at: Instant,
}

impl LockItem {
    pub fn key(&self) -> &LockKey { &self.stored.key }
    pub fn owner(&self) -> &OwnerName { &self.stored.owner }
    pub fn rvn(&self) -> Rvn { self.stored.rvn }
    pub fn data(&self) -> Option<&[u8]> { self.stored.data.as_deref() }

    pub fn is_expired(&self, now: Instant) -> bool {
        now.saturating_duration_since(self.acquired_at) > self.stored.lease_duration
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rvn_generates_unique_values() {
        let a = Rvn::new();
        let b = Rvn::new();
        assert_ne!(a, b);
    }

    #[test]
    fn lock_key_equality() {
        let k1 = LockKey::new("foo");
        let k2 = LockKey::new("foo");
        let k3 = LockKey::with_sort("foo", "bar");
        assert_eq!(k1, k2);
        assert_ne!(k1, k3);
    }

    #[test]
    fn lock_item_is_expired_after_lease_duration() {
        let now = Instant::now();
        let stored = StoredLock {
            key: LockKey::new("foo"),
            owner: OwnerName::new("alice"),
            rvn: Rvn::new(),
            lease_duration: Duration::from_secs(5),
            data: None,
            is_released: false,
        };
        let item = LockItem { stored, acquired_at: now };
        assert!(!item.is_expired(now + Duration::from_secs(4)));
        assert!(item.is_expired(now + Duration::from_secs(6)));
    }
}
```

- [ ] **Step 2: Run the tests**

Run: `cargo test -p ddb-lock-core types::tests`
Expected: `3 passed`. (The sibling modules are still missing, so `lib.rs` may fail to compile. If so, temporarily comment the other `pub mod` lines and uncomment as each task lands.)

- [ ] **Step 3: Commit**

```bash
git add crates/ddb-lock-core/src/types.rs
git commit -m "feat(core): core types — LockKey, OwnerName, Rvn, StoredLock, LockItem"
```

---

## Task A2: `Clock` trait + `SystemClock` ✅ (commit `d94a3f9`)

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-core/src/clock.rs`

- [ ] **Step 1: Write tests and trait**

```rust
// ddb-lock-core/src/clock.rs
use std::time::{Duration, Instant};

/// Source of monotonic time for the protocol.
///
/// The protocol uses `Clock` instead of `std::time::Instant::now` directly
/// so that concurrency tests can drive lease expiry deterministically via
/// `MockClock`. Implementations must be `Send + Sync`.
pub trait Clock: Send + Sync {
    fn now(&self) -> Instant;
    fn sleep(&self, duration: Duration);
}

#[derive(Debug, Default, Clone, Copy)]
pub struct SystemClock;

impl Clock for SystemClock {
    fn now(&self) -> Instant { Instant::now() }
    fn sleep(&self, duration: Duration) { std::thread::sleep(duration); }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn system_clock_advances() {
        let c = SystemClock;
        let t0 = c.now();
        c.sleep(Duration::from_millis(1));
        let t1 = c.now();
        assert!(t1 > t0);
    }
}
```

- [ ] **Step 2: Run tests**

Run: `cargo test -p ddb-lock-core clock::tests`
Expected: `1 passed`.

- [ ] **Step 3: Commit**

```bash
git add crates/ddb-lock-core/src/clock.rs
git commit -m "feat(core): Clock trait + SystemClock"
```

---

## Task A3: `LockStorage` trait and `StorageError` ✅ (commit `3f9a1b6`)

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-core/src/storage.rs`

- [ ] **Step 1: Write the trait and error**

```rust
// ddb-lock-core/src/storage.rs
use crate::types::{LockKey, OwnerName, Rvn, StoredLock};

#[derive(Debug, thiserror::Error)]
pub enum StorageError {
    /// A conditional write (put_if_absent, update_if, delete_if) was rejected
    /// because the precondition on RVN or owner did not match.
    #[error("conditional check failed")]
    ConditionalCheckFailed,
    /// The backend is transiently unavailable (e.g. 5xx from DynamoDB).
    /// Callers may decide to retry or surface the error.
    #[error("backend temporarily unavailable: {0}")]
    Unavailable(String),
    #[error("backend error: {0}")]
    Backend(Box<dyn std::error::Error + Send + Sync>),
}

/// Low-level storage abstraction shaped after DynamoDB's conditional-write API.
///
/// Implementations MUST make each method atomic with respect to the backing
/// store. In particular:
/// - `put_if_absent` succeeds iff no item exists at `key`.
/// - `update_if` succeeds iff the existing item's RVN and owner match exactly.
/// - `delete_if` succeeds iff the existing item's RVN and owner match exactly.
///
/// All methods are synchronous. Adapters for async backends (DynamoDB) spin
/// up a runtime internally; this keeps `ddb-lock-core` free of async machinery.
pub trait LockStorage: Send + Sync {
    fn get(&self, key: &LockKey) -> Result<Option<StoredLock>, StorageError>;

    fn put_if_absent(&self, item: &StoredLock) -> Result<(), StorageError>;

    fn update_if(
        &self,
        expect_rvn: &Rvn,
        expect_owner: &OwnerName,
        new: &StoredLock,
    ) -> Result<(), StorageError>;

    fn delete_if(
        &self,
        key: &LockKey,
        expect_rvn: &Rvn,
        expect_owner: &OwnerName,
    ) -> Result<(), StorageError>;
}
```

- [ ] **Step 2: Verify it compiles**

Run: `cargo check -p ddb-lock-core`
Expected: No errors for `storage.rs`.

- [ ] **Step 3: Commit**

```bash
git add crates/ddb-lock-core/src/storage.rs
git commit -m "feat(core): LockStorage trait + StorageError"
```

---

## Task A4: `MemStorage` — in-memory `LockStorage` ✅ (commit `acc1e60`)

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-memory/src/storage.rs`

- [ ] **Step 1: Write the failing tests**

```rust
// ddb-lock-memory/src/storage.rs
use ddb_lock_core::{LockKey, LockStorage, OwnerName, Rvn, StorageError, StoredLock};
use parking_lot::Mutex;
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Debug, Clone, Default)]
pub struct MemStorage {
    inner: Arc<Mutex<HashMap<LockKey, StoredLock>>>,
}

impl MemStorage {
    pub fn new() -> Self { Self::default() }

    /// Test-only: forcibly insert or overwrite an item, bypassing conditions.
    #[doc(hidden)]
    pub fn force_put(&self, item: StoredLock) {
        self.inner.lock().insert(item.key.clone(), item);
    }

    /// Test-only: forcibly remove an item, bypassing conditions.
    #[doc(hidden)]
    pub fn force_remove(&self, key: &LockKey) {
        self.inner.lock().remove(key);
    }

    pub fn len(&self) -> usize { self.inner.lock().len() }
    pub fn is_empty(&self) -> bool { self.inner.lock().is_empty() }
}

impl LockStorage for MemStorage {
    fn get(&self, key: &LockKey) -> Result<Option<StoredLock>, StorageError> {
        Ok(self.inner.lock().get(key).cloned())
    }

    fn put_if_absent(&self, item: &StoredLock) -> Result<(), StorageError> {
        let mut guard = self.inner.lock();
        if guard.contains_key(&item.key) {
            return Err(StorageError::ConditionalCheckFailed);
        }
        guard.insert(item.key.clone(), item.clone());
        Ok(())
    }

    fn update_if(
        &self,
        expect_rvn: &Rvn,
        expect_owner: &OwnerName,
        new: &StoredLock,
    ) -> Result<(), StorageError> {
        let mut guard = self.inner.lock();
        match guard.get(&new.key) {
            Some(existing) if existing.rvn == *expect_rvn && existing.owner == *expect_owner => {
                guard.insert(new.key.clone(), new.clone());
                Ok(())
            }
            _ => Err(StorageError::ConditionalCheckFailed),
        }
    }

    fn delete_if(
        &self,
        key: &LockKey,
        expect_rvn: &Rvn,
        expect_owner: &OwnerName,
    ) -> Result<(), StorageError> {
        let mut guard = self.inner.lock();
        match guard.get(key) {
            Some(existing) if existing.rvn == *expect_rvn && existing.owner == *expect_owner => {
                guard.remove(key);
                Ok(())
            }
            _ => Err(StorageError::ConditionalCheckFailed),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    fn sample(key: &str, owner: &str, rvn: Rvn) -> StoredLock {
        StoredLock {
            key: LockKey::new(key),
            owner: OwnerName::new(owner),
            rvn,
            lease_duration: Duration::from_secs(10),
            data: None,
            is_released: false,
        }
    }

    #[test]
    fn put_if_absent_inserts_when_empty() {
        let s = MemStorage::new();
        let item = sample("k", "alice", Rvn::new());
        s.put_if_absent(&item).unwrap();
        assert_eq!(s.get(&item.key).unwrap(), Some(item));
    }

    #[test]
    fn put_if_absent_rejects_duplicate() {
        let s = MemStorage::new();
        let item = sample("k", "alice", Rvn::new());
        s.put_if_absent(&item).unwrap();
        let err = s.put_if_absent(&item).unwrap_err();
        assert!(matches!(err, StorageError::ConditionalCheckFailed));
    }

    #[test]
    fn update_if_requires_matching_rvn_and_owner() {
        let s = MemStorage::new();
        let old = sample("k", "alice", Rvn::new());
        s.put_if_absent(&old).unwrap();

        let new = StoredLock { rvn: Rvn::new(), ..old.clone() };

        // Wrong RVN
        let err = s.update_if(&Rvn::new(), &old.owner, &new).unwrap_err();
        assert!(matches!(err, StorageError::ConditionalCheckFailed));

        // Wrong owner
        let err = s.update_if(&old.rvn, &OwnerName::new("bob"), &new).unwrap_err();
        assert!(matches!(err, StorageError::ConditionalCheckFailed));

        // Correct: succeeds
        s.update_if(&old.rvn, &old.owner, &new).unwrap();
        assert_eq!(s.get(&old.key).unwrap().unwrap().rvn, new.rvn);
    }

    #[test]
    fn delete_if_removes_with_correct_preconditions() {
        let s = MemStorage::new();
        let item = sample("k", "alice", Rvn::new());
        s.put_if_absent(&item).unwrap();
        s.delete_if(&item.key, &item.rvn, &item.owner).unwrap();
        assert_eq!(s.get(&item.key).unwrap(), None);
    }
}
```

- [ ] **Step 2: Run tests**

Run: `cargo test -p ddb-lock-memory`
Expected: `4 passed`.

- [ ] **Step 3: Commit**

```bash
git add crates/ddb-lock-memory/src/storage.rs crates/ddb-lock-memory/src/lib.rs
git commit -m "feat(memory): in-memory LockStorage with conditional checks"
```

---

## Task A5: `MockClock` — driveable time for tests ✅ (commit `61f4faa`)

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-memory/src/clock.rs`

- [ ] **Step 1: Write tests and impl**

```rust
// ddb-lock-memory/src/clock.rs
use ddb_lock_core::Clock;
use parking_lot::{Condvar, Mutex};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// Manually-advanced clock for deterministic tests.
///
/// `sleep` blocks the caller until another thread calls `advance(…)` such
/// that the cumulative advancement is at least the requested duration.
/// `now()` returns an `Instant` that moves forward only via `advance`.
#[derive(Debug, Clone, Default)]
pub struct MockClock {
    inner: Arc<Inner>,
}

#[derive(Debug)]
struct Inner {
    state: Mutex<State>,
    cv: Condvar,
}

#[derive(Debug)]
struct State {
    base: Instant,
    offset: Duration,
}

impl Default for Inner {
    fn default() -> Self {
        Self {
            state: Mutex::new(State { base: Instant::now(), offset: Duration::ZERO }),
            cv: Condvar::new(),
        }
    }
}

impl MockClock {
    pub fn new() -> Self { Self::default() }

    /// Advance virtual time by `d`, waking any threads sleeping past the new
    /// virtual now.
    pub fn advance(&self, d: Duration) {
        let mut guard = self.inner.state.lock();
        guard.offset += d;
        self.inner.cv.notify_all();
    }
}

impl Clock for MockClock {
    fn now(&self) -> Instant {
        let guard = self.inner.state.lock();
        guard.base + guard.offset
    }

    fn sleep(&self, duration: Duration) {
        let mut guard = self.inner.state.lock();
        let wake_offset = guard.offset + duration;
        while guard.offset < wake_offset {
            self.inner.cv.wait(&mut guard);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::thread;

    #[test]
    fn now_moves_only_via_advance() {
        let c = MockClock::new();
        let t0 = c.now();
        assert_eq!(c.now(), t0);
        c.advance(Duration::from_secs(3));
        assert_eq!(c.now(), t0 + Duration::from_secs(3));
    }

    #[test]
    fn sleep_blocks_until_advanced() {
        let c = MockClock::new();
        let c2 = c.clone();
        let handle = thread::spawn(move || {
            c2.sleep(Duration::from_secs(5));
        });
        thread::sleep(Duration::from_millis(20));
        assert!(!handle.is_finished());
        c.advance(Duration::from_secs(6));
        handle.join().unwrap();
    }
}
```

- [ ] **Step 2: Run tests**

Run: `cargo test -p ddb-lock-memory clock::tests`
Expected: `2 passed`.

- [ ] **Step 3: Commit**

```bash
git add crates/ddb-lock-memory/src/clock.rs
git commit -m "feat(memory): MockClock with advance-driven sleep"
```

---

## Task A6: Options types ✅ (commit `8580b88`)

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-core/src/options.rs`

- [ ] **Step 1: Write option structs**

```rust
// ddb-lock-core/src/options.rs
use crate::types::LockKey;
use std::time::Duration;

/// Options for `acquire`. Matches (a subset of) Java's `AcquireLockOptions`.
#[derive(Debug, Clone)]
pub struct AcquireOptions {
    pub key: LockKey,
    pub data: Option<Vec<u8>>,
    /// If true, on acquiring an existing released/stale lock, overwrite its `data`
    /// with `self.data`. If false, preserve the existing item's data.
    pub replace_data: bool,
    /// If true, release deletes the DynamoDB item. If false, release marks
    /// `is_released=true` but keeps the item (Java's soft-release semantics).
    pub delete_on_release: bool,
    pub lease_duration: Duration,
    /// Total time budget spent polling before returning `AcquireError::Timeout`.
    pub acquire_timeout: Duration,
    /// Polling interval while another owner holds the lock. One full
    /// `acquire_timeout / refresh_period` polls will happen in the worst case.
    pub refresh_period: Duration,
    /// If true and this client already holds `key`, return the cached `LockItem`
    /// instead of `AcquireError::NotAvailable`.
    pub reentrant: bool,
    /// If true, `acquire` never sleeps: it returns `AcquireError::NotAvailable`
    /// immediately if the lock is currently held and non-stale.
    pub skip_blocking_wait: bool,
    /// Additional DynamoDB attributes merged into the item at acquire time.
    /// Pure pass-through for the DynamoDB adapter; ignored by other backends.
    pub additional_attrs: std::collections::HashMap<String, Vec<u8>>,
}

impl AcquireOptions {
    pub fn new(key: LockKey) -> Self {
        Self {
            key,
            data: None,
            replace_data: false,
            delete_on_release: false,
            lease_duration: Duration::from_secs(20),
            acquire_timeout: Duration::from_secs(10),
            refresh_period: Duration::from_secs(1),
            reentrant: false,
            skip_blocking_wait: false,
            additional_attrs: Default::default(),
        }
    }
}

/// Options for `heartbeat`. Mirrors `SendHeartbeatOptions`.
#[derive(Debug, Clone, Default)]
pub struct HeartbeatOptions {
    /// `None` = leave data unchanged; `Some(None)` = clear; `Some(Some(v))` = set.
    pub new_data: Option<Option<Vec<u8>>>,
}

/// Options for `release`. Mirrors `ReleaseLockOptions`.
#[derive(Debug, Clone, Default)]
pub struct ReleaseOptions {
    /// If `Some`, update `data` as part of the release (useful when leaving
    /// a "final state" payload in a soft-released lock).
    pub new_data: Option<Option<Vec<u8>>>,
    /// If true, missing/stolen-lock errors are swallowed and release returns Ok.
    pub best_effort: bool,
}
```

- [ ] **Step 2: Compile check**

Run: `cargo check -p ddb-lock-core`
Expected: Clean.

- [ ] **Step 3: Commit**

```bash
git add crates/ddb-lock-core/src/options.rs
git commit -m "feat(core): AcquireOptions, HeartbeatOptions, ReleaseOptions"
```

---

## Task A7: Error types ✅ (commit `7cc9b99`)

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-core/src/errors.rs`

- [ ] **Step 1: Write error enums**

```rust
// ddb-lock-core/src/errors.rs
use crate::storage::StorageError;

#[derive(Debug, thiserror::Error)]
pub enum AcquireError {
    #[error("lock is currently held and acquire_timeout elapsed")]
    Timeout,
    #[error("lock is currently held (skip_blocking_wait=true)")]
    NotAvailable,
    #[error(transparent)]
    Storage(#[from] StorageError),
}

#[derive(Debug, thiserror::Error)]
pub enum HeartbeatError {
    /// The lock has been stolen (RVN/owner mismatch). The caller should treat
    /// the `LockItem` as no longer held.
    #[error("lock no longer owned by this client")]
    OwnershipLost,
    /// Local lease already expired when we went to heartbeat. Storage may or
    /// may not still have our row.
    #[error("lock already expired locally")]
    LeaseExpired,
    #[error(transparent)]
    Storage(#[from] StorageError),
}

#[derive(Debug, thiserror::Error)]
pub enum ReleaseError {
    #[error("lock no longer owned by this client")]
    OwnershipLost,
    #[error(transparent)]
    Storage(#[from] StorageError),
}
```

- [ ] **Step 2: Commit**

```bash
git add crates/ddb-lock-core/src/errors.rs
git commit -m "feat(core): AcquireError, HeartbeatError, ReleaseError"
```

---

## Task A8: `protocol::acquire` — new-lock and reacquire-released cases ✅ (commit `7ce0c26`)

> **Delta from plan text:** tests moved from `#[cfg(test)] mod tests` inline to `tests/acquire.rs` integration test. See design delta #3 at the top of this document.

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-core/src/protocol/mod.rs`
- Create: `ddb-lock-rs/crates/ddb-lock-core/src/protocol/acquire.rs`

- [ ] **Step 1: Create `protocol/mod.rs`**

```rust
// ddb-lock-core/src/protocol/mod.rs
pub mod acquire;
pub mod heartbeat;
pub mod release;

pub use acquire::acquire;
pub use heartbeat::heartbeat;
pub use release::release;
```

Placeholder empty files for `heartbeat.rs` and `release.rs`:

```rust
// heartbeat.rs — fill in Task A11
```

```rust
// release.rs — fill in Task A12
```

- [ ] **Step 2: Write failing test + new-lock implementation**

Create `ddb-lock-core/src/protocol/acquire.rs`:

```rust
//! Acquire protocol.
//!
//! Named after Leslie's `MsgLeaseLock` actions so the Verus→Lean bridge can
//! map Rust functions to protocol transitions 1-to-1:
//!
//!     acquire  = send_acquire_request
//!              ; process_acquire (this is the storage-level conditional write)
//!              ; recv_acquire_response (the LockItem we return)

use crate::clock::Clock;
use crate::errors::AcquireError;
use crate::options::AcquireOptions;
use crate::storage::{LockStorage, StorageError};
use crate::types::{LockItem, OwnerName, Rvn, StoredLock};
use std::time::Instant;

pub fn acquire<S: LockStorage, C: Clock>(
    storage: &S,
    clock: &C,
    owner: &OwnerName,
    opts: &AcquireOptions,
) -> Result<LockItem, AcquireError> {
    let deadline = clock.now() + opts.acquire_timeout;
    let mut observed: Option<(Rvn, Instant)> = None;

    loop {
        let now = clock.now();
        match storage.get(&opts.key)? {
            // Case 1: no item — try to create one.
            None => {
                let new = build_new(owner, opts);
                match storage.put_if_absent(&new) {
                    Ok(()) => return Ok(LockItem { stored: new, acquired_at: now }),
                    Err(StorageError::ConditionalCheckFailed) => continue,
                    Err(e) => return Err(e.into()),
                }
            }

            Some(existing) => {
                // Case 2: item is soft-released — take over.
                if existing.is_released {
                    let new = take_over(owner, opts, &existing);
                    match storage.update_if(&existing.rvn, &existing.owner, &new) {
                        Ok(()) => return Ok(LockItem { stored: new, acquired_at: now }),
                        Err(StorageError::ConditionalCheckFailed) => continue,
                        Err(e) => return Err(e.into()),
                    }
                }

                // Case 3: item is held by someone else. Implemented in Task A9.
                // For now, return NotAvailable unconditionally.
                let _ = (observed, deadline); // silence unused warnings
                return Err(AcquireError::NotAvailable);
            }
        }
    }
}

fn build_new(owner: &OwnerName, opts: &AcquireOptions) -> StoredLock {
    StoredLock {
        key: opts.key.clone(),
        owner: owner.clone(),
        rvn: Rvn::new(),
        lease_duration: opts.lease_duration,
        data: opts.data.clone(),
        is_released: false,
    }
}

fn take_over(owner: &OwnerName, opts: &AcquireOptions, existing: &StoredLock) -> StoredLock {
    StoredLock {
        key: existing.key.clone(),
        owner: owner.clone(),
        rvn: Rvn::new(),
        lease_duration: opts.lease_duration,
        data: if opts.replace_data { opts.data.clone() } else { existing.data.clone() },
        is_released: false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ddb_lock_memory::{MemStorage, MockClock};
    use crate::options::AcquireOptions;
    use crate::types::LockKey;
    use std::time::Duration;

    fn opts(key: &str) -> AcquireOptions {
        AcquireOptions {
            lease_duration: Duration::from_secs(10),
            acquire_timeout: Duration::from_millis(0),
            refresh_period: Duration::from_millis(100),
            ..AcquireOptions::new(LockKey::new(key))
        }
    }

    #[test]
    fn acquires_new_lock() {
        let s = MemStorage::new();
        let c = MockClock::new();
        let lock = acquire(&s, &c, &OwnerName::new("alice"), &opts("k")).unwrap();
        assert_eq!(lock.owner(), &OwnerName::new("alice"));
    }

    #[test]
    fn acquires_released_soft_lock() {
        let s = MemStorage::new();
        let c = MockClock::new();
        s.force_put(StoredLock {
            key: LockKey::new("k"),
            owner: OwnerName::new("bob"),
            rvn: Rvn::new(),
            lease_duration: Duration::from_secs(10),
            data: Some(b"payload".to_vec()),
            is_released: true,
        });
        let lock = acquire(&s, &c, &OwnerName::new("alice"), &opts("k")).unwrap();
        assert_eq!(lock.owner(), &OwnerName::new("alice"));
        // Data preserved by default (replace_data=false).
        assert_eq!(lock.data(), Some(&b"payload"[..]));
    }
}
```

`ddb-lock-core/Cargo.toml` needs a dev-dependency on `ddb-lock-memory`:

```toml
[dev-dependencies]
ddb-lock-memory = { path = "../ddb-lock-memory" }
```

- [ ] **Step 3: Run tests**

Run: `cargo test -p ddb-lock-core protocol::acquire::tests`
Expected: `2 passed`.

- [ ] **Step 4: Commit**

```bash
git add crates/ddb-lock-core/src/protocol crates/ddb-lock-core/Cargo.toml
git commit -m "feat(core): acquire — new-lock and soft-released cases"
```

---

## Task A9: `acquire` — stale detection and blocking poll ✅ (commit `d286e57`)

> **Delta:** new tests appended to `tests/acquire.rs` (not inline).

Extends Task A8 to cover the contention case where someone else holds the lock.

**Files:**
- Modify: `ddb-lock-rs/crates/ddb-lock-core/src/protocol/acquire.rs`

- [ ] **Step 1: Replace the `Case 3` body**

In `acquire.rs`, replace the `// Case 3:` block with:

```rust
                // Case 3: item is held and not released. Decide between:
                // (a) steal because it's stale (RVN unchanged since we first saw it
                //     and `existing.lease_duration` has elapsed locally), or
                // (b) wait and poll, or
                // (c) give up (skip_blocking_wait or deadline exceeded).

                let is_same_rvn_as_before = observed.map(|(r, _)| r) == Some(existing.rvn);
                let stale = match observed {
                    Some((rvn, first_seen)) if rvn == existing.rvn => {
                        now.saturating_duration_since(first_seen) > existing.lease_duration
                    }
                    _ => false,
                };

                if stale {
                    let new = take_over(owner, opts, &existing);
                    match storage.update_if(&existing.rvn, &existing.owner, &new) {
                        Ok(()) => return Ok(LockItem { stored: new, acquired_at: now }),
                        Err(StorageError::ConditionalCheckFailed) => {
                            // Someone else took it; reset and re-observe.
                            observed = None;
                            continue;
                        }
                        Err(e) => return Err(e.into()),
                    }
                }

                if !is_same_rvn_as_before {
                    observed = Some((existing.rvn, now));
                }

                if opts.skip_blocking_wait {
                    return Err(AcquireError::NotAvailable);
                }

                if now >= deadline {
                    return Err(AcquireError::Timeout);
                }

                clock.sleep(opts.refresh_period);
```

- [ ] **Step 2: Add contention tests**

Append to `#[cfg(test)] mod tests` in `acquire.rs`:

```rust
    #[test]
    fn returns_not_available_when_held_and_skip_blocking_wait() {
        let s = MemStorage::new();
        let c = MockClock::new();
        s.force_put(StoredLock {
            key: LockKey::new("k"),
            owner: OwnerName::new("bob"),
            rvn: Rvn::new(),
            lease_duration: Duration::from_secs(10),
            data: None,
            is_released: false,
        });
        let mut o = opts("k");
        o.skip_blocking_wait = true;
        let err = acquire(&s, &c, &OwnerName::new("alice"), &o).unwrap_err();
        assert!(matches!(err, AcquireError::NotAvailable));
    }

    #[test]
    fn steals_stale_lock_after_lease_elapses() {
        let s = MemStorage::new();
        let c = MockClock::new();
        s.force_put(StoredLock {
            key: LockKey::new("k"),
            owner: OwnerName::new("bob"),
            rvn: Rvn::new(),
            lease_duration: Duration::from_secs(10),
            data: None,
            is_released: false,
        });

        // Drive acquire on a worker thread; advance virtual time past the lease.
        let s2 = s.clone();
        let c2 = c.clone();
        let handle = std::thread::spawn(move || {
            let mut o = opts("k");
            o.acquire_timeout = Duration::from_secs(60);
            acquire(&s2, &c2, &OwnerName::new("alice"), &o)
        });
        // Give the worker a moment to record first-seen, then expire the lease.
        std::thread::sleep(Duration::from_millis(20));
        c.advance(Duration::from_secs(11));
        let lock = handle.join().unwrap().unwrap();
        assert_eq!(lock.owner(), &OwnerName::new("alice"));
    }

    #[test]
    fn times_out_when_lock_stays_held() {
        let s = MemStorage::new();
        let c = MockClock::new();
        s.force_put(StoredLock {
            key: LockKey::new("k"),
            owner: OwnerName::new("bob"),
            rvn: Rvn::new(),
            lease_duration: Duration::from_secs(300), // longer than we'll wait
            data: None,
            is_released: false,
        });

        let s2 = s.clone();
        let c2 = c.clone();
        let handle = std::thread::spawn(move || {
            let mut o = opts("k");
            o.acquire_timeout = Duration::from_secs(5);
            o.refresh_period = Duration::from_secs(1);
            acquire(&s2, &c2, &OwnerName::new("alice"), &o)
        });
        std::thread::sleep(Duration::from_millis(20));
        c.advance(Duration::from_secs(6));
        let err = handle.join().unwrap().unwrap_err();
        assert!(matches!(err, AcquireError::Timeout));
    }
```

- [ ] **Step 3: Run the tests**

Run: `cargo test -p ddb-lock-core protocol::acquire::tests`
Expected: `5 passed`.

- [ ] **Step 4: Commit**

```bash
git add crates/ddb-lock-core/src/protocol/acquire.rs
git commit -m "feat(core): acquire — stale detection and blocking poll"
```

---

## Task A10: `protocol::heartbeat` ✅ (commit `96bb46d`)

> **Delta:** tests live in `tests/heartbeat.rs` (not inline).

**Files:**
- Modify: `ddb-lock-rs/crates/ddb-lock-core/src/protocol/heartbeat.rs`

- [ ] **Step 1: Write failing test + impl**

```rust
// ddb-lock-core/src/protocol/heartbeat.rs
//! Heartbeat protocol.
//!
//!     heartbeat = send_heartbeat_request
//!               ; process_heartbeat (conditional update of RVN)
//!               ; recv_heartbeat_response (LockItem RVN + acquired_at refreshed)

use crate::clock::Clock;
use crate::errors::HeartbeatError;
use crate::options::HeartbeatOptions;
use crate::storage::{LockStorage, StorageError};
use crate::types::{LockItem, Rvn, StoredLock};

pub fn heartbeat<S: LockStorage, C: Clock>(
    storage: &S,
    clock: &C,
    lock: &mut LockItem,
    opts: &HeartbeatOptions,
) -> Result<(), HeartbeatError> {
    let now = clock.now();
    if lock.is_expired(now) {
        return Err(HeartbeatError::LeaseExpired);
    }

    let new = StoredLock {
        rvn: Rvn::new(),
        data: match &opts.new_data {
            None => lock.stored.data.clone(),
            Some(v) => v.clone(),
        },
        ..lock.stored.clone()
    };

    match storage.update_if(&lock.stored.rvn, &lock.stored.owner, &new) {
        Ok(()) => {
            lock.stored = new;
            lock.acquired_at = now;
            Ok(())
        }
        Err(StorageError::ConditionalCheckFailed) => Err(HeartbeatError::OwnershipLost),
        Err(e) => Err(e.into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ddb_lock_memory::{MemStorage, MockClock};
    use crate::options::AcquireOptions;
    use crate::protocol::acquire::acquire;
    use crate::types::{LockKey, OwnerName};
    use std::time::Duration;

    fn setup() -> (MemStorage, MockClock, LockItem) {
        let s = MemStorage::new();
        let c = MockClock::new();
        let mut o = AcquireOptions::new(LockKey::new("k"));
        o.lease_duration = Duration::from_secs(10);
        let item = acquire(&s, &c, &OwnerName::new("alice"), &o).unwrap();
        (s, c, item)
    }

    #[test]
    fn heartbeat_rotates_rvn_and_refreshes_lease() {
        let (s, c, mut item) = setup();
        let old_rvn = item.rvn();
        heartbeat(&s, &c, &mut item, &HeartbeatOptions::default()).unwrap();
        assert_ne!(item.rvn(), old_rvn);
        assert_eq!(s.get(&item.key().clone()).unwrap().unwrap().rvn, item.rvn());
    }

    #[test]
    fn heartbeat_updates_data_when_requested() {
        let (s, c, mut item) = setup();
        let opts = HeartbeatOptions { new_data: Some(Some(b"new".to_vec())) };
        heartbeat(&s, &c, &mut item, &opts).unwrap();
        assert_eq!(item.data(), Some(&b"new"[..]));
    }

    #[test]
    fn heartbeat_detects_stolen_lock() {
        let (s, c, mut item) = setup();
        // Simulate theft: rotate RVN under us.
        let key = item.key().clone();
        let mut current = s.get(&key).unwrap().unwrap();
        current.rvn = Rvn::new();
        current.owner = OwnerName::new("thief");
        s.force_put(current);
        let err = heartbeat(&s, &c, &mut item, &HeartbeatOptions::default()).unwrap_err();
        assert!(matches!(err, HeartbeatError::OwnershipLost));
    }

    #[test]
    fn heartbeat_fails_fast_on_local_expiry() {
        let (s, c, mut item) = setup();
        c.advance(Duration::from_secs(11));
        let err = heartbeat(&s, &c, &mut item, &HeartbeatOptions::default()).unwrap_err();
        assert!(matches!(err, HeartbeatError::LeaseExpired));
    }
}
```

- [ ] **Step 2: Run tests**

Run: `cargo test -p ddb-lock-core protocol::heartbeat::tests`
Expected: `4 passed`.

- [ ] **Step 3: Commit**

```bash
git add crates/ddb-lock-core/src/protocol/heartbeat.rs
git commit -m "feat(core): heartbeat with rvn rotation and theft detection"
```

---

## Task A11: `protocol::release` ✅ (commit `0d505f5` + RVN-preservation assertion in `823590d`)

> **Delta:** tests live in `tests/release.rs` (not inline). `tests/release.rs::soft_release_marks_released_and_preserves_item` now also asserts `stored.rvn == item.rvn()` to pin the load-bearing invariant.

**Files:**
- Modify: `ddb-lock-rs/crates/ddb-lock-core/src/protocol/release.rs`

- [ ] **Step 1: Write failing test + impl**

```rust
// ddb-lock-core/src/protocol/release.rs
//! Release protocol.
//!
//!     release = send_release_request
//!             ; process_release (conditional delete OR conditional soft-release update)
//!             ; recv_release_response (drop LockItem)

use crate::errors::ReleaseError;
use crate::options::ReleaseOptions;
use crate::storage::{LockStorage, StorageError};
use crate::types::{LockItem, StoredLock};

/// Returns `Ok(true)` if the release was accepted by storage, `Ok(false)` if
/// `best_effort=true` swallowed an OwnershipLost condition.
pub fn release<S: LockStorage>(
    storage: &S,
    lock: &LockItem,
    delete_on_release: bool,
    opts: &ReleaseOptions,
) -> Result<bool, ReleaseError> {
    let outcome = if delete_on_release {
        storage.delete_if(&lock.stored.key, &lock.stored.rvn, &lock.stored.owner)
    } else {
        let new = StoredLock {
            is_released: true,
            data: match &opts.new_data {
                None => lock.stored.data.clone(),
                Some(v) => v.clone(),
            },
            rvn: lock.stored.rvn, // soft-release keeps RVN; item stays claimable by re-acquire
            ..lock.stored.clone()
        };
        storage.update_if(&lock.stored.rvn, &lock.stored.owner, &new)
    };

    match outcome {
        Ok(()) => Ok(true),
        Err(StorageError::ConditionalCheckFailed) if opts.best_effort => Ok(false),
        Err(StorageError::ConditionalCheckFailed) => Err(ReleaseError::OwnershipLost),
        Err(e) => Err(e.into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ddb_lock_memory::{MemStorage, MockClock};
    use crate::options::AcquireOptions;
    use crate::protocol::acquire::acquire;
    use crate::types::{LockKey, OwnerName, Rvn};
    use std::time::Duration;

    fn setup() -> (MemStorage, LockItem) {
        let s = MemStorage::new();
        let c = MockClock::new();
        let mut o = AcquireOptions::new(LockKey::new("k"));
        o.lease_duration = Duration::from_secs(10);
        let item = acquire(&s, &c, &OwnerName::new("alice"), &o).unwrap();
        (s, item)
    }

    #[test]
    fn delete_release_removes_item() {
        let (s, item) = setup();
        release(&s, &item, true, &ReleaseOptions::default()).unwrap();
        assert!(s.get(item.key()).unwrap().is_none());
    }

    #[test]
    fn soft_release_marks_released_and_preserves_item() {
        let (s, item) = setup();
        release(&s, &item, false, &ReleaseOptions::default()).unwrap();
        let stored = s.get(item.key()).unwrap().unwrap();
        assert!(stored.is_released);
    }

    #[test]
    fn release_with_final_data() {
        let (s, item) = setup();
        let opts = ReleaseOptions {
            new_data: Some(Some(b"final".to_vec())),
            best_effort: false,
        };
        release(&s, &item, false, &opts).unwrap();
        let stored = s.get(item.key()).unwrap().unwrap();
        assert_eq!(stored.data.as_deref(), Some(&b"final"[..]));
    }

    #[test]
    fn release_errors_when_stolen() {
        let (s, item) = setup();
        // Simulate theft.
        let mut current = s.get(item.key()).unwrap().unwrap();
        current.rvn = Rvn::new();
        s.force_put(current);
        let err = release(&s, &item, true, &ReleaseOptions::default()).unwrap_err();
        assert!(matches!(err, ReleaseError::OwnershipLost));
    }

    #[test]
    fn best_effort_release_swallows_ownership_loss() {
        let (s, item) = setup();
        let mut current = s.get(item.key()).unwrap().unwrap();
        current.rvn = Rvn::new();
        s.force_put(current);
        let ok = release(
            &s,
            &item,
            true,
            &ReleaseOptions { new_data: None, best_effort: true },
        ).unwrap();
        assert!(!ok);
    }
}
```

- [ ] **Step 2: Run tests**

Run: `cargo test -p ddb-lock-core protocol::release::tests`
Expected: `5 passed`.

- [ ] **Step 3: Commit**

```bash
git add crates/ddb-lock-core/src/protocol/release.rs
git commit -m "feat(core): release with delete + soft-release variants"
```

---

## Task A12: `ClientOptions` and scaffold `LockClient` ✅ (commit `99ceea1` + sentinel-fix `1505ff1`)

> **MAJOR DELTA — design change: `Arc<LockClient>`, not raw pointer.** `OwnedLock` holds `Arc<LockClient<S, C>>` (no `*const`, no `unsafe impl Send`). `LockClient::new` returns `Arc<Self>`. `acquire` takes `self: &Arc<Self>` and `Arc::clone`s into the returned `OwnedLock`. Structs carry `S: LockStorage + 'static, C: Clock + 'static`. `heartbeat_handle: Mutex<Option<HeartbeatHandle>>` so `Drop` can `.take()` it. See design deltas #1, #2, #4 at the top. The specific code snippets in this task body are superseded; the repo state as of `99ceea1+1505ff1` is authoritative.

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-client/src/client.rs`
- Create: `ddb-lock-rs/crates/ddb-lock-client/src/tracking.rs`
- Modify: `ddb-lock-rs/crates/ddb-lock-client/src/lib.rs`

- [ ] **Step 1: `lib.rs` module wiring**

```rust
// ddb-lock-client/src/lib.rs
pub mod client;
pub mod heartbeat_thread;
pub mod session_monitor;
pub mod tracking;

pub use client::{ClientOptions, LockClient, OwnedLock};
```

Placeholder files for `heartbeat_thread.rs` and `session_monitor.rs`:

```rust
// heartbeat_thread.rs — filled in Task A13
```

```rust
// session_monitor.rs — filled in Task A16
```

- [ ] **Step 2: `tracking.rs` — held-locks map**

```rust
// ddb-lock-client/src/tracking.rs
use ddb_lock_core::{LockItem, LockKey};
use parking_lot::Mutex;
use std::collections::HashMap;
use std::sync::Arc;

/// Shared map of locks currently owned by this client.
#[derive(Debug, Clone, Default)]
pub struct HeldLocks {
    inner: Arc<Mutex<HashMap<LockKey, LockItem>>>,
}

impl HeldLocks {
    pub fn new() -> Self { Self::default() }

    pub fn insert(&self, item: LockItem) {
        self.inner.lock().insert(item.stored.key.clone(), item);
    }

    pub fn remove(&self, key: &LockKey) -> Option<LockItem> {
        self.inner.lock().remove(key)
    }

    pub fn get_clone(&self, key: &LockKey) -> Option<LockItem> {
        self.inner.lock().get(key).cloned()
    }

    pub fn contains(&self, key: &LockKey) -> bool {
        self.inner.lock().contains_key(key)
    }

    pub fn keys(&self) -> Vec<LockKey> {
        self.inner.lock().keys().cloned().collect()
    }

    pub fn with<R>(&self, key: &LockKey, f: impl FnOnce(Option<&mut LockItem>) -> R) -> R {
        let mut guard = self.inner.lock();
        f(guard.get_mut(key))
    }
}
```

- [ ] **Step 3: `client.rs` — `ClientOptions` and shell**

```rust
// ddb-lock-client/src/client.rs
use crate::tracking::HeldLocks;
use ddb_lock_core::{
    protocol, AcquireError, AcquireOptions, Clock, HeartbeatError, HeartbeatOptions, LockItem,
    LockKey, LockStorage, OwnerName, ReleaseError, ReleaseOptions,
};
use std::sync::Arc;
use std::time::Duration;

#[derive(Debug, Clone)]
pub struct ClientOptions {
    pub owner: OwnerName,
    pub lease_duration: Duration,
    pub heartbeat_period: Duration,
    /// If true, spawn a background thread that heartbeats all held locks on
    /// `heartbeat_period`. If false, the caller must drive heartbeats manually.
    pub background_heartbeat: bool,
    /// If DynamoDB returns a transient "unavailable" response during heartbeat,
    /// keep the lock locally (dangerous; allows temporary dual ownership but
    /// avoids dropping locks during AWS hiccups). Default: false.
    pub hold_lock_on_service_unavailable: bool,
}

impl ClientOptions {
    pub fn new(owner: OwnerName) -> Self {
        Self {
            owner,
            lease_duration: Duration::from_secs(20),
            heartbeat_period: Duration::from_secs(5),
            background_heartbeat: true,
            hold_lock_on_service_unavailable: false,
        }
    }
}

pub struct LockClient<S: LockStorage + 'static, C: Clock + 'static> {
    pub(crate) storage: Arc<S>,
    pub(crate) clock: Arc<C>,
    pub(crate) options: ClientOptions,
    pub(crate) held: HeldLocks,
    pub(crate) heartbeat_handle: Option<crate::heartbeat_thread::Handle>,
}

/// Returned from `acquire`. Automatically released when dropped (best-effort).
pub struct OwnedLock<S: LockStorage + 'static, C: Clock + 'static> {
    client: *const LockClient<S, C>,
    key: LockKey,
    released: bool,
}

// Safety: LockClient uses interior Arcs and is Send+Sync; OwnedLock borrows it
// immutably for the lifetime expressed by the caller.
unsafe impl<S: LockStorage + 'static, C: Clock + 'static> Send for OwnedLock<S, C> {}

impl<S: LockStorage + 'static, C: Clock + 'static> LockClient<S, C> {
    pub fn new(storage: S, clock: C, options: ClientOptions) -> Self {
        let storage = Arc::new(storage);
        let clock = Arc::new(clock);
        let held = HeldLocks::new();
        let heartbeat_handle = if options.background_heartbeat {
            Some(crate::heartbeat_thread::spawn(
                storage.clone(),
                clock.clone(),
                held.clone(),
                options.clone(),
            ))
        } else {
            None
        };
        Self { storage, clock, options, held, heartbeat_handle }
    }

    pub fn acquire(&self, mut opts: AcquireOptions) -> Result<OwnedLock<S, C>, AcquireError> {
        // Reentrant acquire implemented in Task A15.
        if self.held.contains(&opts.key) && opts.reentrant {
            return Ok(OwnedLock { client: self, key: opts.key, released: false });
        }
        // Use client-wide lease_duration unless options override.
        if opts.lease_duration == Duration::from_secs(20) {
            opts.lease_duration = self.options.lease_duration;
        }
        let item = protocol::acquire(&*self.storage, &*self.clock, &self.options.owner, &opts)?;
        let key = item.stored.key.clone();
        self.held.insert(item);
        Ok(OwnedLock { client: self, key, released: false })
    }

    pub fn heartbeat(
        &self,
        key: &LockKey,
        opts: &HeartbeatOptions,
    ) -> Result<(), HeartbeatError> {
        self.held.with(key, |slot| match slot {
            Some(item) => protocol::heartbeat(&*self.storage, &*self.clock, item, opts),
            None => Err(HeartbeatError::OwnershipLost),
        })
    }

    pub fn release(
        &self,
        key: &LockKey,
        delete_on_release: bool,
        opts: &ReleaseOptions,
    ) -> Result<bool, ReleaseError> {
        let item = match self.held.remove(key) {
            Some(i) => i,
            None => return Err(ReleaseError::OwnershipLost),
        };
        protocol::release(&*self.storage, &item, delete_on_release, opts)
    }

    pub fn close(mut self) {
        // Release everything we hold, then stop heartbeat thread.
        for key in self.held.keys() {
            let _ = self.release(&key, true, &ReleaseOptions { best_effort: true, new_data: None });
        }
        if let Some(h) = self.heartbeat_handle.take() { h.shutdown(); }
    }
}

impl<S: LockStorage + 'static, C: Clock + 'static> Drop for LockClient<S, C> {
    fn drop(&mut self) {
        for key in self.held.keys() {
            let item = match self.held.remove(&key) { Some(i) => i, None => continue };
            let _ = protocol::release(
                &*self.storage, &item, true,
                &ReleaseOptions { best_effort: true, new_data: None },
            );
        }
        if let Some(h) = self.heartbeat_handle.take() { h.shutdown(); }
    }
}

impl<S: LockStorage + 'static, C: Clock + 'static> OwnedLock<S, C> {
    pub fn key(&self) -> &LockKey { &self.key }

    pub fn heartbeat(&self, opts: &HeartbeatOptions) -> Result<(), HeartbeatError> {
        let client = unsafe { &*self.client };
        client.heartbeat(&self.key, opts)
    }

    pub fn release(mut self, delete: bool, opts: &ReleaseOptions) -> Result<bool, ReleaseError> {
        self.released = true;
        let client = unsafe { &*self.client };
        client.release(&self.key, delete, opts)
    }
}

impl<S: LockStorage + 'static, C: Clock + 'static> Drop for OwnedLock<S, C> {
    fn drop(&mut self) {
        if self.released { return; }
        let client = unsafe { &*self.client };
        let _ = client.release(
            &self.key, true,
            &ReleaseOptions { best_effort: true, new_data: None },
        );
    }
}
```

- [ ] **Step 4: Test the client shell (acquire+release round trip)**

Create `ddb-lock-rs/crates/ddb-lock-client/src/client.rs` append test module:

```rust
#[cfg(test)]
mod tests {
    use super::*;
    use ddb_lock_memory::{MemStorage, MockClock};
    use ddb_lock_core::LockKey;

    fn opts() -> ClientOptions {
        let mut o = ClientOptions::new(OwnerName::new("alice"));
        o.background_heartbeat = false; // heartbeat thread lands in A13
        o
    }

    #[test]
    fn acquire_and_release_round_trip() {
        let c = LockClient::new(MemStorage::new(), MockClock::new(), opts());
        let mut aopts = AcquireOptions::new(LockKey::new("k"));
        aopts.acquire_timeout = Duration::from_millis(0);
        let lock = c.acquire(aopts).unwrap();
        let released = lock.release(true, &ReleaseOptions::default()).unwrap();
        assert!(released);
    }
}
```

Add to `ddb-lock-client/Cargo.toml`:

```toml
[dev-dependencies]
ddb-lock-memory = { path = "../ddb-lock-memory" }
```

- [ ] **Step 5: Run tests**

Run: `cargo test -p ddb-lock-client`
Expected: `1 passed`.

- [ ] **Step 6: Commit**

```bash
git add crates/ddb-lock-client
git commit -m "feat(client): LockClient scaffold with acquire/release round trip"
```

---

## Task A13: Background heartbeat thread ✅ (commit `e209e13`)

> **Delta:** thread takes `Arc<S>, Arc<C>, HeldLocks, ClientOptions` — NOT `Arc<LockClient>`. Avoids cycle.

**Files:**
- Modify: `ddb-lock-rs/crates/ddb-lock-client/src/heartbeat_thread.rs`

- [ ] **Step 1: Implement the thread**

```rust
// ddb-lock-client/src/heartbeat_thread.rs
use crate::client::ClientOptions;
use crate::tracking::HeldLocks;
use ddb_lock_core::{protocol, Clock, HeartbeatOptions, LockStorage, StorageError};
use parking_lot::{Condvar, Mutex};
use std::sync::Arc;
use std::thread::{self, JoinHandle};

pub struct Handle {
    inner: Arc<State>,
    join: Option<JoinHandle<()>>,
}

#[derive(Default)]
struct State {
    shutting_down: Mutex<bool>,
    cv: Condvar,
}

impl Handle {
    pub fn shutdown(mut self) {
        {
            let mut g = self.inner.shutting_down.lock();
            *g = true;
            self.inner.cv.notify_all();
        }
        if let Some(j) = self.join.take() {
            let _ = j.join();
        }
    }
}

pub fn spawn<S: LockStorage + 'static, C: Clock + 'static>(
    storage: Arc<S>,
    clock: Arc<C>,
    held: HeldLocks,
    options: ClientOptions,
) -> Handle {
    let state = Arc::new(State::default());
    let state2 = state.clone();
    let join = thread::Builder::new()
        .name("ddb-lock-heartbeat".into())
        .spawn(move || run(storage, clock, held, options, state2))
        .expect("spawn heartbeat thread");
    Handle { inner: state, join: Some(join) }
}

fn run<S: LockStorage, C: Clock>(
    storage: Arc<S>,
    clock: Arc<C>,
    held: HeldLocks,
    options: ClientOptions,
    state: Arc<State>,
) {
    loop {
        // Sleep until the next tick, or until shutdown.
        {
            let mut g = state.shutting_down.lock();
            if *g { return; }
            state.cv.wait_for(&mut g, options.heartbeat_period);
            if *g { return; }
        }

        // Heartbeat each held lock.
        for key in held.keys() {
            held.with(&key, |slot| {
                let Some(item) = slot else { return };
                match protocol::heartbeat(&*storage, &*clock, item, &HeartbeatOptions::default()) {
                    Ok(()) => {}
                    Err(ddb_lock_core::HeartbeatError::OwnershipLost)
                    | Err(ddb_lock_core::HeartbeatError::LeaseExpired) => {
                        *slot = None; // clearing via &mut Option is not possible here
                    }
                    Err(ddb_lock_core::HeartbeatError::Storage(StorageError::Unavailable(_)))
                        if options.hold_lock_on_service_unavailable =>
                    {
                        // Leave as-is; we'll retry on the next tick.
                    }
                    Err(e) => {
                        tracing::warn!(?key, ?e, "heartbeat error");
                    }
                }
            });
            // If heartbeat decided to drop this lock, remove it from the map.
            if held.get_clone(&key).map(|i| i.is_expired(clock.now())).unwrap_or(false) {
                held.remove(&key);
            }
        }
    }
}
```

*Note: the `slot` pattern needs `Option<&mut LockItem>` semantics. The tracking `with` returns `Option<&mut LockItem>`, which we can't replace in-place; instead detect the failure and remove outside the closure.*

Adjust `tracking::HeldLocks::with` to return a small `enum Outcome { Ok, Lost }`:

```rust
// Replace the `with` method in tracking.rs:
pub fn heartbeat_in_place<S: LockStorage, C: Clock>(
    &self,
    key: &LockKey,
    storage: &S,
    clock: &C,
    opts: &ddb_lock_core::HeartbeatOptions,
) -> Result<(), ddb_lock_core::HeartbeatError> {
    let mut guard = self.inner.lock();
    match guard.get_mut(key) {
        Some(item) => ddb_lock_core::protocol::heartbeat(storage, clock, item, opts),
        None => Err(ddb_lock_core::HeartbeatError::OwnershipLost),
    }
}
```

Then simplify `run()`:

```rust
fn run<S: LockStorage, C: Clock>(
    storage: Arc<S>,
    clock: Arc<C>,
    held: HeldLocks,
    options: ClientOptions,
    state: Arc<State>,
) {
    loop {
        {
            let mut g = state.shutting_down.lock();
            if *g { return; }
            state.cv.wait_for(&mut g, options.heartbeat_period);
            if *g { return; }
        }
        for key in held.keys() {
            match held.heartbeat_in_place(&key, &*storage, &*clock, &HeartbeatOptions::default()) {
                Ok(()) => {}
                Err(ddb_lock_core::HeartbeatError::OwnershipLost)
                | Err(ddb_lock_core::HeartbeatError::LeaseExpired) => {
                    held.remove(&key);
                }
                Err(ddb_lock_core::HeartbeatError::Storage(StorageError::Unavailable(_)))
                    if options.hold_lock_on_service_unavailable => {}
                Err(e) => tracing::warn!(?key, ?e, "heartbeat error"),
            }
        }
    }
}
```

Also remove `HeldLocks::with` since we no longer use it (or keep for future callers).

- [ ] **Step 2: Add an end-to-end test**

Append to `client.rs` test module:

```rust
    #[test]
    fn background_heartbeat_keeps_lock_alive_past_lease() {
        let storage = MemStorage::new();
        let clock = MockClock::new();
        let mut o = ClientOptions::new(OwnerName::new("alice"));
        o.background_heartbeat = true;
        o.lease_duration = Duration::from_secs(10);
        o.heartbeat_period = Duration::from_secs(1);
        let c = LockClient::new(storage.clone(), clock.clone(), o);

        let mut aopts = AcquireOptions::new(LockKey::new("k"));
        aopts.lease_duration = Duration::from_secs(10);
        let _lock = c.acquire(aopts).unwrap();

        // Advance past the lease. Heartbeats should keep the RVN fresh.
        let rvn_before = storage.get(&LockKey::new("k")).unwrap().unwrap().rvn;
        for _ in 0..30 {
            clock.advance(Duration::from_secs(1));
            std::thread::sleep(Duration::from_millis(5));
        }
        let rvn_after = storage.get(&LockKey::new("k")).unwrap().unwrap().rvn;
        assert_ne!(rvn_before, rvn_after, "heartbeat should have rotated RVN");
    }
```

- [ ] **Step 3: Run tests**

Run: `cargo test -p ddb-lock-client`
Expected: `2 passed`.

- [ ] **Step 4: Commit**

```bash
git add crates/ddb-lock-client
git commit -m "feat(client): background heartbeat thread with shutdown"
```

---

## Task A14: Reentrant acquire ✅ (commit `0f17e95`)

> **Delta:** `LockClient::release` is lenient — returns `Ok(true)` (not `Err(OwnershipLost)`) when the key isn't held. See design delta #5.

The `OwnedLock` returned by a reentrant acquire should NOT release on drop (otherwise the outer handle releases the lock the inner code still expects). Add a reference count.

**Files:**
- Modify: `ddb-lock-rs/crates/ddb-lock-client/src/tracking.rs`
- Modify: `ddb-lock-rs/crates/ddb-lock-client/src/client.rs`

- [ ] **Step 1: Add ref count to tracking**

```rust
// In tracking.rs, change HashMap value to (LockItem, u32):
#[derive(Debug, Clone, Default)]
pub struct HeldLocks {
    inner: Arc<Mutex<HashMap<LockKey, (LockItem, u32)>>>,
}

impl HeldLocks {
    pub fn new() -> Self { Self::default() }

    pub fn insert_new(&self, item: LockItem) {
        self.inner.lock().insert(item.stored.key.clone(), (item, 1));
    }

    /// Returns Some(existing_item) and increments refcount if present.
    pub fn bump_if_held(&self, key: &LockKey) -> Option<LockItem> {
        let mut guard = self.inner.lock();
        guard.get_mut(key).map(|(item, rc)| { *rc += 1; item.clone() })
    }

    /// Decrement refcount. Returns the item to release iff refcount hit zero.
    pub fn release_one(&self, key: &LockKey) -> Option<LockItem> {
        let mut guard = self.inner.lock();
        let rc = match guard.get_mut(key) { Some((_, rc)) => rc, None => return None };
        *rc -= 1;
        if *rc == 0 {
            guard.remove(key).map(|(i, _)| i)
        } else {
            None
        }
    }

    pub fn remove(&self, key: &LockKey) -> Option<LockItem> {
        self.inner.lock().remove(key).map(|(i, _)| i)
    }

    pub fn contains(&self, key: &LockKey) -> bool {
        self.inner.lock().contains_key(key)
    }

    pub fn keys(&self) -> Vec<LockKey> {
        self.inner.lock().keys().cloned().collect()
    }

    pub fn heartbeat_in_place<S: LockStorage, C: Clock>(
        &self,
        key: &LockKey,
        storage: &S,
        clock: &C,
        opts: &ddb_lock_core::HeartbeatOptions,
    ) -> Result<(), ddb_lock_core::HeartbeatError> {
        let mut guard = self.inner.lock();
        match guard.get_mut(key) {
            Some((item, _)) => ddb_lock_core::protocol::heartbeat(storage, clock, item, opts),
            None => Err(ddb_lock_core::HeartbeatError::OwnershipLost),
        }
    }
}
```

- [ ] **Step 2: Update `LockClient::acquire` and `release` paths**

```rust
// In client.rs, replace the acquire body:
pub fn acquire(&self, mut opts: AcquireOptions) -> Result<OwnedLock<S, C>, AcquireError> {
    if opts.reentrant {
        if let Some(_existing) = self.held.bump_if_held(&opts.key) {
            return Ok(OwnedLock { client: self, key: opts.key, released: false });
        }
    }
    if opts.lease_duration == Duration::from_secs(20) {
        opts.lease_duration = self.options.lease_duration;
    }
    let item = protocol::acquire(&*self.storage, &*self.clock, &self.options.owner, &opts)?;
    let key = item.stored.key.clone();
    self.held.insert_new(item);
    Ok(OwnedLock { client: self, key, released: false })
}

// And release:
pub fn release(
    &self,
    key: &LockKey,
    delete_on_release: bool,
    opts: &ReleaseOptions,
) -> Result<bool, ReleaseError> {
    let item = match self.held.release_one(key) {
        Some(i) => i, // refcount hit zero; actually release with storage
        None => return Ok(true), // refcount still positive OR not held at all
    };
    protocol::release(&*self.storage, &item, delete_on_release, opts)
}
```

- [ ] **Step 3: Add reentrant acquire test**

```rust
    #[test]
    fn reentrant_acquire_returns_second_handle_without_storage_roundtrip() {
        let storage = MemStorage::new();
        let c = LockClient::new(storage.clone(), MockClock::new(), opts());

        let mut aopts = AcquireOptions::new(LockKey::new("k"));
        aopts.reentrant = true;
        aopts.acquire_timeout = Duration::from_millis(0);

        let outer = c.acquire(aopts.clone()).unwrap();
        let rvn_before = storage.get(&LockKey::new("k")).unwrap().unwrap().rvn;
        let inner = c.acquire(aopts).unwrap();
        let rvn_after = storage.get(&LockKey::new("k")).unwrap().unwrap().rvn;
        assert_eq!(rvn_before, rvn_after, "reentrant must not roundtrip to storage");

        // Inner drops first: storage still holds the lock because outer is alive.
        drop(inner);
        assert!(storage.get(&LockKey::new("k")).unwrap().is_some());
        drop(outer);
        // Drop of outer completes release.
        assert!(storage.get(&LockKey::new("k")).unwrap().is_none());
    }
```

- [ ] **Step 4: Run tests**

Run: `cargo test -p ddb-lock-client`
Expected: `3 passed`.

- [ ] **Step 5: Commit**

```bash
git add crates/ddb-lock-client
git commit -m "feat(client): reentrant acquire with refcounted handles"
```

---

## Task A15: `SessionMonitor` — danger-zone callback ✅ (commit `b9b8dfd`)

> **Delta:** callback attached via `OwnedLock::on_danger(safe_time, cb)` after acquire — NOT via `AcquireOptions` (which would require `Clone` on `FnOnce`). `SessionMonitorRegistry` (analogous to `HeldLocks`) shared between client and heartbeat thread so heartbeats call `record_heartbeat(&key)` to reset the danger timer. See design delta #6.

**Files:**
- Modify: `ddb-lock-rs/crates/ddb-lock-client/src/session_monitor.rs`
- Modify: `ddb-lock-rs/crates/ddb-lock-client/src/client.rs`

- [ ] **Step 1: Implement `SessionMonitor`**

```rust
// ddb-lock-client/src/session_monitor.rs
use parking_lot::Mutex;
use std::sync::Arc;
use std::time::{Duration, Instant};

type Callback = Box<dyn FnOnce() + Send + 'static>;

/// Fires `callback` on a background thread if the lock has not been
/// heartbeated for `safe_time` before its lease expires — i.e., the caller is
/// about to lose the lock and should stop using it.
pub struct SessionMonitor {
    state: Arc<MonitorState>,
    _handle: std::thread::JoinHandle<()>,
}

struct MonitorState {
    safe_time: Duration,
    last_heartbeat: Mutex<Instant>,
    callback: Mutex<Option<Callback>>,
    fired: Mutex<bool>,
    shutdown: Mutex<bool>,
    cv: parking_lot::Condvar,
}

impl SessionMonitor {
    pub fn start(
        lease_duration: Duration,
        safe_time: Duration,
        callback: impl FnOnce() + Send + 'static,
    ) -> Self {
        assert!(safe_time < lease_duration);
        let state = Arc::new(MonitorState {
            safe_time,
            last_heartbeat: Mutex::new(Instant::now()),
            callback: Mutex::new(Some(Box::new(callback))),
            fired: Mutex::new(false),
            shutdown: Mutex::new(false),
            cv: parking_lot::Condvar::new(),
        });
        let s = state.clone();
        let handle = std::thread::Builder::new()
            .name("ddb-lock-session".into())
            .spawn(move || run(s, lease_duration))
            .unwrap();
        Self { state, _handle: handle }
    }

    pub fn record_heartbeat(&self) {
        *self.state.last_heartbeat.lock() = Instant::now();
    }

    pub fn shutdown(&self) {
        *self.state.shutdown.lock() = true;
        self.state.cv.notify_all();
    }
}

fn run(state: Arc<MonitorState>, lease_duration: Duration) {
    loop {
        let now = Instant::now();
        let last = *state.last_heartbeat.lock();
        let elapsed = now.saturating_duration_since(last);
        let danger_at = lease_duration.saturating_sub(state.safe_time);

        if elapsed >= danger_at {
            let mut fired = state.fired.lock();
            if !*fired {
                if let Some(cb) = state.callback.lock().take() {
                    *fired = true;
                    drop(fired);
                    cb();
                }
            }
            return;
        }

        let sleep = danger_at - elapsed;
        let mut g = state.shutdown.lock();
        if *g { return; }
        state.cv.wait_for(&mut g, sleep);
        if *g { return; }
    }
}
```

- [ ] **Step 2: Wire it into `LockClient::acquire` when provided**

Add to `AcquireOptions`:

```rust
// In options.rs, add field and constructor support:
pub session_monitor: Option<SessionMonitorConfig>,

#[derive(Debug, Clone)]
pub struct SessionMonitorConfig {
    pub safe_time: Duration,
}
```

(And update `AcquireOptions::new` to set `session_monitor: None`.)

In `client.rs`, track monitors per lock:

```rust
pub struct LockClient<S, C> {
    // ... existing fields
    pub(crate) session_monitors: parking_lot::Mutex<std::collections::HashMap<ddb_lock_core::LockKey, crate::session_monitor::SessionMonitor>>,
}
```

Update `new` and `acquire` accordingly; when acquiring a lock with `session_monitor` set, spawn a `SessionMonitor::start` and register it.

Update `heartbeat` wrapper and heartbeat thread to call `monitor.record_heartbeat()` on success.

Update `release` and `Drop` to `shutdown()` the monitor.

- [ ] **Step 3: Test that the callback fires when heartbeats stop**

```rust
    #[test]
    fn session_monitor_fires_when_heartbeat_stops() {
        use std::sync::atomic::{AtomicBool, Ordering};
        let storage = MemStorage::new();
        let mut o = ClientOptions::new(OwnerName::new("alice"));
        o.background_heartbeat = false; // we control heartbeats
        o.lease_duration = Duration::from_millis(200);
        let c = LockClient::new(storage.clone(), ddb_lock_core::clock::SystemClock, o);

        let fired = Arc::new(AtomicBool::new(false));
        let f = fired.clone();
        let mut aopts = AcquireOptions::new(LockKey::new("k"));
        aopts.session_monitor = Some(ddb_lock_core::options::SessionMonitorConfig {
            safe_time: Duration::from_millis(50),
        });
        // Monitor fires after ~150ms of no heartbeat.
        let _lock = c.acquire(aopts).unwrap();
        // Register the callback externally via a thin wrapper: for this scaffold,
        // expose a `on_lock_danger` method on LockClient or a builder hook.
        // (Simplest: AcquireOptions gains a callback field OwnedLock::on_danger(cb).)

        std::thread::sleep(Duration::from_millis(200));
        assert!(fired.load(Ordering::SeqCst), "monitor should have fired");
    }
```

*Decision needed during implementation: threading the callback through `AcquireOptions` requires boxed `FnOnce`, which breaks `Clone`. Simpler: add `OwnedLock::on_danger(cb)` that attaches a callback after acquire. Use that in the test.*

- [ ] **Step 4: Run tests**

Run: `cargo test -p ddb-lock-client`
Expected: all previous tests plus monitor test pass.

- [ ] **Step 5: Commit**

```bash
git add crates/ddb-lock-client
git commit -m "feat(client): SessionMonitor danger-zone callback"
```

---

## Task A16: Concurrency test — N-owner contention invariant ✅ (commit `b01a3c2`)

This is the M4 cornerstone: randomly interleaved acquire/heartbeat/release from multiple clients on the same `MemStorage`, asserting that at most one live owner exists for each key at any observable moment.

**Files:**
- Create: `ddb-lock-rs/tests/contention.rs`

- [ ] **Step 1: Add cross-crate integration test dependencies**

Create a top-level `Cargo.toml` section:

```toml
# In workspace Cargo.toml, already covers members. Create a fifth "tests" dummy crate
# or put tests inside ddb-lock-client's integration-tests directory. Preferred:
```

Put integration test under `crates/ddb-lock-client/tests/contention.rs`:

```rust
// crates/ddb-lock-client/tests/contention.rs
use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::{AcquireError, AcquireOptions, LockKey, OwnerName, ReleaseOptions};
use ddb_lock_memory::{MemStorage, MockClock};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

#[test]
fn at_most_one_owner_per_key_under_contention() {
    let storage = MemStorage::new();
    let clock = MockClock::new();
    let live_holders = Arc::new(AtomicUsize::new(0));
    let max_concurrent = Arc::new(AtomicUsize::new(0));

    let mut threads = Vec::new();
    for i in 0..8 {
        let s = storage.clone();
        let cl = clock.clone();
        let lh = live_holders.clone();
        let mc = max_concurrent.clone();
        threads.push(std::thread::spawn(move || {
            let mut opts = ClientOptions::new(OwnerName::new(format!("worker-{i}")));
            opts.background_heartbeat = false;
            opts.lease_duration = Duration::from_secs(30);
            let client = LockClient::new(s, cl, opts);

            for _ in 0..20 {
                let mut a = AcquireOptions::new(LockKey::new("K"));
                a.lease_duration = Duration::from_secs(30);
                a.acquire_timeout = Duration::from_secs(10);
                a.refresh_period = Duration::from_millis(5);

                let lock = match client.acquire(a) {
                    Ok(l) => l,
                    Err(AcquireError::Timeout) => continue,
                    Err(e) => panic!("acquire: {e:?}"),
                };

                let now = lh.fetch_add(1, Ordering::SeqCst) + 1;
                mc.fetch_max(now, Ordering::SeqCst);
                // "Critical section" — trivial, but we assert exclusivity
                // by inspecting the atomic count.
                assert_eq!(now, 1, "more than one thread in critical section");
                std::thread::sleep(Duration::from_millis(1));
                lh.fetch_sub(1, Ordering::SeqCst);

                let _ = lock.release(true, &ReleaseOptions::default());
            }
        }));
    }

    // Tick the clock so any blocked acquires that end up sleeping see time move.
    for _ in 0..200 {
        std::thread::sleep(Duration::from_millis(2));
        clock.advance(Duration::from_millis(2));
    }

    for t in threads { t.join().unwrap(); }
    assert_eq!(max_concurrent.load(Ordering::SeqCst), 1);
}
```

- [ ] **Step 2: Write lease-expiry test (crash-then-steal)**

Create `crates/ddb-lock-client/tests/lease_expiry.rs`:

```rust
use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::{AcquireOptions, LockKey, OwnerName};
use ddb_lock_memory::{MemStorage, MockClock};
use std::time::Duration;

#[test]
fn crashed_owner_lock_is_stolen_after_lease_expires() {
    let storage = MemStorage::new();
    let clock = MockClock::new();

    // Alice acquires, then "crashes" (we just drop her client without shutting
    // down heartbeats? no — simpler: acquire with background_heartbeat=false,
    // then forget to release.).
    let mut alice_opts = ClientOptions::new(OwnerName::new("alice"));
    alice_opts.background_heartbeat = false;
    alice_opts.lease_duration = Duration::from_secs(5);
    let alice = LockClient::new(storage.clone(), clock.clone(), alice_opts);
    let mut a = AcquireOptions::new(LockKey::new("k"));
    a.lease_duration = Duration::from_secs(5);
    a.acquire_timeout = Duration::from_millis(0);
    let alice_lock = alice.acquire(a).unwrap();
    std::mem::forget(alice_lock); // simulate crash — no Drop release

    // Bob tries; blocks in polling until lease expires.
    let mut bob_opts = ClientOptions::new(OwnerName::new("bob"));
    bob_opts.background_heartbeat = false;
    bob_opts.lease_duration = Duration::from_secs(5);
    let bob = LockClient::new(storage.clone(), clock.clone(), bob_opts);

    let clock2 = clock.clone();
    let bob_handle = std::thread::spawn(move || {
        let mut a = AcquireOptions::new(LockKey::new("k"));
        a.lease_duration = Duration::from_secs(5);
        a.acquire_timeout = Duration::from_secs(30);
        a.refresh_period = Duration::from_millis(20);
        bob.acquire(a).unwrap()
    });

    std::thread::sleep(Duration::from_millis(100));
    clock.advance(Duration::from_secs(7));
    let bob_lock = bob_handle.join().unwrap();
    assert_eq!(bob_lock.key(), &LockKey::new("k"));
}
```

- [ ] **Step 3: Run the integration tests**

Run: `cargo test -p ddb-lock-client --tests`
Expected: all tests pass. The contention test may be flaky at first; run 3× to check:

`for i in 1 2 3; do cargo test -p ddb-lock-client --tests contention -- --nocapture; done`

- [ ] **Step 4: Commit**

```bash
git add crates/ddb-lock-client/tests
git commit -m "test(client): contention and lease-expiry integration tests"
```

---

## Task A17: Property test — randomized interleavings ✅ (commit `d417d06`)

> **Delta:** invariant checked against **storage state**, not just local handle count. At most one client whose `holders[i].is_some()` AND whose owner matches `storage.get(&key).unwrap().owner`. Distinguishes live holders from stale-but-not-yet-dropped ones. `run` returns `Result<(), TestCaseError>` so `prop_assert!` expands correctly.

Use `proptest` to fuzz the sequence of acquire/heartbeat/release/advance-time operations across multiple clients and verify mutual exclusion.

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-client/tests/proptest_interleavings.rs`

- [ ] **Step 1: Write the property test**

Add to `ddb-lock-client/Cargo.toml`:

```toml
[dev-dependencies]
proptest = { workspace = true }
```

```rust
// crates/ddb-lock-client/tests/proptest_interleavings.rs
use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::{AcquireOptions, LockKey, OwnerName, ReleaseOptions};
use ddb_lock_memory::{MemStorage, MockClock};
use proptest::prelude::*;
use std::time::Duration;

#[derive(Debug, Clone)]
enum Op {
    Acquire(usize),       // which client
    Release(usize),
    Heartbeat(usize),
    Advance(u32),         // millis
}

fn arb_op(n_clients: usize) -> impl Strategy<Value = Op> {
    prop_oneof![
        (0..n_clients).prop_map(Op::Acquire),
        (0..n_clients).prop_map(Op::Release),
        (0..n_clients).prop_map(Op::Heartbeat),
        (1u32..200).prop_map(Op::Advance),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 200, .. ProptestConfig::default() })]
    #[test]
    fn mutual_exclusion_holds(ops in proptest::collection::vec(arb_op(3), 1..60)) {
        run(&ops);
    }
}

fn run(ops: &[Op]) {
    let storage = MemStorage::new();
    let clock = MockClock::new();
    let clients: Vec<_> = (0..3).map(|i| {
        let mut o = ClientOptions::new(OwnerName::new(format!("c-{i}")));
        o.background_heartbeat = false;
        o.lease_duration = Duration::from_millis(500);
        LockClient::new(storage.clone(), clock.clone(), o)
    }).collect();

    let mut holders: [Option<_>; 3] = [None, None, None];
    let key = LockKey::new("K");

    for op in ops {
        match op {
            Op::Acquire(i) => {
                if holders[*i].is_some() { continue; }
                let mut a = AcquireOptions::new(key.clone());
                a.lease_duration = Duration::from_millis(500);
                a.acquire_timeout = Duration::from_millis(0);
                a.skip_blocking_wait = true;
                if let Ok(lock) = clients[*i].acquire(a) {
                    holders[*i] = Some(lock);
                }
            }
            Op::Release(i) => {
                if let Some(l) = holders[*i].take() {
                    let _ = l.release(true, &ReleaseOptions::default());
                }
            }
            Op::Heartbeat(i) => {
                if let Some(l) = &holders[*i] {
                    let _ = l.heartbeat(&ddb_lock_core::HeartbeatOptions::default());
                }
            }
            Op::Advance(ms) => clock.advance(Duration::from_millis(*ms as u64)),
        }
        // Invariant check: at most one non-released, non-expired owner in storage.
        if let Some(item) = storage.get(&key).unwrap() {
            if !item.is_released {
                let now = clock.now();
                let live_in_storage = now.saturating_duration_since(
                    /* stored.acquired_at is not tracked in StoredLock */
                    // We approximate: exactly one live holder in `holders[]`.
                    now
                );
                let _ = live_in_storage;
            }
        }
        let n_local_holders = holders.iter().filter(|h| h.is_some()).count();
        assert!(n_local_holders <= 1, "more than one client holds the lock");
    }
}
```

*Note: the "live owner in storage" check is imprecise without storing `acquired_at` in `StoredLock`. The per-client held count is exact.*

- [ ] **Step 2: Run**

Run: `cargo test -p ddb-lock-client --test proptest_interleavings`
Expected: 200 cases pass.

- [ ] **Step 3: Commit**

```bash
git add crates/ddb-lock-client/tests/proptest_interleavings.rs crates/ddb-lock-client/Cargo.toml
git commit -m "test(client): proptest for randomized interleavings"
```

---

## Task A18: DynamoDB adapter — attribute mapping ✅ (commit `fba417e`)

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-dynamodb/src/attrs.rs`

- [ ] **Step 1: Serialize/deserialize `StoredLock` ↔ DynamoDB `AttributeValue`**

```rust
// ddb-lock-dynamodb/src/attrs.rs
use aws_sdk_dynamodb::types::AttributeValue;
use ddb_lock_core::{LockKey, OwnerName, Rvn, StoredLock};
use std::collections::HashMap;
use std::time::Duration;
use uuid::Uuid;

pub const A_PK: &str = "lock_key";
pub const A_SK: &str = "sort_key";
pub const A_OWNER: &str = "owner_name";
pub const A_RVN: &str = "record_version_number";
pub const A_LEASE_MS: &str = "lease_duration_ms";
pub const A_DATA: &str = "data";
pub const A_RELEASED: &str = "is_released";

pub fn to_item(lock: &StoredLock) -> HashMap<String, AttributeValue> {
    let mut m = HashMap::new();
    m.insert(A_PK.into(), AttributeValue::S(lock.key.partition.clone()));
    if let Some(s) = &lock.key.sort {
        m.insert(A_SK.into(), AttributeValue::S(s.clone()));
    }
    m.insert(A_OWNER.into(), AttributeValue::S(lock.owner.0.clone()));
    m.insert(A_RVN.into(), AttributeValue::S(lock.rvn.0.to_string()));
    m.insert(
        A_LEASE_MS.into(),
        AttributeValue::N(lock.lease_duration.as_millis().to_string()),
    );
    if let Some(d) = &lock.data {
        m.insert(A_DATA.into(), AttributeValue::B(aws_sdk_dynamodb::primitives::Blob::new(d.clone())));
    }
    if lock.is_released {
        m.insert(A_RELEASED.into(), AttributeValue::S("1".into()));
    }
    m
}

pub fn from_item(mut m: HashMap<String, AttributeValue>) -> Option<StoredLock> {
    let partition = m.remove(A_PK)?.as_s().ok()?.clone();
    let sort = m.remove(A_SK).and_then(|v| v.as_s().ok().cloned());
    let owner = m.remove(A_OWNER)?.as_s().ok()?.clone();
    let rvn_str = m.remove(A_RVN)?.as_s().ok()?.clone();
    let rvn = Rvn(Uuid::parse_str(&rvn_str).ok()?);
    let lease_ms: u64 = m.remove(A_LEASE_MS)?.as_n().ok()?.parse().ok()?;
    let data = m.remove(A_DATA).and_then(|v| v.as_b().ok().map(|b| b.as_ref().to_vec()));
    let is_released = m
        .remove(A_RELEASED)
        .and_then(|v| v.as_s().ok().cloned())
        .map(|s| s == "1")
        .unwrap_or(false);
    Some(StoredLock {
        key: LockKey { partition, sort },
        owner: OwnerName(owner),
        rvn,
        lease_duration: Duration::from_millis(lease_ms),
        data,
        is_released,
    })
}

pub fn key_map(key: &LockKey) -> HashMap<String, AttributeValue> {
    let mut m = HashMap::new();
    m.insert(A_PK.into(), AttributeValue::S(key.partition.clone()));
    if let Some(s) = &key.sort {
        m.insert(A_SK.into(), AttributeValue::S(s.clone()));
    }
    m
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn round_trip() {
        let lock = StoredLock {
            key: LockKey { partition: "p".into(), sort: Some("s".into()) },
            owner: OwnerName("alice".into()),
            rvn: Rvn::new(),
            lease_duration: Duration::from_secs(20),
            data: Some(b"d".to_vec()),
            is_released: false,
        };
        let m = to_item(&lock);
        let back = from_item(m).unwrap();
        assert_eq!(back, lock);
    }
}
```

- [ ] **Step 2: Run**

Run: `cargo test -p ddb-lock-dynamodb`
Expected: `1 passed`.

- [ ] **Step 3: Commit**

```bash
git add crates/ddb-lock-dynamodb/src/attrs.rs
git commit -m "feat(dynamodb): StoredLock ⇌ AttributeValue mapping"
```

---

## Task A19: DynamoDB adapter — conditional expressions ✅ (commit `cc9d0a6`)

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-dynamodb/src/conditions.rs`

- [ ] **Step 1: Build condition strings + expression-attribute-value maps**

```rust
// ddb-lock-dynamodb/src/conditions.rs
use aws_sdk_dynamodb::types::AttributeValue;
use ddb_lock_core::{OwnerName, Rvn};
use std::collections::HashMap;

pub const PK_NOT_EXISTS: &str = "attribute_not_exists(#pk)";

pub const PK_EXISTS_RVN_OWNER_MATCH: &str =
    "attribute_exists(#pk) AND #rvn = :rvn AND #owner = :owner";

pub fn names() -> HashMap<String, String> {
    let mut m = HashMap::new();
    m.insert("#pk".into(), crate::attrs::A_PK.into());
    m.insert("#rvn".into(), crate::attrs::A_RVN.into());
    m.insert("#owner".into(), crate::attrs::A_OWNER.into());
    m
}

pub fn values_rvn_owner(rvn: &Rvn, owner: &OwnerName) -> HashMap<String, AttributeValue> {
    let mut m = HashMap::new();
    m.insert(":rvn".into(), AttributeValue::S(rvn.0.to_string()));
    m.insert(":owner".into(), AttributeValue::S(owner.0.clone()));
    m
}
```

- [ ] **Step 2: Commit**

```bash
git add crates/ddb-lock-dynamodb/src/conditions.rs
git commit -m "feat(dynamodb): conditional expression constants"
```

---

## Task A20: DynamoDB adapter — `LockStorage` impl ✅ (commit `4bd4a9e` + docs `ea39ccf`)

> **Delta:** `update_if` via `PutItem` (not `UpdateItem`) overwrites the whole row — this **requires** the DynamoDB table to be lock-client-exclusive. `DynamoDbStorage::new` now carries a doc warning about this and about nested `block_on` panic in async contexts.

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-dynamodb/src/storage.rs`
- Modify: `ddb-lock-rs/crates/ddb-lock-dynamodb/src/lib.rs`

- [ ] **Step 1: Implement `DynamoDbStorage`**

```rust
// ddb-lock-dynamodb/src/storage.rs
use crate::{attrs, conditions};
use aws_sdk_dynamodb::error::SdkError;
use aws_sdk_dynamodb::operation::delete_item::DeleteItemError;
use aws_sdk_dynamodb::operation::put_item::PutItemError;
use aws_sdk_dynamodb::operation::update_item::UpdateItemError;
use aws_sdk_dynamodb::Client;
use ddb_lock_core::{LockKey, LockStorage, OwnerName, Rvn, StorageError, StoredLock};
use std::sync::Arc;
use tokio::runtime::Handle as RtHandle;

pub struct DynamoDbStorage {
    client: Arc<Client>,
    table: String,
    runtime: RtHandle,
}

impl DynamoDbStorage {
    /// Construct from an existing tokio handle. The caller is responsible for
    /// keeping the runtime alive.
    pub fn new(client: Client, table: impl Into<String>, runtime: RtHandle) -> Self {
        Self { client: Arc::new(client), table: table.into(), runtime }
    }
}

fn convert<E: std::fmt::Display + std::fmt::Debug + Send + Sync + 'static>(e: SdkError<E>) -> StorageError {
    use aws_sdk_dynamodb::error::ProvideErrorMetadata;
    let transient = match &e {
        SdkError::TimeoutError(_) | SdkError::DispatchFailure(_) => true,
        SdkError::ServiceError(svc) => svc.err().code().map(|c| c == "ProvisionedThroughputExceededException"
            || c == "ThrottlingException" || c == "InternalServerError").unwrap_or(false),
        _ => false,
    };
    if transient {
        StorageError::Unavailable(format!("{e}"))
    } else {
        StorageError::Backend(Box::new(std::io::Error::new(std::io::ErrorKind::Other, format!("{e:?}"))))
    }
}

impl LockStorage for DynamoDbStorage {
    fn get(&self, key: &LockKey) -> Result<Option<StoredLock>, StorageError> {
        let client = self.client.clone();
        let table = self.table.clone();
        let km = attrs::key_map(key);
        self.runtime.block_on(async move {
            let resp = client
                .get_item()
                .table_name(&table)
                .consistent_read(true)
                .set_key(Some(km))
                .send()
                .await
                .map_err(convert)?;
            Ok(resp.item.and_then(attrs::from_item))
        })
    }

    fn put_if_absent(&self, item: &StoredLock) -> Result<(), StorageError> {
        let client = self.client.clone();
        let table = self.table.clone();
        let m = attrs::to_item(item);
        let names = conditions::names();
        self.runtime.block_on(async move {
            match client
                .put_item()
                .table_name(&table)
                .condition_expression(conditions::PK_NOT_EXISTS)
                .set_expression_attribute_names(Some(names))
                .set_item(Some(m))
                .send()
                .await
            {
                Ok(_) => Ok(()),
                Err(e) => match &e {
                    SdkError::ServiceError(svc)
                        if matches!(svc.err(), PutItemError::ConditionalCheckFailedException(_)) =>
                        Err(StorageError::ConditionalCheckFailed),
                    _ => Err(convert(e)),
                }
            }
        })
    }

    fn update_if(
        &self,
        expect_rvn: &Rvn,
        expect_owner: &OwnerName,
        new: &StoredLock,
    ) -> Result<(), StorageError> {
        // We implement update_if by PutItem with a conditional expression rather
        // than UpdateItem, because StoredLock is the whole item — simpler and
        // matches Java's releaseLock path. The only caveat is that data,
        // is_released, lease_duration and rvn all come from `new`.
        let client = self.client.clone();
        let table = self.table.clone();
        let m = attrs::to_item(new);
        let mut values = conditions::values_rvn_owner(expect_rvn, expect_owner);
        values.insert(":_dummy".into(), aws_sdk_dynamodb::types::AttributeValue::S("".into())); // avoid empty map issues
        values.remove(":_dummy");
        let names = conditions::names();
        self.runtime.block_on(async move {
            match client
                .put_item()
                .table_name(&table)
                .condition_expression(conditions::PK_EXISTS_RVN_OWNER_MATCH)
                .set_expression_attribute_names(Some(names))
                .set_expression_attribute_values(Some(values))
                .set_item(Some(m))
                .send()
                .await
            {
                Ok(_) => Ok(()),
                Err(e) => match &e {
                    SdkError::ServiceError(svc)
                        if matches!(svc.err(), PutItemError::ConditionalCheckFailedException(_)) =>
                        Err(StorageError::ConditionalCheckFailed),
                    _ => Err(convert(e)),
                }
            }
        })
    }

    fn delete_if(
        &self,
        key: &LockKey,
        expect_rvn: &Rvn,
        expect_owner: &OwnerName,
    ) -> Result<(), StorageError> {
        let client = self.client.clone();
        let table = self.table.clone();
        let km = attrs::key_map(key);
        let values = conditions::values_rvn_owner(expect_rvn, expect_owner);
        let names = conditions::names();
        self.runtime.block_on(async move {
            match client
                .delete_item()
                .table_name(&table)
                .condition_expression(conditions::PK_EXISTS_RVN_OWNER_MATCH)
                .set_expression_attribute_names(Some(names))
                .set_expression_attribute_values(Some(values))
                .set_key(Some(km))
                .send()
                .await
            {
                Ok(_) => Ok(()),
                Err(e) => match &e {
                    SdkError::ServiceError(svc)
                        if matches!(svc.err(), DeleteItemError::ConditionalCheckFailedException(_)) =>
                        Err(StorageError::ConditionalCheckFailed),
                    _ => Err(convert(e)),
                }
            }
        })
    }
}
```

Update `lib.rs`:

```rust
pub mod attrs;
pub mod conditions;
pub mod storage;

pub use storage::DynamoDbStorage;
```

- [ ] **Step 2: Compile check**

Run: `cargo check -p ddb-lock-dynamodb`
Expected: clean.

- [ ] **Step 3: Commit**

```bash
git add crates/ddb-lock-dynamodb
git commit -m "feat(dynamodb): DynamoDbStorage LockStorage impl"
```

---

## Task A21: Integration tests against DynamoDB Local ✅ (commit `3b1dd17`)

> **Delta:** skipped the `testcontainers` crate; tests assume DynamoDB Local already running on `:8000` (started externally via Docker). Tests are `#[ignore]`d by default; GitHub Actions CI runs them in a service-container job.

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-dynamodb/tests/local.rs`

- [ ] **Step 1: Add dev-deps**

```toml
# ddb-lock-dynamodb/Cargo.toml
[dev-dependencies]
ddb-lock-client = { path = "../ddb-lock-client" }
ddb-lock-memory = { path = "../ddb-lock-memory" }
testcontainers = "0.15"
```

- [ ] **Step 2: Write the test**

```rust
// ddb-lock-dynamodb/tests/local.rs
//! Tests that run against a DynamoDB Local docker container. Marked `#[ignore]`
//! by default so `cargo test` in environments without Docker doesn't fail.
//! Run with: `cargo test -p ddb-lock-dynamodb -- --ignored`.

use aws_config::BehaviorVersion;
use aws_sdk_dynamodb::{Client, config::{Credentials, Region}};
use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::{AcquireOptions, LockKey, LockStorage, OwnerName, ReleaseOptions};
use ddb_lock_core::clock::SystemClock;
use ddb_lock_dynamodb::DynamoDbStorage;
use std::time::Duration;

async fn make_client(port: u16) -> Client {
    let cfg = aws_config::defaults(BehaviorVersion::latest())
        .endpoint_url(format!("http://localhost:{port}"))
        .region(Region::new("us-east-1"))
        .credentials_provider(Credentials::new("akid", "secret", None, None, "test"))
        .load()
        .await;
    Client::new(&cfg)
}

async fn create_table(client: &Client, table: &str) {
    use aws_sdk_dynamodb::types::*;
    let _ = client.create_table()
        .table_name(table)
        .attribute_definitions(AttributeDefinition::builder()
            .attribute_name("lock_key")
            .attribute_type(ScalarAttributeType::S)
            .build().unwrap())
        .key_schema(KeySchemaElement::builder()
            .attribute_name("lock_key")
            .key_type(KeyType::Hash)
            .build().unwrap())
        .billing_mode(BillingMode::PayPerRequest)
        .send().await;
}

#[test]
#[ignore = "requires DynamoDB Local on :8000"]
fn acquire_release_against_dynamodb_local() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    rt.block_on(async {
        let client = make_client(8000).await;
        create_table(&client, "locks_test").await;
    });
    let rt_handle = rt.handle().clone();
    let client = rt.block_on(make_client(8000));
    let storage = DynamoDbStorage::new(client, "locks_test", rt_handle);

    let mut co = ClientOptions::new(OwnerName::new("alice"));
    co.background_heartbeat = false;
    let lc = LockClient::new(storage, SystemClock, co);

    let mut ao = AcquireOptions::new(LockKey::new(format!("k-{}", uuid::Uuid::new_v4())));
    ao.acquire_timeout = Duration::from_secs(1);
    let lock = lc.acquire(ao).unwrap();
    let released = lock.release(true, &ReleaseOptions::default()).unwrap();
    assert!(released);
}
```

- [ ] **Step 3: Document how to run**

Add a paragraph to README (Task A25) about `docker run -p 8000:8000 amazon/dynamodb-local` + `cargo test -p ddb-lock-dynamodb -- --ignored`.

- [ ] **Step 4: Commit**

```bash
git add crates/ddb-lock-dynamodb
git commit -m "test(dynamodb): integration test against DynamoDB Local (ignored by default)"
```

---

## Task A22: `trace` feature — ProtocolEvent log ✅ (commit `d144176`)

> **Delta (scope reduction):** the plan proposed parallel `acquire_with_trace` / `heartbeat_with_trace` / `release_with_trace` functions. Instead, A22 ships only the types (`ProtocolEvent`, `TraceSink`, `MemTrace`, `NullTrace`) under feature `trace`. Wiring into the protocol functions is deferred to the point where the bridge actually consumes traces — doubling API surface speculatively adds maintenance cost with no current benefit. `parking_lot` is an optional dep activated by the feature; default builds don't pay for it.

**Files:**
- Create: `ddb-lock-rs/crates/ddb-lock-core/src/trace.rs`
- Modify: `ddb-lock-rs/crates/ddb-lock-core/src/protocol/{acquire,heartbeat,release}.rs` (trace hooks)

- [ ] **Step 1: Define `ProtocolEvent` and `TraceSink`**

```rust
// ddb-lock-core/src/trace.rs
use crate::types::{LockKey, OwnerName, Rvn};
use parking_lot::Mutex;
use std::sync::Arc;
use std::time::Instant;

/// State-machine event matching Leslie's MsgLeaseLock actions 1-to-1.
/// Used for runtime refinement checks against the Lean model.
#[derive(Debug, Clone)]
pub enum ProtocolEvent {
    SendAcquireRequest { owner: OwnerName, key: LockKey, at: Instant },
    ProcessAcquire { owner: OwnerName, key: LockKey, new_rvn: Rvn, at: Instant },
    RecvAcquireResponse { owner: OwnerName, key: LockKey, rvn: Rvn, at: Instant },
    SendHeartbeatRequest { owner: OwnerName, key: LockKey, old_rvn: Rvn, at: Instant },
    ProcessHeartbeat { owner: OwnerName, key: LockKey, new_rvn: Rvn, at: Instant },
    RecvHeartbeatResponse { owner: OwnerName, key: LockKey, rvn: Rvn, at: Instant },
    SendReleaseRequest { owner: OwnerName, key: LockKey, rvn: Rvn, at: Instant },
    ProcessRelease { owner: OwnerName, key: LockKey, at: Instant },
    RecvReleaseResponse { owner: OwnerName, key: LockKey, at: Instant },
    /// Emitted when a conditional write was rejected — "steal" or "lost lock".
    ConditionalFailed { context: &'static str, key: LockKey, at: Instant },
}

pub trait TraceSink: Send + Sync {
    fn record(&self, event: ProtocolEvent);
}

/// In-memory ring buffer TraceSink for tests.
#[derive(Debug, Clone, Default)]
pub struct MemTrace {
    events: Arc<Mutex<Vec<ProtocolEvent>>>,
}

impl MemTrace {
    pub fn new() -> Self { Self::default() }
    pub fn snapshot(&self) -> Vec<ProtocolEvent> { self.events.lock().clone() }
}

impl TraceSink for MemTrace {
    fn record(&self, event: ProtocolEvent) {
        self.events.lock().push(event);
    }
}

/// Null sink — zero overhead when tracing is disabled at runtime.
pub struct NullTrace;
impl TraceSink for NullTrace {
    fn record(&self, _: ProtocolEvent) {}
}
```

- [ ] **Step 2: Thread `&dyn TraceSink` through protocol functions**

Change `acquire`/`heartbeat`/`release` signatures to accept `trace: &dyn TraceSink` as the last argument. Emit events at each state-machine boundary. Default callers pass `&NullTrace` behind the feature flag:

```rust
#[cfg(feature = "trace")]
pub fn acquire_with_trace<S, C>(
    storage: &S, clock: &C, owner: &OwnerName, opts: &AcquireOptions,
    trace: &dyn crate::trace::TraceSink,
) -> Result<LockItem, AcquireError> { /* ... */ }
```

Keep the existing `acquire` as a thin wrapper calling `acquire_with_trace(..., &crate::trace::NullTrace)`.

- [ ] **Step 3: Test that trace records expected sequence**

```rust
#[cfg(feature = "trace")]
#[test]
fn acquire_emits_expected_events() {
    use crate::trace::{MemTrace, ProtocolEvent};
    let s = ddb_lock_memory::MemStorage::new();
    let c = ddb_lock_memory::MockClock::new();
    let t = MemTrace::new();
    let _lock = crate::protocol::acquire::acquire_with_trace(
        &s, &c, &OwnerName::new("alice"), &AcquireOptions::new(LockKey::new("k")), &t,
    ).unwrap();
    let events = t.snapshot();
    assert!(matches!(events.first(), Some(ProtocolEvent::SendAcquireRequest { .. })));
    assert!(matches!(events.last(), Some(ProtocolEvent::RecvAcquireResponse { .. })));
}
```

- [ ] **Step 4: Run tests**

Run: `cargo test -p ddb-lock-core --features trace`
Expected: tests pass.

- [ ] **Step 5: Commit**

```bash
git add crates/ddb-lock-core/src
git commit -m "feat(core): optional trace feature emitting ProtocolEvents aligned with Leslie actions"
```

---

## Task A23: Bridge-prep — state-machine-shaped re-exports ✅ (commit `c6a3d21`)

The goal is that `ddb-lock-core::protocol` exposes pure transition functions whose names + signatures align with the Leslie actions defined in Track B. A future Verus port reads this module directly.

**Files:**
- Modify: `ddb-lock-rs/crates/ddb-lock-core/src/protocol/mod.rs`

- [ ] **Step 1: Document the mapping**

Replace `protocol/mod.rs` with a doc-heavy version:

````rust
//! Protocol functions, aligned with Leslie's `MsgLeaseLock` actions.
//!
//! # Leslie ↔ Rust mapping
//!
//! | Leslie action         | Rust function                       |
//! |-----------------------|--------------------------------------|
//! | `sendAcquireReq`      | `acquire::acquire` (phase 1)        |
//! | `processAcquire`      | `acquire::acquire` (phase 2, storage write) |
//! | `recvAcquireResp`     | `acquire::acquire` (phase 3, LockItem returned) |
//! | `sendHeartbeatReq`    | `heartbeat::heartbeat` (phase 1)    |
//! | `processHeartbeat`    | `heartbeat::heartbeat` (phase 2, storage update_if) |
//! | `recvHeartbeatResp`   | `heartbeat::heartbeat` (phase 3, LockItem updated) |
//! | `sendReleaseReq`      | `release::release` (phase 1)        |
//! | `processRelease`      | `release::release` (phase 2, storage delete_if / update_if) |
//! | `recvReleaseResp`     | `release::release` (phase 3, return) |
//! | `expireLease`         | n/a — modelled, not implemented; surfaced by `HeartbeatError::LeaseExpired` |
//! | `dropMsg`             | n/a — in DynamoDB requests don't drop silently; timeouts surface as `StorageError::Unavailable` |
//!
//! When we port this module to Verus, each `*::*` function becomes a
//! `transition!` entry in a state machine, with `requires`/`ensures` clauses
//! that the Leslie invariants (`MsgNetInv`, `SimRel`) can consume.

pub mod acquire;
pub mod heartbeat;
pub mod release;

pub use acquire::acquire;
pub use heartbeat::heartbeat;
pub use release::release;
````

- [ ] **Step 2: Commit**

```bash
git add crates/ddb-lock-core/src/protocol/mod.rs
git commit -m "docs(core): Leslie ↔ Rust action mapping for bridge-prep"
```

---

## Task A24: Example binary ✅ (commit `8c150f8`)

**Files:**
- Create: `ddb-lock-rs/examples/single_writer.rs`
- Modify: workspace `Cargo.toml` to add an examples section (or make it a member crate)

- [ ] **Step 1: Write example**

Prefer making `examples` a member crate for workspace tooling:

```toml
# ddb-lock-rs/examples/Cargo.toml
[package]
name = "ddb-lock-examples"
version.workspace = true
edition.workspace = true
publish = false

[dependencies]
ddb-lock-core = { path = "../crates/ddb-lock-core" }
ddb-lock-client = { path = "../crates/ddb-lock-client" }
ddb-lock-memory = { path = "../crates/ddb-lock-memory" }
```

```rust
// examples/src/bin/single_writer.rs
use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::{AcquireOptions, LockKey, OwnerName};
use ddb_lock_core::clock::SystemClock;
use ddb_lock_memory::MemStorage;
use std::time::Duration;

fn main() {
    let storage = MemStorage::new();
    let mut co = ClientOptions::new(OwnerName::new("single-writer"));
    co.lease_duration = Duration::from_secs(5);
    let client = LockClient::new(storage, SystemClock, co);

    let mut ao = AcquireOptions::new(LockKey::new("my-resource"));
    ao.acquire_timeout = Duration::from_secs(5);

    let lock = client.acquire(ao).expect("acquire failed");
    println!("acquired {:?}", lock.key());
    std::thread::sleep(Duration::from_secs(3));
    drop(lock);
    println!("released");
}
```

Add `examples` to workspace members.

- [ ] **Step 2: Run**

Run: `cargo run -p ddb-lock-examples --bin single_writer`
Expected: prints "acquired", sleeps 3s, prints "released".

- [ ] **Step 3: Commit**

```bash
git add examples
git commit -m "docs: example binary single_writer"
```

---

## Task A25: README + CI ✅ (commit `b8d7eb2`)

**Files:**
- Create: `ddb-lock-rs/README.md`
- Create: `ddb-lock-rs/.github/workflows/ci.yml`

- [ ] **Step 1: Write README**

```markdown
# ddb-lock-rs

Rust port of the Amazon DynamoDB lock client. A lease-based distributed lock
with conditional-write safety, modular backend, and a testable in-memory mock.

## Crates

| Crate | Purpose |
|-------|---------|
| `ddb-lock-core`     | Pure protocol. No I/O, no threads. |
| `ddb-lock-memory`   | `MemStorage` + `MockClock` for tests. |
| `ddb-lock-client`   | Threaded `LockClient` with background heartbeat. |
| `ddb-lock-dynamodb` | AWS SDK adapter implementing `LockStorage`. |

## Quick start

```rust
use ddb_lock_client::{ClientOptions, LockClient};
use ddb_lock_core::{AcquireOptions, LockKey, OwnerName, clock::SystemClock};
use ddb_lock_memory::MemStorage;

let client = LockClient::new(
    MemStorage::new(),
    SystemClock,
    ClientOptions::new(OwnerName::new("my-app")),
);
let lock = client.acquire(AcquireOptions::new(LockKey::new("resource"))).unwrap();
// ... critical section ...
drop(lock); // releases
```

## Running tests

- Unit + integration: `cargo test --workspace`
- DynamoDB Local (requires Docker): `docker run -p 8000:8000 amazon/dynamodb-local` then `cargo test -p ddb-lock-dynamodb -- --ignored`

## Relationship to the Java client

Java class → Rust equivalent:

| Java | Rust |
|------|------|
| `AmazonDynamoDBLockClient` | `ddb_lock_client::LockClient` |
| `LockItem` | `ddb_lock_core::LockItem` + `ddb_lock_client::OwnedLock` |
| `AcquireLockOptions` | `ddb_lock_core::AcquireOptions` |
| `SessionMonitor` | `ddb_lock_client::session_monitor::SessionMonitor` |

## Future work

- **Higher-level `LockStorage` trait** (`try_acquire`, `heartbeat`) for
  non-DynamoDB backends (Redis, etcd) — currently the trait is DynamoDB-shaped.
- **Async `LockClient`** (tokio) — currently the client is sync.
- **Verus port** of `ddb-lock-core::protocol` and **Lean refinement proof**
  against the Leslie `MsgLeaseLock` model (see `../refinement-bridge-plan-verus.md`).
```

- [ ] **Step 2: Write CI workflow**

```yaml
# .github/workflows/ci.yml
name: CI
on: [push, pull_request]

jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: dtolnay/rust-toolchain@stable
        with:
          components: rustfmt, clippy
      - name: Check formatting
        run: cargo fmt --all -- --check
      - name: Clippy
        run: cargo clippy --workspace --all-targets -- -D warnings
      - name: Test
        run: cargo test --workspace

  dynamodb-local:
    runs-on: ubuntu-latest
    services:
      dynamodb:
        image: amazon/dynamodb-local
        ports:
          - 8000:8000
    steps:
      - uses: actions/checkout@v4
      - uses: dtolnay/rust-toolchain@stable
      - run: cargo test -p ddb-lock-dynamodb -- --ignored
```

- [ ] **Step 3: Commit**

```bash
git add README.md .github
git commit -m "docs: README and CI"
```

---

## Task A26: `getLock` read-only accessor and `close()` parity ✅ (commit `afb9585`)

> **Note:** `get_lock` and `close` were already implemented in A12's `LockClient` scaffold (commit `99ceea1`). A26 added the two parity tests to `tests/basic.rs`.

Java exposes a `getLock(key)` read-only accessor and an explicit `close()` that releases held locks. Ensure parity.

**Files:**
- Modify: `ddb-lock-rs/crates/ddb-lock-client/src/client.rs`

- [ ] **Step 1: Add `get_lock` and smoke-test `close`**

```rust
impl<S: LockStorage + 'static, C: Clock + 'static> LockClient<S, C> {
    /// Read the current state of a lock from storage without attempting to
    /// acquire. Mirrors Java's `AmazonDynamoDBLockClient::getLock`.
    pub fn get_lock(&self, key: &LockKey) -> Result<Option<ddb_lock_core::StoredLock>, StorageError> {
        self.storage.get(key)
    }
}
```

Add tests:

```rust
    #[test]
    fn get_lock_reads_without_acquiring() {
        let storage = MemStorage::new();
        let c = LockClient::new(storage.clone(), MockClock::new(), opts());
        let key = LockKey::new("k");
        assert!(c.get_lock(&key).unwrap().is_none());

        let mut a = AcquireOptions::new(key.clone());
        a.acquire_timeout = Duration::from_millis(0);
        let _l = c.acquire(a).unwrap();
        let got = c.get_lock(&key).unwrap().unwrap();
        assert_eq!(got.owner, OwnerName::new("alice"));
    }

    #[test]
    fn close_releases_all_held_locks() {
        let storage = MemStorage::new();
        let c = LockClient::new(storage.clone(), MockClock::new(), opts());
        let mut a = AcquireOptions::new(LockKey::new("k1"));
        a.acquire_timeout = Duration::from_millis(0);
        let _ = c.acquire(a.clone()).unwrap();
        a.key = LockKey::new("k2");
        let _ = c.acquire(a).unwrap();
        assert_eq!(storage.len(), 2);
        c.close();
        assert_eq!(storage.len(), 0);
    }
```

- [ ] **Step 2: Run**

Run: `cargo test -p ddb-lock-client`
Expected: all pass.

- [ ] **Step 3: Commit**

```bash
git add crates/ddb-lock-client
git commit -m "feat(client): get_lock accessor and close()"
```

---

# Track B — Leslie MsgLeaseLock: add `processHeartbeat` + reprove invariants

Track B extends the Leslie model so the bridge can cover heartbeats. We add three messages (`heartbeatReq`, `heartbeatResp`) and three actions (`sendHeartbeatReq`, `processHeartbeat`, `recvHeartbeatResp`), update `MsgNetInv` with clauses for the new messages, reprove invariant preservation, and extend `SimRel` so heartbeats are stuttering steps w.r.t. the atomic `LeaseLock`.

**Why stuttering:** atomic `LeaseLock` has no heartbeat concept — heartbeat is purely a liveness mechanism that refreshes the fencing token without changing holder/leaseActive/highToken. So at the abstract level, a heartbeat is a no-op.

**Files touched (all under `/Users/rupak/Code/tla/leslie/`):**
- Modify: `Leslie/Examples/MsgLeaseLock.lean`
- Verify: `Leslie/Examples/LeaseLock.lean` (no change expected; heartbeats are concrete-only)

All tasks below run in `/Users/rupak/Code/tla/leslie/` and verify with `lake build Leslie.Examples.MsgLeaseLock`.

---

## Task B1: Add `heartbeatReq` / `heartbeatResp` messages

**Files:**
- Modify: `leslie/Leslie/Examples/MsgLeaseLock.lean` at the `inductive Msg` definition (line 20).

- [ ] **Step 1: Extend the `Msg` inductive**

Replace lines 20–27 with:

```lean
inductive Msg (n : Nat) where
  | acquireReq    (p : Fin n)
  | acquireResp   (p : Fin n) (token : Nat)
  | writeReq      (p : Fin n) (v : Nat) (token : Nat) (seq : Nat)
  | writeResp     (p : Fin n) (token : Nat) (seq : Nat)
  | releaseReq    (p : Fin n) (token : Nat)
  | releaseResp   (p : Fin n) (token : Nat)
  | heartbeatReq  (p : Fin n) (token : Nat)
  | heartbeatResp (p : Fin n) (token : Nat)
  deriving DecidableEq
```

Extend `Msg.isRequest`:

```lean
def Msg.isRequest : Msg n → Bool
  | .acquireReq _         => true
  | .writeReq _ _ _ _     => true
  | .releaseReq _ _       => true
  | .heartbeatReq _ _     => true
  | _                     => false
```

- [ ] **Step 2: Build, expect failures in pattern-matches that don't cover new cases**

Run: `lake build Leslie.Examples.MsgLeaseLock`
Expected: failures in `SimRel` and any place that exhaustively matches `Msg`. Note the locations for B2+.

- [ ] **Step 3: Commit**

```bash
cd /Users/rupak/Code/tla/leslie
git add Leslie/Examples/MsgLeaseLock.lean
git commit -m "feat(MsgLeaseLock): add heartbeatReq / heartbeatResp messages"
```

---

## Task B2: Add `sendHeartbeatReq` / `processHeartbeat` / `recvHeartbeatResp` actions

**Files:**
- Modify: `leslie/Leslie/Examples/MsgLeaseLock.lean` at `inductive MsgLeaseAction` (line 63) and `msgLeaseSpec.actions` (line 76).

- [ ] **Step 1: Extend the action enum**

Replace lines 63–74 with:

```lean
inductive MsgLeaseAction (n : Nat) where
  | sendAcquireReq    (p : Fin n)
  | processAcquire    (p : Fin n)
  | recvAcquireResp   (p : Fin n) (token : Nat)
  | sendWriteReq      (p : Fin n) (v : Nat)
  | processWrite      (p : Fin n) (v : Nat) (token : Nat) (seq : Nat)
  | recvWriteResp     (p : Fin n) (token : Nat) (seq : Nat)
  | sendReleaseReq    (p : Fin n)
  | processRelease    (p : Fin n) (token : Nat)
  | recvReleaseResp   (p : Fin n) (token : Nat)
  | sendHeartbeatReq  (p : Fin n)
  | processHeartbeat  (p : Fin n) (token : Nat)
  | recvHeartbeatResp (p : Fin n) (token : Nat)
  | expireLease
  | dropMsg           (msg : Msg n)
```

- [ ] **Step 2: Add the three new actions to `msgLeaseSpec`**

Inside `def msgLeaseSpec`, after `recvReleaseResp`, add:

```lean
    | .sendHeartbeatReq p => {
        -- A client believes it's leader and wants to refresh its lease.
        gate := fun s => s.believesLeader p = true
        transition := fun s s' =>
          s' = { s with
            network := s.network ++ [Msg.heartbeatReq p (s.myToken p)] } }
    | .processHeartbeat p token => {
        -- Server accepts the heartbeat iff the client is still the current holder
        -- with the latest token, AND the lease is still active. Heartbeat does
        -- NOT change `highToken` / `highSeq` / `journal`; it only reaffirms the
        -- lease and emits a response.
        gate := fun s =>
          Msg.heartbeatReq p token ∈ s.network ∧
          s.lockHolder = some p ∧
          s.leaseActive = true ∧
          token + 1 = s.nextToken
        transition := fun s s' =>
          s' = { s with
            -- Lease remains active; no token rotation (heartbeat refreshes the
            -- *lease*, not the *fencing generation*).
            network := s.network.erase (Msg.heartbeatReq p token) ++
              [Msg.heartbeatResp p token] } }
    | .recvHeartbeatResp p token => {
        gate := fun s =>
          Msg.heartbeatResp p token ∈ s.network ∧ s.myToken p = token
        transition := fun s s' =>
          s' = { s with
            network := s.network.erase (Msg.heartbeatResp p token) } }
```

- [ ] **Step 3: Build and note new proof obligations**

Run: `lake build Leslie.Examples.MsgLeaseLock`
Expected: failures in invariant preservation proofs and simulation proofs for the three new actions. These are addressed in B3–B5.

- [ ] **Step 4: Commit**

```bash
git add Leslie/Examples/MsgLeaseLock.lean
git commit -m "feat(MsgLeaseLock): add sendHeartbeatReq/processHeartbeat/recvHeartbeatResp actions"
```

---

## Task B3: Extend `MsgNetInv` with heartbeat-specific clauses

**Files:**
- Modify: `leslie/Leslie/Examples/MsgLeaseLock.lean` at `structure MsgNetInv` (line 179).

- [ ] **Step 1: Add heartbeat clauses to the invariant**

After the existing `writeResp_count` clause, add:

```lean
  heartbeatReq_tok   : ∀ p t, Msg.heartbeatReq p t ∈ ms.network → t ≤ ms.myToken p
  heartbeatResp_eq   : ∀ p t, Msg.heartbeatResp p t ∈ ms.network → t = ms.myToken p
  heartbeatResp_bl   : ∀ p t, Msg.heartbeatResp p t ∈ ms.network →
                       ms.believesLeader p = true
  heartbeatResp_count: ∀ p t, ms.network.count (Msg.heartbeatResp p t) ≤ 1
  heartbeatReq_lease : ∀ p t, Msg.heartbeatReq p t ∈ ms.network →
                       ms.leaseActive = true ∨ ms.lockHolder ≠ some p
```

The last clause captures "heartbeat requests only matter while the lease is active"; after expiry, they become no-ops because `processHeartbeat`'s gate requires `leaseActive = true`.

*Note: if it's cleaner to relax and prove the stronger version during B5, start with just the first four clauses and add the fifth only if required by `processWrite`/`expireLease` preservation.*

- [ ] **Step 2: Build and expect "missing field" diagnostics**

Run: `lake build Leslie.Examples.MsgLeaseLock`
Expected: the `initial_inv` lemma (if present in the file) and preservation lemmas now need the new fields. Diagnostics point at those locations.

- [ ] **Step 3: Commit**

```bash
git add Leslie/Examples/MsgLeaseLock.lean
git commit -m "feat(MsgLeaseLock): extend MsgNetInv with heartbeat clauses"
```

---

## Task B4: Prove `MsgNetInv` preserved by each heartbeat action

**Files:**
- Modify: `leslie/Leslie/Examples/MsgLeaseLock.lean` — the proof(s) establishing `MsgNetInv` preservation.

Because leslie's proof style uses structured preservation lemmas (often via `action_cases` per the CLAUDE.md), we must extend the per-action case analysis.

- [ ] **Step 1: Locate the preservation proof**

Use `lean_file_outline` or `grep` to find the existing proof of `MsgNetInv` preservation. It's typically named `msgNetInv_preserved`, `MsgNetInv.preserved`, or lives inside a `theorem` that calls `action_cases`.

Run: `grep -n "MsgNetInv" /Users/rupak/Code/tla/leslie/Leslie/Examples/MsgLeaseLock.lean | head -20`

- [ ] **Step 2: Add three cases for the heartbeat actions**

Inside the preservation proof, add cases matching:

```lean
    | .sendHeartbeatReq p =>
      -- Only adds a heartbeatReq to the network.
      -- heartbeatReq_tok: new msg has t = myToken p, satisfying t ≤ myToken p.
      -- All other clauses: network-only change; other fields preserved.
      constructor <;> (try (intros; simp_all [List.mem_append, List.mem_cons]; omega)) <;>
        sorry -- placeholder; fill clause-by-clause below
    | .processHeartbeat p token =>
      -- Erases heartbeatReq, adds heartbeatResp at same token.
      -- processHeartbeat gate forces s.lockHolder = some p, leaseActive = true,
      -- and token + 1 = nextToken (i.e., token is p's current myToken; use
      -- holder_believes to get believesLeader p = true, which proves heartbeatResp_bl).
      sorry
    | .recvHeartbeatResp p token =>
      -- Erases heartbeatResp. Only clauses that might break are
      -- heartbeatResp_count/eq/bl — all are monotone under erase.
      sorry
```

- [ ] **Step 3: Fill `sendHeartbeatReq` case**

Unfold the gate + transition, destructure `MsgNetInv` hypothesis, prove each field:

- Fields untouched by this action: copy directly from hypothesis.
- `heartbeatReq_tok`: the new message has token `= s.myToken p ≤ s.myToken p` (reflexivity).
- `heartbeatReq_lease`: the gate requires `believesLeader p = true`; use `holder_believes` to conclude `leaseActive = true ∨ lockHolder ≠ some p`.

Use the gadget `action_cases` (Leslie/Gadgets/ActionCases.lean, per CLAUDE.md) if the proof uses that style.

- [ ] **Step 4: Fill `processHeartbeat` case**

Similar structure. The interesting clauses are:

- `heartbeatResp_eq`: the new response has `token = s.myToken p`. From gate: `token + 1 = s.nextToken` and from inv's `myToken_lt`: `s.myToken p < s.nextToken`, so `s.myToken p ≤ token`. Combined with `heartbeatReq_tok` giving `token ≤ s.myToken p`, we get equality.
- `heartbeatResp_bl`: `lockHolder = some p` + `holder_believes` → `believesLeader p = true`.
- `heartbeatResp_count`: before processing, no `heartbeatResp p token` was in the network (provable from `heartbeatResp_eq` + newness; formalize as an auxiliary lemma if needed).
- Other fields: network-only change, fields unchanged.

- [ ] **Step 5: Fill `recvHeartbeatResp` case**

Erasing a message can only decrease counts; prove each clause by `List.mem_erase_of_mem` / `List.count_erase_le`. Field updates: only `network` changes.

- [ ] **Step 6: Build**

Run: `lake build Leslie.Examples.MsgLeaseLock`
Expected: no sorries, no errors.

- [ ] **Step 7: Verify no new axioms**

Run: `echo '#print axioms msg_writes_serialized' | lean --stdin Leslie/Examples/MsgLeaseLock.lean` (or use `lean_verify` MCP tool).
Expected: only `propext`, `Classical.choice`, `Quot.sound` — no new custom axioms.

- [ ] **Step 8: Commit**

```bash
git add Leslie/Examples/MsgLeaseLock.lean
git commit -m "proof(MsgLeaseLock): MsgNetInv preserved by heartbeat actions"
```

---

## Task B5: Verify existing actions still preserve the extended `MsgNetInv`

Adding new clauses to the invariant means *every* existing action case must now also prove those clauses.

**Files:**
- Modify: `leslie/Leslie/Examples/MsgLeaseLock.lean` — existing preservation cases.

- [ ] **Step 1: Check which existing cases fail**

Run: `lake build Leslie.Examples.MsgLeaseLock 2>&1 | grep -E "error|sorry"`

For each failing case (e.g. `sendAcquireReq`, `processWrite`, …), add trivial sub-proofs:

- **Actions that don't touch heartbeat messages**: the new clauses hold because the network's heartbeat content is unchanged. Use `List.mem_append_left`/`List.count_append` lemmas.
- **`expireLease`**: sets `leaseActive := false`. The clause `heartbeatReq_lease` may be affected: if there's a `heartbeatReq p t` in the network and `lockHolder = some p`, the "lease active or not holder" disjunct must still hold. Since `lockHolder` is unchanged by `expireLease`, the right disjunct may fail. **Fix**: strengthen `expireLease`'s transition to also drop `heartbeatReq` messages for the affected holder, OR restate the clause to `ms.lockHolder = none ∨ ms.leaseActive = true ∨ ...`. Prefer the former per the CLAUDE.md "Prefer strengthening action guards over weakening invariant definitions" principle.

Concretely, extend `expireLease`'s transition:

```lean
    | .expireLease => {
        gate := fun s => s.leaseActive = true
        transition := fun s s' =>
          s' = { s with
            leaseActive := false
            -- Drop pending heartbeat requests targeting the expired lease.
            network := s.network.filter
              (fun m => match m with
                | .heartbeatReq _ _ => false
                | _ => true) } }
```

This keeps the invariant clean without weakening it.

- [ ] **Step 2: Build and iterate until clean**

Run: `lake build Leslie.Examples.MsgLeaseLock`
Expected: zero errors.

- [ ] **Step 3: Commit**

```bash
git add Leslie/Examples/MsgLeaseLock.lean
git commit -m "proof(MsgLeaseLock): existing actions preserve extended MsgNetInv"
```

---

## Task B6: Extend `SimRel` and forward-simulation proof

**Files:**
- Modify: `leslie/Leslie/Examples/MsgLeaseLock.lean` at `structure SimRel` (line 231) and the simulation proof.

- [ ] **Step 1: Identify simulation action for heartbeat**

Heartbeats do not change abstract state (no atomic action fires). The simulation for heartbeat is a **stutter step**: abstract state stays fixed while concrete advances.

Add the heartbeat actions to the list of "stuttering" actions in whatever structure the file uses. Typically this looks like:

```lean
-- In the simulation proof, for each concrete action, either fire an abstract
-- action or prove the abstract state is unchanged and SimRel is preserved.

| .sendHeartbeatReq _ => by
    -- Concrete adds heartbeatReq to network; abstract unchanged.
    -- SimRel fields touching network: acq_resp_token / etc. Heartbeat messages
    -- aren't mentioned in SimRel, so the relation is preserved trivially.
    exact ⟨abstract_state_unchanged, simrel_preserved⟩
| .processHeartbeat _ _ => by
    -- Same: abstract unchanged, no new acquire/write/release response in play.
    exact ⟨rfl, by simp [SimRel, ‹existing SimRel›]⟩
| .recvHeartbeatResp _ _ => by
    exact ⟨rfl, by simp [SimRel, ‹existing SimRel›]⟩
```

The exact structure depends on how the existing proof is shaped — investigate with `grep -n "SimRel\|simulation\|refines" Leslie/Examples/MsgLeaseLock.lean`.

- [ ] **Step 2: Update `SimRel` if needed**

Likely no changes are needed: `SimRel` already mentions only acquire/write/release message families. Confirm by inspection.

If `SimRel` has a clause like "the network contains only these message variants", extend the variant list to include `heartbeatReq`/`heartbeatResp`.

- [ ] **Step 3: Build**

Run: `lake build Leslie.Examples.MsgLeaseLock`
Expected: clean.

- [ ] **Step 4: Verify the top-level refinement theorem still goes through**

The theorem `msg_writes_serialized` (line 1859 in the original file) transfers write serialization from atomic to concrete. After our additions, it should still build with identical statement.

Run: `grep -n "msg_writes_serialized" Leslie/Examples/MsgLeaseLock.lean`
Read its proof; ensure no new sorries were introduced upstream.

- [ ] **Step 5: Commit**

```bash
git add Leslie/Examples/MsgLeaseLock.lean
git commit -m "proof(MsgLeaseLock): heartbeat actions are stuttering in SimRel"
```

---

## Task B7: Optional — rename Leslie actions to snake_case for Rust alignment

The Rust code uses snake_case names (`send_acquire_request`, `process_heartbeat`, etc.). Leslie uses camelCase. For the bridge to generate 1-to-1 mappings automatically, alignment helps but isn't strictly required.

**Files:**
- Modify: `leslie/Leslie/Examples/MsgLeaseLock.lean`

- [ ] **Step 1: Decide rename scope**

Two options:
- **A (recommended)**: keep Leslie in camelCase; have the bridge translator do the case conversion. Zero risk to leslie ecosystem.
- **B**: rename in Leslie to `send_acquire_req` etc. Touches all dependents.

**Default: skip this task (option A) unless the bridge design later shows a strong need.** Record the decision in the plan's outcome.

- [ ] **Step 2 (only if B chosen): Rename**

Rename each action constructor. Update all `match` expressions referencing old names. Rebuild. Commit.

---

## Task B8: Re-verify end-to-end

**Files:**
- N/A — verification only.

- [ ] **Step 1: Full build**

Run: `cd /Users/rupak/Code/tla/leslie && lake build`
Expected: whole library builds with zero errors and zero new sorries.

- [ ] **Step 2: Axiom hygiene**

Use `lean_verify` MCP tool on the top-level theorem:

```
lean_verify MsgLeaseLock.msg_writes_serialized
```

Expected: only kernel axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms.

- [ ] **Step 3: Document the extension**

Add a comment block near the top of `MsgLeaseLock.lean` documenting the heartbeat extension and its purpose:

```lean
/-! ## Heartbeat extension

    Adds `sendHeartbeatReq` / `processHeartbeat` / `recvHeartbeatResp` actions
    modelling lease refresh. Heartbeats are stuttering w.r.t. the atomic
    `LeaseLock` spec (no abstract action fires) because they refresh the
    lease without changing the fencing generation, holder, or journal.
    They exist purely for liveness; safety remains intact.

    Motivation: the Rust `ddb-lock-rs` implementation (sibling repo) exposes
    `heartbeat` as a first-class protocol function. Modelling it here enables
    the Verus→Lean bridge to map concrete heartbeats to (stuttering) abstract
    transitions 1-to-1.
-/
```

- [ ] **Step 4: Commit and tag**

```bash
git add Leslie/Examples/MsgLeaseLock.lean
git commit -m "docs(MsgLeaseLock): document heartbeat extension"
git tag msg-lease-lock-heartbeat-v1
```

---

# Self-review notes (plan author)

**Spec coverage checklist:**
- [x] (1) Storage-layer trait — Task A3, used throughout.
- [x] (2) In-memory mock for integration tests — Tasks A4, A16.
- [x] (3) Concurrency tests in a single process — Tasks A16, A17.
- [x] Java parity — Tasks A8–A11 (acquire/heartbeat/release), A13 (bg heartbeat), A14 (reentrant), A15 (session monitor), A26 (get_lock/close), A18–A20 (DynamoDB adapter).
- [x] Bridge readiness — Tasks A22 (trace), A23 (action mapping doc).
- [x] Leslie MsgLeaseLock heartbeat + reproof — Track B.

**Known deferrals called out inline:**
- Higher-level `LockStorage` trait → README "Future work".
- Async `LockClient` → README "Future work".
- Paginated lock iteration / table-creation helper → not included (low-value for correctness-oriented port; can be added post-M5).
- Leslie action renaming → Task B7 optional, default-skip.

**Ambiguity flags for the implementer:**
- Task A15's `SessionMonitor` wiring: callback threading via `AcquireOptions` vs. `OwnedLock::on_danger` is a design choice left to the implementer. I recommend the latter.
- Task A20's `update_if` uses `PutItem` (overwriting all attributes) rather than `UpdateItem`. This is simpler and correct because `StoredLock` is the whole item, but differs from Java which uses `UpdateItem`. If the DynamoDB table is shared with non-lock data (it shouldn't be), switch to `UpdateItem`.
- Task B5 chooses to strengthen `expireLease` to drop pending heartbeat requests rather than weaken the invariant. Verify during implementation that no other proof pathway is blocked by this strengthening.
