# ddb-lock-rs

A Rust port of the Amazon DynamoDB lock client. A lease-based distributed lock
with conditional-write safety, a modular backend, and a testable in-memory
mock for integration and concurrency testing.

Inspired by (and semantically compatible with) the Java client at
`amazon-dynamodb-lock-client` (AWS Labs).

## Status

v0.1 (in development). Rust library complete end-to-end: acquire / heartbeat
/ release over a generic `LockStorage`, in-memory backend, AWS DynamoDB
backend, threaded client with reentrant handles, background heartbeat
thread, session-monitor callbacks, contention + proptest-based mutual-
exclusion tests. **Not yet published to crates.io.**

The protocol is also **mechanically verified** end-to-end in Lean 4. The
top theorem proves that every execution of acquire/heartbeat/release
linearizes against an abstract single-server lease lock — i.e., writes
guarded by lock ownership are serialized by fencing token. See
`docs/end-to-end-proof-status.md` for the chain summary, trust budget,
and audit findings. To re-run the chain locally, see `scripts/verify.sh`.

## Crates

| Crate | Purpose |
|-------|---------|
| `ddb-lock-core`     | Pure protocol. No threads, no async, no I/O. Returns a `LockItem` from `acquire` given any `LockStorage` and `Clock`. |
| `ddb-lock-memory`   | `MemStorage` (in-memory `LockStorage`) and `MockClock` (manually-advanced clock) for tests. |
| `ddb-lock-client`   | Threaded `LockClient` wrapping the core protocol — background heartbeat, reentrant acquire, `SessionMonitor`, `OwnedLock` handles with best-effort Drop release. |
| `ddb-lock-dynamodb` | AWS SDK adapter: `DynamoDbStorage` implementing `LockStorage` over `aws-sdk-dynamodb`. Sync API backed by a caller-supplied tokio runtime handle. |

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
drop(lock); // releases via Drop (best-effort)
```

For a DynamoDB-backed client, substitute `DynamoDbStorage::new(aws_client, "my-locks-table", runtime_handle)` for `MemStorage::new()`.

## Running tests

- Unit and integration: `cargo test --workspace`
- With trace instrumentation: `cargo test -p ddb-lock-core --features trace`
- Against DynamoDB Local (requires Docker):
  ```bash
  docker run -d -p 8000:8000 amazon/dynamodb-local
  cargo test -p ddb-lock-dynamodb -- --ignored
  ```

## Mapping to the Java client

| Java | Rust |
|------|------|
| `AmazonDynamoDBLockClient` | `ddb_lock_client::LockClient` |
| `LockItem` | `ddb_lock_core::LockItem` (internal) + `ddb_lock_client::OwnedLock` (user handle) |
| `AcquireLockOptions` | `ddb_lock_core::AcquireOptions` |
| `SendHeartbeatOptions` | `ddb_lock_core::HeartbeatOptions` |
| `ReleaseLockOptions` | `ddb_lock_core::ReleaseOptions` |
| `SessionMonitor` | `ddb_lock_client::session_monitor::SessionMonitor` (attached via `OwnedLock::on_danger`) |
| `getLock` | `LockClient::get_lock` |
| `close` | `LockClient::close` |

## Design notes

- **Sync-only in the core.** `ddb-lock-core` contains no `async` machinery. This keeps the protocol state machine small and portable — a future Verus port (to be proved against the Leslie `MsgLeaseLock` model) benefits from not having to formalize `Future`s.
- **`Arc<LockClient>` ownership.** `LockClient::new` returns `Arc<Self>`; `OwnedLock` holds an `Arc` clone. An `OwnedLock` keeps the client alive for as long as any lock is outstanding. Zero unsafe code.
- **DynamoDB table must be lock-client-exclusive.** `update_if` issues `PutItem` with a conditional expression, overwriting the entire row. Sharing the table with non-lock data would drop those attributes on each heartbeat.
- **Callers supply a tokio runtime handle.** `DynamoDbStorage::new` takes `tokio::runtime::Handle`; the adapter calls `block_on` internally. This avoids forcing a runtime type on callers and lets binaries share one runtime across components. **Do not call `LockStorage` methods from within a task on the same runtime** — nested `block_on` panics. Use `spawn_blocking` from async code.

## Verification

The protocol is mechanically verified end-to-end in Lean 4. The proof
chain has five layers:

```
  Rust impl  ─┐
              │ T1 (informal: structural similarity, code review)
  Verus mirror (crates/ddb-lock-core-verify)
              │ T2 (per-function `<fn>_call` axioms via verus -V emit-lean)
  Generated Lean (proofs/generated/)
              │ Translation axioms: VerusTy ↔ domain types
  Domain Lean (proofs/DdbLockBridge/)
              │ SimRel + per-action refinement obligations
  Leslie MsgLeaseLock (sibling Lean library, abstract spec)
```

Top theorem trust closure: **23 axioms** — Lean kernel (3) + one
principal-mapping (`ownerToFinN`) + 19 opaque-type carrier axioms.
No protocol hand-axioms; no sorries. See `docs/end-to-end-proof-status.md`
for the full audit.

### Reproducing the proof

```bash
./scripts/verify.sh       # full chain: verus + lean + rust tests (~5 min cold)
( cd proofs && lake build )   # just the Lean chain (~30 sec warm)
```

### Prerequisites

- **Lean 4** via [elan](https://elan.lean-lang.org/) — `lake` reads
  `proofs/lean-toolchain` and fetches `v4.27.0` automatically.
- **Rust 1.75+** (pinned in `Cargo.toml`).
- **The Verus fork** at https://github.com/rupakm/verus (with the
  `emit-lean` backend). Install per its README and ensure `cargo verus`
  is on PATH.
- Network access on first run (lake clones leslie + mathlib from GitHub).

A `flake.nix` is provided for nix users; it gives a devShell with the
Rust toolchain and tooling. Verus itself is left to the consumer to
install (its build pulls a specific Rust nightly that's awkward inside
nix's sandbox).

### Repo layout

* `crates/ddb-lock-core/` — the protocol (verifiable Rust subset).
* `crates/ddb-lock-core-verify/` — the Verus mirror crate. Run
  `cargo verus verify -p ddb-lock-core-verify` to discharge VCs.
* `crates/ddb-lock-{memory,client,dynamodb}/` — backends and the
  threaded client wrapper (not in the Verus path).
* `proofs/` — the Lean refinement chain. `lake build` here runs the
  full proof check.
* `proofs/generated/` — emit-lean output from Verus (committed; can be
  re-emitted via `REEMIT=1 ./scripts/verify.sh`).

## Future work

- **Higher-level `LockStorage` trait** (`try_acquire`, `heartbeat`) for non-DynamoDB backends (Redis, etcd) — currently the trait is DynamoDB-shaped. Note that an async backend would also require revisiting the three non-local gates in Leslie's `MsgLeaseLock` (vacuously satisfied for synchronous-RPC clients but not for genuinely asynchronous ones).
- **Async `LockClient`** (tokio) — currently the client is sync, matching the Java reference.
- **Closing T1 mechanically** — long-term, run Verus directly on `ddb-lock-core` rather than maintaining the parallel `ddb-lock-core-verify` mirror.
- **Runtime refinement testing** via the optional `trace` feature — emit `ProtocolEvent`s and compare an execution trace against the Lean model's trace.

## License

Apache-2.0 (per workspace `Cargo.toml`).
