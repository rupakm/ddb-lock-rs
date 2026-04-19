//! Acquire protocol.
//!
//! Named after Leslie's `MsgLeaseLock` actions so the Verus→Lean bridge can
//! map Rust functions to protocol transitions 1-to-1:
//!
//! ```text
//! acquire  = send_acquire_request
//!          ; process_acquire (this is the storage-level conditional write)
//!          ; recv_acquire_response (the LockItem we return)
//! ```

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
                    Ok(()) => {
                        return Ok(LockItem {
                            stored: new,
                            acquired_at: now,
                        })
                    }
                    Err(StorageError::ConditionalCheckFailed) => continue,
                    Err(e) => return Err(e.into()),
                }
            }

            Some(existing) => {
                // Case 2: item is soft-released — take over.
                if existing.is_released {
                    let new = take_over(owner, opts, &existing);
                    // `expect_is_released=true`: takeover of a soft-released row.
                    match storage.update_if(&existing.rvn, &existing.owner, true, &new) {
                        Ok(()) => {
                            return Ok(LockItem {
                                stored: new,
                                acquired_at: now,
                            })
                        }
                        Err(StorageError::ConditionalCheckFailed) => continue,
                        Err(e) => return Err(e.into()),
                    }
                }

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
                    // `expect_is_released=false`: stale-steal targets an
                    // outwardly-live row (whose lease has elapsed locally).
                    match storage.update_if(&existing.rvn, &existing.owner, false, &new) {
                        Ok(()) => {
                            return Ok(LockItem {
                                stored: new,
                                acquired_at: now,
                            })
                        }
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
        data: if opts.replace_data {
            opts.data.clone()
        } else {
            existing.data.clone()
        },
        is_released: false,
    }
}

// Tests for `acquire` live in `tests/acquire.rs` as an integration test.
// Because `ddb-lock-memory` depends on `ddb-lock-core`, we can't pull
// `MemStorage` into a `#[cfg(test)] mod tests` inside the library: cargo's
// test-target build of `ddb-lock-core` would see two distinct copies of
// `ddb_lock_core` (one compiled for the test target, one pulled in through
// `ddb-lock-memory`), and the type identities wouldn't match. An integration
// test is a separate binary crate that consumes `ddb-lock-core` as an ordinary
// dependency, so both paths resolve to the same copy.
