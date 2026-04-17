// ddb-lock-core/src/trace.rs
//! Optional protocol event log, enabled with the `trace` feature.
//!
//! Each variant of `ProtocolEvent` corresponds 1-to-1 to an action in Leslie's
//! `MsgLeaseLock` model (with the heartbeat extension planned in Track B of the
//! plan at `../../../ddb-lock-rs-plan.md`). A `TraceSink` consumes events; the
//! included `MemTrace` is an in-memory ring buffer suitable for tests and for
//! runtime refinement checks that compare an execution trace to a model trace.
//!
//! This module is compiled only when the `trace` feature is enabled:
//!
//! ```text
//! cargo build -p ddb-lock-core --features trace
//! ```

use crate::types::{LockKey, OwnerName, Rvn};
use parking_lot::Mutex;
use std::sync::Arc;
use std::time::Instant;

/// State-machine event aligned with Leslie's `MsgLeaseLock` actions.
#[derive(Debug, Clone)]
pub enum ProtocolEvent {
    SendAcquireRequest {
        owner: OwnerName,
        key: LockKey,
        at: Instant,
    },
    ProcessAcquire {
        owner: OwnerName,
        key: LockKey,
        new_rvn: Rvn,
        at: Instant,
    },
    RecvAcquireResponse {
        owner: OwnerName,
        key: LockKey,
        rvn: Rvn,
        at: Instant,
    },
    SendHeartbeatRequest {
        owner: OwnerName,
        key: LockKey,
        old_rvn: Rvn,
        at: Instant,
    },
    ProcessHeartbeat {
        owner: OwnerName,
        key: LockKey,
        new_rvn: Rvn,
        at: Instant,
    },
    RecvHeartbeatResponse {
        owner: OwnerName,
        key: LockKey,
        rvn: Rvn,
        at: Instant,
    },
    SendReleaseRequest {
        owner: OwnerName,
        key: LockKey,
        rvn: Rvn,
        at: Instant,
    },
    ProcessRelease {
        owner: OwnerName,
        key: LockKey,
        at: Instant,
    },
    RecvReleaseResponse {
        owner: OwnerName,
        key: LockKey,
        at: Instant,
    },
    /// A conditional write was rejected (put_if_absent/update_if/delete_if
    /// condition failed). `context` names the operation that was attempted.
    ConditionalFailed {
        context: &'static str,
        key: LockKey,
        at: Instant,
    },
}

/// Consumer for `ProtocolEvent`s. Implementations must be cheap — protocol
/// code will call `record` synchronously from hot paths.
pub trait TraceSink: Send + Sync {
    fn record(&self, event: ProtocolEvent);
}

/// In-memory trace sink for tests. Records all events in insertion order.
#[derive(Debug, Clone, Default)]
pub struct MemTrace {
    events: Arc<Mutex<Vec<ProtocolEvent>>>,
}

impl MemTrace {
    pub fn new() -> Self {
        Self::default()
    }

    /// Snapshot of the events recorded so far.
    pub fn snapshot(&self) -> Vec<ProtocolEvent> {
        self.events.lock().clone()
    }

    pub fn len(&self) -> usize {
        self.events.lock().len()
    }

    pub fn is_empty(&self) -> bool {
        self.events.lock().is_empty()
    }
}

impl TraceSink for MemTrace {
    fn record(&self, event: ProtocolEvent) {
        self.events.lock().push(event);
    }
}

/// Null sink for when tracing is enabled at compile time but runtime tracing
/// isn't desired. Zero allocation, zero synchronization.
pub struct NullTrace;

impl TraceSink for NullTrace {
    fn record(&self, _: ProtocolEvent) {}
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::LockKey;

    #[test]
    fn mem_trace_records_events_in_order() {
        let t = MemTrace::new();
        t.record(ProtocolEvent::SendAcquireRequest {
            owner: OwnerName::new("alice"),
            key: LockKey::new("k"),
            at: Instant::now(),
        });
        t.record(ProtocolEvent::ProcessAcquire {
            owner: OwnerName::new("alice"),
            key: LockKey::new("k"),
            new_rvn: Rvn::new(),
            at: Instant::now(),
        });
        let events = t.snapshot();
        assert_eq!(events.len(), 2);
        assert!(matches!(
            events[0],
            ProtocolEvent::SendAcquireRequest { .. }
        ));
        assert!(matches!(events[1], ProtocolEvent::ProcessAcquire { .. }));
    }

    #[test]
    fn mem_trace_is_clone_shared() {
        // Cloning MemTrace shares the underlying Arc, so both clones see the
        // same events.
        let t = MemTrace::new();
        let t2 = t.clone();
        t.record(ProtocolEvent::RecvAcquireResponse {
            owner: OwnerName::new("alice"),
            key: LockKey::new("k"),
            rvn: Rvn::new(),
            at: Instant::now(),
        });
        assert_eq!(t.len(), 1);
        assert_eq!(t2.len(), 1);
    }

    #[test]
    fn null_trace_is_a_trace_sink() {
        let n = NullTrace;
        <NullTrace as TraceSink>::record(
            &n,
            ProtocolEvent::ProcessRelease {
                owner: OwnerName::new("alice"),
                key: LockKey::new("k"),
                at: Instant::now(),
            },
        );
        // No panic, no observable effect.
    }
}
