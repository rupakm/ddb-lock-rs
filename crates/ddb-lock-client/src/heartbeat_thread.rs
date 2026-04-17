// ddb-lock-client/src/heartbeat_thread.rs
//! Heartbeat thread — real implementation lands in Task A13.

use parking_lot::{Condvar, Mutex};
use std::sync::Arc;
use std::thread::JoinHandle;

/// Handle returned from the heartbeat spawn; shutdown() stops the thread.
pub struct HeartbeatHandle {
    pub(crate) state: Arc<HeartbeatState>,
    pub(crate) join: Option<JoinHandle<()>>,
}

#[derive(Default)]
pub(crate) struct HeartbeatState {
    pub(crate) shutting_down: Mutex<bool>,
    pub(crate) cv: Condvar,
}

impl HeartbeatHandle {
    pub fn shutdown(mut self) {
        {
            let mut g = self.state.shutting_down.lock();
            *g = true;
            self.state.cv.notify_all();
        }
        if let Some(j) = self.join.take() {
            let _ = j.join();
        }
    }
}
