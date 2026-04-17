//! In-memory `LockStorage` and `MockClock` implementations for testing.

pub mod clock;
pub mod storage;

pub use clock::MockClock;
pub use storage::MemStorage;
