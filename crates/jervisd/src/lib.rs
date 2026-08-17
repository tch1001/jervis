//! Reusable core of the Jervis node daemon.
//!
//! The binary composes these modules; keeping them in a library lets embedded callers
//! and integration tests run the same router without starting a GUI or an LLM runtime.

pub mod agents;
pub mod audit;
pub mod bus;
pub mod config;
pub mod idempotency;
pub mod identity;
pub mod mesh;
pub mod notifications;
pub mod peers;
pub mod registry;
pub mod router;
pub mod sessions;
pub mod store;
