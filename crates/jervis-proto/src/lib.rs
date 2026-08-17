//! Shared wire protocol and durable coordination model for Jervis.
//!
//! The crate intentionally depends only on serialization and UUID support.  A tiny
//! embedded daemon, a full desktop daemon, and adapters written in other languages all
//! speak the same newline-delimited JSON protocol without pulling in a runtime.

pub mod model;
pub mod rpc;

pub use model::*;
pub use rpc::*;
