//! Rustle proves that the machine code `rustc` emits meets a spec.
//!
//! `rustc` and LLVM are not trusted. What is trusted: this crate's instruction
//! semantics, its induction over loops, the specs, the ELF and x86 decoders, and Z3.

pub mod arch;
pub mod build;
pub mod cases;
pub mod code;
pub mod corrupt;
pub mod exec;
pub mod expr;
mod guess;
mod ints;
mod loops;
pub mod objfile;
mod property;
pub mod solver;
pub mod specs;
pub mod verify;
