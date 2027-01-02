// Library crate for the Vet compiler: one module per stage, so tests and the
// `vet` binary call the same code. Each stage reads the one before it.

pub mod lexer;
pub mod report;

pub mod ast;
pub mod files;
pub mod parser;
mod uses;

mod advice;
mod builtins;
mod consts;
mod copies;
mod foreign;
mod infer;
pub mod limits;
mod names;
mod own;
pub mod rules;
pub mod typed;
pub mod types;

pub mod inputs;
pub mod interp;
pub mod keys;
pub mod map;
mod output;
pub mod parallel;
pub mod remember;
mod skip;
pub mod value;
pub mod verify;

pub mod emit_c;
mod emit_map;
mod emit_own;
pub mod native;

pub mod cache;
pub mod load;
pub mod parts;
pub mod quick;

pub mod cli;
pub mod format;
mod memory;
pub mod stack;
