// Gives the compiler a version that changes with each change of its source: `VET_BUILD`, a hash
// of all files in `src`.
//
// Called by: Cargo, before it builds the crate. Used by: `src/remember.rs`, as `VERSION`.
//
// Why: `vet check` remembers results, and nearly every change of the compiler can change one. The
// version in Cargo.toml stays the same for months. The time of the program file would also do,
// but some package managers give all files the same time.

use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::PathBuf;

fn main() {
    println!("cargo::rerun-if-changed=src");
    println!("cargo::rerun-if-changed=build.rs");
    let mut files: Vec<PathBuf> = std::fs::read_dir("src").expect("the folder `src`").map(|e| e.expect("readable").path()).collect();
    // The system gives them in any order.
    files.sort();
    let mut h = DefaultHasher::new();
    for file in files {
        file.hash(&mut h);
        // Not a folder: the crate has none, and one would stop the build here and be noticed.
        std::fs::read(&file).expect("readable").hash(&mut h);
    }
    println!("cargo::rustc-env=VET_BUILD={:016x}", h.finish());
}
