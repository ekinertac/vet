// Gives the compiler a version that changes with each change of its source: `VET_BUILD`, a hash
// of all source files in `src`.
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
        let name = file.file_name().expect("each entry has a name").to_string_lossy();
        // An editor can leave other files here, also a link that leads nowhere.
        if name.starts_with('.') {
            continue;
        }
        // Else the version would not change with the modules in it.
        assert!(!file.is_dir(), "`build.rs` does not read folders in `src`, so change it for {}", file.display());
        if name.ends_with(".rs") && file.is_file() {
            file.hash(&mut h);
            std::fs::read(&file).expect("readable").hash(&mut h);
        }
    }
    println!("cargo::rustc-env=VET_BUILD={:016x}", h.finish());
}
