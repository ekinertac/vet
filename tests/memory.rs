// Tests for `src/memory.rs`: the compiler does not use the default zone of macOS, which can give
// one block to two owners. The fault itself needs luck or the addresses of one macOS version,
// so these tests look only at where the memory comes from and that it works.

#![cfg(target_os = "macos")]

use std::alloc::{alloc, alloc_zeroed, dealloc, realloc, Layout};
use std::ffi::c_void;

unsafe extern "C" {
    safe fn malloc_default_zone() -> *mut c_void;
    fn malloc_zone_from_ptr(at: *const c_void) -> *mut c_void;
    fn malloc(size: usize) -> *mut c_void;
    fn free(at: *mut c_void);
}

/// Of memory that is in use.
fn zone_of<T>(at: *const T) -> *mut c_void {
    unsafe { malloc_zone_from_ptr(at.cast()) }
}

/// Uses the crate, or Rust would leave it and its allocator out of this program.
fn numbers(jobs: usize, count: usize) -> Vec<Vec<usize>> {
    vet::parallel::map(jobs, count, |i| vec![i; 4])
}

#[test]
fn small_and_large_blocks_are_not_in_the_default_zone() {
    let small = numbers(4, 100);
    let large = vec![0u8; 300];
    let zone = zone_of(large.as_ptr());
    assert!(!zone.is_null());
    assert_ne!(zone, malloc_default_zone());
    for list in &small {
        assert_eq!(zone_of(list.as_ptr()), zone);
    }
    // The address shows the faulty part of the default zone also if its zone has another name.
    let c = unsafe { malloc(32) };
    assert_ne!(zone_of(c), zone);
    unsafe { free(c) };
}

#[test]
fn blocks_keep_their_bytes_and_their_alignment() {
    numbers(1, 1);
    for align in [1, 8, 16, 64, 4096, 1 << 15] {
        for size in [1, 32, 300, 70_000] {
            let layout = Layout::from_size_align(size, align).unwrap();
            unsafe {
                let zero = alloc_zeroed(layout);
                assert!(zero as usize % align == 0 && (0..size).all(|i| *zero.add(i) == 0), "{layout:?}");
                let mut at = alloc(layout);
                at.write_bytes(7, size);
                at = realloc(at, layout, size * 3);
                assert!(at as usize % align == 0 && (0..size).all(|i| *at.add(i) == 7), "{layout:?}");
                let larger = Layout::from_size_align(size * 3, align).unwrap();
                at = realloc(at, larger, 1);
                assert!(at as usize % align == 0 && *at == 7, "{layout:?}");
                dealloc(at, Layout::from_size_align(1, align).unwrap());
                dealloc(zero, layout);
            }
        }
    }
}
