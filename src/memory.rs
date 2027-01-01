// The memory of the compiler on macOS: an own zone of the C library in place of the default one.
//
// Used by: every program with this crate in it, so also the tests. Nothing calls it by name.
// Depends on: the C library. Other systems keep the allocator of Rust.
//
// Why: the default zone of macOS ("nano", for up to 256 bytes) can give one block to two owners.
// Its free list has a counter against exactly this (`gen_count` in Apple's `nanov2_zone.h`),
// but with only 10 bits. A thread that the system stops in the middle of `malloc`, while other
// threads make a multiple of 1024 calls for the same block, continues with an old list. `vet check`
// makes millions of calls on many threads. On a busy computer it ended two times with "pointer
// being freed was not allocated" in code without `unsafe`, and a small C program that only
// allocates and frees does the same. Two owners can also change a value without any message.
//
// Constraints:
// - A zone from `malloc_create_zone` uses locks and has no such list. It costs about a fifth
//   more processor time in `vet check`. `MallocNanoZone=0` does the same, but only for the
//   programs that a process starts, and not for the tests, which call this crate directly.
// - Nothing here may use the allocator of Rust, such as a `OnceLock` with a `Box` in it.
// - Memory from here must never go to `free` of C code or back. `load.rs` shares none.

#![cfg(target_os = "macos")]

use std::alloc::{GlobalAlloc, Layout};
use std::ffi::{c_uint, c_void};
use std::ptr::null_mut;
use std::sync::atomic::{AtomicPtr, Ordering};

unsafe extern "C" {
    fn malloc_create_zone(start: usize, flags: c_uint) -> *mut c_void;
    fn malloc_destroy_zone(zone: *mut c_void);
    fn malloc_zone_malloc(zone: *mut c_void, size: usize) -> *mut c_void;
    fn malloc_zone_calloc(zone: *mut c_void, count: usize, size: usize) -> *mut c_void;
    fn malloc_zone_memalign(zone: *mut c_void, align: usize, size: usize) -> *mut c_void;
    fn malloc_zone_realloc(zone: *mut c_void, at: *mut c_void, size: usize) -> *mut c_void;
    fn malloc_zone_free(zone: *mut c_void, at: *mut c_void);
}

/// What each block of a zone is aligned to without `memalign`.
const ALIGN: usize = 16;

struct Zone;

#[global_allocator]
static ZONE: Zone = Zone;

static MADE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

#[inline]
fn zone() -> *mut c_void {
    let made = MADE.load(Ordering::Acquire);
    if made.is_null() { make() } else { made }
}

#[cold]
fn make() -> *mut c_void {
    // SAFETY: a new zone that nobody else knows is not in use, so the second one can go away.
    unsafe {
        let new = malloc_create_zone(0, 0);
        match MADE.compare_exchange(null_mut(), new, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => new,
            Err(first) => {
                malloc_destroy_zone(new);
                first
            }
        }
    }
}

// SAFETY: each block comes from `zone()`, which never changes, and goes back to it. The C
// library returns null if it has no memory, as `GlobalAlloc` wants.
unsafe impl GlobalAlloc for Zone {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe {
            match layout.align() {
                ..=ALIGN => malloc_zone_malloc(zone(), layout.size()),
                align => malloc_zone_memalign(zone(), align, layout.size()),
            }
            .cast()
        }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        unsafe {
            if layout.align() <= ALIGN {
                return malloc_zone_calloc(zone(), 1, layout.size()).cast();
            }
            let at = self.alloc(layout);
            if !at.is_null() {
                at.write_bytes(0, layout.size());
            }
            at
        }
    }

    unsafe fn realloc(&self, at: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        unsafe {
            if layout.align() <= ALIGN {
                return malloc_zone_realloc(zone(), at.cast(), size).cast();
            }
            let new = self.alloc(Layout::from_size_align_unchecked(size, layout.align()));
            if !new.is_null() {
                new.copy_from_nonoverlapping(at, layout.size().min(size));
                self.dealloc(at, layout);
            }
            new
        }
    }

    unsafe fn dealloc(&self, at: *mut u8, _: Layout) {
        unsafe { malloc_zone_free(zone(), at.cast()) }
    }
}
