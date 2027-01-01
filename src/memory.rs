// The memory of the compiler on macOS: free lists for each thread, over an own zone of the C
// library in place of the default one.
//
// Used by: every program with this crate in it, so also the tests. Nothing calls it by name.
// Depends on: the C library. Other systems keep the allocator of Rust.
//
// Why not the default zone: on macOS ("nano", for up to 256 bytes) it can give one block to two
// owners. Its free list has a counter against exactly this (`gen_count` in Apple's
// `nanov2_zone.h`), but with only 10 bits. A thread that the system stops in the middle of `malloc`,
// while other threads make a multiple of 1024 calls for the same block, continues with an old
// list. `vet check` makes millions of calls on many threads. On a busy computer it ended two times
// with "pointer being freed was not allocated" in code without `unsafe`, and a small C program
// that only allocates and frees does the same. Two owners can also change a value without any
// message.
//
// Why the lists: an own zone alone uses locks and costs a fifth more processor time in
// `vet check`. bench/RESULTS.md has the numbers.
//
// How: a block of up to `SMALL` bytes comes from the list of its size. The lists belong to one
// thread, so they need no lock and no atomic step. New blocks are cut from pieces of the zone. A
// free puts the block into the list of the thread that frees it, whoever allocated it. When a
// thread ends, all its lists go to the shelf as they are, and the next thread that starts
// takes them. Larger blocks, and those with a larger alignment, come from the zone.
//
// Constraints:
// - The size at a free must be the size at the allocation. Rust promises that, and C does not.
//   So memory from here must never go to `free` of C code or back. `load.rs` shares none.
// - Nothing here may use the allocator of Rust, such as a `Mutex`, which has a `Box` on macOS.
// - Small blocks never go back to the zone. shortcut: if one thread only allocates and another one
//   only frees, each round needs new memory. `parallel::map` is such a case: its workers make the
//   results, and its caller frees them into its own lists, where no later worker finds them. With
//   large results, 1,000 calls of `map` in one process took 3 GB. A command of `vet` makes a few
//   calls and ends. A program that stays, such as a server or a watch mode, must first give a part
//   of a long list to the shelf.
// - `END` can be registered inside an allocation only because the Rust library keeps its list of
//   destructors in the allocator of the system (read in Rust 1.101).

#![cfg(target_os = "macos")]

use std::alloc::{GlobalAlloc, Layout};
use std::cell::{Cell, UnsafeCell};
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
    fn os_unfair_lock_lock(lock: *mut u32);
    fn os_unfair_lock_unlock(lock: *mut u32);
}

/// What each block is aligned to without `memalign`. The sizes of the lists are its multiples.
const ALIGN: usize = 16;
/// The largest block that comes from a list.
const SMALL: usize = 512;
/// With 64 KB, the check of 100,000 lines needed 13% more memory and the same time.
const PIECE: usize = 32 << 10;

struct Memory;

#[global_allocator]
static MEMORY: Memory = Memory;

static ZONE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

#[inline]
fn zone() -> *mut c_void {
    let made = ZONE.load(Ordering::Acquire);
    if made.is_null() { make_zone() } else { made }
}

#[cold]
fn make_zone() -> *mut c_void {
    // SAFETY: a new zone that nobody else knows is not in use, so the second one can go away.
    unsafe {
        let new = malloc_create_zone(0, 0);
        if new.is_null() {
            // No memory at the start of the program. The C library would use the null.
            std::process::abort();
        }
        match ZONE.compare_exchange(null_mut(), new, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => new,
            Err(first) => {
                malloc_destroy_zone(new);
                first
            }
        }
    }
}

/// A free block holds the next one of its list.
struct Free {
    next: *mut Free,
}

/// The free blocks that one thread owns. All zero is a valid empty one.
struct Lists {
    /// The place `n` is for blocks of `n * ALIGN` bytes. The first place stays empty.
    free: [*mut Free; SMALL / ALIGN + 1],
    /// The part of the present piece that was never used.
    fresh: *mut u8,
    left: usize,
    /// On the shelf.
    next: *mut Lists,
}

impl Lists {
    #[inline]
    unsafe fn take(&mut self, class: usize) -> *mut u8 {
        unsafe {
            let first = self.free[class];
            if first.is_null() {
                return self.cut(class);
            }
            self.free[class] = (*first).next;
            first.cast()
        }
    }

    #[inline]
    unsafe fn give(&mut self, class: usize, at: *mut u8) {
        unsafe {
            let at: *mut Free = at.cast();
            (*at).next = self.free[class];
            self.free[class] = at;
        }
    }

    #[cold]
    unsafe fn cut(&mut self, class: usize) -> *mut u8 {
        unsafe {
            let size = class * ALIGN;
            if self.left < size {
                let piece: *mut u8 = malloc_zone_malloc(zone(), PIECE).cast();
                if piece.is_null() {
                    return piece;
                }
                // The rest is smaller than a small block, so it is one.
                if self.left > 0 {
                    self.give(self.left / ALIGN, self.fresh);
                }
                (self.fresh, self.left) = (piece, PIECE);
            }
            let at = self.fresh;
            self.fresh = at.add(size);
            self.left -= size;
            at
        }
    }
}

/// The lists of threads that ended.
struct Shelf {
    lock: UnsafeCell<u32>,
    first: UnsafeCell<*mut Lists>,
}

// SAFETY: `first` is used only between lock and unlock.
unsafe impl Sync for Shelf {}

static SHELF: Shelf = Shelf { lock: UnsafeCell::new(0), first: UnsafeCell::new(null_mut()) };

impl Shelf {
    /// Null if the system has no memory.
    fn take(&self) -> *mut Lists {
        // SAFETY: a `Lists` on the shelf belongs to nobody, and only one thread gets it.
        unsafe {
            os_unfair_lock_lock(self.lock.get());
            let lists = *self.first.get();
            if !lists.is_null() {
                *self.first.get() = (*lists).next;
            }
            os_unfair_lock_unlock(self.lock.get());
            if lists.is_null() { malloc_zone_calloc(zone(), 1, size_of::<Lists>()).cast() } else { lists }
        }
    }

    /// The caller must own `lists` and not use it again.
    unsafe fn give(&self, lists: *mut Lists) {
        unsafe {
            os_unfair_lock_lock(self.lock.get());
            (*lists).next = *self.first.get();
            *self.first.get() = lists;
            os_unfair_lock_unlock(self.lock.get());
        }
    }
}

thread_local! {
    /// The lists of this thread. Null before the first use and after the end. It has nothing to
    /// drop, so it can be used at any time.
    static MINE: Cell<*mut Lists> = const { Cell::new(null_mut()) };
    static END: End = const { End };
}

/// Gives the lists to the shelf when the thread ends.
struct End;

impl Drop for End {
    fn drop(&mut self) {
        let lists = MINE.replace(null_mut());
        if !lists.is_null() {
            // SAFETY: they were the lists of this thread, and it has no others now.
            unsafe { SHELF.give(lists) }
        }
    }
}

/// `work` with the lists of this thread. Null if there is no memory for new lists. `work` must not
/// allocate.
#[inline]
fn with_lists(work: impl FnOnce(&mut Lists) -> *mut u8) -> *mut u8 {
    let lists = MINE.get();
    if lists.is_null() {
        return with_new_lists(work);
    }
    // SAFETY: only this thread has them, and `work` does not come here again.
    work(unsafe { &mut *lists })
}

#[cold]
fn with_new_lists(work: impl FnOnce(&mut Lists) -> *mut u8) -> *mut u8 {
    let lists = SHELF.take();
    if lists.is_null() {
        return null_mut();
    }
    // SAFETY: as above.
    let result = work(unsafe { &mut *lists });
    // First the lists and then `END`, in case that the library allocates to remember it.
    MINE.set(lists);
    if END.try_with(|_| {}).is_err() {
        // The thread is at its end and drops other values. So it only borrows the lists.
        MINE.set(null_mut());
        // SAFETY: nobody else has them.
        unsafe { SHELF.give(lists) }
    }
    result
}

/// The place in `Lists::free`, or `None` for a block of the zone.
#[inline]
fn class(size: usize, align: usize) -> Option<usize> {
    (size <= SMALL && align <= ALIGN).then_some(size.div_ceil(ALIGN))
}

// SAFETY: `class` depends only on the layout, which is the same at the allocation and at the free.
// So a block goes back to a list of its own size, or to the zone that it came from. A list has each
// block once, because its owner frees it once. All return null if there is no memory.
unsafe impl GlobalAlloc for Memory {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe {
            match class(layout.size(), layout.align()) {
                Some(class) => with_lists(|lists| lists.take(class)),
                None if layout.align() <= ALIGN => malloc_zone_malloc(zone(), layout.size()).cast(),
                None => malloc_zone_memalign(zone(), layout.align(), layout.size()).cast(),
            }
        }
    }

    #[inline]
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        unsafe {
            match class(layout.size(), layout.align()) {
                // Without memory for new lists, the block is lost.
                Some(class) => _ = with_lists(|lists| {
                    lists.give(class, at);
                    at
                }),
                None => malloc_zone_free(zone(), at.cast()),
            }
        }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        unsafe {
            if layout.size() > SMALL && layout.align() <= ALIGN {
                // The zone knows which memory is new and zero.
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
            match (class(layout.size(), layout.align()), class(size, layout.align())) {
                (Some(old), Some(new)) if old == new => return at,
                (None, None) if layout.align() <= ALIGN => return malloc_zone_realloc(zone(), at.cast(), size).cast(),
                _ => {}
            }
            let new = self.alloc(Layout::from_size_align_unchecked(size, layout.align()));
            if !new.is_null() {
                new.copy_from_nonoverlapping(at, layout.size().min(size));
                self.dealloc(at, layout);
            }
            new
        }
    }
}
