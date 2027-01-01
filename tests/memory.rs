// Tests for `src/memory.rs`: no block has two owners, each block keeps its bytes, and the memory of
// threads that ended is used again. The fault of the default zone of macOS itself needs luck or
// the addresses of one macOS version, so one test only looks at where the memory comes from.
//
// `cargo test --release --test memory -- --ignored` runs the threads for ten minutes, by hand.

#![cfg(target_os = "macos")]

use std::alloc::{alloc, alloc_zeroed, dealloc, realloc, Layout};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::ffi::{c_int, c_void};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{channel, Receiver, Sender};
use std::sync::Mutex;
use std::time::{Duration, Instant};

unsafe extern "C" {
    safe fn malloc_default_zone() -> *mut c_void;
    fn malloc_zone_from_ptr(at: *const c_void) -> *mut c_void;
    fn malloc(size: usize) -> *mut c_void;
    fn free(at: *mut c_void);
    fn pthread_create(thread: *mut *mut c_void, options: *const c_void, start: extern "C" fn(*mut c_void) -> *mut c_void, value: *mut c_void) -> c_int;
    fn pthread_join(thread: *mut c_void, result: *mut *mut c_void) -> c_int;
}

/// Null for a block that is a part of a piece.
fn zone_of<T>(at: *const T) -> *mut c_void {
    unsafe { malloc_zone_from_ptr(at.cast()) }
}

/// Uses the crate, or Rust would leave it and its allocator out of this program.
fn numbers(jobs: usize, count: usize) -> Vec<Vec<usize>> {
    vet::parallel::map(jobs, count, |i| vec![i; 4])
}

#[test]
fn no_block_is_in_the_default_zone() {
    let small = numbers(4, 100);
    for list in &small {
        assert_ne!(zone_of(list.as_ptr()), malloc_default_zone());
    }
    for size in [513, 4000, 100_000] {
        let large = vec![0u8; size];
        assert!(!zone_of(large.as_ptr()).is_null());
        assert_ne!(zone_of(large.as_ptr()), malloc_default_zone());
    }
    let c = unsafe { malloc(32) };
    assert_eq!(zone_of(c), malloc_default_zone(), "the question itself works");
    unsafe { free(c) };
}

/// A block with a pattern of its own in all its bytes.
struct Block {
    at: *mut u8,
    layout: Layout,
    tag: u64,
}

// SAFETY: a block has one owner, and a raw pointer can be used in each thread.
unsafe impl Send for Block {}

static NEXT: AtomicU64 = AtomicU64::new(1);

impl Block {
    fn new(size: usize, align: usize) -> Block {
        let layout = Layout::from_size_align(size, align).unwrap();
        let block = Block { at: unsafe { alloc(layout) }, layout, tag: NEXT.fetch_add(1, Ordering::Relaxed).wrapping_mul(0x9e37_79b9_7f4a_7c15) };
        assert!(!block.at.is_null() && block.at as usize % align == 0, "{layout:?} at {:?}", block.at);
        block.fill();
        block
    }

    fn byte(&self, i: usize) -> u8 {
        self.tag.to_le_bytes()[i % 8] ^ (i >> 3) as u8
    }

    fn fill(&self) {
        (0..self.layout.size()).for_each(|i| unsafe { self.at.add(i).write(self.byte(i)) });
    }

    fn check(&self, size: usize) {
        for i in 0..size {
            assert_eq!(unsafe { self.at.add(i).read() }, self.byte(i), "byte {i} of {:?} at {:?} belongs to somebody else too", self.layout, self.at);
        }
    }

    fn resize(&mut self, size: usize) {
        self.check(self.layout.size());
        self.at = unsafe { realloc(self.at, self.layout, size) };
        let kept = self.layout.size().min(size);
        self.layout = Layout::from_size_align(size, self.layout.align()).unwrap();
        assert!(!self.at.is_null() && self.at as usize % self.layout.align() == 0, "{:?} at {:?}", self.layout, self.at);
        self.check(kept);
        self.fill();
    }
}

impl Drop for Block {
    fn drop(&mut self) {
        // A second failure would hide the first one.
        if !std::thread::panicking() {
            self.check(self.layout.size());
            unsafe { dealloc(self.at, self.layout) }
        }
    }
}

#[test]
fn all_sizes_and_alignments_keep_their_bytes() {
    numbers(1, 1);
    // All live at the same time, so blocks that overlap show themselves.
    let mut blocks = vec![];
    for align in [1, 8, 16, 32, 64, 4096, 1 << 15] {
        for size in (1..=600).chain([1008, 1009, 4096, 70_000]) {
            blocks.push(Block::new(size, align));
        }
    }
    // Every second one goes, and others take the places.
    let mut place = 0;
    blocks.retain(|_| {
        place += 1;
        place % 2 == 0
    });
    for size in 1..=600 {
        blocks.push(Block::new(601 - size, 8));
    }
    drop(blocks);
    for align in [8, 64] {
        for size in [1, 16, 17, 32, 300, 511, 512, 513, 5000] {
            for new in [1, 16, 17, 33, 300, 512, 513, 514, 9000] {
                Block::new(size, align).resize(new);
            }
        }
    }
}

#[test]
fn zeroed_blocks_are_zero() {
    numbers(1, 1);
    for align in [8, 64] {
        for size in [1, 16, 100, 512, 513, 5000] {
            // The second one gets a used block.
            for _ in 0..2 {
                let layout = Layout::from_size_align(size, align).unwrap();
                unsafe {
                    // Else the optimizer knows that it is zero, and does not look.
                    let at = std::hint::black_box(alloc_zeroed(layout));
                    assert!(at as usize % align == 0 && (0..size).all(|i| *at.add(i) == 0), "{layout:?}");
                    at.write_bytes(0xff, size);
                    dealloc(std::hint::black_box(at), layout);
                }
            }
        }
    }
}

/// Allocates, changes and frees blocks, and sends half of them to the next thread.
fn exchange(seed: u64, end: Instant, to: Sender<Block>, from: Receiver<Block>) {
    let mut x = (seed + 1).wrapping_mul(0x9e37_79b9_7f4a_7c55);
    let mut random = |n: u64| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        (x >> 16) % n
    };
    let mut held: Vec<Block> = vec![];
    while Instant::now() < end {
        for _ in 0..500 {
            match random(8) {
                0..=3 => {
                    let most = if random(20) == 0 { 2000 } else { 130 };
                    held.push(Block::new(1 + random(most) as usize, 8 << random(3)));
                }
                4 if !held.is_empty() => {
                    let place = random(held.len() as u64) as usize;
                    held[place].resize(1 + random(600) as usize);
                }
                5 if !held.is_empty() => _ = to.send(held.swap_remove(random(held.len() as u64) as usize)),
                _ if !held.is_empty() => drop(held.swap_remove(random(held.len() as u64) as usize)),
                _ => {}
            }
            held.extend(from.try_iter().take(4));
            if held.len() > 300 {
                held.truncate(100);
            }
        }
    }
}

/// Rounds of 20 threads in a ring. Each round ends while blocks of its threads live in others.
fn exchange_for(time: Duration) {
    numbers(1, 1);
    let end = Instant::now() + time;
    let mut round = 0;
    while Instant::now() < end {
        round += 1;
        let (mut to, from): (Vec<_>, Vec<_>) = (0..20).map(|_| channel()).unzip();
        to.rotate_left(1);
        let stop = end.min(Instant::now() + Duration::from_millis(200));
        std::thread::scope(|scope| {
            for (i, (to, from)) in to.into_iter().zip(from).enumerate() {
                scope.spawn(move || exchange(round * 100 + i as u64, stop, to, from));
            }
        });
    }
}

#[test]
fn threads_that_exchange_blocks_never_share_one() {
    exchange_for(Duration::from_secs(3));
}

#[test]
#[ignore = "ten minutes, by hand"]
fn threads_that_exchange_blocks_never_share_one_for_long() {
    exchange_for(Duration::from_secs(600));
}

#[test]
fn blocks_live_longer_than_their_thread() {
    let mut old: Vec<Block> = vec![];
    for _ in 0..50 {
        let new = vet::parallel::map(4, 8, |_| (1..200).map(|size| Block::new(size, 8)).collect::<Vec<_>>());
        // These go to the lists of this thread, and later threads get the lists of the ended ones.
        old = new.into_iter().flatten().collect();
        old.iter().for_each(|block| block.check(block.layout.size()));
    }
    drop(old);
}

/// Allocates and frees while its thread ends.
struct Late(Vec<Block>);

impl Drop for Late {
    fn drop(&mut self) {
        self.0.clear();
        self.0.extend((1..600).map(|size| Block::new(size, 8)));
    }
}

thread_local!(static LATE: RefCell<Late> = const { RefCell::new(Late(vec![])) });

/// Runs `work` in `count` threads that use memory again after their lists went to the shelf. A
/// thread drops its newest value first, so `LATE` must be older than the lists. The start of a
/// thread of Rust already needs lists, so these are threads of the C library.
fn with_late_ends(count: usize, work: fn()) {
    extern "C" fn start(work: *mut c_void) -> *mut c_void {
        // A large block, which needs no lists.
        LATE.with(|late| late.borrow_mut().0.reserve(600));
        unsafe { std::mem::transmute::<*mut c_void, fn()>(work)() };
        std::ptr::null_mut()
    }
    let mut threads = vec![std::ptr::null_mut(); count];
    for thread in &mut threads {
        assert_eq!(unsafe { pthread_create(thread, std::ptr::null(), start, work as *mut c_void) }, 0);
    }
    for thread in threads {
        assert_eq!(unsafe { pthread_join(thread, std::ptr::null_mut()) }, 0);
    }
}

#[test]
fn threads_can_allocate_at_their_end() {
    numbers(1, 1);
    for _ in 0..20 {
        with_late_ends(40, || drop((1..600).map(|size| Block::new(size, 8)).collect::<Vec<_>>()));
    }
}

#[test]
fn the_memory_of_ended_threads_is_used_again() {
    static PLACES: Mutex<BTreeSet<usize>> = Mutex::new(BTreeSet::new());
    numbers(1, 1);
    // 1 MB in each thread, one thread after the other.
    let work = || {
        let blocks: Vec<Block> = (0..10_000).map(|_| Block::new(100, 8)).collect();
        PLACES.lock().unwrap().extend(blocks.iter().map(|block| block.at as usize >> 15));
    };
    for _ in 0..100 {
        with_late_ends(1, work);
        std::thread::spawn(work).join().unwrap();
    }
    let places = PLACES.lock().unwrap();
    // Other tests run at the same time and can hold some lists: 60 MB on a busy computer. Without the
    // shelf it is 200 MB.
    let megabytes = places.len() * 32 / 1024;
    assert!(megabytes < 120, "{megabytes} MB");
}
