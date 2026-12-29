// Tests for `vet::parallel`: the order of the results, how the work is shared, and
// what happens after a panic. The tests of `vet check --jobs` are in `check.rs`.

use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread::ThreadId;
use std::time::{Duration, Instant};
use vet::parallel::map;

/// Waits for `ready`, or fails, so a mistake cannot hang the tests.
fn wait_for(what: &str, ready: impl Fn() -> bool) {
    let start = Instant::now();
    while !ready() {
        assert!(start.elapsed() < Duration::from_secs(20), "waited too long for {what}");
        std::thread::sleep(Duration::from_millis(1));
    }
}

fn threads(jobs: usize, count: usize) -> Vec<ThreadId> {
    let mut ids: Vec<ThreadId> = vec![];
    for id in map(jobs, count, |_| std::thread::current().id()) {
        if !ids.contains(&id) {
            ids.push(id);
        }
    }
    ids
}

#[test]
fn results_are_in_order() {
    for jobs in [1, 2, 3, 64] {
        for count in [0, 1, 2, 100] {
            assert_eq!(map(jobs, count, |i| i * i), (0..count).map(|i| i * i).collect::<Vec<_>>(), "{jobs} jobs, {count} items");
        }
    }
}

/// The first item ends only after all the others, so the other thread must take them.
#[test]
fn a_slow_item_does_not_hold_the_others() {
    let done = AtomicUsize::new(0);
    map(2, 50, |i| {
        if i == 0 {
            wait_for("the other items", || done.load(Ordering::SeqCst) == 49);
        }
        done.fetch_add(1, Ordering::SeqCst);
    });
}

#[test]
fn no_thread_without_work() {
    let here = std::thread::current().id();
    assert_eq!(threads(8, 1), [here]);
    assert_eq!(threads(1, 20), [here]);
    assert!(threads(3, 100).len() <= 3);
}

/// The caller gets the panic with its message, and most items never start: after a
/// mistake of the compiler, nobody wants to wait for the rest of the work.
#[test]
fn a_panic_reaches_the_caller() {
    for jobs in [1, 2, 8] {
        let started = AtomicUsize::new(0);
        let end = catch_unwind(AssertUnwindSafe(|| {
            map(jobs, 100_000, |i| {
                started.fetch_add(1, Ordering::SeqCst);
                std::thread::sleep(Duration::from_millis(1));
                assert!(i != 3, "item {i} is bad");
            })
        }));
        let panic = end.expect_err("the panic arrives");
        assert_eq!(panic.downcast_ref::<String>().map(String::as_str), Some("item 3 is bad"));
        assert!(started.load(Ordering::SeqCst) < 10_000, "{jobs} jobs went on after the panic");
    }
}
