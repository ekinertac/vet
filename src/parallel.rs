// Shares independent work between threads and returns the results in the order of
// the items, so the number of threads cannot change what a caller prints.
//
// Called by: `verify.rs`, with one item for each function, `parts.rs` and `quick.rs`, with
// one item for each part of a quick build, and `load.rs`, with one for each MB of an image.
// Depends on: nothing.
//
// Constraints:
// - A thread takes the next item only when it is free. So one slow item holds one
//   thread, and the others do the rest.
// - `work` must depend only on its item, or the results would change with the
//   number of threads.
// - The calling thread works too. One job or one item starts no thread.

use std::sync::atomic::{AtomicUsize, Ordering};

/// The stack of each extra thread. The work recurses over types and expressions,
/// which have at most 200 levels, and the interpreter does not recurse at all
/// (ruling P19). The deepest program of the tests needs less than 512 KiB in a debug
/// build. The 1 GiB of `stack.rs` for each core could go over a memory limit of the
/// system, because some systems also count memory that is only reserved.
const STACK_BYTES: usize = 16 << 20;

/// Stops the other threads after their present item when this one panics.
struct StopOnPanic<'a> {
    next: &'a AtomicUsize,
    count: usize,
}

impl Drop for StopOnPanic<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.next.store(self.count, Ordering::Relaxed);
        }
    }
}

/// `work(0)`, `work(1)` and so on up to `count`, on at most `jobs` threads. A panic
/// in `work` continues in the caller.
pub fn map<T: Send>(jobs: usize, count: usize, work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let worker = || {
        let _stop = StopOnPanic { next: &next, count };
        let mut done = vec![];
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= count {
                return done;
            }
            done.push((i, work(i)));
        }
    };
    let mut done = std::thread::scope(|scope| {
        // If the system refuses a thread, the ones that run do all the work.
        let start = |_| std::thread::Builder::new().stack_size(STACK_BYTES).spawn_scoped(scope, worker).ok();
        let others: Vec<_> = (1..jobs.min(count)).map_while(start).collect();
        let mut done = worker();
        for other in others {
            done.extend(other.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
        }
        done
    });
    done.sort_unstable_by_key(|(i, _)| *i);
    done.into_iter().map(|(_, result)| result).collect()
}
