// Runs work on a thread with a 1 GiB stack (rulings P5 and P8). The parser, the
// checker and the formatter recurse through trees that can be 200 levels deep,
// and in a debug build that needs more than a normal thread offers.
//
// Called by: `main.rs` for the whole command line, and tests with deep programs.
// Depends on: nothing.
//
// The system reserves the stack but uses memory only for the part that is
// touched, so the size costs nothing for a small program.

const STACK_BYTES: usize = 1 << 30;

/// The result of `work`. The error means that the thread could not start. A
/// panic in `work` continues in the caller.
pub fn on_big_stack<T: Send>(work: impl FnOnce() -> T + Send) -> std::io::Result<T> {
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new().stack_size(STACK_BYTES).spawn_scoped(scope, work)?;
        Ok(worker.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    })
}
