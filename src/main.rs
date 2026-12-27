// Entry point of the `vet` binary. Runs the command on a thread with a 1 GiB
// stack (ruling P8): the parser and later stages recurse through trees that
// can be 200 levels deep, and a debug build needs more than the 8 MB main
// thread offers. Depends on `cli.rs`, which owns the commands and exit codes.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let worker = std::thread::Builder::new().stack_size(1 << 30).spawn(move || vet::cli::run(args));
    let code = match worker {
        Ok(handle) => handle.join().unwrap_or(101),
        Err(e) => {
            eprintln!("vet: cannot start the worker thread: {e}");
            2
        }
    };
    std::process::exit(code);
}
