// Entry point of the `vet` binary. Runs the command on the big stack of
// `stack.rs`, because the parser and later stages recurse deeply. A panic of the
// compiler itself ends the process with exit code 101. Depends on `cli.rs`,
// which owns the commands and exit codes.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = vet::stack::on_big_stack(move || vet::cli::run(args)).unwrap_or_else(|e| {
        eprintln!("vet: cannot start the worker thread: {e}");
        2
    });
    std::process::exit(code);
}
