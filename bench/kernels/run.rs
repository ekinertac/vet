// The runner of the kernels: builds each program in this folder, compares the outputs, and then
// measures the programs in turns. It prints the tables of README.md in Markdown.
//
// Called by: a person, with the two commands in README.md. Without crates, so `rustc` is enough.
// Depends on: `cargo`, `rustc`, `clang` and `/usr/bin/time` of macOS, which counts instructions.
//
// How it measures:
// - Every run starts through `/usr/bin/time -l`, which reports instructions, cycles and memory.
//   Its times have only hundredths of a second, so the processor time comes from `getrusage` for
//   ended children, in microseconds. That adds the start of `time` itself, about one millisecond,
//   to every program in the same way. The wall time is measured around `time` too. It also has the
//   waits for a free core, so other work on the computer changes it most.
// - The programs of a kernel run in turns, and each round starts with another one, so a slow
//   moment of the computer does not always hit the same program.
// - A ratio is C divided by the program: above 1.00 the program is faster than C.
// - The lowest cycles are the best single number on a busy computer. The clock of the processor
//   changes with the load, so a time changes with it, and a run on a slow core needs more cycles.
//   Instructions hardly change, but a program with fewer of them can still be slower.
// - If the ratios of the median and of the lowest processor time do not agree within 5 percent, the row says
//   `noisy`.
//
// Exit code: 0 also for a kernel below its target. 1 if a build fails or has a warning, or if an
// output differs. The plain C version may differ from the others, because Clang joins a
// multiplication and an addition there. The runner prints this and goes on.

use std::path::{Path, PathBuf};
use std::process::{exit, Command};
use std::time::Instant;

/// Name, default size, target of the ratio to C.
const KERNELS: [(&str, &str, f64); 5] =
    [("nbody", "5000000", 0.93), ("spectral-norm", "2500", 0.83), ("fannkuch-redux", "10", 1.06), ("mandelbrot", "4000", 1.02), ("binary-trees", "16", 1.09)];

const USAGE: &str = "usage: run [--vet FILE] [--runs N] [--out FOLDER] [KERNEL...]
  --vet FILE    measure this compiler and do not build one
  --runs N      runs of each program, at least 1 (default 20)
  --out FOLDER  where the programs go (default target/kernels)";

struct Program {
    name: &'static str,
    path: PathBuf,
}

#[derive(Clone, Copy)]
struct Run {
    /// Wall time in seconds.
    wall: f64,
    /// Processor time in seconds.
    seconds: f64,
    instructions: f64,
    cycles: f64,
    memory: f64,
}

#[repr(C)]
struct Usage {
    user_seconds: i64,
    user_micros: i64,
    system_seconds: i64,
    system_micros: i64,
    rest: [i64; 14],
}

extern "C" {
    fn getrusage(who: i32, usage: *mut Usage) -> i32;
}

/// Processor time of all children that have ended, in seconds.
fn children_seconds() -> f64 {
    let mut u = Usage { user_seconds: 0, user_micros: 0, system_seconds: 0, system_micros: 0, rest: [0; 14] };
    // Safety: `Usage` has the size and the layout of `struct rusage` on macOS with 64 bits. The
    // microseconds are 32 bits there with 32 unused ones behind them, which stay 0.
    if unsafe { getrusage(-1, &mut u) } != 0 {
        stop("getrusage failed");
    }
    (u.user_seconds + u.system_seconds) as f64 + (u.user_micros + u.system_micros) as f64 / 1e6
}

fn stop(message: &str) -> ! {
    eprintln!("run: {message}");
    exit(1);
}

/// Runs a build step. Its output on stderr is a warning, and that counts as a failure.
fn build(program: &Path, args: &[&str], envs: &[(&str, &str)]) {
    let done = Command::new(program).args(args).envs(envs.iter().copied()).output().unwrap_or_else(|e| stop(&format!("cannot start {}: {e}", program.display())));
    if !done.status.success() || !done.stderr.is_empty() {
        stop(&format!("{} {}\n{}", program.display(), args.join(" "), String::from_utf8_lossy(&done.stderr)));
    }
}

fn measure(program: &Program, size: &str) -> Run {
    let before = children_seconds();
    let start = Instant::now();
    let done = Command::new("/usr/bin/time").arg("-l").arg(&program.path).arg(size).output().unwrap_or_else(|e| stop(&format!("cannot start time: {e}")));
    let wall = start.elapsed().as_secs_f64();
    let seconds = children_seconds() - before;
    let text = String::from_utf8_lossy(&done.stderr);
    if !done.status.success() {
        stop(&format!("{} failed\n{text}", program.path.display()));
    }
    let number = |name: &str| {
        let line = text.lines().find(|l| l.contains(name)).unwrap_or_else(|| stop(&format!("time prints no `{name}`")));
        line.split_whitespace().next().and_then(|n| n.parse().ok()).unwrap_or_else(|| stop("time prints no number"))
    };
    Run { wall, seconds,instructions: number("instructions retired"), cycles: number("cycles elapsed"), memory: number("maximum resident set size") }
}

fn output(program: &Program, size: &str) -> Vec<u8> {
    let done = Command::new(&program.path).arg(size).output().unwrap_or_else(|e| stop(&format!("cannot start {}: {e}", program.path.display())));
    if !done.status.success() {
        stop(&format!("{} failed", program.path.display()));
    }
    done.stdout
}

fn median(runs: &[Run], of: impl Fn(&Run) -> f64) -> f64 {
    let mut all: Vec<f64> = runs.iter().map(of).collect();
    all.sort_by(f64::total_cmp);
    (all[(all.len() - 1) / 2] + all[all.len() / 2]) / 2.0
}

fn lowest(runs: &[Run], of: impl Fn(&Run) -> f64) -> f64 {
    runs.iter().map(of).fold(f64::INFINITY, f64::min)
}

/// All programs of one kernel, built. The first one is C, which the ratios use.
fn programs(kernel: &str, folder: &Path, out: &Path, vet: &Path) -> Vec<Program> {
    let mut all = vec![];
    let mut add = |name: &'static str, tool: &Path, args: &[&str], source: &str, envs: &[(&str, &str)]| {
        let path = out.join(format!("{kernel}-{name}"));
        let source = folder.join(kernel).join(source);
        let mut line = args.to_vec();
        let (source, to) = (source.to_string_lossy(), path.to_string_lossy());
        line.extend([&*source, "-o", &*to]);
        build(tool, &line, envs);
        all.push(Program { name, path });
    };
    // The same processor for all: the oldest one of this family, which is the default of Clang and
    // of Rust on this system. Written out, so that a new default of one of them changes nothing.
    let c = ["-std=c11", "-O3", "-mcpu=apple-m1", "-Wall", "-Wextra", "-Werror"];
    let rust = ["-O", "-C", "target-cpu=apple-m1", "--edition=2021"];
    let (clang, rustc) = (Path::new("clang"), Path::new("rustc"));
    add("c", clang, &c, "main.c", &[]);
    add("c-no-fma", clang, &[&c[..], &["-ffp-contract=off"]].concat(), "main.c", &[]);
    add("vet", vet, &["build"], "main.vet", &[("VET_CFLAGS", "-mcpu=apple-m1")]);
    add("rust", rustc, &rust, "main.rs", &[]);
    add("rust-checks", rustc, &[&rust[..], &["-C", "overflow-checks=yes"]].concat(), "main.rs", &[]);
    if kernel == "binary-trees" {
        add("c-tuned", clang, &c, "tuned.c", &[]);
        add("c-malloc", clang, &c, "malloc.c", &[]);
    }
    all
}

/// The outputs of all programs but the first must be equal.
fn compare(kernel: &str, programs: &[Program], size: &str) {
    let outputs: Vec<Vec<u8>> = programs.iter().map(|p| output(p, size)).collect();
    for (p, text) in programs.iter().zip(&outputs).skip(2) {
        if *text != outputs[1] {
            stop(&format!("{kernel}: the output of {} differs from {}", p.name, programs[1].name));
        }
    }
    let plain = if outputs[0] == outputs[1] { "all outputs are equal" } else { "all outputs are equal, but C with joined operations prints other numbers" };
    println!("{plain}\n");
}

/// Prints the table of one kernel. The results are C divided by Vet: the median wall time, the median
/// and the lowest processor time, the lowest cycles and the instructions. Then the cycles of Rust
/// with checks by those of Vet.
fn table(programs: &[Program], runs: &[Vec<Run>]) -> [f64; 6] {
    println!("| Program | Median wall time | C / it | Median processor time | C / it | Lowest processor time | C / it | Lowest cycles | C / it | Instructions | C / it | Peak memory | Binary |");
    println!("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |");
    let numbers = |r: &[Run]| [median(r, |r| r.wall), median(r, |r| r.seconds), lowest(r, |r| r.seconds), lowest(r, |r| r.cycles), median(r, |r| r.instructions)];
    let c = numbers(&runs[0]);
    let mut result = [0.0; 6];
    for (p, r) in programs.iter().zip(runs) {
        let n = numbers(r);
        let ratio: [f64; 5] = std::array::from_fn(|i| c[i] / n[i]);
        let noisy = if (ratio[1] / ratio[2] - 1.0).abs() > 0.05 { ", noisy" } else { "" };
        let binary = std::fs::metadata(&p.path).map_or(0, |m| m.len());
        println!(
            "| {} | {:.1} ms | {:.2} | {:.1} ms{noisy} | {:.2} | {:.1} ms | {:.2} | {:.1} M | {:.2} | {:.1} M | {:.2} | {:.1} MB | {:.0} KB |",
            p.name,
            n[0] * 1e3,
            ratio[0],
            n[1] * 1e3,
            ratio[1],
            n[2] * 1e3,
            ratio[2],
            n[3] / 1e6,
            ratio[3],
            n[4] / 1e6,
            ratio[4],
            median(r, |r| r.memory) / 1e6,
            binary as f64 / 1e3
        );
        match p.name {
            "vet" => result[..5].copy_from_slice(&ratio),
            "rust-checks" => result[5] = result[3] / ratio[3],
            _ => {}
        }
    }
    println!();
    result
}

fn main() {
    let (mut vet, mut count, mut out) = (None, 20usize, PathBuf::from("target/kernels"));
    let mut chosen: Vec<String> = vec![];
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut next = || args.next().unwrap_or_else(|| stop(USAGE));
        match a.as_str() {
            "--vet" => vet = Some(PathBuf::from(next())),
            "--runs" => count = next().parse().ok().filter(|n| *n > 0).unwrap_or_else(|| stop(USAGE)),
            "--out" => out = PathBuf::from(next()),
            name if KERNELS.iter().any(|k| k.0 == name) => chosen.push(a),
            _ => stop(USAGE),
        }
    }
    let folder = Path::new("bench/kernels");
    if !folder.is_dir() {
        stop("start this in the main folder of the repository");
    }
    std::fs::create_dir_all(&out).unwrap_or_else(|e| stop(&format!("cannot make {}: {e}", out.display())));
    let vet = vet.unwrap_or_else(|| {
        build(Path::new("cargo"), &["build", "--release", "--quiet"], &[]);
        PathBuf::from("target/release/vet")
    });
    let mut results = vec![];
    for (kernel, size, target) in KERNELS {
        if !chosen.is_empty() && !chosen.iter().any(|c| c == kernel) {
            continue;
        }
        print!("### {kernel} {size}\n\n{count} runs of each program, ");
        let programs = programs(kernel, folder, &out, &vet);
        compare(kernel, &programs, size);
        let mut runs: Vec<Vec<Run>> = programs.iter().map(|_| vec![]).collect();
        for round in 0..count {
            for i in 0..programs.len() {
                let i = (i + round) % programs.len();
                runs[i].push(measure(&programs[i], size));
            }
        }
        results.push((kernel, target, table(&programs, &runs)));
    }
    println!("### C divided by Vet\n");
    println!("| Kernel | Target | Median wall time | Median processor time | Lowest processor time | Lowest cycles | Instructions | Rust with checks / Vet, lowest cycles |");
    println!("| --- | --- | --- | --- | --- | --- | --- | --- |");
    let row = |name: &str, target: f64, r: [f64; 6]| println!("| {name} | {target:.2} | {:.2} | {:.2} | {:.2} | {:.2} | {:.2} | {:.2} |", r[0], r[1], r[2], r[3], r[4], r[5]);
    for (kernel, target, r) in &results {
        row(kernel, *target, *r);
    }
    let mean = |of: &dyn Fn(&(&str, f64, [f64; 6])) -> f64| (results.iter().map(|r| of(r).ln()).sum::<f64>() / results.len() as f64).exp();
    row("Geometric mean", mean(&|r| r.1), std::array::from_fn(|i| mean(&|r| r.2[i])));
}
