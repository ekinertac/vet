// Tests for the arguments, the standard input and the exit code of a program: the
// parameters and the result of `main`, in both engines, and what the start code does with
// each kind of standard input. The last part compares `programs/tools/wc.vet` with `wc`.
//
// `tests/compile_errors.rs` has the wrong forms of `main` (C015), and `tests/parser.rs` the
// ones that do not parse.
// Depends on: `tests/common/mod.rs`, the `vet` binary, Clang, `sh`, and `wc` for the last part.
//
// - `ends` runs a built program and gives stdout, stderr and the exit code. `VET_COUNT` is on,
//   so a program that does not free `args` and `input` exits with 102.
// - `fake_read` puts a function in the place of `read`, for what a real pipe does only
//   sometimes.

mod common;

use std::ffi::{CString, OsString};
use std::io::Write;
use std::os::unix::ffi::OsStringExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use common::*;
use vet::lexer::Source;
use vet::typed::TEXT;
use vet::value::{Chars, Items, Value, NOWHERE};

/// Prints everything that `main` gets, and ends with the number of arguments.
const SHOW: &str = "\
pub fn main(read args: List<Text>, read input: Text) -> Int
  effects Console
{
  for a in args {
    print(a);
  }
  print(len(input));
  print(input);
  return len(args);
}
";

type End = (String, String, i32);

fn end(o: &Output) -> End {
    (text(&o.stdout), text(&o.stderr), o.status.code().expect("no signal"))
}

/// Runs a command with these bytes as its standard input.
fn feed(command: &mut Command, input: &[u8]) -> Output {
    let mut child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("it starts");
    let mut pipe = child.stdin.take().expect("a pipe");
    std::thread::scope(|s| {
        // A program that reads nothing closes the pipe.
        s.spawn(move || pipe.write_all(input));
        child.wait_with_output().expect("it ends")
    })
}

/// Builds the program. `more` are flags for Clang.
fn build(name: &str, code: &str, more: &str) -> PathBuf {
    let dir = folder(name);
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let _core = Core::take();
    let made = vet_command(&dir, &["build", "t.vet", "-o", "t"]).env("VET_CFLAGS", format!("{} {more}", flags())).output().expect("vet runs");
    assert_eq!(end(&made), (String::new(), String::new(), 0), "{code}");
    dir.join("t")
}

fn ends(program: &Path, args: &[&str], input: &[u8]) -> End {
    end(&feed(Command::new(program).args(args), input))
}

/// The end of the program in native code, after a check that the interpreter agrees.
fn same(name: &str, code: &str, args: &[&str], input: &str) -> End {
    let program_file = build(name, code, "");
    let got = ends(&program_file, args, input.as_bytes());
    let src = Source::new("t.vet", code);
    let p = strip(&program(&src));
    let main = index_of(&p, "main");
    let a_text = |t: &str| Value::Text(Chars::new(t.to_string()), NOWHERE);
    let values = p.funcs[main as usize].params.iter().map(|l| match l.ty {
        TEXT => a_text(input),
        _ => Value::List(Items::new(args.iter().map(|a| a_text(a)).collect()), NOWHERE),
    });
    let want = expected(&p, &src, main, values.collect(), 1_000_000).expect("the program finishes");
    assert_eq!(got, want, "native code and the interpreter differ for {name}");
    got
}

fn sh(program: &Path, script: &str) -> End {
    end(&Command::new("sh").current_dir(program.parent().expect("a folder")).args(["-c", script]).output().expect("sh runs"))
}

// ---------------------------------------------------------------- arguments and input

#[test]
fn main_gets_arguments_and_input() {
    assert_eq!(same("both", SHOW, &["-l", "", "é b", "-"], "one\ntwo"), ("-l\n\né b\n-\n7\none\ntwo\n".to_string(), String::new(), 4));
    let swapped = SHOW.replace("read args: List<Text>, read input: Text", "read input: Text, read args: List<Text>");
    assert_eq!(same("swapped", &swapped, &["x"], "y\n"), ("x\n2\ny\n\n".to_string(), String::new(), 1));
    let none = same("empty", SHOW, &[], "");
    assert_eq!(none, ("0\n\n".to_string(), String::new(), 0));
    let only_input = "fn main(read input: Text)\n  effects Console\n{\n  let kept = copy(input);\n  if len(kept) > 3 {\n    return;\n  }\n  print(kept);\n}\n";
    assert_eq!(same("only-input", only_input, &["unused"], "abc").0, "abc\n");
    assert_eq!(same("early", only_input, &[], "abcd").0, "");
    // `main` can call itself with other values.
    let again = "fn main(read args: List<Text>) -> Int\n  effects Console\n{\n  if len(args) == 0 {\n    print(\"none\");\n    return 7;\n  }\n  return main(args[1..len(args)]);\n}\n";
    assert_eq!(same("again", again, &["a", "b"], ""), ("none\n".to_string(), String::new(), 7));
}

/// Everything after FILE is for the program, as for a built one.
#[test]
fn run_passes_all_arguments_on() {
    let dir = folder("run");
    std::fs::write(dir.join("t.vet"), SHOW).expect("writable");
    let args = ["-l", "--help", "-h", "--", "--json", "t.vet"];
    let got = feed(&mut vet_command(&dir, &[&["run", "t.vet"], &args[..]].concat()), b"in");
    assert_eq!(end(&got), (format!("{}\n2\nin\n", args.join("\n")), String::new(), 6));
    // The program reports a wrong argument, and not `vet`.
    let bad = OsString::from_vec(b"a\xffb".to_vec());
    let got = end(&vet_command(&dir, &["run", "t.vet", "ok"]).arg(&bad).output().expect("vet runs"));
    assert_eq!(got.1, "error R016: `args[1]` is not valid UTF-8: the character at byte 1 is broken\n  at        t.main, line 1: args\n  blame     caller\n");
    assert_eq!((got.0.as_str(), got.2), ("", 101));
    // Before FILE, an option is a mistake.
    let got = end(&vet(&dir, &["run", "-l", "t.vet"]));
    assert!(got.2 == 2 && got.1.contains("come after FILE"), "{}", got.1);
    for args in [&["run", "--help"][..], &["run", "-h"]] {
        let got = end(&vet(&dir, args));
        assert!(got.2 == 0 && got.0.contains("usage"), "{args:?}");
    }
    assert_eq!(vet(&dir, &["run"]).status.code(), Some(2));
}

/// A caller can leave out even the name of the program.
#[test]
fn a_start_without_any_argument() {
    extern "C" {
        fn execv(path: *const std::ffi::c_char, args: *const *const std::ffi::c_char) -> i32;
    }
    let program = build("no-name", SHOW, "");
    let path = CString::new(program.to_str().expect("UTF-8")).expect("no zero byte");
    let mut command = Command::new(&program);
    // SAFETY: `execv` is allowed between fork and exec. Both pointers live until it runs.
    unsafe {
        command.pre_exec(move || {
            execv(path.as_ptr(), [std::ptr::null()].as_ptr());
            Err(std::io::Error::last_os_error())
        });
    }
    assert_eq!(end(&feed(&mut command, b"in")), ("2\nin\n".to_string(), String::new(), 0));
}

/// A program without `input` must not wait for it.
#[test]
fn input_is_read_only_when_declared() {
    for (name, code) in [("unread", "fn main() {\n}\n"), ("unread-args", "fn main(read args: List<Text>) {\n}\n")] {
        let program = build(name, code, "");
        let mut child = Command::new(program).stdin(Stdio::piped()).spawn().expect("it starts");
        let open = child.stdin.take();
        assert_eq!(child.wait().expect("it ends").code(), Some(0));
        drop(open);
    }
}

#[test]
fn every_kind_of_standard_input() {
    let program = build("kinds", SHOW, "");
    for script in ["exec ./t <&-", "exec ./t </dev/null", ": >none; exec ./t <none"] {
        // The address sanitizer opens a socket at its start, which then has the free number 0.
        if sanitized() && script.contains("<&-") {
            continue;
        }
        assert_eq!(sh(&program, script), ("0\n\n".to_string(), String::new(), 0), "{script}");
    }
    // A file that another command has read in part starts there.
    assert_eq!(sh(&program, "printf 'one\\ntwo\\n' >f; { dd bs=1 count=4 of=/dev/null 2>/dev/null; ./t; } <f").0, "4\ntwo\n\n");
    // Small pieces with a pause.
    assert_eq!(sh(&program, "{ printf a; sleep 0.1; printf 'b\\303'; sleep 0.1; printf '\\251'; } | ./t").0, "4\nabé\n");
    let folder = sh(&program, "exec ./t </");
    assert!(folder.1.starts_with("vet: cannot read the input: ") && folder.2 == 2, "{folder:?}");
}

/// The size of a file is only a guess, and a pipe has none. The sizes are around each
/// growth of the memory.
#[test]
fn long_input_arrives_completely() {
    let sum = "fn main(read input: Text)\n  effects Console\n{\n  var sum = 0;\n  for i in 0..len(input) {\n    sum = (sum * 31 + byte_at(input, i)) % 1000003;\n  }\n  print(len(input));\n  print(sum);\n}\n";
    let program = build("long", sum, "");
    let file = program.with_file_name("data");
    for size in [65_535_u64,65_536, 65_537, 131_072, 300_001, 5_000_000] {
        let data: Vec<u8> = (0..size).map(|i| b'a' + (i * i / 7 % 26) as u8).collect();
        let sum = data.iter().fold(0, |sum, b| (sum * 31 + *b as i64) % 1_000_003);
        let want = (format!("{size}\n{sum}\n"), String::new(), 0);
        assert_eq!(ends(&program, &[], &data), want, "a pipe");
        std::fs::write(&file, &data).expect("writable");
        assert_eq!(sh(&program, "exec ./t <data"), want, "a file");
    }
}

/// Puts this body in the place of `read`. `left` and `calls` start with 0.
fn fake_read(name: &str, body: &str) -> PathBuf {
    let dir = folder(&format!("{name}-header"));
    let header = dir.join("fake.h");
    let code = format!("#include <errno.h>\n#include <unistd.h>\nstatic ssize_t fake_read(int fd, void *to, size_t size) {{\n  static int calls;\n  calls++;\n{body}\n}}\n#define read fake_read\n");
    std::fs::write(&header, code).expect("writable");
    build(name, SHOW, &format!("-include {}", header.display()))
}

#[test]
fn a_disturbed_read_starts_again() {
    let body = "  if (calls % 3 == 1) {\n    errno = EINTR;\n    return -1;\n  }\n  if (calls % 3 == 2) {\n    errno = EAGAIN;\n    return -1;\n  }\n  return read(fd, to, 1);";
    let program = fake_read("disturbed", body);
    assert_eq!(ends(&program, &[], "é\nx".as_bytes()), ("4\né\nx\n".to_string(), String::new(), 0));
    let broken = fake_read("broken", "  if (calls == 2) {\n    errno = EIO;\n    return -1;\n  }\n  return read(fd, to, 1);");
    let got = ends(&broken, &[], b"abc");
    assert!(got.0.is_empty() && got.1.starts_with("vet: cannot read the input: ") && got.2 == 2, "{got:?}");
}

#[test]
fn input_without_memory_is_r008() {
    let program = build("no-memory", SHOW, "-DVET_LIMIT=100000");
    assert_eq!(ends(&program, &[], &[b'a'; 60_000]).2, 0);
    let got = ends(&program, &[], &[b'a'; 200_000]);
    assert_eq!(got.1, "error R008: the program needs more memory than it can get\n  at        t.main, line 1: input\n  blame     main\n");
    assert_eq!((got.0.as_str(), got.2), ("", 101));
}

// ---------------------------------------------------------------- UTF-8

/// The start code and Rust agree on each text, also when the bad byte is near the end of
/// a block of the fast loop.
#[test]
fn only_valid_utf8_comes_in() {
    let program = build("utf8", "fn main(read input: Text)\n  effects Console\n{\n  var n = 0;\n  for c in input {\n    n = n + c;\n  }\n  print(n);\n}\n", "");
    let parts: [&[u8]; 28] = [
        b"\0", b"\x7f", b"\x80", b"\xbf", b"\xc0\x80", b"\xc1\xbf", b"\xc2\x80", b"\xc2", b"\xc2a", b"\xdf\xbf", b"\xe0\x9f\xbf", b"\xe0\xa0\x80", b"\xe1\x80", b"\xe1\x80a", b"\xed\x9f\xbf",
        b"\xed\xa0\x80", b"\xee\x80\x80", b"\xef\xbf\xbf", b"\xf0\x8f\xbf\xbf", b"\xf0\x90\x80\x80", b"\xf0\x90\x80", b"\xf0\x90\x80a", b"\xf3\xbf\xbf\xbf", b"\xf4\x8f\xbf\xbf", b"\xf4\x90\x80\x80", b"\xf5\x80\x80\x80", b"\xff", b"\xc3\xa9\xa9",
    ];
    let mut inputs = vec![];
    for part in parts {
        for (before, after) in [(0, 0), (61, 3), (63, 70), (130, 1)] {
            inputs.push([&vec![b'a'; before], part, &vec![b'b'; after]].concat());
        }
    }
    let mut refused = 0;
    for input in &inputs {
        let got = ends(&program, &[], input);
        match std::str::from_utf8(input) {
            Ok(t) => assert_eq!(got, (format!("{}\n", t.chars().map(|c| c as u64).sum::<u64>()), String::new(), 0), "{input:x?}"),
            Err(e) => {
                refused += 1;
                let first = format!("error R016: `input` is not valid UTF-8: the character at byte {} is broken\n", e.valid_up_to());
                assert!(got.1.starts_with(&first) && got.2 == 101 && got.0.is_empty(), "{input:x?}: {got:?}");
            }
        }
    }
    assert!(refused > 50 && refused < inputs.len() - 30);
}

// ---------------------------------------------------------------- exit code

const RETURNS: &str = "fn main(read args: List<Text>) -> Int\n  effects Console\n{\n  let code = byte_at(args[0], 0) * 3 - 97;\n  print(\"before\");\n  return code;\n}\n";

#[test]
fn the_result_is_the_exit_code() {
    for (body, code) in [("return 0;", 0), ("return 1;", 1), ("return 255;", 255)] {
        assert_eq!(same(&format!("code-{code}"), &format!("fn main() -> Int {{\n  {body}\n}}\n"), &[], ""), (String::new(), String::new(), code));
    }
    assert_eq!(same("calculated", RETURNS, &["!"], ""), ("before\n".to_string(), String::new(), 2));
    // The output comes before the report.
    let got = same("too-high", RETURNS, &["z"], "");
    assert_eq!(got, ("before\n".to_string(), "error R015: the exit code 269 is not from 0 to 255\n  at        t.main, line 6: code\n  value     code = 269\n  blame     main\n".to_string(), 101));
    for (name, code) in [("high", "256"), ("low", "-1")] {
        let got = same(name, &format!("pub fn main() -> Int\n  ensures result != 5\n{{\n  return {code};\n}}\n"), &[], "");
        assert!(got.1.starts_with(&format!("error R015: the exit code {code} is not")) && got.2 == 101, "{got:?}");
    }
}

/// A pipe without a reader is no failure. Any other output that cannot be written is lost, and
/// the program says so. Without output there is nothing to lose.
#[test]
fn lost_output_is_reported() {
    let program = build("closed", "fn main(read args: List<Text>) -> Int\n  effects Console\n{\n  if len(args) == 0 {\n    print(1);\n  }\n  return 3;\n}\n", "");
    // The address sanitizer can take the free number 1 for itself.
    let closed = if sanitized() { None } else { Some(">&-") };
    for to in closed.into_iter().chain(["1</dev/null"]) {
        let got = sh(&program, &format!("exec ./t {to}"));
        assert!(got.0.is_empty() && got.1.starts_with("vet: cannot write the output: ") && got.2 == 1, "{to}: {got:?}");
        assert_eq!(sh(&program, &format!("exec ./t quiet {to}")), (String::new(), String::new(), 3), "{to}");
    }
    // The reader is gone before the program writes. `main` has ended, so its code counts.
    let gone = "{ sleep 0.3; ./t; echo $? >code; } | true; while ! [ -s code ]; do sleep 0.1; done; cat code";
    assert_eq!(sh(&program, gone), ("3\n".to_string(), String::new(), 0));
    let many = build("closed-many", "fn main() -> Int\n  effects Console\n{\n  while true {\n    print(1);\n  }\n  return 3;\n}\n", "");
    assert_eq!(sh(&many, "./t | head -1"), ("1\n".to_string(), String::new(), 0));
}

// ---------------------------------------------------------------- `vet check`

fn check(name: &str, code: &str, args: &[&str]) -> End {
    let dir = folder(name);
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    end(&vet_command(&dir, &[&["check"], args].concat()).output().expect("vet runs"))
}

/// The input has line ends, and the arguments have the texts of the program.
#[test]
fn check_finds_bugs_behind_lines_and_options() {
    let lines = "fn main(read input: Text) -> Int {\n  var lines = 0;\n  for c in input {\n    if c == '\\n' {\n      lines = lines + 1;\n    }\n  }\n  let part = 10 / (lines - 2);\n  return 0;\n}\n";
    let got = check("lines", lines, &["t.vet"]);
    assert!(got.0.contains("error R002") && got.0.contains("input = \"\\n\\n\"\n"), "{}", got.0);
    let option = "fn main(read args: List<Text>) -> Int {\n  for a in args {\n    if a == \"--count\" {\n      return 300;\n    }\n  }\n  return 0;\n}\n";
    let got = check("option", option, &["t.vet"]);
    assert!(got.0.contains("error R015") && got.0.contains("args = list [\"--count\"]\n") && got.0.contains("fix       return a number from 0 to 255\n"), "{}", got.0);
    // The token of a report runs again.
    let replay = got.0.lines().find_map(|l| l.strip_prefix("  replay    vet check ")).expect("a token").split(' ').collect::<Vec<_>>();
    assert_eq!(check("option", option, &replay).0, got.0);
}

/// Nobody can promise what `main` gets, so no advice asks for a `requires` there.
#[test]
fn no_advice_for_a_requires_on_main() {
    for (name, body) in [("index", "print(args[0]);"), ("part", "print(input[0..1]);"), ("divisor", "print(10 / len(input));"), ("ensures", "print(1);")] {
        let contract = if name == "ensures" { "\n  ensures len(input) < 3" } else { "" };
        let got = check(&format!("advice-{name}"), &format!("fn main(read args: List<Text>, read input: Text)\n  effects Console{contract}\n{{\n  {body}\n}}\n"), &["t.vet"]);
        let fix = got.0.lines().find(|l| l.starts_with("  fix ")).unwrap_or_else(|| panic!("no fix in {}", got.0));
        assert!(!fix.contains("requires"), "{name}: {fix}");
    }
}

/// No list has an element before the one that the bug needs, and no text a character.
#[test]
fn a_small_input_has_only_what_the_bug_needs() {
    let code = "fn main(read args: List<Text>, read input: Text) {\n  var ends = 0;\n  for i in 0..len(input) {\n    if byte_at(input, i) == '\\t' {\n      ends = ends + 1;\n    }\n  }\n  for a in args {\n    if a == \"-f\" && ends == 1 {\n      let x = 1 / (ends - 1);\n    }\n  }\n}\n";
    let got = check("small", code, &["t.vet"]);
    assert!(got.0.contains("args = list [\"-f\"]\n") && got.0.contains("input = \"\\t\"\n"), "{}", got.0);
}

#[test]
fn examples_of_main_run() {
    let right = "fn main(read args: List<Text>, read input: Text) -> Int\n  effects Console\n  example main(list [\"-l\"], \"a\\n\") == 1\n{\n  print(input);\n  return len(args) % 256;\n}\n";
    let got = check("example", right, &["t.vet", "--examples-only"]);
    assert_eq!(got, ("checked 1 function with 1 example and no generated inputs: no problems\n".to_string(), String::new(), 0));
    let got = check("example-wrong", &right.replace("== 1", "== 2"), &["t.vet", "--examples-only"]);
    assert!(got.0.starts_with("error R014"), "{}", got.0);
    let got = check("example-code", &right.replace("% 256", "+ 255"), &["t.vet", "--examples-only"]);
    assert!(got.0.starts_with("error R015"), "{}", got.0);
}

// ---------------------------------------------------------------- the tool `wc`

/// The Vet program prints the same numbers as the `wc` of the system. `LC_ALL=C`, because
/// with another setting `wc` also takes some characters above ASCII as spaces.
#[test]
fn wc_counts_like_the_real_one() {
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/programs/tools/wc.vet");
    let code = std::fs::read_to_string(file).expect("readable");
    let got = check("wc-check", &code, &["t.vet"]);
    assert!(got.0.ends_with(": no problems\n") && got.2 == 0, "{}", got.0);
    let program = build("wc", &code, "");
    let long = "word é 語 😀\t\n".repeat(20_000);
    let inputs = [
        "", "\n", "\n\n\n", " ", "one", "one\n", "one two", "one  two   three\n", " start and end \n", "a\tb\t\tc\n", "\t\n \t", "a\x0bb\x0cc\rd\r\n", "é", "ü é\n", "語 文字\n", "😀😀 😀\n",
        "é\u{a0}ü\u{3000}語\u{85}x\n", "a\0b \0\n", &long,
    ];
    let options: [&[&str]; 8] = [&[], &["-l"], &["-w"], &["-c"], &["-c", "-l"], &["-w", "-l"], &["-l", "-w", "-c"], &["-w", "-w"]];
    for input in inputs {
        for args in options {
            let ours = ends(&program, args, input.as_bytes());
            let real = end(&feed(Command::new("wc").args(args).env("LC_ALL", "C"), input.as_bytes()));
            let start: String = input.chars().take(40).collect();
            if cfg!(target_os = "macos") {
                assert_eq!(ours, real, "{args:?} {start:?}");
            } else {
                // The GNU `wc` makes the columns as wide as the numbers need.
                let numbers = |e: &End| e.0.split_whitespace().map(str::to_string).collect::<Vec<_>>();
                assert_eq!((numbers(&ours), ours.2), (numbers(&real), real.2), "{args:?} {start:?}");
            }
        }
    }
    let got = ends(&program, &["-l", "report.txt"], b"");
    assert_eq!(got, ("wc: unknown argument report.txt\nusage: wc [-l] [-w] [-c] < FILE\n".to_string(), String::new(), 1));
}
