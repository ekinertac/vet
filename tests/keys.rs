// Tests for `wait_byte`, the function that waits for a key: its compile errors, what it does
// with a pipe in both engines, the time, the terminal at each way out of a program, and how
// `vet check` gives keys to a function, makes them few, shows them and remembers the result.
//
// Related: `src/keys.rs`, the part "keys and the terminal" of `runtime/vet_rt.h`, and
// `tests/blocks.rs` for a whole game.
// Depends on: `tests/common/mod.rs`, the `vet` binary, Clang, and `tests/data/terminal.py` for a
// pseudo terminal. Without `python3` those tests are skipped with a reason.
//
// - A pipe has real time and the interpreter has the times of its list. So the two are compared
//   only where the time changes nothing.

mod common;

use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

use common::*;
use vet::inputs::{decode, encode};
use vet::keys::{at_once, timed};
use vet::lexer::Source;
use vet::parser::parse;
use vet::report::Report;
use vet::types::check_types;
use vet::value::{Items, Value, NOWHERE};

// ---------------------------------------------------------------- compile errors

fn errors(code: &str) -> Vec<Report> {
    let src = Source::new("t.vet", code);
    let ast = parse(&src).unwrap_or_else(|r| panic!("does not parse: {r:?}\n{code}"));
    check_types(&ast).err().unwrap_or_default()
}

/// The code has one error: its code, and texts of its message and its fix.
fn refused(code: &str, wanted: &str, texts: &[&str]) {
    let found = errors(code);
    assert_eq!(found.iter().map(|r| r.code).collect::<Vec<_>>(), [wanted], "{code}\n{found:#?}");
    let all = format!("{} | {}", found[0].message, found[0].fix.as_deref().unwrap_or(""));
    for text in texts {
        assert!(all.contains(text), "{text} is not in {all}");
    }
}

/// A function with the effect, whose body has a `var left`.
fn waits(call: &str) -> String {
    format!("fn f()\n  effects Console\n{{\n  var left = 5;\n  {call}\n}}\n")
}

#[test]
fn a_call_has_the_type_of_an_option() {
    assert!(errors(&waits("match wait_byte(edit left) {\n    Option.Some { value } => {\n      print(value + left);\n    }\n    Option.None => {}\n  }")).is_empty());
    assert!(errors("struct S {\n  times: [Int; 2],\n}\n\nfn f(edit s: S) -> Option<Int>\n  effects Console\n{\n  return wait_byte(edit s.times[1]);\n}\n").is_empty());
    refused(&waits("print(wait_byte(edit left));"), "C003", &["not `Option<Int>`"]);
}

#[test]
fn a_wrong_call_has_a_fix() {
    refused(&waits("let b = wait_byte(left);"), "C021", &["write `edit left`"]);
    refused(&waits("let b = wait_byte();"), "C003", &["takes 1 argument, found 0", "write `wait_byte(edit left)`"]);
    refused(&waits("let b = wait_byte(edit left, 1);"), "C003", &["found 2"]);
    refused("fn f(left: Int)\n  effects Console\n{\n  let b = wait_byte(edit left);\n}\n", "C009", &["left"]);
    refused("fn f()\n  effects Console\n{\n  var left = 1.5;\n  let b = wait_byte(edit left);\n}\n", "C003", &["`Int`", "`Float`"]);
    refused("fn wait_byte() {\n}\n", "C010", &["wait_byte"]);
}

#[test]
fn it_has_the_effect_and_stays_out_of_contracts() {
    refused("fn f() {\n  var left = 5;\n  let b = wait_byte(edit left);\n}\n", "C007", &["`wait_byte` has the effect `Console`", "add `effects Console` to the signature of `f`"]);
    refused("fn f(edit n: Int)\n  ensures wait_byte(edit n) == Option.None\n{\n  n = 1;\n}\n", "C012", &["a contract cannot change a value"]);
    refused("fn f(n: Int)\n  ensures wait_byte(n) == Option.None\n{\n}\n", "C021", &["edit"]);
}

/// Both would read the same bytes.
#[test]
fn main_has_an_input_or_waits() {
    let wait = "fn key() -> Option<Int>\n  effects Console\n{\n  var left = 5;\n  return wait_byte(edit left);\n}\n\n";
    let main = |params: &str, body: &str| format!("{wait}fn main({params})\n  effects Console\n{{\n{body}}}\n");
    let fix = ["`main` cannot have the parameter `input`", "remove `read input: Text` from `main`"];
    refused(&main("read input: Text", "  var left = 5;\n  let b = wait_byte(edit left);\n  print(input);\n"), "C015", &fix);
    refused(&main("read args: List<Text>, read input: Text", "  let b = key();\n  print(input);\n"), "C015", &fix);
    // Also through more than one function, and wherever they stand.
    let far = "fn far() -> Option<Int>\n  effects Console\n{\n  return near();\n}\n\nfn near() -> Option<Int>\n  effects Console\n{\n  return key();\n}\n\n".to_string();
    refused(&(far + &main("read input: Text", "  let b = far();\n  print(input);\n")), "C015", &fix);
    assert!(errors(&main("read input: Text", "  print(input);\n")).is_empty(), "`main` does not reach it");
    assert!(errors(&main("read args: List<Text>", "  let b = key();\n")).is_empty());
}

/// Each fix leads to the next state of the program, and never back.
#[test]
fn the_fixes_for_the_input_lead_to_a_program() {
    let code = |params: &str, more: &str, value: &str| format!("fn main({params})\n  effects Console\n{{\n  var left = 5;\n{more}  print({value});\n}}\n");
    let take = "  var all = list<Int> [];\n  match wait_byte(edit left) {\n    Option.Some { value } => {\n      push(edit all, value);\n    }\n    Option.None => {}\n  }\n";
    refused(&code("read input: Text", take, "len(input)"), "C015", &["remove `read input: Text` from `main`", "where `input` was used, use the bytes from `wait_byte`", "`push(edit all, value)`"]);
    for name in ["input", "stdin"] {
        let found = errors(&code("", take, &format!("len({name})")));
        let fix = found[0].fix.as_deref().expect("a fix");
        assert!(found[0].code == "C002" && !fix.contains("read input: Text") && fix.contains("use the bytes from `wait_byte`"), "{found:?}");
        // Without `wait_byte`, the parameter is right.
        let found = errors(&code("", "  print(left);\n  left = 1;\n", &format!("len({name})")));
        assert!(found[0].fix.as_deref().expect("a fix").contains("read input: Text"), "{found:?}");
    }
    // A name of Rust, which the parser refuses before it knows any call.
    let found = parse(&Source::new("t.vet", &code("", take, "std::io::stdin()"))).err().expect("it is refused");
    assert!(!format!("{found:?}").contains("read input: Text"), "{found:?}");
    assert!(errors(&code("", take, "len(all)")).is_empty());
}

// ---------------------------------------------------------------- a pipe

/// Reads to the end, each time with 1000 ms. Prints each byte and what is left: an early end
/// leaves all of it.
const READ: &str = "fn main()\n  effects Console\n{\n  while true {\n    var left = 1000;\n    write(\"> \");\n    match wait_byte(edit left) {\n      Option.Some { value } => {\n        print(value);\n      }\n      Option.None => {\n        if left > 0 {\n          print(\"end\");\n          break;\n        }\n        print(\"late\");\n      }\n    }\n  }\n}\n";

/// A folder with the source `t.vet` and the program `t`.
struct Built {
    dir: PathBuf,
}

impl Built {
    fn new(name: &str, code: &str) -> Built {
        let program = build(name, code, "");
        Built { dir: program.parent().expect("a folder").to_path_buf() }
    }

    /// Each way to run the program: in memory, as a program of its own, and built.
    fn commands(&self) -> [Command; 3] {
        let [quick, release] = BUILDS.map(|args| vet_command(&self.dir, args));
        let mut built = Command::new(self.dir.join("t"));
        built.current_dir(&self.dir);
        [quick, release, built]
    }

    /// Each way, and the interpreter with bytes that come at once, give the same.
    fn same(&self, input: &[u8]) -> End {
        let want = interpreted(&self.dir, "t.vet", vec![at_once(input)]).expect("it finishes");
        for mut command in self.commands() {
            assert_eq!(end(&feed(&mut command, input)), want, "{command:?}");
        }
        want
    }
}

#[test]
fn a_pipe_gives_each_byte_and_then_the_end() {
    let read = Built::new("pipe", READ);
    assert_eq!(read.same(b"a\n\x1b").0, "> 97\n> 10\n> 27\n> end\n");
    assert_eq!(read.same(b"").0, "> end\n");
    let all: Vec<u8> = (0..=255).collect();
    assert_eq!(read.same(&all).0.lines().count(), 257);
    // A file, and an input that is closed.
    let program = read.dir.join("t");
    std::fs::write(read.dir.join("keys"), "xy").expect("writable");
    assert_eq!(sh(&program, "./t < keys"), ("> 120\n> 121\n> end\n".to_string(), String::new(), 0));
    assert_eq!(sh(&program, "./t <&-"), ("> end\n".to_string(), String::new(), 0));
}

/// With `left == 0` it only looks. The end is still clear, because `left` is then 1.
#[test]
fn no_time_left_still_finds_the_end() {
    let look = "fn main()\n  effects Console\n{\n  var times = [0, 0];\n  for i in 0..1000000 {\n    match wait_byte(edit times[1]) {\n      Option.Some { value } => {\n        print(value);\n      }\n      Option.None => {\n        if times[1] > 0 {\n          break;\n        }\n      }\n    }\n  }\n  print(times[1]);\n}\n";
    assert_eq!(Built::new("look", look).same(b"ab").0, "97\n98\n1\n");
}

#[test]
fn a_negative_time_is_r017() {
    let code = "struct Clock {\n  left: Int,\n}\n\nfn main()\n  effects Console\n{\n  var c = Clock { left: 5 };\n  c.left = c.left - 8;\n  print(\"before\");\n  let b = wait_byte(edit c.left);\n}\n";
    let (out, err, exit) = Built::new("negative", code).same(b"a");
    assert_eq!((&out[..], exit), ("before\n", 101));
    assert_eq!(err, "error R017: `wait_byte` cannot wait -3 milliseconds\n  at        t.main, line 11: wait_byte(edit c.left)\n  value     c.left = -3\n  blame     main\n");
}

/// A byte comes 300 ms after the first wait of 100 ms. The output stands there before the wait.
#[test]
fn the_time_passes_and_comes_back() {
    let code = "fn wait(time: Int)\n  effects Console\n{\n  var left = time;\n  let byte = wait_byte(edit left);\n  write(byte == Option.None);\n  write(\" \");\n  print(time - left);\n}\n\nfn main()\n  effects Console\n{\n  wait(100);\n  wait(10000);\n  wait(10000);\n}\n";
    let want = |out: &str, real: bool| {
        let times: Vec<(bool, i64)> = out.lines().map(|l| l.split_once(' ').expect("two words")).map(|(a, b)| (a == "true", b.parse().expect("a number"))).collect();
        assert_eq!((times.len(), times[0]), (3, (true, 100)), "{out}");
        // The second wait ends with the byte, and the third with the end a short time later.
        let most = if real { 5000 } else { 300 };
        assert!(!times[1].0 && (200..=most).contains(&times[1].1), "{out}");
        assert!(times[2].0 && times[2].1 < 5000, "{out}");
    };
    let built = Built::new("time", code);
    let timed = interpreted(&built.dir, "t.vet", vec![timed(&[(350, "x")])]).expect("it finishes");
    want(&timed.0, false);
    for mut command in built.commands() {
        // The input stays open, and the pipe is made before the program starts.
        let mut child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("it starts");
        let (mut keys, mut out) = (child.stdin.take().expect("a pipe"), child.stdout.take().expect("a pipe"));
        let mut first = [0; 1];
        // Each call writes out what waits, so this line is here long before the program ends.
        out.read_exact(&mut first).expect("the first line");
        std::thread::sleep(Duration::from_millis(300));
        keys.write_all(b"x").expect("it reads");
        drop(keys);
        let mut rest = String::new();
        out.read_to_string(&mut rest).expect("UTF-8");
        assert!(child.wait().expect("it ends").success());
        want(&(text(&first) + &rest), true);
    }
}

/// Each look at this clock is 0.4 ms later than the one before, so each call needs 0.8 ms. Ten
/// calls need 8 ms, and not 0.
#[test]
fn many_fast_keys_do_not_slow_the_clock() {
    let dir = folder("clock-header");
    let header = dir.join("fake.h");
    std::fs::write(&header, "#include <time.h>\nstatic int fake_clock(clockid_t id, struct timespec *now) {\n  static long calls;\n  now->tv_sec = 5 + 0 * id;\n  now->tv_nsec = 400000 * ++calls;\n  return 0;\n}\n#define clock_gettime fake_clock\n").expect("writable");
    let code = "fn main()\n  effects Console\n{\n  var left = 1000;\n  for i in 0..10 {\n    let byte = wait_byte(edit left);\n  }\n  print(left);\n}\n";
    let program = build("clock", code, &format!("-include {}", header.display()));
    assert_eq!(ends(&program, &[], b"0123456789").0, "992\n");
    // Each call needs 3 ms here, and the first five have only 1 ms to give. The sixth pays the
    // other 10 and its own 3.
    let slow = std::fs::read_to_string(&header).expect("readable").replace("400000", "1500000");
    std::fs::write(&header, slow).expect("writable");
    let code = "fn main()\n  effects Console\n{\n  for i in 0..5 {\n    var short = 1;\n    let byte = wait_byte(edit short);\n  }\n  var left = 1000;\n  let byte = wait_byte(edit left);\n  print(left);\n}\n";
    let program = build("slow-clock", code, &format!("-include {}", header.display()));
    assert_eq!(ends(&program, &[], b"0123456789").0, "987\n");
    // But a computer that slept for ten seconds does not make the next waits empty.
    let slept = std::fs::read_to_string(&header).expect("readable").replace("1500000 * ++calls", "0; now->tv_sec += 10 * ++calls");
    std::fs::write(&header, slept).expect("writable");
    let code = "fn main()\n  effects Console\n{\n  var short = 1;\n  let byte = wait_byte(edit short);\n  var left = 30000;\n  let next = wait_byte(edit left);\n  print(left);\n}\n";
    let program = build("slept", code, &format!("-include {}", header.display()));
    assert_eq!(ends(&program, &[], b"0123456789").0, "10000\n");
}

/// What a real input does only sometimes. None of it is the end.
#[test]
fn a_disturbed_wait_goes_on() {
    let dir = folder("disturbed-header");
    let header = dir.join("fake.h");
    let fake = |name: &str, params: &str, args: &str, errors: &str| format!("static ssize_t fake_{name}({params}) {{\n  static int calls;\n  static const int errors[] = {{{errors}, 0}};\n  errno = errors[calls++ % (int)(sizeof errors / sizeof *errors)];\n  return errno != 0 ? -1 : {name}({args});\n}}\n#define {name} fake_{name}\n");
    let text = ["#include <errno.h>\n#include <sys/select.h>\n#include <unistd.h>\n", &fake("read", "int fd, void *to, size_t size", "fd, to, size", "EINTR, EAGAIN"), &fake("select", "int n, fd_set *a, fd_set *b, fd_set *c, struct timeval *t", "n, a, b, c, t", "EINTR")].concat();
    std::fs::write(&header, text).expect("writable");
    let program = build("disturbed", READ, &format!("-include {}", header.display()));
    assert_eq!(ends(&program, &[], b"ab").0, "> 97\n> 98\n> end\n");
}

/// The system refuses a time of several years.
#[test]
fn the_longest_time_is_no_error() {
    let built = Built::new("longest", &READ.replace("1000", "9223372036854775807"));
    assert_eq!(sh(&built.dir.join("t"), "(sleep 0.2; printf a) | ./t").0, "> 97\n> end\n");
}

// ---------------------------------------------------------------- a terminal

/// Waits for keys and ends in the way that the key names.
const WAYS: &str = "error Stop {\n  Now,\n}\n\nfn act(key: Int) -> Int\n  errors Stop\n{\n  if key == 'b' {\n    return 1 / (key - 'b');\n  }\n  if key == 'e' {\n    fail Stop.Now;\n  }\n  return key;\n}\n\nfn main() -> Int\n  effects Console\n{\n  print(\"ready\");\n  while true {\n    var left = 20000;\n    match wait_byte(edit left) {\n      Option.Some { value } => {\n        if value == 'q' {\n          break;\n        }\n        if value == 'c' {\n          return 3;\n        }\n        let got = act(value) catch { Stop.Now => 0 };\n        if got == 0 {\n          print_error(\"stopped\");\n          return 1;\n        }\n        write(\"<\");\n        write(got);\n        print(\">\");\n      }\n      Option.None => {\n        break;\n      }\n    }\n  }\n  return 0;\n}\n";

/// What `vet_restore` writes.
const CLEAN: &str = "\x1b[?2026l\x1b[0m\x1b[?2004l\x1b[?25h\x1b7\x1b[?1049l";

#[test]
fn each_way_out_gives_the_terminal_back() {
    let built = Built::new("ways", WAYS);
    // The steps after the first key, the exit code, and what is the last output.
    // ABRT works too, but macOS would write a report about a crash for each test run.
    let ways: [(&[&str], i32, &str); 12] = [
        (&["signal:SIGUSR1"], -30, ""),
        (&["signal:SIGALRM"], -14, ""),
        (&["signal:SIGXCPU"], -24, ""),
        (&["send:q"], 0, ""),
        (&["send:c"], 3, ""),
        (&["send:e"], 1, ""),
        (&["send:b"], 101, "error R002: division by zero: 1 / (key - 'b')\r\n"),
        (&["send:\x03"], -2, ""),
        (&["send:\x1c"], -3, ""),
        (&["signal:SIGTERM"], -15, ""),
        (&["signal:SIGHUP"], -1, ""),
        (&["signal:SIGINT"], -2, ""),
    ];
    for (steps, code, last) in ways {
        for mut command in built.commands() {
            let steps = [&["want:ready", "keys", "send:x\x1a\x13\n", "want:<120>\r\n<26>\r\n<19>\r\n<10>"], steps].concat();
            let Some(played) = play(&steps, &mut command) else { return };
            assert!(played.is_same && played.code == code, "{steps:?} {command:?} {played:?}");
            let (before, after) = played.output.split_once(CLEAN).unwrap_or_else(|| panic!("{steps:?} {played:?}"));
            assert!(after.starts_with(last) && !before.contains("error R") && !after.contains(CLEAN), "{steps:?} {played:?}");
            // No key has an echo.
            assert!(before.starts_with("ready\r\n<120>"), "{played:?}");
        }
    }
}

/// A signal that is off stays off, and a program that never waits leaves the terminal alone.
#[test]
fn nothing_else_changes() {
    let built = Built::new("off", WAYS);
    let Some(played) = play(&["want:ready", "send:x", "want:<120>", "signal:SIGHUP", "sleep:50", "send:xq"], Command::new("sh").current_dir(&built.dir).args(["-c", "trap '' HUP; exec ./t"])) else { return };
    assert!(played.is_same && played.code == 0 && played.output.matches("<120>").count() == 2, "{played:?}");
    // The output is a file: the terminal gets only its settings back.
    let played = play(&["sleep:200", "keys", "send:xq"], Command::new("sh").current_dir(&built.dir).args(["-c", "exec ./t > out"])).expect("as before");
    assert!(played.is_same && played.code == 0 && played.output.is_empty(), "{played:?}");
    assert_eq!(std::fs::read_to_string(built.dir.join("out")).expect("the output"), "ready\n<120>\n");
    let quiet = Built::new("quiet", "fn main()\n  effects Console\n{\n  print(1);\n}\n");
    assert_eq!(play(&[], &mut Command::new(quiet.dir.join("t"))).expect("as before").output, "1\r\n");
}

/// The program stands in a `write`, and no space for the text that cleans up comes.
#[test]
fn a_signal_ends_a_program_that_nobody_reads() {
    let built = Built::new("deaf", "fn main()\n  effects Console\n{\n  var left = 0;\n  let byte = wait_byte(edit left);\n  while true {\n    print(\"a line that nobody reads, again and again\");\n  }\n}\n");
    for (name, number) in [("SIGINT", 2), ("SIGTERM", 15), ("SIGHUP", 1)] {
        for mut command in built.commands() {
            let Some(played) = play(&["keys", "deaf:300", &format!("signal:{name}"), "end:2000"], &mut command) else { return };
            assert!(played.is_same && played.code == -number, "{name} {command:?} {} {}", played.is_same, played.code);
            // A terminal that is only slow also has no space at that moment, and it must get this.
            assert!(played.output.ends_with(CLEAN), "{name} {command:?} {:?}", played.output);
        }
    }
}

/// A TERM comes while the normal end gives the terminal back. Its handler must do it then.
#[test]
fn a_signal_during_the_end_gives_the_terminal_back() {
    let dir = folder("late-header");
    let header = dir.join("fake.h");
    std::fs::write(&header, "#include <signal.h>\n#include <termios.h>\nstatic int fake_tcsetattr(int fd, int when, const struct termios *to) {\n  static int calls;\n  if (++calls == 2) raise(SIGTERM);\n  return tcsetattr(fd, when, to);\n}\n#define tcsetattr fake_tcsetattr\n").expect("writable");
    let program = build("late", WAYS, &format!("-include {}", header.display()));
    let Some(played) = play(&["want:ready", "keys", "send:q"], &mut Command::new(program)) else { return };
    assert!(played.is_same && played.code == -15, "{played:?}");
}

/// It sleeps for a second, and a program that runs for a second would use 1000 ms.
#[test]
fn waiting_uses_no_processor() {
    let built = Built::new("idle", WAYS);
    for mut command in built.commands() {
        let run = |sleep: &str, command: &mut Command| play(&["want:ready", sleep, "send:q"], command).map(|p| p.processor);
        // The first run also builds the program.
        run("sleep:0", &mut command);
        let (Some(short), Some(long)) = (run("sleep:0", &mut command), run("sleep:1000", &mut command)) else { return };
        assert!(long - short < 100.0, "{command:?}: {long} and {short} ms");
    }
}

// ---------------------------------------------------------------- the check

/// The output of `vet` with these arguments, in a folder with the source.
fn ran(dir: &Path, args: &[&str]) -> (String, i32) {
    let (out, err, code) = end(&vet(dir, args));
    assert_eq!(err, "", "{args:?}");
    (out, code)
}

/// The line of a report that starts with this word, without the word.
fn line<'a>(out: &'a str, word: &str) -> &'a str {
    out.lines().find_map(|l| l.strip_prefix("  ")?.strip_prefix(word)).unwrap_or_else(|| panic!("no {word} in:\n{out}")).trim()
}

/// The bug needs the key `z` right after an `A`. An arrow up ends with one.
#[test]
fn the_check_finds_a_key_and_plays_it_again() {
    let code = "fn play(width: Int) -> Int\n  effects Console\n  requires width > 0\n{\n  var x = 0;\n  var last = 0;\n  while true {\n    var left = 50;\n    match wait_byte(edit left) {\n      Option.Some { value } => {\n        if value == 'z' && last == 'A' {\n          x = 1 / (width - width);\n        }\n        last = value;\n      }\n      Option.None => {\n        if left > 0 {\n          break;\n        }\n      }\n    }\n  }\n  return x;\n}\n";
    let dir = folder("planted");
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let (out, exit) = ran(&dir, &["check", "t.vet"]);
    assert!(exit == 1 && out.contains("error R002") && out.contains("  value     wait_byte = 'A' 'z' end\n"), "{out}");
    let replay: Vec<&str> = line(&out, "replay").split(' ').skip(1).collect();
    let (again, exit) = ran(&dir, &replay);
    assert!(exit == 1 && again.contains("error R002") && again.contains("wait_byte = 'A' 'z' end"), "{again}");
    // A correct loop finishes with each list, so there is no note.
    std::fs::write(dir.join("t.vet"), code.replace("width - width", "width")).expect("writable");
    assert_eq!(ran(&dir, &["check", "t.vet"]), ("checked 1 function with 250 inputs: no problems\n".to_string(), 0));
    // A loop that never looks for the end does not.
    std::fs::write(dir.join("t.vet"), code.replace("width - width", "width").replace("left > 0", "left < 0")).expect("writable");
    let (out, _) = ran(&dir, &["check", "t.vet"]);
    assert!(out.contains("N001") && out.contains("wait_byte = ") && out.contains("end\n"), "{out}");
    let fix = "the input has ended, and the program still waits: stop when `left > 0` after `Option.None`";
    assert_eq!(line(&out, "fix"), fix);
    // A loop that does not wait at all has another reason.
    std::fs::write(dir.join("t.vet"), "fn f(n: Int) -> Int\n  effects Console\n{\n  var left = n % 50 + 50;\n  let b = wait_byte(edit left);\n  while left > -1 {\n    left = 1;\n  }\n  return left;\n}\n").expect("writable");
    let (out, _) = ran(&dir, &["check", "t.vet"]);
    assert!(out.contains("N001") && !out.contains("  fix"), "{out}");
}

/// Without a parameter, all runs were the same before, so there was only one.
#[test]
fn a_function_without_parameters_gets_many_lists() {
    let dir = folder("no-params");
    let code = "fn key() -> Int\n  effects Console\n{\n  var left = 50;\n  match wait_byte(edit left) {\n    Option.Some { value } => {\n      return value;\n    }\n    Option.None => {\n      return 1;\n    }\n  }\n}\n\nfn main()\n  effects Console\n{\n  print(8 / (key() - 'k'));\n}\n";
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let (out, exit) = ran(&dir, &["check", "t.vet"]);
    assert!(exit == 1 && out.contains("error R002") && out.contains("wait_byte = 'k' end\n"), "{out}");
}

#[test]
fn a_negative_time_gets_a_fix() {
    let dir = folder("fix");
    let code = "fn key(time: Int) -> Option<Int>\n  effects Console\n{\n  var left = time;\n  return wait_byte(edit left);\n}\n\nfn same(edit left: Int) -> Option<Int>\n  effects Console\n{\n  return wait_byte(edit left);\n}\n";
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let (out, exit) = ran(&dir, &["check", "t.vet"]);
    assert!(exit == 1 && out.matches("error R017").count() == 2, "{out}");
    assert_eq!(ran(&dir, &["check", "t.vet"]), (out.clone(), exit), "the remembered report is the same");
    assert!(out.contains("fix       check `left >= 0` before this call\n") && out.contains("fix       add `requires left >= 0` to `same`, or check `left >= 0` before this call\n"), "{out}");
    let fixed = code.replace("  return wait_byte(edit left);\n}\n\nfn same", "  if left < 0 {\n    return Option.None;\n  }\n  return wait_byte(edit left);\n}\n\nfn same").replace("fn same(edit left: Int) -> Option<Int>\n  effects Console\n", "fn same(edit left: Int) -> Option<Int>\n  effects Console\n  requires left >= 0\n");
    std::fs::write(dir.join("t.vet"), fixed).expect("writable");
    assert_eq!(ran(&dir, &["check", "t.vet"]), ("checked 2 functions with 500 inputs: no problems\n".to_string(), 0));
}

/// A token from another program, or one that somebody changed, is refused.
#[test]
fn a_token_with_wrong_keys_is_refused() {
    let p = |code: &str| check_types(&parse(&Source::new("t.vet", code)).expect("it parses")).unwrap_or_else(|r| panic!("{r:#?}"));
    let waiting = p("fn f(n: Int)\n  effects Console\n{\n  var left = 5;\n  let b = wait_byte(edit left);\n}\n");
    let other = p("fn f(n: Int)\n  effects Console\n{\n  var left = 5;\n  print(left);\n}\n");
    assert!(waiting.funcs[0].waits && !other.funcs[0].waits);
    let right = vec![Value::Int(7, NOWHERE), timed(&[(5, "a")])];
    let token = encode(&waiting, 0, &right);
    assert_eq!(format!("{:?}", decode(&waiting, 0, &token)), format!("{:?}", Ok::<_, String>(right.clone())));
    // The reason helps only if it says that the function changed.
    for (p, token) in [(&other, &token), (&waiting, &encode(&other, 0, &right[..1]))] {
        let why = decode(p, 0, token).unwrap_err();
        assert!(why.contains("changed after this token was made"), "{why}");
    }
    let ints = |ints: &[i64]| Value::List(Items::new(ints.iter().map(|n| Value::Int(*n, NOWHERE)).collect()), NOWHERE);
    for wrong in [&[5][..], &[-1, 97], &[0, 256], &[0, -1]] {
        let token = encode(&waiting, 0, &[right[0].clone(), ints(wrong)]);
        assert_eq!(decode(&waiting, 0, &token).unwrap_err(), "it holds keys that no terminal sends", "{wrong:?}");
    }
}

/// The body of `caller` stays the same, but what it gets changes when `helper` starts to wait,
/// waits for another key, or stops.
#[test]
fn a_remembered_result_changes_with_the_keys() {
    let dir = folder("remembered");
    let code = |body: &str| format!("fn helper() -> Int\n  effects Console\n{{\n  var left = 50;\n  {body}\n}}\n\nfn caller() -> Int\n  effects Console\n{{\n  return 8 / (helper() - 1000);\n}}\n");
    let waits = |key: char| code(&format!("match wait_byte(edit left) {{\n    Option.Some {{ value }} => {{\n      if value == '{key}' {{\n        return 1000;\n      }}\n    }}\n    Option.None => {{}}\n  }}\n  return left;"));
    let quiet = code("print(left);\n  left = 2;\n  return left;");
    for (i, (text, wanted)) in [(&quiet, None), (&waits('~'), Some("'~'")), (&waits('~'), Some("'~'")), (&waits('#'), Some("'#'")), (&quiet, None)].into_iter().enumerate() {
        std::fs::write(dir.join("t.vet"), text).expect("writable");
        let (out, exit) = ran(&dir, &["check", "t.vet"]);
        let found = (out.contains("no problems"), exit);
        assert_eq!(found, (wanted.is_none(), i32::from(wanted.is_some())), "{out}");
        if let Some(key) = wanted {
            assert!(out.contains(&format!("wait_byte = {key} end\n")), "{out}");
        }
        // The same without anything that is remembered.
        let fresh = vet_command(&dir, &["check", "t.vet"]).env("VET_CACHE", dir.join(format!("empty-{i}"))).output().expect("vet runs");
        assert_eq!(end(&fresh), (out, String::new(), exit));
    }
}
