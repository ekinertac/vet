// Tests for `write` and `print_error`: the text of each type in both engines, the effect, the
// order of both outputs, when the text appears, outputs that are closed or full, and the
// fixes for the output functions of other languages.
//
// `tests/main_input.rs` has the cases of a lost standard output for `print`, and
// `tests/native.rs` the ones of `print` alone.
// Depends on: `tests/common/mod.rs`, the `vet` binary, Clang and `sh`.
//
// - `fake_write` puts a function in the place of `write` and `isatty` of the system. It shows
//   each call, so a test sees what a terminal gets and when, without a terminal.
// - `applied` puts the text of a fix into the program exactly as an agent does it.

mod common;

use std::path::PathBuf;

use common::*;
use vet::lexer::Source;
use vet::parser::parse;
use vet::report::Report;
use vet::types::check_types;

fn strings(end: &End) -> (&str, &str, i32) {
    (&end.0, &end.1, end.2)
}

// ---------------------------------------------------------------- values

#[test]
fn each_type_has_the_text_of_print() {
    let values = [
        "-7", "'a'", "9223372036854775807 - 1", "1.0", "1.0 / 3.0", "1.0 / 0.0", "10000000000000000000.0", "true", "len(t) == 1", "\"\"", "\"a\\\"b\\\\ %d ??/ é\\n\"", "t", "t[1..3]", "\"part\"[0..2]", "copy(t)",
        "to_text(12)", "joined(t)", "user.name", "names[1]",
    ];
    let head = "struct User {\n  name: Text,\n}\n\nfn joined(read a: Text) -> Text {\n  var all = copy(a);\n  append(edit all, a);\n  return all;\n}\n\n";
    let start = "  let t = \"xéy\";\n  let user = User { name: to_text(5) };\n  let names = list [\"a\", joined(\"b\")];\n";
    let end = "  for c in t {\n    FUNCTION(c);\n  }\n";
    let all = |function: &str| {
        let calls: String = values.iter().map(|v| format!("  {function}({v});\n")).collect();
        format!("{head}{}", main_with(&format!("{start}{calls}{}", end.replace("FUNCTION", function))))
    };
    let (printed, nothing) = assert_same("print-all", &all("print"));
    assert_eq!(nothing, "");
    assert!(printed.starts_with("-7\n97\n9223372036854775806\n1.0\n") && printed.ends_with("120\n233\n121\n"), "{printed}");
    assert_eq!(assert_same("error-all", &all("print_error")), (String::new(), printed.clone()));
    // Without the line ends that `print` adds. One is in a text.
    let bare = |t: &str| t.replace('\n', "");
    let (written, nothing) = assert_same("write-all", &all("write"));
    assert_eq!((bare(&written), nothing.as_str()), (bare(&printed), ""));
    assert_eq!(written.matches('\n').count(), 1);
}

/// Longer than each buffer of the runtime.
#[test]
fn long_texts_arrive_completely() {
    let body = "  var t = \"\";\n  for i in 0..30000 {\n    append(edit t, to_text(i));\n  }\n  write(t);\n  print_error(t);\n  write(t[5..len(t)]);\n  print_error(t[5..len(t)]);";
    let (out, err) = assert_same("long", &main_with(body));
    assert!(out.len() > 200_000);
    assert_eq!(err.len(), out.len() + 2);
    assert_eq!(err.replace('\n', ""), out);
}

/// An argument that ends with an error is freed, and nothing is printed.
#[test]
fn an_argument_that_fails_prints_nothing() {
    let code = "error E {\n  A,\n}\n\nfn text(n: Int) -> Text\n  errors E\n{\n  if n > 1 {\n    fail E.A;\n  }\n  return to_text(n);\n}\n\nfn show(n: Int)\n  effects Console\n  errors E\n{\n  write(text(n)?);\n  print_error(text(n + 1)?);\n}\n\n";
    let body = "  show(0) catch {\n    E.A => print(\"no\"),\n  };\n  show(1) catch {\n    E.A => print_error(\"failed\"),\n  };\n  show(2) catch {\n    E.A => write(\"last\"),\n  };";
    assert_eq!(assert_same("fails", &format!("{code}{}", main_with(body))), ("01last".to_string(), "1\nfailed\n".to_string()));
}

// ---------------------------------------------------------------- the rules of `print`

fn reports(code: &str) -> Vec<Report> {
    let ast = parse(&Source::new("t.vet", code)).unwrap_or_else(|r| panic!("does not parse: {r:?}\n{code}"));
    check_types(&ast).err().unwrap_or_default()
}

fn one(code: &str) -> Report {
    let mut all = reports(code);
    assert_eq!(all.len(), 1, "{all:#?}\n{code}");
    all.remove(0)
}

#[test]
fn both_need_the_effect() {
    for name in ["write", "print_error"] {
        let without = one(&format!("fn f() {{\n  {name}(1);\n}}\n"));
        assert_eq!((without.code, without.message.as_str()), ("C007", format!("`{name}` has the effect `Console`, but `f` does not declare it").as_str()));
        assert!(reports(&format!("fn f()\n  effects Console\n{{\n  {name}(1);\n}}\n")).is_empty());
        let far = one(&format!("fn g()\n  effects Console\n{{\n  {name}(1);\n}}\n\nfn f() {{\n  g();\n}}\n"));
        assert_eq!(far.code, "C007");
        let contract = one(&format!("fn f(n: Int)\n  requires {name}(n)\n{{\n}}\n"));
        assert_eq!((contract.code, contract.message.as_str()), ("C012", format!("a contract cannot call `{name}`, because it has the effect `Console`").as_str()));
        let value = one(&format!("fn f()\n  effects Console\n{{\n  let a = {name}(1);\n}}\n"));
        assert_eq!((value.code, value.message.as_str()), ("C003", "this gives no value, because the function has no result type"));
        let array = one(&format!("fn f()\n  effects Console\n{{\n  {name}([1, 2]);\n}}\n"));
        assert_eq!(array.message, format!("`{name}` takes an `Int`, a `Float`, a `Bool` or a text, not `[Int; 2]`"));
        let option = one(&format!("fn f(n: Option<Int>)\n  effects Console\n{{\n  {name}(n);\n}}\n"));
        assert!(option.fix.is_some_and(|f| f.starts_with("write `match n {")));
        for taken in [format!("fn {name}() {{\n}}\n"), format!("fn f({name}: Int) {{\n}}\n"), format!("fn f() {{\n  let {name} = 1;\n}}\n")] {
            let r = one(&taken);
            assert_eq!((r.code, r.message.as_str()), ("C010", format!("`{name}` is the name of a built-in function").as_str()));
        }
    }
}

/// `vet check` shows no output, and the text costs steps, so a loop cannot fill the memory.
#[test]
fn check_hides_the_output() {
    let dir = folder("hidden");
    let code = "fn main(read args: List<Text>) -> Int\n  effects Console\n  example main(list []) == 0\n{\n  write(\"hidden\");\n  print_error(\"hidden\");\n  return 0;\n}\n";
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let got = end(&vet(&dir, &["check", "t.vet"]));
    assert!(got.0.ends_with(": no problems\n") && got.1.is_empty() && got.2 == 0, "{got:?}");
    let src = |name: &str| Source::new("t.vet", &main_with(&format!("  let t = \"{}\";\n  while true {{\n    {name}(t);\n    {name}(\"{0}\");\n  }}", "x".repeat(1600))));
    let limits = vet::interp::Limits { steps: 100_000, depth: 10 };
    let mut sizes = vec![];
    for name in ["print", "write", "print_error"] {
        let mut out = String::new();
        let run = vet::interp::call_counted(&program(&src(name)), 0, vec![], &limits, &mut out);
        assert!(matches!(run.outcome, vet::interp::Outcome::NotFinished));
        sizes.push((out.len() + run.errors.len()) / 1600);
    }
    assert!(sizes[0] > 500 && sizes[0] < 1000 && sizes.iter().all(|s| *s == sizes[0]), "{sizes:?}");
}

// ---------------------------------------------------------------- order and time

const MIXED: &str = "  print(\"one\");\n  write(\"two \");\n  print_error(\"three\");\n  write(4);\n  print(\" five\");\n  print_error(6);\n  write(\"seven\");\n  let zero = 0;\n  print(1 / zero);";

/// Both outputs in one file, one pipe or one terminal have the order of the program.
#[test]
fn both_outputs_keep_the_order() {
    let program = build("order", &main_with(MIXED), "");
    let start = "one\ntwo three\n4 five\n6\nsevenerror R002: ";
    for script in ["./t >out 2>&1; cat out", "./t 2>&1 | cat", ": >out; ./t >>out 2>>out; cat out"] {
        let got = sh(&program, script);
        assert!(got.0.starts_with(start) && got.1.is_empty(), "{script}: {got:?}");
    }
    let apart = sh(&program, "exec ./t");
    assert_eq!(apart.0, "one\ntwo 4 five\nseven");
    assert!(apart.1.starts_with("three\n6\nerror R002: ") && apart.2 == 101, "{apart:?}");
}

/// Puts this body in the place of `write`, and says that a terminal is there if
/// `is_terminal`. `calls` starts with 0.
fn fake_write(name: &str, code: &str, body: &str, is_terminal: bool) -> PathBuf {
    let dir = folder(&format!("{name}-header"));
    let header = dir.join("fake.h");
    let fake = format!(
        "#include <errno.h>\n#include <unistd.h>\nstatic ssize_t fake_write(int fd, const void *from, size_t size) {{\n  static int calls;\n  calls++;\n  (void)calls;\n{body}\n}}\n#define write fake_write\n#define isatty(fd) {}\n",
        i32::from(is_terminal)
    );
    std::fs::write(&header, fake).expect("writable");
    build(name, code, &format!("-include {}", header.display()))
}

/// Puts `|` after what each call writes.
const MARKED: &str = "  ssize_t n = write(fd, from, size);\n  if (n > 0) write(fd, \"|\", 1);\n  return n;";

/// The points of a progress line have no line end, and a person must see them.
#[test]
fn a_terminal_gets_each_write_at_once() {
    let code = main_with("  write(\"name? \");\n  write(1);\n  write(true);\n  print_error(\"wrong\");\n  write(\".\");\n  print(2);");
    let program = fake_write("terminal", &code, MARKED, true);
    assert_eq!(sh(&program, "exec ./t 2>&1").0, "name? |1|true|wrong\n|.|2\n|");
    // Without a terminal, the text goes out in blocks, and before `print_error`.
    let program = fake_write("no-terminal", &code, MARKED, false);
    assert_eq!(sh(&program, "exec ./t 2>&1").0, "name? 1true|wrong\n|.2\n|");
}

// ---------------------------------------------------------------- outputs that do not work

const TALKS: &str = "fn main(read args: List<Text>) -> Int\n  effects Console\n{\n  print_error(\"a\");\n  if len(args) > 0 {\n    write(\"b\");\n  }\n  print_error(\"c\");\n  return 3;\n}\n";

#[test]
fn a_lost_error_text_does_not_stop_the_program() {
    let program = build("lost", TALKS, "");
    // The address sanitizer can take the free number 2 for itself.
    let closed = if sanitized() { None } else { Some("2>&-") };
    for to in closed.into_iter().chain(["2</dev/null"]) {
        assert_eq!(strings(&sh(&program, &format!("exec ./t x {to}"))), ("b", "", 3), "{to}");
    }
    // Nobody reads the pipe.
    let gone = "{ sleep 0.3; ./t x 2>&1 >out; echo $? >code; } | true; while ! [ -s code ]; do sleep 0.1; done; cat out code";
    assert_eq!(strings(&sh(&program, gone)), ("b3\n", "", 0));
    // Each error text meets a full disk, a signal, and a slow reader.
    let full = "  if (fd == 2) {\n    errno = calls % 2 == 0 ? ENOSPC : EINTR;\n    return -1;\n  }\n  return write(fd, from, size);";
    assert_eq!(strings(&sh(&fake_write("full", TALKS, full, false), "exec ./t x")), ("b", "", 3));
    let slow = "  if (calls % 3 != 0) {\n    errno = calls % 3 == 1 ? EAGAIN : EINTR;\n    return -1;\n  }\n  return write(fd, from, 1);";
    assert_eq!(strings(&sh(&fake_write("slow", TALKS, slow, false), "exec ./t x")), ("b", "a\nc\n", 3));
}

/// `write` loses its text in the same way as `print`. With `print_error` the program hears it
/// earlier, because the text goes out first.
#[test]
fn a_lost_output_ends_the_program() {
    let program = build("lost-output", TALKS, "");
    let closed = if sanitized() { None } else { Some(">&-") };
    for to in closed.into_iter().chain(["1</dev/null"]) {
        let got = sh(&program, &format!("exec ./t x {to}"));
        assert!(got.1.starts_with("a\nvet: cannot write the output: ") && got.1.lines().count() == 2 && got.2 == 1, "{to}: {got:?}");
        assert_eq!(strings(&sh(&program, &format!("exec ./t {to}"))), ("", "a\nc\n", 3), "{to}");
    }
    let many = build("lost-many", &main_with("  while true {\n    write(\"ab\\n\");\n  }"), "");
    assert_eq!(strings(&sh(&many, "./t | head -1")), ("ab\n", "", 0));
}

// ---------------------------------------------------------------- names of other languages

const LOCALS: &str = "  let x = 7;\n  let y = 1.5;\n  let c = 65;\n  let t = to_text(5);\n";

/// The program with this statement, and what it prints after the only report is followed
/// literally: the code between the first two ` takes the place of the call.
fn applied(before: &str, call: &str, after: &str) -> (String, String, String) {
    let with = |code: &str| format!("fn str_of(n: Int) -> Text {{\n  return to_text(n);\n}}\n\n{}", main_with(&format!("{LOCALS}{before}{code}{after}")));
    let code = with(call);
    let r = one(&code);
    let fix = r.fix.unwrap_or_else(|| panic!("no fix for {call}: {}", r.message));
    let new = fix.strip_prefix("write `").and_then(|f| f.split('`').next()).unwrap_or_else(|| panic!("{call}: {fix}"));
    // Only the call: its `;` stays, so a fix must not bring another one.
    let code = with(&call.replace(call.trim_end_matches(';'), new));
    let left = reports(&code);
    assert!(left.is_empty(), "{call}: {fix}\n{left:#?}");
    let src = Source::new("t.vet", &code);
    let p = vet::types::check_types(&parse(&src).expect("it parses")).expect("it checks");
    let (out, err, _) = expected(&p, &src, index_of(&p, "main"), vec![], 100_000).expect("it ends");
    (fix, out, err)
}

#[test]
fn foreign_calls_get_a_fix_with_the_same_output() {
    for (call, out, err) in [
        // Rust
        ("println!(\"a\");", "a\n", ""),
        ("println!();", "\n", ""),
        ("println!(\"{}\", x);", "7\n", ""),
        ("println!(\"{} and {}\", x, t);", "7 and 5\n", ""),
        ("println!(\"{x}, {t}!\");", "7, 5!\n", ""),
        ("println!(\"{1} {0} {{}}\", x, y);", "1.5 7 {}\n", ""),
        ("println!(\"a\\n\");", "a\n\n", ""),
        ("print!(\"a\");", "a", ""),
        ("print!(\"a\\n\");", "a\n", ""),
        ("print!(\"{}\", y);", "1.5", ""),
        ("print!(\"{} \\\"{}\\\" \", x, t);", "7 \"5\" ", ""),
        ("eprintln!(\"a\");", "", "a\n"),
        ("eprintln!();", "", "\n"),
        ("eprintln!(\"{}\", t);", "", "5\n"),
        ("eprintln!(\"x = {}, y = {y}, t = {}\", x, t);", "", "x = 7, y = 1.5, t = 5\n"),
        ("eprintln!(\"{}{}\", x + 1, str_of(2));", "", "82\n"),
        ("eprint!(\"a\\n\");", "", "a\n"),
        ("eprint!(\"{}\\n\", x);", "", "7\n"),
        // Without the `!`
        ("println(x);", "7\n", ""),
        ("println(\"{} {}\", x, t);", "7 5\n", ""),
        ("eprintln(t);", "", "5\n"),
        ("print(\"x = {}\", x);", "x = 7\n", ""),
        // Python and Node
        ("print();", "\n", ""),
        ("print(x, t);", "7 5\n", ""),
        ("print(\"x\", x, y);", "x 7 1.5\n", ""),
        ("print_error(\"x\", x, t);", "", "x 7 5\n"),
        ("sys.stderr.write(\"a\\n\");", "", "a\n"),
        ("sys.stderr.write(\"x: \" + str(x) + \", \" + t + \"\\n\");", "", "x: 7, 5\n"),
        ("sys.stdout.write(t);", "5", ""),
        ("process.stdout.write(\"a\");", "a", ""),
        ("process.stderr.write(\"a\\n\");", "", "a\n"),
        ("console.error(\"a\");", "", "a\n"),
        ("console.error(t);", "", "5\n"),
        ("console.error(\"x\", x, t);", "", "x 7 5\n"),
        ("console.log(\"x\", x);", "x 7\n", ""),
        ("console.log(\"x: \" + x);", "x: 7\n", ""),
        // C, Go and Java
        ("write(1, \"a\");", "a", ""),
        ("write(1, t);", "5", ""),
        ("write(1, \"ab\\n\", 3);", "ab\n", ""),
        ("write(1, t, strlen(t));", "5", ""),
        ("write(1, t, len(t));", "5", ""),
        ("write(1, t, c - 64);", "5", ""),
        ("write(2, \"a\\n\", 2);", "", "a\n"),
        ("write(x, t);", "75", ""),
        ("printf(\"a\\n\");", "a\n", ""),
        ("printf(\"%d %s %%\\n\", x, t);", "7 5 %\n", ""),
        ("printf(\"%ld\", x);", "7", ""),
        ("printf(\"%d\\n\", 'a');", "97\n", ""),
        ("printf(\"%c%s\\n\", 'a', 'b');", "ab\n", ""),
        ("printf(\"<%c>\\n\", c);", "<A>\n", ""),
        ("fprintf(stderr, \"%s: %d\\n\", t, x);", "", "5: 7\n"),
        ("fprintf(stdout, \"%d\", x);", "7", ""),
        ("fputs(\"a\\n\", stderr);", "", "a\n"),
        ("fputs(t, stdout);", "5", ""),
        ("puts(t);", "5\n", ""),
        ("putchar(c);", "A", ""),
        ("putchar('\\n');", "\n", ""),
        ("putchar('é');", "é", ""),
        ("fmt.Println(\"x\", x);", "x 7\n", ""),
        ("fmt.Printf(\"%d\\n\", x);", "7\n", ""),
        ("fmt.Fprintln(os.Stderr, \"x\", x);", "", "x 7\n"),
        ("System.out.println(x);", "7\n", ""),
        ("System.err.println(t);", "", "5\n"),
    ] {
        let (fix, got_out, got_err) = applied("", call, "");
        assert_eq!((got_out.as_str(), got_err.as_str()), (out, err), "{call}: {fix}");
    }
}

/// What the fix cannot keep, it says.
#[test]
fn a_fix_says_what_it_changes() {
    for (call, shown, says) in [
        ("eprint!(\"a\");", "a\n", "which also ends the line"),
        ("eprint!(\"{} {}\", x, t);", "7 5\n", "which also ends the line"),
        ("sys.stderr.write(t);", "5\n", "which also ends the line"),
        ("write(2, t);", "5\n", "which also ends the line"),
        ("println!(\"{:.2}\", y);", "1.5\n", "no format such as `{:.2}`"),
        ("println!(\"{y:>8} {:?}\", t);", "1.5 5\n", "no format such as `{y:>8}`"),
        ("printf(\"%5.1f\\n\", y);", "1.5\n", "no format such as `%5.1f`"),
        ("printf(\"%x\\n\", x);", "7\n", "no format such as `%x`"),
    ] {
        let (fix, out, err) = applied("", call, "");
        assert_eq!(out + &err, shown, "{call}: {fix}");
        assert!(fix.contains(says), "{call}: {fix}");
    }
    let plain = applied("", "eprintln!(\"a\");", "").0;
    assert_eq!(plain, "write `print_error(\"a\")`");
}

/// In other languages the character of a loop prints as itself. In Vet it is a number.
#[test]
fn the_character_of_a_loop_stays_a_character() {
    let (before, after) = ("  for ch in \"aé\" {\n    ", "\n  }");
    assert_eq!(applied(before, "print!(\"{}\", ch);", after).1, "aé");
    assert_eq!(applied(before, "console.error(\"c\", ch);", after).2, "c a\nc é\n");
    assert_eq!(applied(before, "println!(\"{}\", 'x');", after).1, "x\nx\n");
    assert_eq!(applied(before, "printf(\"%d %c\\n\", ch, ch + 1);", after).1, "97 b\n233 ê\n");
}

/// Other languages calculate all values before they print. So a value that fails must not
/// leave half a line, and what a value prints comes before the line.
#[test]
fn values_come_before_the_text() {
    let code = |call: &str| {
        format!(
            "error E {{\n  A,\n}}\n\nfn risky(n: Int) -> Int\n  effects Console\n  errors E\n{{\n  print(\"risky\");\n  if n > 1 {{\n    fail E.A;\n  }}\n  return n;\n}}\n\n\
             fn loud() -> Int\n  effects Console\n{{\n  print(\"loud\");\n  return 5;\n}}\n\nfn f(n: Int)\n  effects Console\n  errors E\n{{\n  if n > 5 {{\n    fail E.A;\n  }}\n  {call};\n}}\n\n{}",
            main_with("  f(1) catch {\n    E.A => print(\"failed\"),\n  };\n  f(2) catch {\n    E.A => print(\"failed\"),\n  };")
        )
    };
    for (call, out) in [
        ("println!(\"got {}\", risky(n)?)", "risky\ngot 1\nrisky\nfailed\n"),
        ("print(\"got\", loud())", "loud\ngot 5\nloud\ngot 5\n"),
        ("println!(\"{}\", loud())", "loud\n5\nloud\n5\n"),
    ] {
        let fix = one(&code(call)).fix.expect("a fix");
        let new = fix.strip_prefix("write `").and_then(|f| f.strip_suffix('`')).expect("only code");
        assert_eq!(assert_same(&format!("first-{}", out.len()), &code(new)), (out.to_string(), String::new()), "{call}: {fix}");
    }
}

/// All fixes of one function can be applied together, so their variables have other names.
#[test]
fn fixes_do_not_share_a_variable() {
    let code = main_with("  let line = 1;\n  eprintln!(\"{} {}\", line, 2);\n  eprintln!(\"{} {}\", line, 3);\n  putchar(line);");
    let mut names: Vec<String> = reports(&code).iter().map(|r| r.fix.as_ref().and_then(|f| f.strip_prefix("write `var ")).and_then(|f| f.split(' ').next()).expect("a variable").to_string()).collect();
    names.sort();
    names.dedup();
    assert!(names.len() == 3 && !names.contains(&"line".to_string()), "{names:?}");
}

/// A case is one expression, so there several statements need a function.
#[test]
fn a_fix_in_a_case_of_catch() {
    let code = |call: &str| format!("error E {{\n  A {{ n: Int }},\n}}\n\nfn f()\n  errors E\n{{\n  fail E.A {{ n: 1 }};\n}}\n\n{}", main_with(&format!("  f() catch {{\n    E.A {{ n }} => {call},\n  }};")));
    let single = one(&code("eprintln!(\"{}\", n)"));
    assert_eq!(single.fix.as_deref(), Some("write `print_error(n)`"));
    let fix = one(&code("eprintln!(\"n = {}\", n)")).fix.expect("a fix");
    assert!(fix.starts_with("call a function with `effects Console` here, and write `var line = \"n = \"; ") && fix.ends_with("print_error(line);` in it"), "{fix}");
}

/// A program can have its own function with a name from C, and a wrong name inside the
/// arguments keeps its report.
#[test]
fn own_functions_and_other_mistakes() {
    assert!(reports("fn printf(n: Int) -> Int {\n  return n;\n}\n\nfn f() -> Int {\n  return printf(1);\n}\n").is_empty());
    let two = reports(&main_with("  println!(\"{}\", missing);"));
    assert!(two.len() == 2 && two.iter().any(|r| r.message == "unknown name `missing`"), "{two:#?}");
    // Fewer values than places: nobody knows what was meant.
    let short = one(&main_with("  println!(\"{} {}\", 1);"));
    assert_eq!(short.fix.as_deref(), Some("write each part with its own `write(..)`, and the last one with `print(..)`"));
    // A near name still gets the nearest function.
    assert_eq!(one(&main_with("  print_err(1);")).fix.as_deref(), Some("did you mean `print_error`?"));
    assert_eq!(one(&main_with("  wrte(1);")).fix.as_deref(), Some("did you mean `write`?"));
}

/// The texts are those of Python 3.
#[test]
fn named_arguments_of_python() {
    for (call, out, err) in [
        ("print(x, end=\"\");", "7", ""),
        ("print(\"a\", end=\" \");", "a ", ""),
        ("print(\"a\", end=' ');", "a ", ""),
        ("print(\"a\", end=\"\\n\\n\");", "a\n\n", ""),
        ("print(\"a\", end=None);", "a\n", ""),
        ("print(\"a\", end=t);", "a5", ""),
        ("print(end=\"\");", "", ""),
        ("print(\"a\", x, sep=\", \");", "a, 7\n", ""),
        ("print(\"a\", x, sep=\"\", end=\"!\\n\");", "a7!\n", ""),
        ("print(x, flush=True);", "7\n", ""),
        ("print(x, file=sys.stdout);", "7\n", ""),
        ("print(x, file=sys.stderr);", "", "7\n"),
        ("print(\"a\", x, file=sys.stderr);", "", "a 7\n"),
    ] {
        let (fix, got_out, got_err) = applied("", call, "");
        assert_eq!((got_out.as_str(), got_err.as_str()), (out, err), "{call}: {fix}");
    }
    let r = one(&main_with("  print(1, end=\"\");"));
    assert_eq!((r.code, r.message.as_str()), ("C001", "Vet has no named arguments"));
    // No code is surely right: a file, and a separator that would stand in several places.
    assert_eq!(one(&main_with("  let f = 1;\n  print(1, file=f);")).fix, None);
    assert_eq!(one(&main_with("  print(1, ende=\"\");")).fix, None);
    let words = one(&main_with("  let s = \"-\";\n  print(1, 2, sep=s);")).fix;
    assert_eq!(words.as_deref(), Some("write each part with its own `write(..)`, and the last one with `print(..)`"));
    // The formatter must not lose an argument.
    let source = Source::new("t.vet", &main_with("  print(1, sep=\", \", end=\"\", file=sys.stderr);"));
    assert_eq!(vet::format::format(&parse(&source).expect("it parses")), source.text);
}

#[test]
fn several_values_with_an_end_keep_their_spaces() {
    assert_eq!(applied("", "print(\"a\", x, end=\"\");", "").1, "a 7");
}

#[test]
fn a_character_with_an_end_stays_a_character() {
    assert_eq!(applied("  for ch in \"hey\" {\n    ", "print(ch, end=\"\");", "\n  }").1, "hey");
}

/// The order of the named arguments does not matter.
#[test]
fn an_end_and_the_standard_error() {
    for call in ["print(x, end=\"\", file=sys.stderr);", "print(x, file=sys.stderr, end=\"\");"] {
        let (fix, out, err) = applied("", call, "");
        assert_eq!((out.as_str(), err.as_str()), ("", "7\n"), "{call}: {fix}");
        assert!(fix.contains("which also ends the line"), "{fix}");
    }
}

/// The texts are those of Node.
#[test]
fn the_console_of_node_has_formats() {
    for (call, out, err) in [
        ("console.log(\"%d items\", x);", "7 items\n", ""),
        ("console.log(\"%i of %d: %s\", x, c, t);", "7 of 65: 5\n", ""),
        ("console.error(\"%s failed\", t);", "", "5 failed\n"),
        // No place for a value.
        ("console.log(\"100%\", x);", "100% 7\n", ""),
        ("console.log(\"%d items\");", "%d items\n", ""),
    ] {
        let (fix, got_out, got_err) = applied("", call, "");
        assert_eq!((got_out.as_str(), got_err.as_str()), (out, err), "{call}: {fix}");
    }
    // More or fewer values than places, a sign that Node reads in another way, and a value
    // that is no whole number: words, because the code could be wrong.
    for call in ["console.log(\"%d items\", x, y)", "console.log(\"%d %d\", x)", "console.log(\"5% done %s\", x, t)", "console.log(\"%d\", t)", "console.log(\"%i\", y)"] {
        let fix = one(&main_with(&format!("{LOCALS}  {call};"))).fix.expect("a fix");
        assert!(fix.starts_with("write each part with its own"), "{call}: {fix}");
    }
}
