// Tests for `prints` and `prints_error`, the texts that an `example` of `main` expects on the
// two outputs: what holds, each form of the report R014, the reports for wrong forms, the
// layout of `vet fmt`, and that a run which prints without end stays limited.
//
// Depends on: `tests/common/mod.rs`, the `vet` binary, and the parser, the formatter and the
// interpreter of the library. `tests/tools.rs` compares the
// output examples of the tools with the real tools.
//
// - `SHOUT` is the program of most tests: each test gives it other examples or another body.
// - The test of a fix does what the fix says and checks again.

mod common;

use common::*;
use vet::format::format;
use vet::interp::{run_example, Limits, Outcome, MAX_DEPTH};
use vet::lexer::{lex, Source};
use vet::parser::{dump, parse};
use vet::verify::STEPS;

/// Prints each line with a `!`. Without a line it complains and ends with 1.
const SHOUT: &str = "\
fn shout(read input: Text) -> Int
  effects Console
{
  if len(input) == 0 {
    print_error(\"shout: no input\");
    print_error(\"usage: shout < FILE\");
    return 1;
  }
  write(input);
  print(\"!\");
  return 0;
}

pub fn main(read input: Text) -> Int
  effects Console
  EXAMPLES
{
  return shout(input);
}
";

fn shout(examples: &str) -> String {
    SHOUT.replace("EXAMPLES", examples)
}

/// Exit code and output of `vet check`.
fn check_with(name: &str, code: &str, options: &[&str]) -> (i32, String) {
    let dir = folder(name);
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let got = end(&vet(&dir, &[&["check", "t.vet"], options].concat()));
    assert_eq!(got.1, "", "{code}");
    (got.2, got.0)
}

fn check(name: &str, code: &str) -> (i32, String) {
    check_with(name, code, &["--examples-only"])
}

fn holds(name: &str, code: &str) {
    let got = check(name, code);
    assert!(got.0 == 0 && got.1.ends_with(": no problems\n"), "{code}\n{}", got.1);
}

/// The only report of the program, from its first line to its `fix`.
fn report_of(name: &str, code: &str) -> String {
    let got = check(name, code);
    let reports = got.1.lines().filter(|l| l.starts_with("error ") || l.starts_with("note ")).count();
    assert!(got.0 == 1 && reports == 1, "{code}\n{}", got.1);
    got.1
}

// ---------------------------------------------------------------- examples that hold

#[test]
fn output_that_is_right() {
    holds("right", &shout("\
example main(\"a\") == 0 prints \"a!\\n\"
  example main(\"a\") prints \"a!\\n\"
  example main(\"a\") == 0 prints \"a!\\n\" prints_error \"\"
  example main(\"\") == 1 prints \"\" prints_error \"shout: no input\\nusage: shout < FILE\\n\"
  example main(\"\") == 1 prints_error \"shout: no input\\nusage: shout < FILE\\n\"
  example main(\"\") == 1
    prints \"\"
  example main(\"é\\t\\\"\\\\\") prints \"é\\t\\\"\\\\!\\n\""));
    // A `main` without a result, and one that calls itself.
    holds("no-result", "pub fn main()\n  effects Console\n  example main() prints \"1\\n2.0\\ntrue\\n\"\n{\n  print(1);\n  print(2.0);\n  print(true);\n}\n");
    holds("no-result-error", "pub fn main()\n  effects Console\n  example main() prints_error \"1\\n\"\n{\n  print_error(1);\n}\n");
    holds("again", "pub fn main(read input: Text)\n  effects Console\n  example main(\"abc\") prints \"abc\\nbc\\nc\\n\"\n{\n  if len(input) > 0 {\n    print(input);\n    main(input[1..len(input)]);\n  }\n}\n");
    // The example can stand at another function.
    holds("other-place", &shout("ensures result <= 1").replace("  effects Console\n{\n  if", "  effects Console\n  example main(\"b\") prints \"b!\\n\"\n{\n  if"));
}

/// Without `prints` the output is ignored, and an error text that is not stated too.
#[test]
fn output_that_is_not_stated() {
    holds("ignored", &shout("example main(\"a\") == 0\n  example main(\"\") == 1"));
    holds("error-ignored", &shout("example main(\"\") == 1 prints \"\""));
    holds("output-ignored", &shout("example main(\"a\") == 0 prints_error \"\""));
}

#[test]
fn both_words_stay_free_as_names() {
    holds("names", "struct Job {\n  prints: Int,\n}\n\nfn prints_error(n: Int) -> Int\n  example prints_error(1) == 1\n{\n  return n;\n}\n\nfn prints(job: Job) -> Int\n  example prints(Job { prints: 1 }) == prints_error(1)\n{\n  return job.prints;\n}\n");
    holds("names-local", "fn f(prints: Int) -> Int\n  requires prints < 9\n  example f(1) == 1\n{\n  let prints_error = prints;\n  return prints_error;\n}\n");
}

// ---------------------------------------------------------------- the report

#[test]
fn the_first_line_that_differs() {
    let got = report_of("line-one", &shout("example main(\"a\\tb\") == 0 prints \"a\\tc!\\n\""));
    assert_eq!(got, "\
error R014: example broken: main(\"a\\tb\") == 0 prints \"a\\tc!\\n\"
  at        t.main, line 16: main(\"a\\tb\") == 0
  line 1    \"a\\tb!\\n\"
  expected  \"a\\tc!\\n\"
  blame     main
  fix       correct `main`, or the text after `prints` if the requirement says something else
  replay    vet check t.main
");
    for (name, example, lines) in [
        ("line-two", "main(\"a\\nb \") prints \"a\\nb!\\n\"", "  line 2    \"b !\\n\"\n  expected  \"b!\\n\"\n"),
        ("line-more", "main(\"a\\nb\") prints \"a\\n\"", "  line 2    \"b!\\n\"\n  expected  (no more output)\n"),
        ("line-less", "main(\"a\") prints \"a!\\nb\\n\"", "  line 2    (no more output)\n  expected  \"b\\n\"\n"),
        ("line-none", "main(\"\") == 1 prints \"b\\n\"", "  line 1    (no more output)\n  expected  \"b\\n\"\n"),
        ("line-any", "main(\"a\") prints \"\"", "  line 1    \"a!\\n\"\n  expected  (no more output)\n"),
        // Only the return character and the no-break space differ.
        ("line-invisible", "main(\"a\\r \") prints \"a\\r\u{a0}!\\n\"", "  line 1    \"a\\r !\\n\"\n  expected  \"a\\r\\u{a0}!\\n\"\n"),
    ] {
        let got = report_of(name, &shout(&format!("example {example}")));
        assert!(got.contains(lines), "{example}\n{got}");
    }
}

/// The mistake that everybody makes. Which side is right, only the requirement says.
#[test]
fn a_missing_line_end_is_named() {
    let fix = "  fix       only the `\\n` at the end differs, which `print` writes and `write` does not: correct `main`, or the text after `prints` if the requirement says something else\n";
    let got = report_of("end-missing", &shout("example main(\"a\") prints \"a!\""));
    assert!(got.contains("  line 1    \"a!\\n\"\n  expected  \"a!\"\n") && got.contains(fix), "{got}");
    let got = report_of("end-extra", &shout("example main(\"a\") prints \"a\\n\"").replace("print(\"!\");", ""));
    assert!(got.contains("  line 1    \"a\"\n  expected  \"a\\n\"\n") && got.contains(fix), "{got}");
    // More output follows, so this is another problem.
    let got = report_of("end-more", &shout("example main(\"a\\nb\") prints \"a\""));
    assert!(got.contains("  line 1    \"a\\n\"\n  expected  \"a\"\n") && !got.contains("only the"), "{got}");
    // `write` has no form for the standard error.
    let error = "shout: no input\\nusage: shout < FILE";
    let got = report_of("end-stderr", &shout(&format!("example main(\"\") == 1 prints \"\" prints_error \"{error}\"")));
    assert!(got.contains("  fix       only the `\\n` at the end differs, which `print_error` always writes: correct `main`, or the text after `prints_error` if"), "{got}");
    let both = shout(&format!("example main(\"\") == 1 prints \"a\" prints_error \"{error}\"")).replace("    return 1;", "    print(\"a\");\n    return 1;");
    let got = report_of("end-both", &both);
    assert!(got.contains("  fix       only the `\\n` at the end differs, which `print` and `print_error` write and `write` does not: correct `main`, or the texts after"), "{got}");
    // In one of the two outputs more differs.
    for (name, from, to) in [("end-stdout-only", "usage: shout < FILE\"\n", "usage\"\n"), ("end-stderr-only", "prints \"a\"", "prints \"b\"")] {
        let got = report_of(name, &both.replacen(from, to, 1));
        assert!(got.contains("  line 1 ") && got.contains("  stderr ") && !got.contains("only the"), "{got}");
    }
}

/// These have no width, look like a space or change the direction of the text around them. In
/// each part of a report they stand as numbers, or two different texts look equal.
#[test]
fn hidden_characters_are_shown() {
    for (i, c) in "\u{ad}\u{34f}\u{200b}\u{2028}\u{202e}\u{2061}\u{2066}\u{3000}\u{3164}\u{fe0f}\u{feff}\u{e0041}".chars().enumerate() {
        let code = shout(&format!("example main(\"a{c}\") prints \"a!\\n\""));
        let got = report_of(&format!("hidden-{i}"), &code);
        let number = format!("a\\u{{{:x}}}", c as u32);
        assert!(got.starts_with(&format!("error R014: example broken: main(\"{number}\") prints")) && got.contains(&format!("  line 1    \"{number}!\\n\"\n")), "{got}");
        assert!(!got.contains(c), "{got}");
        // JSON keeps the character and writes it as an escape.
        let got = check_with(&format!("hidden-json-{i}"), &code, &["--examples-only", "--json"]).1;
        let units: String = c.encode_utf16(&mut [0; 2]).iter().map(|u| format!("\\u{u:04x}")).collect();
        assert!(!got.contains(c) && got.contains(&format!("\"found\":\"\\\"a{units}!\\\\n\\\"\"")), "{got}");
    }
}

#[test]
fn standard_error_that_differs() {
    let got = report_of("stderr", &shout("example main(\"\") == 1 prints \"\" prints_error \"shout: no input\\nusage: shout\\n\""));
    assert!(got.contains("line 16: main(\"\") == 1\n  stderr 2  \"usage: shout < FILE\\n\"\n  expected  \"usage: shout\\n\"\n  blame"), "{got}");
    assert!(got.contains("or the text after `prints_error` if"), "{got}");
    let got = report_of("stderr-both", &shout("example main(\"\") == 1 prints \"a\\n\" prints_error \"\""));
    assert!(got.contains("  line 1    (no more output)\n  expected  \"a\\n\"\n  stderr 1  \"shout: no input\\n\"\n  expected  (no more output)\n"), "{got}");
    assert!(got.contains("or the texts after `prints` and `prints_error` if"), "{got}");
    // Not stated, but it tells why the example broke.
    let got = report_of("stderr-why", &shout("example main(\"\") == 1 prints \"a\\n\""));
    assert!(got.contains("  expected  \"a\\n\"\n  stderr 1  \"shout: no input\\n\"\n  blame"), "{got}");
}

#[test]
fn an_exit_code_that_differs() {
    // Without this rule, a program that prints the right text and then fails would pass.
    let got = report_of("code-default", &shout("example main(\"\") prints \"\""));
    assert!(got.starts_with("error R014: example broken: main(\"\") prints \"\"\n  at        t.main, line 16: main(\"\")\n  value     main(\"\") = 1\n  created   t.shout, line 7: return 1\n  stderr 1  \"shout: no input\\n\"\n  blame     main\n"), "{got}");
    assert!(got.contains("  fix       correct `main`, or the example if it states the wrong result: without `==` it wants exit code 0\n"), "{got}");
    let got = report_of("code-stated", &shout("example main(\"a\") == 1 prints \"b!\\n\""));
    assert!(got.contains("  value     main(\"a\") = 0\n") && got.contains("  line 1    \"a!\\n\"\n  expected  \"b!\\n\"\n"), "{got}");
    assert!(got.contains("  fix       correct `main`, or the example if it states the wrong result\n"), "{got}");
    // An example without these words has the report that it always had.
    let got = report_of("code-plain", &shout("example main(\"\") == 0"));
    assert!(!got.contains("stderr") && !got.contains("line 1 "), "{got}");
}

#[test]
fn long_lines_and_long_outputs() {
    let long = "é".repeat(500);
    let got = report_of("long-line", &shout(&format!("example main(\"{long}x{long}\") prints \"{long}y{long}!\\n\"")));
    let around = |c: &str| format!("(after 960 bytes) \"{}{c}{}\" ... 924 more bytes\n", "é".repeat(20), "é".repeat(39));
    assert!(got.contains(&format!("  line 1    {}  expected  {}", around("x"), around("y"))), "{got}");
    // Only the end of a long line differs.
    let got = report_of("long-end", &shout(&format!("example main(\"{long}\") prints \"{long}!\"")));
    let end = |c: &str| format!("(after 962 bytes) \"{}!{c}\"\n", "é".repeat(19));
    assert!(got.contains(&format!("  line 1    {}  expected  {}", end("\\n"), end(""))), "{got}");
    // The report has neither the whole new output nor the whole expected text.
    let many = "abc\\n".repeat(400);
    let got = report_of("many-lines", &shout(&format!("example main(\"{many}\") prints \"{many}?\\n\"")));
    let place = got.lines().position(|l| l.starts_with("  line ")).expect("a line");
    let rest: String = got.lines().skip(place).collect::<Vec<_>>().join("\n");
    assert!(rest.starts_with("  line 401  \"!\\n\"\n  expected  \"?\\n\"\n"), "{got}");
    assert!(got.lines().next().is_some_and(|l| l.ends_with("more bytes")), "{got}");
    assert!(got.matches("abc").count() < 900, "{got}");
}

#[test]
fn the_same_facts_in_json() {
    let code = shout("example main(\"\") == 1 prints \"a\\n\"");
    let got = check_with("json", &code, &["--examples-only", "--json"]);
    assert_eq!(got.0, 1);
    let wanted = "\"output\":[{\"stream\":\"stdout\",\"line\":1,\"found\":\"(no more output)\",\"expected\":\"\\\"a\\\\n\\\"\"},{\"stream\":\"stderr\",\"line\":1,\"found\":\"\\\"shout: no input\\\\n\\\"\",\"expected\":null}],";
    assert!(got.1.contains(wanted), "{}", got.1);
    let got = check_with("json-plain", &shout("example main(\"\") == 0"), &["--examples-only", "--json"]);
    assert!(got.1.contains("\"output\":null,"), "{}", got.1);
}

/// A bug says more than the output that it cut off.
#[test]
fn a_bug_comes_first() {
    let code = shout("example main(\"a\") == 0 prints \"never\\n\"").replace("print(\"!\");", "print(10 / (len(input) - 1));");
    let got = report_of("bug", &code);
    assert!(got.starts_with("error R002: division by zero: 10 / (len(input) - 1), in the example main(\"a\") == 0 prints \"never\\n\"\n"), "{got}");
    assert!(!got.contains("expected"), "{got}");
}

/// `main` runs `start` and then a loop that needs more steps than there are. The loop is in
/// another function, so the run stops inside a call.
fn endless(example: &str, start: &str) -> String {
    format!("fn turn()\n  effects Console\n{{\n  while true {{\n    write(\"\");\n  }}\n}}\n\npub fn main() -> Int\n  effects Console\n  example {example}\n{{\n  {start}\n  turn();\n  return 0;\n}}\n")
}

/// Later output cannot repair a wrong start.
#[test]
fn a_wrong_start_without_an_end() {
    let got = report_of("start-wrong", &endless("main() == 0 prints \"start\\n0\\n\"", "print(\"start\");\n  print(\"WRONG\");"));
    assert_eq!(got, "\
error R014: example broken: main() == 0 prints \"start\\n0\\n\", and it did not finish in 100000 steps
  at        t.main, line 11: main() == 0
  line 2    \"WRONG\\n\"
  expected  \"0\\n\"
  blame     main
  fix       correct `main`, or the text after `prints` if the requirement says something else
  replay    vet check t.main
");
    for (name, example, start, lines) in [
        ("start-more", "main() prints \"a\"", "print(\"a\");", "  line 1    \"a\\n\"\n  expected  \"a\"\n  blame"),
        ("start-any", "main() prints \"\"", "write(\"a\");", "  line 1    \"a\"\n  expected  (no more output)\n  blame"),
        // The other output is a right start, so it is no part of the problem.
        ("start-stderr", "main() == 1 prints \"a\\nb\\n\" prints_error \"c\\n\"", "print(\"a\");\n  print_error(\"d\");", "main() == 1\n  stderr 1  \"d\\n\"\n  expected  \"c\\n\"\n  blame"),
        ("start-stdout", "main() == 1 prints \"a\\n\" prints_error \"c\\nd\\n\"", "print(\"b\");\n  print_error(\"c\");", "main() == 1\n  line 1    \"b\\n\"\n  expected  \"a\\n\"\n  blame"),
        ("start-why", "main() == 1 prints \"a\\n\"", "print(\"b\");\n  print_error(\"c\");", "  expected  \"a\\n\"\n  stderr 1  \"c\\n\"\n  blame"),
    ] {
        let got = report_of(name, &endless(example, start));
        // Nobody knows if only the `\n` would differ at the end.
        assert!(got.starts_with("error R014") && got.contains(lines) && !got.contains("only the"), "{example}\n{got}");
    }
}

/// A right start proves nothing, and the note says so.
#[test]
fn a_right_start_without_an_end() {
    for (name, example, start) in [
        ("open-none", "main() == 0 prints \"a\\n\"", ""),
        ("open-part", "main() == 0 prints \"a\\nb\\n\" prints_error \"c\\n\"", "write(\"a\\nb\");"),
        ("open-all", "main() == 0 prints \"a\\n\" prints_error \"c\\n\"", "print(\"a\");\n  print_error(\"c\");"),
        ("open-ignored", "main() == 0 prints \"a\\n\"", "print_error(\"c\");"),
    ] {
        let got = check(name, &endless(example, start));
        let note = format!("note N001: the example {example} did not finish in 100000 steps, so its output was not compared completely\n");
        assert!(got.0 == 0 && got.1.starts_with(&note), "{}", got.1);
    }
    let got = check("open-plain", &endless("main() == 0", ""));
    assert!(got.1.starts_with("note N001: the example main() == 0 did not finish in 100000 steps\n"), "{}", got.1);
}

/// Printed texts cost steps, so the step limit also limits the memory.
#[test]
fn output_without_end_stays_limited() {
    let long = "x".repeat(5000);
    for (name, body, start) in [
        ("endless", "while true {\n    print(input);\n  }".to_string(), "a\na\na\n"),
        ("endless-error", "while true {\n    print_error(input);\n  }".to_string(), ""),
        ("endless-long", format!("while true {{\n    write(\"{long}\");\n  }}"), &long),
        ("endless-empty", "while true {\n    write(\"\");\n  }".to_string(), ""),
    ] {
        let code = format!("pub fn main(read input: Text)\n  effects Console\n  example main(\"a\") prints \"a\\n\"\n{{\n  {body}\n}}\n");
        let got = check(name, &code);
        assert_eq!(got.0, i32::from(!start.is_empty()), "{}", got.1);
        assert!(got.1.len() < 1000, "{}", got.1);
        let p = program(&Source::new("t.vet", &code));
        let mut out = String::new();
        let end = run_example(&p, 0, 0, &Limits { steps: STEPS, depth: MAX_DEPTH }, &mut out);
        assert_eq!(matches!(end, Outcome::NotFinished), start.is_empty(), "{name}");
        assert!(out.starts_with(start) && out.is_empty() == start.is_empty() && out.len() < 4_000_000, "{name}: {} bytes", out.len());
    }
    // Much output that ends is compared completely.
    let code = "pub fn main(read input: Text)\n  effects Console\n  example main(\"a\") prints \"a\\n\"\n{\n  for _i in 0..20000 {\n    print(input);\n  }\n}\n";
    let got = report_of("much", code);
    assert!(got.contains("  line 2    \"a\\n\"\n  expected  (no more output)\n") && got.len() < 1000, "{got}");
}

// ---------------------------------------------------------------- wrong forms

/// The first line of the only report, and its fix.
fn wrong(name: &str, code: &str) -> (String, String) {
    let got = report_of(name, code);
    let fix = got.lines().find_map(|l| l.strip_prefix("  fix       ")).unwrap_or("").to_string();
    (got.lines().next().expect("a line").to_string(), fix)
}

/// Forms with one sure meaning: the fix has the code, and with it the example holds.
#[test]
fn wrong_forms_with_a_code_fix() {
    for (i, (example, message, bad, good)) in [
        ("main(\"a\") == 0 outputs \"a!\\n\"", "C001: `outputs` is no word of an `example`", "outputs \"a!\\n\"", "prints \"a!\\n\""),
        ("main(\"a\") print \"a!\\n\"", "C001: `print` is no word of an `example`", "print \"a!\\n\"", "prints \"a!\\n\""),
        ("main(\"a\") == 0 stderr \"\"", "C001: `stderr` is no word of an `example`", "stderr \"\"", "prints_error \"\""),
        ("main(\"a\") == 0 outputs(\"a!\\n\")", "C001: `outputs` is no word of an `example`", "outputs(\"a!\\n\")", "prints \"a!\\n\""),
        ("main(\"\") == 1 prints \"\" stderr: \"shout: no input\\nusage: shout < FILE\\n\"", "C001: `stderr` is no word of an `example`", "stderr: ", "prints_error "),
        ("main(\"a\") prints(\"a!\\n\")","C001: the text stands directly after `prints`", "prints(\"a!\\n\")", "prints \"a!\\n\""),
        ("main(\"\") == 1 prints_error: \"shout: no input\\nusage: shout < FILE\\n\"", "C001: the text stands directly after `prints_error`", "prints_error: ", "prints_error "),
        ("main(\"a\") prints \"a\" + \"!\\n\"", "C001: `prints` takes one text literal", "prints \"a\" + \"!\\n\"", "prints \"a!\\n\""),
        ("main(\"\") prints \"\" == 1", "C001: the exit code stands before `prints`", "prints \"\" == 1", "== 1 prints \"\""),
        ("main(\"\") prints \"\" prints_error \"shout: no input\\nusage: shout < FILE\\n\" == 1", "C001: the exit code stands before `prints`", "prints \"\" prints_error \"shout: no input\\nusage: shout < FILE\\n\" == 1", "== 1 prints \"\" prints_error \"shout: no input\\nusage: shout < FILE\\n\""),
        ("main(\"a\") == 0 prints_error \"\" prints \"a!\\n\"", "C001: `prints` stands before `prints_error`", "prints_error \"\" prints \"a!\\n\"", "prints \"a!\\n\" prints_error \"\""),
        ("main(\"a\") == \"a!\\n\"", "C003: the text that `main` writes stands after `prints`", "== \"a!\\n\"", "prints \"a!\\n\""),
        ("main(\"a\") == \"a\" + \"!\" + \"\\n\"", "C003: the text that `main` writes stands after `prints`", "== \"a\" + \"!\" + \"\\n\"", "prints \"a!\\n\""),
        ("\"a!\\n\" == main(\"a\")", "C003: the text that `main` writes stands after `prints`", "\"a!\\n\" == main(\"a\")", "main(\"a\") prints \"a!\\n\""),
        ("\"a!\" + \"\\n\" == main(\"a\")", "C003: the text that `main` writes stands after `prints`", "\"a!\" + \"\\n\" == main(\"a\")", "main(\"a\") prints \"a!\\n\""),
    ]
    .iter()
    .enumerate()
    {
        let code = shout(&format!("example {example}"));
        let got = wrong(&format!("code-fix-{i}"), &code);
        assert_eq!(got.0, format!("error {message}"));
        assert!(got.1.contains(&format!("`{good}`")) || got.1.contains(&format!("`{good}")), "{example}: {}", got.1);
        holds(&format!("code-fixed-{i}"), &code.replace(bad, good));
    }
}

/// Here only the writer knows the text, so the fix has words.
#[test]
fn wrong_forms_with_a_fix_in_words() {
    let in_quotes = "write the expected text itself in quotes, with `\\n` at the end of each line";
    let behind = "put `prints` after `main(..)`, and write the expected text itself in quotes, with `\\n` at the end of each line";
    let behind_main = "C003: the text that `main` writes stands after `prints`";
    for (i, (example, message, fix)) in [
        ("main(\"a\") == \"a\" + wanted", behind_main, behind),
        ("main(\"a\") == to_text(1) + \"\\n\"", behind_main, behind),
        ("to_text(1) + \"\\n\" == main(\"a\")", behind_main, behind),
        ("main(\"a\") > \"a\"", behind_main, behind),
        ("main(\"a\") != \"a\"", behind_main, behind),
        ("\"a\" <= main(\"a\")", behind_main, behind),
        ("main(\"a\") == to_text(1)", "C003: `==` needs the same type on both sides, found `Int` and `Text`", behind),
        ("main(\"a\") == \"a\" && true", "C003: `==` needs the same type on both sides, found `Int` and `Text`", behind),
        ("main(\"a\") == \"a\" prints \"a!\\n\"", "C003: the exit code of `main` is a number, not a text", "write the exit code as a number"),
        ("main(\"a\") prints \"a!\\n\";", "C001: no `;` stands after a clause", "remove `;`"),
        ("main(\"\") == 1 prints \"\" && prints_error \"\"", "C001: no `&&` stands before `prints_error`", "remove `&&`"),
        ("main(\"a\") == 0 and prints \"a!\\n\"", "C001: no `and` stands before `prints`", "remove `and`"),
        ("main(\"a\") prints wanted", "C001: `prints` needs a text literal, found `wanted`", in_quotes),
        ("main(\"a\") prints 2", "C001: `prints` needs a text literal, found `2`", in_quotes),
        ("main(\"a\") prints", "C001: `prints` needs a text literal, found `{`", in_quotes),
        ("main(\"a\") prints to_text(2)", "C001: `prints` needs a text literal, found `to_text`", in_quotes),
        ("main(\"a\") prints \"a\" + wanted", "C001: `prints` takes one text literal", in_quotes),
        ("main(\"a\") prints \"a\" \"!\\n\"", "C001: `prints` takes one text literal", in_quotes),
        ("main(\"a\") prints \"a\\n\" prints \"b\\n\"", "C001: `prints` stands twice", in_quotes),
        ("main(\"a\") == 0 returns \"a\"", "C001: `returns` is no word of an `example`", "only `prints` and `prints_error` can stand here, each with a text"),
        ("main(\"a\") prints(\"a\", 1)", "C001: the text stands directly after `prints`", in_quotes),
        ("main(\"a\") output(\"a\", 1)", "C001: `output` is no word of an `example`", "only `prints` and `prints_error` can stand here, each with a text"),
        ("main(\"a\") == 0, prints \"a\"", "C001: no comma stands before `prints`", "remove the comma"),
        ("main(\"a\") == 0 prints \"a\", prints_error \"\"", "C001: no comma stands before `prints_error`", "remove the comma"),
        ("main(\"a\") == 0 && prints \"a\"","C001: `prints` is no part of the condition", "remove the operator before `prints`"),
        ("main(\"\") fails E.A prints \"a\"", "C001: `fails` and `prints` cannot stand together, because `main` has no errors", "for `main`, state the exit code with `==` and not with `fails`; for another function, remove `prints`"),
        ("main(\"\") prints \"a\" fails E.A", "C001: `fails` and `prints` cannot stand together, because `main` has no errors", "for `main`, state the exit code with `==` and not with `fails`; for another function, remove `prints`"),
        ("main(\"\") prints_error \"a\"", "C003: `prints_error` needs the exit code of `main`", "write `== N` before `prints_error`, with the exit code that the requirement names"),
        ("main(\"\") prints \"\" prints_error \"a\"", "C003: `prints_error` needs the exit code of `main`", "write `== N` before `prints`, with the exit code that the requirement names"),
        ("shout(\"a\") == 0 prints \"a\"", "C012: `prints` stands only after `main(..)` or `main(..) == N`", "write an example of `main` that leads to this output, or remove `prints`"),
        ("0 == main(\"a\") prints \"a!\\n\"", "C012: `prints` stands only after `main(..)` or `main(..) == N`", "write an example of `main` that leads to this output, or remove `prints`"),
        ("main(\"a\") != 1 prints \"a!\\n\"", "C012: `prints` stands only after `main(..)` or `main(..) == N`", "write an example of `main` that leads to this output, or remove `prints`"),
        ("main(\"a\") == main(\"b\") prints \"a!\\n\"", "C012: with `prints`, `main` can stand only once in an `example`", "write the exit code as a number"),
        ("main(\"a\") prints \"a\nb\"", "C001: text is not closed", "close it with `\"` on the same line; a line end inside a text is `\\n`"),
    ]
    .iter()
    .enumerate()
    {
        let got = wrong(&format!("words-{i}"), &shout(&format!("example {example}")));
        assert_eq!(got, (format!("error {message}"), fix.to_string()), "{example}");
    }
    let plain = "fn twice(n: Int) -> Int\n  requires n < 9\n  example twice(1) == 2 prints \"2\\n\"\n{\n  return 2 * n;\n}\n";
    assert!(wrong("words-plain", plain).0.starts_with("error C012: `prints` stands only"));
}

/// `main` without a result has no exit code to compare.
#[test]
fn an_exit_code_of_a_main_without_a_result() {
    let code = |example: &str| format!("pub fn main()\n  effects Console\n  example {example}\n{{\n  print(\"a\");\n}}\n");
    let got = wrong("no-code", &code("main() == 0 prints \"a\\n\""));
    assert_eq!(got, ("error C003: `main` has no result, so its exit code is always 0".to_string(), "remove `== 0`".to_string()));
    holds("no-code-fixed", &code("main() prints \"a\\n\""));
    let got = wrong("no-code-one", &code("main() == 1 prints \"a\\n\""));
    assert_eq!(got.1, "give `main` the result `Int`, or remove the comparison");
    let got = wrong("no-code-text", &code("main() == \"a\\n\""));
    assert!(got.0.starts_with("error C003: the text that `main` writes") && got.1.contains("`prints \"a\\n\"`"), "{got:?}");
}

/// A long sum of texts needs no stack.
#[test]
fn many_literals_in_a_chain() {
    let chain = vec!["\"a\""; 3000].join(" + ");
    let got = wrong("chain", &shout(&format!("example main(\"a\") prints {chain}")));
    assert_eq!(got.0, "error C001: `prints` takes one text literal");
}

// ---------------------------------------------------------------- layout

fn formatted(code: &str) -> String {
    let parsed = |t: &str| parse(&Source::new("t.vet", t)).unwrap_or_else(|r| panic!("{r:?}\n{t}"));
    let once = format(&parsed(code));
    assert_eq!(format(&parsed(&once)), once, "not stable");
    assert_eq!(dump(&parsed(code)), dump(&parsed(&once)), "another meaning");
    let comments = |t: &str| lex(&Source::new("t.vet", t)).comments.len();
    assert_eq!(comments(code), comments(&once), "a comment is lost:\n{once}");
    once
}

#[test]
fn layout_of_output_examples() {
    let layout = |example: &str| {
        let all = formatted(&shout(&format!("example {example}")));
        let from = all.find("  example").expect("the example");
        let to = all.rfind("\n{").expect("the body");
        all[from..to].to_string()
    };
    // On one line if there is room, also when the source has several.
    assert_eq!(layout("(main(\"a\")==0)\n\n prints \"a!\\n\"\n prints_error\n \"\""), "  example main(\"a\") == 0 prints \"a!\\n\" prints_error \"\"");
    assert_eq!(layout("main(\"a\") prints_error \"é\\t\\r\\\\\\\"\""), "  example main(\"a\") prints_error \"é\\t\\r\\\\\\\"\"");
    // `  example main("a") prints ` and the quotes have 29 columns.
    let fits = "x".repeat(71);
    assert_eq!(layout(&format!("main(\"a\") prints \"{fits}\"")), format!("  example main(\"a\") prints \"{fits}\""));
    let long = "x".repeat(72);
    assert_eq!(layout(&format!("main(\"a\") prints \"{long}\"")), format!("  example main(\"a\")\n    prints \"{long}\""));
    // A literal is never cut, and each word has its own line.
    let longer = "a\\n".repeat(80);
    assert_eq!(
        layout(&format!("main(\"a\") == 1 prints \"\" prints_error \"{longer}\"")),
        format!("  example main(\"a\") == 1\n    prints \"\"\n    prints_error \"{longer}\"")
    );
    // The call alone is too long too.
    assert_eq!(
        layout(&format!("main(\"{longer}\") == 1 prints \"b\"")),
        format!("  example main(\n    \"{longer}\",\n  )\n    == 1\n    prints \"b\"")
    );
}

#[test]
fn comments_in_output_examples() {
    let all = formatted(&shout("example main(\"a\") == 0 // one\n    prints // two\n    \"a!\\n\" // three\n  // four\n  example main(\"a\") == 0"));
    assert!(all.contains("  // one\n  // two\n  example main(\"a\") == 0 prints \"a!\\n\" // three\n  // four\n  example"), "{all}");
}
