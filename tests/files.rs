// Tests for programs with several files: the `use` lines and the forms of other languages, names
// over files, private names, missing files, circles, and where reports say that they are.
//
// Uses `tests/common` for the `vet` binary and for both kinds of native build. Everything here
// goes through the binary, because the files must be on the disk. `tests/parser.rs` has the
// syntax, `tests/quick.rs` the parts of a quick build, and `tests/reference.rs` the sample of the
// reference. The real program with several files is `programs/ledger`.
//
// - `FILES` are the files of most tests. `main` uses them from the folder `app`.
// - A fix is followed literally: its code is in the program that must then be right.
// - `both` runs a program in the interpreter, as a quick build and as an optimized one. With
//   `VET_CFLAGS` the native ones have the sanitizers.

mod common;

use common::*;
use std::path::{Path, PathBuf};
use vet::stack::on_big_stack;
use vet::value::{Chars, Items, Value, NOWHERE};

type Files<'a> = &'a [(&'a str, &'a str)];

const LEXER: &str = "\
pub const MAX = 9;
const LOW = 1;

pub enum Kind {
  Word,
  Space { size: Int },
}

pub struct Token {
  kind: Kind,
  start: Int,
}

struct State {
  at: Int,
}

pub error LexError {
  Bad { at: Int },
}

pub fn is_right(n: Int) -> Bool {
  return n >= 0 && n <= MAX;
}

pub fn lex(n: Int) -> Token
  errors LexError
  requires is_right(n)
{
  if n == LOW {
    fail LexError.Bad { at: skip(n) };
  }
  return Token { kind: Kind.Space { size: n }, start: n };
}

fn skip(n: Int) -> Int
  requires n < 100
{
  let state = State { at: n };
  return state.at + 1;
}

pub fn size_of(kind: Kind) -> Int {
  return match kind {
    Kind.Word => 0,
    Kind.Space { size } => size,
  };
}
";

const FILES: Files<'static> = &[
    ("app/lexer.vet", LEXER),
    ("app/old/lexer.vet", "pub fn lex(n: Int) -> Int {\n  return n % 7;\n}\n"),
    ("app/text/words.vet", "pub fn split(n: Int) -> Int {\n  return n % 5;\n}\n"),
    ("common/ids.vet", "pub fn next_id(n: Int) -> Int\n  requires n < 1000\n{\n  return n + 1;\n}\n"),
];

fn write(dir: &std::path::Path, files: Files) {
    for (name, text) in files {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("writable");
        std::fs::write(path, text).expect("writable");
    }
}

/// A new folder with these files.
fn place(name: &str, files: Files) -> PathBuf {
    let dir = folder(name);
    write(&dir, files);
    dir
}

/// Stdout and the exit code of `vet check`.
fn check(name: &str, files: Files, args: &[&str]) -> (String, i32) {
    let dir = place(name, files);
    let got = end(&vet(&dir, &[&["check"], args].concat()));
    assert_eq!(got.1, "", "{name}");
    (got.0, got.2)
}

/// `FILES` and this `app/main.vet`.
fn with_main<'a>(main: &'a str) -> Vec<(&'a str, &'a str)> {
    FILES.iter().copied().chain([("app/main.vet", main)]).collect()
}

fn main_of(uses: &str, items: &str) -> String {
    format!("{uses}\n{items}")
}

/// The line `label` of the only report in `out`.
fn field(out: &str, label: &str) -> String {
    let start = format!("  {label:<10}");
    let found: Vec<&str> = out.lines().filter_map(|l| l.strip_prefix(&start)).collect();
    assert_eq!(found.len(), 1, "one `{label}` in:\n{out}");
    found[0].to_string()
}

fn accepted(name: &str, files: Files, start: &str) {
    let (out, code) = check(name, files, &[start]);
    assert!(code == 0 && !out.contains("error C"), "{name} is not accepted:\n{out}\n{}", files.last().map_or("", |f| f.1));
}

/// The only report of a program: code, message, place and fix.
fn only(name: &str, files: Files, start: &str) -> [String; 4] {
    let (out, code) = check(name, files, &[start]);
    let heads: Vec<&str> = out.lines().filter(|l| l.starts_with("error ")).collect();
    assert!(code == 1 && heads.len() == 1, "{name} has not one report:\n{out}");
    let (code, message) = heads[0][6..].split_once(": ").expect("a code");
    [code.to_string(), message.to_string(), field(&out, "at"), field(&out, "fix")]
}

/// The texts between backticks.
fn code_in(fix: &str) -> Vec<&str> {
    fix.split('`').skip(1).step_by(2).collect()
}

// ---------------------------------------------------------------- `use` lines

/// Each form of the table in the design: the wrong line, what a reader then writes for `CALL`,
/// the fix, and the call after the fix. All code in the fix is in the right program.
#[test]
fn forms_of_other_languages_have_a_line_that_works() {
    let one = "a file is used with `use NAME;`, one line for each file";
    let passes = "a file passes on no names of another one";
    let forms: Vec<(&str, &str, &str, &str, &str)> = vec![
        // Rust.
        ("mod lexer;", "lexer.size_of(k())", one, "write `use lexer;`", "lexer.size_of(k())"),
        ("use crate::lexer;", "lexer.size_of(k())", one, "write `use lexer;`", "lexer.size_of(k())"),
        ("use self::lexer;", "lexer.size_of(k())", one, "write `use lexer;`", "lexer.size_of(k())"),
        ("use super::common::ids;", "ids.next_id(n % 9)", one, "write `use ../common/ids;`", "ids.next_id(n % 9)"),
        ("use crate::lexer::MAX;", "MAX", one, "write `use lexer;`, and then `lexer.MAX`", "lexer.MAX"),
        ("use lexer::{MAX};", "MAX", one, "write `use lexer;`, and then `lexer.MAX`", "lexer.MAX"),
        ("use crate::{lexer, old};", "lexer.MAX", one, "write `use lexer;`, and write `use old;` if a file `old.vet` is next to this one, or remove this line: Vet has no libraries", ""),
        ("pub use lexer;", "lexer.MAX", passes, "write `use lexer;`: each file names what it uses itself", "lexer.MAX"),
        ("pub mod lexer;", "lexer.MAX", passes, "write `use lexer;`: each file names what it uses itself", "lexer.MAX"),
        ("use std::collections::HashMap;", "n", one, "write `use NAME;`, with the path from this file, or remove this line if it names no file of this program", ""),
        // TypeScript and JavaScript.
        ("import { MAX } from \"./lexer\";", "MAX", one, "write `use lexer;`, and then `lexer.MAX`", "lexer.MAX"),
        ("import { MAX } from './lexer.ts'", "MAX", one, "write `use lexer;`, and then `lexer.MAX`", "lexer.MAX"),
        ("import * as lx from \"./lexer\";", "lx.MAX", one, "write `use lexer as lx;`", "lx.MAX"),
        ("import * as i from \"../common/ids\";", "i.next_id(n % 9)", one, "write `use ../common/ids as i;`", "i.next_id(n % 9)"),
        ("const lexer = require(\"./lexer\");", "lexer.MAX", one, "write `use lexer;`", "lexer.MAX"),
        // Python.
        ("from lexer import MAX", "MAX", one, "write `use lexer;`, and then `lexer.MAX`", "lexer.MAX"),
        ("import lexer", "lexer.MAX", one, "write `use lexer;`", "lexer.MAX"),
        ("import lexer as lx", "lx.MAX", one, "write `use lexer as lx;`", "lx.MAX"),
        ("from . import lexer", "lexer.MAX", one, "write `use lexer;`", "lexer.MAX"),
        ("from ..common import ids", "ids.next_id(n % 9)", one, "write `use ../common/ids;`", "ids.next_id(n % 9)"),
        ("from text.words import split", "split(n)", one, "write `use text/words;`, and then `words.split`", "words.split(n)"),
        // Go.
        ("import \"app/lexer\"", "lexer.MAX", one, "write `use lexer;`", "lexer.MAX"),
        ("import (\n  \"app/lexer\"\n  \"app/text/words\"\n)", "lexer.MAX + words.split(n)", one, "write `use lexer;` and `use text/words;`, each on its own line", "lexer.MAX + words.split(n)"),
        ("package main", "n", "Vet has no packages", "remove this line: the name of the file is enough", "n"),
        // Java.
        ("package app.text;", "n", "Vet has no packages", "remove this line: the name of the file is enough", "n"),
        ("import app.text.Words;", "Words.split(n)", one, "write `use text/words;`", "words.split(n)"),
        ("import app.text.*;", "Words.split(n)", one, "write `use NAME;`, with the path from this file, or remove this line if it names no file of this program", ""),
        // Mistakes with the form of Vet.
        ("use lexer.vet;", "lexer.MAX", one, "write `use lexer;`", "lexer.MAX"),
        ("use \"lexer\";", "lexer.MAX", one, "write `use lexer;`", "lexer.MAX"),
        ("use \"text/words.vet\";", "words.split(n)", one, "write `use text/words;`", "words.split(n)"),
        ("use ./lexer;", "lexer.MAX", one, "write `use lexer;`", "lexer.MAX"),
        ("use text.words;", "words.split(n)", one, "write `use text/words;`", "words.split(n)"),
        ("use lexer, text/words;", "lexer.MAX + words.split(n)", one, "write `use lexer;` and `use text/words;`, each on its own line", "lexer.MAX + words.split(n)"),
        ("use lexer.MAX;", "MAX", one, "write `use lexer;`, and then `lexer.MAX`", "lexer.MAX"),
        ("use lexer", "lexer.MAX", one, "write `use lexer;`", "lexer.MAX"),
    ];
    let program = |uses: &str, call: &str| {
        let kind = if call.contains("k()") { "fn k() -> lexer.Kind {\n  return lexer.Kind.Word;\n}\n" } else { "" };
        main_of(uses, &format!("{kind}fn f(n: Int) -> Int {{\n  return {call};\n}}\n"))
    };
    let numbered: Vec<_> = forms.iter().enumerate().collect();
    for_all(&numbered, |(i, (wrong, call, message, fix, right))| {
        // Without the name in the body, where it would be a second mistake that the fix names.
        let shown = if right.is_empty() || call == right { *call } else { "n" };
        let shown = if right.is_empty() { "n" } else { shown };
        let got = only(&format!("form-{i}"), &with_main(&program(wrong, shown)), "app/main.vet");
        assert_eq!([&got[0], &got[1], &got[3]], ["C001", *message, *fix], "{wrong}");
        assert_eq!(got[2].split(": ").next(), Some("app/main, line 1"), "{wrong}");
        if right.is_empty() {
            return;
        }
        let uses: Vec<&str> = code_in(fix).into_iter().filter(|c| c.starts_with("use ")).collect();
        let fixed = program(&uses.join("\n"), right);
        for code in code_in(fix) {
            assert!(fixed.contains(code), "{code} is not in\n{fixed}");
        }
        accepted(&format!("form-{i}-right"), &with_main(&fixed), "app/main.vet");
    });
}

/// `pub(crate) fn`, `export function` and `public static`: the words before the name.
#[test]
fn only_pub_makes_a_name_visible() {
    for (i, (wrong, fix)) in [
        ("pub(crate) fn f", "write `pub fn f`"),
        ("export function f", "write `pub fn f`"),
        ("export default function f", "write `pub fn f`"),
        ("public static f", "write `pub fn f`"),
        ("export fn f", "write `pub fn f`"),
        ("private fn f", "write `fn f`"),
    ].into_iter().enumerate() {
        let program = |head: &str| format!("{head}(n: Int) -> Int {{\n  return n % 3;\n}}\n");
        let got = only(&format!("pub-{i}"), &[("t.vet", &program(wrong))], "t.vet");
        assert_eq!((&got[0][..], &got[3][..]), ("C001", fix), "{wrong}");
        accepted(&format!("pub-{i}-right"), &[("t.vet", &program(code_in(fix)[0]))], "t.vet");
    }
}

/// `lexer::size_of(..)` with a right `use` line.
#[test]
fn a_path_with_colons_has_a_dot() {
    for (i, (wrong, fix)) in [
        ("lexer::MAX", "write `lexer.MAX`"),
        ("lexer::size_of(lexer.Kind.Word)", "write `lexer.size_of`"),
        ("lexer.size_of(lexer::Kind::Word)", "write `lexer.Kind.Word`"),
    ].into_iter().enumerate() {
        let program = |call: &str| main_of("use lexer;\n", &format!("fn f() -> Int {{\n  return {call};\n}}\n"));
        let got = only(&format!("colons-{i}"), &with_main(&program(wrong)), "app/main.vet");
        assert_eq!((&got[0][..], &got[3][..]), ("C001", fix), "{wrong}");
        let right = code_in(fix)[0];
        accepted(&format!("colons-{i}-right"), &with_main(&program(&wrong.replace(&right.replace('.', "::"), right))), "app/main.vet");
    }
}

#[test]
fn a_use_line_comes_first() {
    let text = "fn f() -> Int {\n  return lexer.MAX;\n}\n\nuse lexer;\n";
    let got = only("late", &with_main(text), "app/main.vet");
    assert_eq!((&got[0][..], &got[2][..]), ("C014", "app/main, line 5: use lexer;"));
    assert_eq!(got[3], "move `use lexer;` to the top of the file");
    accepted("late-right", &with_main("use lexer;\n\nfn f() -> Int {\n  return lexer.MAX;\n}\n"), "app/main.vet");
}

// ---------------------------------------------------------------- names

/// A name that a file does not know: each fix is followed.
#[test]
fn a_wrong_name_says_what_to_write() {
    let f = |body: &str| format!("fn f(n: Int) -> Int {{\n  return {body};\n}}\n");
    let cases: Vec<(&str, String, &str, &str, &str, &str, String)> = vec![
        // The `use` line is missing.
        ("", f("lexer.size_of(lexer.Kind.Word)"), "C002", "", "add `use lexer;` at the top of the file", "use lexer;\n", f("lexer.size_of(lexer.Kind.Word)")),
        ("", f("lexer.MAX"), "C002", "", "add `use lexer;` at the top of the file", "use lexer;\n", f("lexer.MAX")),
        ("", "fn f(t: lexer.Token) -> Int {\n  return t.start;\n}\n".into(), "C002", "", "add `use lexer;` at the top of the file", "use lexer;\n", "fn f(t: lexer.Token) -> Int {\n  return t.start;\n}\n".into()),
        // The prefix is missing.
        ("use lexer;\n", f("size_of(lexer.Kind.Word)"), "C002", "unknown function `size_of`", "write `lexer.size_of`", "use lexer;\n", f("lexer.size_of(lexer.Kind.Word)")),
        ("use lexer;\n", f("MAX"), "C002", "unknown name `MAX`", "write `lexer.MAX`", "use lexer;\n", f("lexer.MAX")),
        ("use lexer;\n", "fn f(t: Token) -> Int {\n  return t.start;\n}\n".into(), "C002", "unknown type `Token`", "write `lexer.Token`", "use lexer;\n", "fn f(t: lexer.Token) -> Int {\n  return t.start;\n}\n".into()),
        ("use lexer;\n", f("lexer.size_of(Kind.Word)"), "C002", "", "write `lexer.Kind`", "use lexer;\n", f("lexer.size_of(lexer.Kind.Word)")),
        // The name is wrong.
        ("use lexer;\n", f("lexer.size_off(lexer.Kind.Word)"), "C002", "unknown function `lexer.size_off`: `app/lexer.vet` does not declare it", "did you mean `lexer.size_of`?", "use lexer;\n", f("lexer.size_of(lexer.Kind.Word)")),
        ("use lexer;\n", f("lexer.MAXX"), "C002", "", "did you mean `lexer.MAX`?", "use lexer;\n", f("lexer.MAX")),
        ("use lexer;\n", f("lexer.size_of(lexer.Kinds.Word)"), "C002", "", "did you mean `lexer.Kind`?", "use lexer;\n", f("lexer.size_of(lexer.Kind.Word)")),
        ("use lexer;\n", f("lexer.size_of(lexer.Kind.Words)"), "C002", "`lexer.Kind` has no variant `Words`", "did you mean `Word`?", "use lexer;\n", f("lexer.size_of(lexer.Kind.Word)")),
        // The alias is the only name.
        ("use lexer as lx;\n", f("lexer.MAX"), "C002", "", "write `lx.`, the name of this file in its `use` line", "use lexer as lx;\n", f("lx.MAX")),
        ("use lexer as lx;\n", f("lexer.size_of(lx.Kind.Word)"), "C002", "", "write `lx.`, the name of this file in its `use` line", "use lexer as lx;\n", f("lx.size_of(lx.Kind.Word)")),
    ];
    let numbered: Vec<_> = cases.iter().enumerate().collect();
    for_all(&numbered, |(i, (uses, wrong, code, message, fix, right_uses, right))| {
        let got = only(&format!("name-{i}"), &with_main(&main_of(uses, wrong)), "app/main.vet");
        assert_eq!((&got[0][..], &got[3][..]), (*code, *fix), "{wrong}{got:?}");
        assert!(message.is_empty() || got[1] == *message, "{wrong}{got:?}");
        let fixed = main_of(right_uses, right);
        code_in(fix).iter().for_each(|code| assert!(fixed.contains(code), "{code} is not in\n{fixed}"));
        accepted(&format!("name-{i}-right"), &with_main(&fixed), "app/main.vet");
    });
}

/// C023: the fix changes the other file, and the report names it with its line.
#[test]
fn a_private_name_needs_pub_in_its_file() {
    for (i, (items, message, fix)) in [
        ("fn f() -> Int {\n  return lexer.skip(4);\n}\n", "`skip` is private in `app/lexer.vet`", "write `pub fn skip` on line 36 in app/lexer.vet, or call a `pub` function"),
        ("fn f() -> Int {\n  return lexer.LOW;\n}\n", "`LOW` is private in `app/lexer.vet`", "write `pub const LOW` on line 2 in app/lexer.vet"),
        ("fn f(s: lexer.State) -> Int {\n  return s.at;\n}\n", "`State` is private in `app/lexer.vet`", "write `pub struct State` on line 14 in app/lexer.vet"),
    ].into_iter().enumerate() {
        let main = main_of("use lexer;\n", items);
        let got = only(&format!("private-{i}"), &with_main(&main), "app/main.vet");
        assert_eq!([&got[0], &got[1], &got[3]], ["C023", message, fix]);
        let public = code_in(fix)[0];
        let lexer = LEXER.replacen(&public[4..], public, 1);
        let mut files = with_main(&main);
        files[0].1 = &lexer;
        let line: usize = fix.split("line ").nth(1).and_then(|l| l.split(' ').next()).and_then(|l| l.parse().ok()).expect("a line");
        assert!(lexer.lines().nth(line - 1).is_some_and(|l| l.starts_with(public)), "line {line}");
        accepted(&format!("private-{i}-right"), &files, "app/main.vet");
    }
}

/// Rules 2 and 3 of the design, in a program with one file too.
#[test]
fn a_pub_function_shows_only_pub_names() {
    let cases = [
        ("struct P {\n  x: Int,\n}\n\npub fn f(p: P) -> Int {\n  return p.x;\n}\n", "`f` is `pub`, but the type `P` in it is private", "write `pub struct P` on line 1"),
        ("enum K {\n  A,\n}\n\npub struct P {\n  k: [K; 2],\n}\n", "`P` is `pub`, but the type `K` in it is private", "write `pub enum K` on line 1"),
        ("struct P {\n  x: Int,\n}\n\npub enum K {\n  A { p: Option<P> },\n}\n", "`K` is `pub`, but the type `P` in it is private", "write `pub struct P` on line 1"),
        ("error E {\n  A,\n}\n\npub fn f(n: Int) -> Int\n  errors E\n{\n  if n == 2 {\n    fail E.A;\n  }\n  return 1;\n}\n", "`f` is `pub`, but the type `E` in it is private", "write `pub error E` on line 1"),
        ("fn is_right(n: Int) -> Bool {\n  return n > 0;\n}\n\npub fn f(n: Int) -> Int\n  requires is_right(n)\n{\n  return 9 / n;\n}\n", "a `requires` of the `pub` function `f` needs `is_right`, which is private, so another file cannot check it", "write `pub fn is_right` on line 1"),
        ("const LOW = 1;\n\npub fn f(n: Int) -> Int\n  requires n >= LOW\n{\n  return 9 / n;\n}\n", "a `requires` of the `pub` function `f` needs `LOW`, which is private, so another file cannot check it", "write `pub const LOW` on line 1"),
    ];
    for (i, (text, message, fix)) in cases.into_iter().enumerate() {
        let got = only(&format!("rule-{i}"), &[("t.vet", text)], "t.vet");
        assert_eq!([&got[0], &got[1], &got[3]], ["C023", message, fix], "{text}");
        let public = code_in(fix)[0];
        accepted(&format!("rule-{i}-right"), &[("t.vet", &text.replacen(&public[4..], public, 1))], "t.vet");
    }
    // The body, an `ensures` and an `example` can have private names.
    let free = "struct P {\n  x: Int,\n}\n\nfn half(n: Int) -> Int {\n  return n / 2;\n}\n\npub fn f(n: Int) -> Int\n  ensures result == half(n)\n  example f(half(8)) == 2\n{\n  let p = P { x: half(n) };\n  return p.x;\n}\n";
    accepted("rule-free", &[("t.vet", free)], "t.vet");
}

#[test]
fn a_use_line_is_needed_and_its_name_is_free() {
    let f = "fn f() -> Int {\n  return 1;\n}\n";
    let got = only("unused", &with_main(&main_of("use lexer;\n", f)), "app/main.vet");
    assert_eq!([&got[0], &got[1], &got[2], &got[3]], ["C008", "this file never uses a name of `lexer`", "app/main, line 1: use lexer;", "remove `use lexer;`"]);
    accepted("unused-right", &with_main(f), "app/main.vet");
    // The report about the wrong name explains the line, so there is no second one.
    let got = only("unused-wrong", &with_main(&main_of("use lexer;\n", "fn f() -> Int {\n  return MAX;\n}\n")), "app/main.vet");
    assert_eq!(got[0], "C002");

    // A local, a parameter, a function and a pattern name with the name of a file.
    for (i, items) in [
        "fn f() -> Int {\n  let lexer = 1;\n  return lexer + words.split(1) + ids;\n}\nconst A = 1;\n".replace(" + ids", ""),
        "fn f(words: Int) -> Int {\n  return lexer.MAX + words;\n}\n".to_string(),
        "fn words() -> Int {\n  return lexer.MAX;\n}\n".to_string(),
    ].iter().enumerate() {
        let used = main_of("use lexer;\nuse text/words;\n", &format!("{items}fn g() -> Int {{\n  return words.split(lexer.MAX);\n}}\n"));
        let got = only(&format!("taken-{i}"), &with_main(&used), "app/main.vet");
        assert_eq!(got[0], "C010", "{got:?}");
        // The second way of the fix gives the file another name.
        let name = if i == 0 { "lexer" } else { "words" };
        let path = if i == 0 { "lexer" } else { "text/words" };
        assert!(got[3].contains(&format!("or write `use {path} as {name}_file;` and `{name}_file.` before each name of that file")), "{got:?}");
        let fixed = used.replace(&format!("use {path};"), &format!("use {path} as {name}_file;")).replace(&format!("{name}."), &format!("{name}_file."));
        accepted(&format!("taken-{i}-right"), &with_main(&fixed), "app/main.vet");
    }

    // Two files with one name.
    let g = "fn g() -> Int {\n  return lexer.MAX + old_lexer.lex(1);\n}\n";
    let got = only("two", &with_main(&main_of("use lexer;\nuse old/lexer;\n", &g.replace("old_lexer.lex(1)", "1"))), "app/main.vet");
    assert_eq!([&got[0], &got[1], &got[3]], ["C010", "two files have the name `lexer` here: the other one is on line 1", "write `use old/lexer as old_lexer;`"]);
    accepted("two-right", &with_main(&main_of(&format!("use lexer;\n{}\n", code_in(&got[3])[0]), g)), "app/main.vet");
    let got = only("twice", &with_main(&main_of("use lexer;\nuse lexer;\n", "fn g() -> Int {\n  return lexer.MAX;\n}\n")), "app/main.vet");
    assert_eq!([&got[0], &got[1], &got[3]], ["C010", "`use lexer;` appears twice", "remove this line"]);
    accepted("twice-right", &with_main(&main_of("use lexer;\n", "fn g() -> Int {\n  return lexer.MAX;\n}\n")), "app/main.vet");
}

/// `main` belongs to the program that starts, so nobody calls the one of another file.
#[test]
fn a_used_file_can_have_its_own_main() {
    let tool = "pub fn twice(n: Int) -> Int\n  requires n >= 0 && n < 100\n{\n  return n * 2;\n}\n\npub fn main()\n  effects Console\n{\n  print(\"tool\");\n}\n";
    let main = "use tool;\n\npub fn main()\n  effects Console\n{\n  print(tool.twice(4));\n}\n";
    let dir = place("mains", &[("tool.vet", tool), ("main.vet", main)]);
    for (file, want) in [("main.vet", "8\n"), ("tool.vet", "tool\n")] {
        for args in [&["run"][..], &["run", "--release"]] {
            assert_eq!(end(&vet(&dir, &[args, &[file]].concat())), (want.into(), String::new(), 0), "{file} {args:?}");
        }
    }
    assert_eq!(check("mains-check", &[("tool.vet", tool), ("main.vet", main)], &["main.vet"]).0.split(" with").next(), Some("checked 3 functions in 2 files"));
    let got = only("mains-call", &[("tool.vet", tool), ("main.vet", &main.replace("print(tool.twice(4));", "tool.main();\n  print(tool.twice(4));"))], "main.vet");
    assert_eq!(got[0], "C015", "{got:?}");
    // Without a `main` in the start file there is nothing to run, also when a used file has one.
    let dir = place("mains-none", &[("tool.vet", tool), ("main.vet", "use tool;\n\nfn f() -> Int {\n  return tool.twice(1);\n}\n")]);
    let (out, err, code) = end(&vet(&dir, &["run", "main.vet"]));
    assert!(out.is_empty() && code == 1 && err.starts_with("error C015: there is no function `main` to run\n  at        main, line 1"), "{err}");
}

// ---------------------------------------------------------------- files on the disk

#[test]
fn a_file_that_is_not_there() {
    let main = |uses: &str| main_of(uses, "fn f() -> Int {\n  return lexer.MAX;\n}\n");
    let got = only("missing", &with_main(&main("use lexr as lexer;\n")), "app/main.vet");
    assert_eq!(got, ["C022", "there is no file `lexr.vet`", "app/main, line 1: use lexr as lexer;", "did you mean `lexer`?"]);
    accepted("missing-right", &with_main(&main("use lexer;\n")), "app/main.vet");
    // The names of the missing file give no other report.
    let got = only("missing-names", &with_main("use other;\n\nfn f(t: other.T) -> other.T {\n  return other.g(t, other.MAX);\n}\n"), "app/main.vet");
    assert_eq!(got[0], "C022");
    // The disk of a Mac does not care about capital letters, and the one of a server does.
    let mut files = with_main("use upper;\n\nfn f() -> Int {\n  return upper.one();\n}\n");
    files.push(("app/Upper.vet", "pub fn one() -> Int {\n  return 1;\n}\n"));
    let got = only("capital", &files, "app/main.vet");
    assert_eq!([&got[0], &got[3]], ["C022", "rename the file `Upper.vet` to `upper.vet`"]);
    files.last_mut().expect("a file").0 = "app/upper.vet";
    accepted("capital-right", &files, "app/main.vet");
    // A folder is no file.
    let got = only("a-folder", &with_main("use text;\n\nfn f() -> Int {\n  return text.one();\n}\n"), "app/main.vet");
    assert_eq!(got[0], "C022");
}

#[test]
fn files_cannot_use_each_other() {
    let a = "use b;\n\npub fn one() -> Int {\n  return b.two();\n}\n";
    let b = "// The second one.\nuse c;\n\npub fn two() -> Int {\n  return c.three();\n}\n";
    let c = "use a;\n\npub fn three() -> Int {\n  return a.one();\n}\n";
    let got = only("circle", &[("a.vet", a), ("b.vet", b), ("c.vet", c)], "a.vet");
    assert_eq!(got, [
        "C022",
        "files use each other in a circle: a.vet line 1 uses b.vet, b.vet line 2 uses c.vet, c.vet line 1 uses a.vet",
        "c, line 1: use a;",
        "move what both need into a third file, or put both into one file",
    ]);
    let got = only("self", &[("a.vet", "use a;\n\npub fn one() -> Int {\n  return a.one();\n}\n")], "a.vet");
    assert_eq!([&got[0], &got[1]], ["C022", "a file cannot use itself"]);
    // Two ways to one file are no circle, and the file is there once.
    let d = "pub struct P {\n  x: Int,\n}\n\npub fn made() -> P {\n  return P { x: 7 };\n}\n";
    let left = "use d;\n\npub fn made() -> d.P {\n  return d.made();\n}\n";
    let right = "use d;\n\npub fn read_it(p: d.P) -> Int {\n  return p.x;\n}\n";
    let main = "use left;\nuse right;\n\npub fn main()\n  effects Console\n{\n  print(right.read_it(left.made()));\n}\n";
    both("diamond", &[("d.vet", d), ("left.vet", left), ("right.vet", right), ("main.vet", main)], "main.vet", "7\n", "");
}

/// Two paths to one file: a link, and `../` through the same folder. A second copy of a type
/// would be another type.
#[cfg(unix)]
#[test]
fn two_paths_to_one_file_are_one_file() {
    let point = "pub struct P {\n  x: Int,\n}\n\npub fn made() -> P {\n  return P { x: 7 };\n}\n";
    let user = "use ../lib/point;\n\npub fn read_it(p: point.P) -> Int {\n  return p.x;\n}\n";
    let main = "use lib/point;\nuse lib/link;\nuse lib/../lib/point as same;\nuse tools/user;\n\npub fn main()\n  effects Console\n{\n  print(user.read_it(point.made()) + user.read_it(link.made()));\n}\n";
    let main = main.replace("use lib/../lib/point as same;\n", "");
    let dir = place("links", &[("lib/point.vet", point), ("tools/user.vet", user), ("main.vet", &main)]);
    std::os::unix::fs::symlink("point.vet", dir.join("lib/link.vet")).expect("a link");
    let got = end(&vet(&dir, &["check", "main.vet"]));
    assert!(got.2 == 0 && got.0.starts_with("checked 3 functions in 3 files"), "{got:?}");
    for args in [&["run", "main.vet"][..], &["run", "--release", "main.vet"]] {
        assert_eq!(end(&vet(&dir, args)), ("14\n".into(), String::new(), 0));
    }
}

/// The mistakes of all files come together, a used file first.
#[test]
fn reports_come_in_the_order_of_the_files() {
    let files = [
        ("one.vet", "pub fn a() -> Int {\n  return true;\n}\n\npub fn b() -> Int {\n  return 1.5;\n}\n"),
        ("two.vet", "use one;\n\npub fn c() -> Int {\n  return one.a() + 0.5;\n}\n"),
        ("main.vet", "use two;\nuse one;\n\nfn d() -> Bool {\n  return two.c() + one.b();\n}\n"),
    ];
    let (out, code) = check("order", &files, &["main.vet"]);
    let places: Vec<&str> = out.lines().filter_map(|l| l.strip_prefix("  at        ")).map(|l| l.split(": ").next().unwrap_or("")).collect();
    assert_eq!((code, places), (1, vec!["one.a, line 2", "one.b, line 6", "two.c, line 4", "main.d, line 5"]), "{out}");
    // Mistakes of the parser stop the check of the types, in all files.
    let mut wrong = files;
    wrong[0].1 = "pub fn a() -> Int {\n  return (1;\n}\n";
    wrong[2].1 = "use two;\nuse one;\nuse gone;\n\nfn d( {\n}\n";
    let (out, _) = check("order-parse", &wrong, &["main.vet"]);
    let heads: Vec<&str> = out.lines().filter(|l| l.starts_with("error")).map(|l| &l[6..10]).collect();
    assert_eq!(heads, ["C001", "C022", "C001"], "{out}");
}

// ---------------------------------------------------------------- both engines

/// What the interpreter does with the program `start` in the folder. The names of the files
/// are absolute here and lose the folder. `None` for a recursion that is too deep.
fn interpreted(dir: &Path, start: &str, args: Vec<Value>) -> Option<End> {
    let path = dir.join(start).to_string_lossy().into_owned();
    let bytes = std::fs::read(&path).expect("readable");
    let (out, err, code) = on_big_stack(|| {
        let (src, ast) = vet::files::load(&path, bytes);
        let ast = ast.unwrap_or_else(|r| panic!("does not parse: {r:#?}"));
        let p = strip(&vet::types::check_types(&ast).unwrap_or_else(|r| panic!("does not check: {r:#?}")));
        expected(&p, &src, p.main().expect("a `main`") as u32, args, 50_000_000)
    }).expect("a thread")?;
    Some((out, err.replace(&format!("{}/", dir.display()), ""), code))
}

/// Runs `start` as a quick and as an optimized program and in the interpreter. `err` is the
/// start of stderr. Then `vet check` must not find a compile error.
fn both(name: &str, files: Files, start: &str, out: &str, err: &str) -> String {
    let dir = place(name, files);
    let mut all = vec![];
    if let Some(want) = interpreted(&dir, start, vec![]) {
        assert_eq!((&want.0[..], want.2), (out, if err.is_empty() { 0 } else { 101 }), "{name}: {}", want.1);
        all.push(want.1);
    }
    for args in [&["run", start][..], &["run", "--release", start]] {
        let got = end(&vet(&dir, args));
        assert_eq!((&got.0[..], got.2), (out, if err.is_empty() { 0 } else { 101 }), "{name} {args:?}: {}", got.1);
        assert!(if err.is_empty() { got.1.is_empty() } else { got.1.starts_with(err) }, "{name} {args:?}: {}", got.1);
        all.push(got.1);
    }
    assert!(all.windows(2).all(|two| two[0] == two[1]), "{name}: the reports differ: {all:#?}");
    let (checked, _, _) = end(&vet(&dir, &["check", start]));
    assert!(!checked.contains("error C"), "{checked}");
    all.remove(0)
}

/// The report of `vet check` without what a native report does not have.
fn checked_report(name: &str, files: Files, start: &str) -> String {
    let (out, _) = check(name, files, &[start]);
    let mut lines = vec![];
    for line in out.split("\nerror ").next().unwrap_or("").lines() {
        if !["  created", "  fix", "  replay", "  types"].iter().any(|start| line.starts_with(start)) {
            lines.push(line);
        }
    }
    lines.join("\n") + "\n"
}

/// Generic functions, types, constants and errors of other files. Two files have a `Token`,
/// and both are inside of `Pair<..>` and of a list, so each stage must tell them apart.
#[test]
fn files_with_equal_names_stay_apart() {
    let pairs = "pub struct Pair<A, B> {\n  a: A,\n  b: B,\n}\n\npub fn made<A, B>(take a: A, take b: B) -> Pair<A, B> {\n  return Pair { a: take a, b: take b };\n}\n\npub fn last<T>(read items: List<T>) -> T\n  requires len(items) > 0\n{\n  return copy(items[len(items) - 1]);\n}\n";
    let left = "pub const SIZE = 3;\n\npub struct Token {\n  name: Text,\n}\n\npub error Bad {\n  Low { n: Int },\n}\n\nfn helper(n: Int) -> Int {\n  return n % 10;\n}\n\npub fn token(n: Int) -> Token\n  errors Bad\n{\n  if n < 0 {\n    fail Bad.Low { n: helper(n) };\n  }\n  return Token { name: to_text(helper(n)) };\n}\n";
    let right = "use left;\n\npub const SIZE = 40;\n\npub struct Token {\n  size: Int,\n  other: left.Token,\n}\n\npub error Bad {\n  Low,\n}\n\nfn helper(n: Int) -> Int {\n  return n % 100;\n}\n\npub fn token(n: Int) -> Token\n  errors left.Bad, Bad\n{\n  if n == 5 {\n    fail Bad.Low;\n  }\n  return Token { size: helper(n) + left.SIZE, other: left.token(n)? };\n}\n";
    let main = "\
use deep/pairs;
use left;
use right as r;

const SIZE = 500;

fn text_of(n: Int) -> Text
  errors left.Bad, r.Bad
{
  let pair = pairs.made(left.token(n)?, r.token(n)?);
  let tokens = list [copy(pair)];
  let one = pairs.last(tokens);
  let nested = pairs.Pair<List<left.Token>, r.Token> { a: list [copy(one.a)], b: copy(one.b) };
  if one == pair && nested.a[0] == one.a {
    var out = copy(nested.b.other.name);
    append(edit out, to_text(nested.b.size + SIZE + r.SIZE));
    return out;
  }
  return \"no\";
}

pub fn main()
  effects Console
{
  for n in [12, -3, 5] {
    print(text_of(n) catch {
      left.Bad.Low { n: digit } => to_text(digit),
      r.Bad.Low => \"r\",
    });
  }
}
";
    let files = [("deep/pairs.vet", pairs), ("left.vet", left), ("right.vet", right), ("main.vet", main)];
    both("equal", &files, "main.vet", "2555\n-3\nr\n", "");
    let (out, code) = check("equal-check", &files, &["main.vet"]);
    assert!(code == 0 && out.contains(" in 4 files with "), "{out}");
}

/// R012 with a value whose type is from another file: the native reports and `vet check` say
/// the same, and each file writes the names in its own way.
#[test]
fn reports_name_the_types_of_other_files() {
    let kinds = "pub enum Kind {\n  Word,\n  Pair { a: Int, b: Int },\n}\n\npub struct Token {\n  kind: Kind,\n  at: Int,\n}\n\npub fn is_first(token: Token) -> Bool {\n  return token.at == 0;\n}\n\npub fn first(token: Token) -> Int\n  requires is_first(token) && token.kind != Kind.Word\n{\n  return token.at;\n}\n";
    let user = "use kinds as k;\n\npub const LOW = 0;\n\npub fn second(token: k.Token, n: Int) -> Int\n  requires token.at > LOW && token != k.Token { kind: k.Kind.Word, at: 1 }\n  ensures result != n || token.kind == k.Kind.Word\n{\n  return n - n + 3;\n}\n".replace("token != k.Token { kind: k.Kind.Word, at: 1 }", "token != (k.Token { kind: k.Kind.Word, at: 1 })");
    let main = |call: &str| format!("use kinds;\nuse user;\n\npub fn main()\n  effects Console\n{{\n  let token = kinds.Token {{ kind: kinds.Kind.Pair {{ a: 1, b: 2 }}, at: 4 }};\n  let word = kinds.Kind.Word;\n  print({call});\n  print(word == kinds.Kind.Word && user.LOW == 0);\n}}\n");
    for (i, (call, want)) in [
        ("kinds.first(token)", "error R012: contract broken: is_first(token) && token.kind != Kind.Word\n  at        app/main.main, line 9: kinds.first(token)\n  value     token = Token { kind: Kind.Pair { a: 1, b: 2 }, at: 4 }\n  value     token.kind = Kind.Pair { a: 1, b: 2 }\n  blame     caller\n"),
        ("user.second(token, 3)", "error R013: contract broken: result != n || token.kind == k.Kind.Word\n  at        app/user.second, line 7: result != n || token.kind == k.Kind.Word\n  value     result = 3\n  value     n = 3\n  value     token.kind = k.Kind.Pair { a: 1, b: 2 }\n  blame     second\n"),
        ("user.second(kinds.Token { kind: kinds.Kind.Word, at: 0 }, 3)", "error R012: contract broken: token.at > LOW && token != (k.Token { kind: k.Kind.Word, at: 1 })\n  at        app/main.main, line 9: user.second(kinds.Token { kind: kinds.Kind.Word, at: 0 }, 3)\n  value     token.at = 0\n  value     LOW = 0\n  value     token = k.Token { kind: k.Kind.Word, at: 0 }\n  blame     caller\n"),
    ].into_iter().enumerate() {
        let main = main(call);
        let files = [("app/kinds.vet", kinds), ("app/user.vet", &user), ("app/main.vet", &main)];
        assert_eq!(both(&format!("named-{i}"), &files, "app/main.vet", "", "error"), want);
        assert_eq!(checked_report(&format!("named-{i}-check"), &files, "app/main.main"), want);
    }
}

/// A condition of another file, in the fix for its caller: with the prefix of this file, and
/// with the `use` line if there is none. The fix is followed.
#[test]
fn a_fix_writes_the_condition_for_the_caller() {
    let limits = "pub const MOST = 50;\n\npub fn is_small(n: Int) -> Bool {\n  return n >= 0 && n <= MOST;\n}\n";
    let user = "use limits;\n\npub fn half(n: Int) -> Int\n  requires limits.is_small(n) && n < limits.MOST\n{\n  return n / 2;\n}\n";
    let main = |uses: &str, body: &str| format!("{uses}use user;\n\npub fn f(count: Int) -> Int {{\n{body}  return user.half(count);\n}}\n");
    let files = |main: &str| [("limits.vet".to_string(), limits.to_string()), ("user.vet".into(), user.into()), ("main.vet".into(), main.into())];
    let run = |name: &str, main: &str| {
        let files = files(main);
        check(name, &files.iter().map(|(n, t)| (&n[..], &t[..])).collect::<Vec<_>>(), &["main.vet"])
    };
    let (out, _) = run("condition", &main("", ""));
    assert_eq!(field(&out, "fix"), "check `limits.is_small(n) && n < limits.MOST` before the call, where `n` is `count`, and add `use limits;` at the top of the file");
    let body = "  if !(limits.is_small(count) && count < limits.MOST) {\n    return 0;\n  }\n";
    let (out, code) = run("condition-right", &main("use limits;\n", body));
    assert!(code == 0, "{out}");
    let (out, _) = run("condition-as", &main("use limits as l;\n", &body.replace("limits.", "l.").replace("&& count < l.MOST", "|| count == l.MOST")));
    assert_eq!(field(&out, "fix"), "check `l.is_small(n) && n < l.MOST` before the call, where `n` is `count`");
}

/// The callee writes `MOST` and `Kind.A`, and the caller needs the prefix.
#[test]
fn a_fix_adds_the_prefix_to_the_names_of_the_called_file() {
    let part = "pub const MOST = 50;\n\npub enum Kind {\n  A,\n  B { n: Int },\n}\n\npub fn is_small(n: Int) -> Bool {\n  return n >= 0 && n <= MOST;\n}\n\npub fn f(n: Int, kind: Kind) -> Int\n  requires is_small(n) && n != MOST && match kind { Kind.A => true, Kind.B { n: k } => k > 1 }\n{\n  return n;\n}\n";
    let main = "use part;\n\nfn g(n: Int, kind: part.Kind) -> Int {\n  return part.f(n, kind);\n}\n";
    let (out, _) = check("prefix", &[("part.vet", part), ("main.vet", main)], &["main.vet"]);
    let rule = "part.is_small(n) && n != part.MOST && match kind { part.Kind.A => true, part.Kind.B { n: k } => k > 1 }";
    assert_eq!(field(&out, "fix"), format!("check `{rule}` before the call"));
    let right = main.replace("  return part", &format!("  if !({rule}) {{\n    return 0;\n  }}\n  return part"));
    accepted("prefix-right", &[("part.vet", part), ("main.vet", &right)], "main.vet");
}

/// An error passes through `middle`, and `main` has no `use` line for the file that declares
/// it. Each fix is followed.
#[test]
fn an_error_of_a_file_that_is_not_used_here() {
    let low = "pub error Bad {\n  Low,\n}\n\npub fn f(n: Int) -> Int\n  errors Bad\n{\n  if n < 0 {\n    fail Bad.Low;\n  }\n  return 1;\n}\n";
    let middle = "use low;\n\npub fn g(n: Int) -> Int\n  errors low.Bad\n{\n  return low.f(n)?;\n}\n";
    let run = |name: &str, main: &str| only(name, &[("lib/low.vet", low), ("lib/middle.vet", middle), ("app/main.vet", main)], "app/main.vet");
    let main = "use ../lib/middle;\n\nfn h(n: Int) -> Int {\n  return middle.g(n)?;\n}\n";
    let got = run("passed", main);
    assert_eq!([&got[0], &got[3]], ["C005", "write `errors low.Bad` in the signature of `h`, or use `catch`, and add `use ../lib/low;` at the top of the file"], "{got:?}");
    let right = main.replace("use ../lib/middle;\n", "use ../lib/middle;\nuse ../lib/low;\n").replace("-> Int {", "-> Int\n  errors low.Bad\n{");
    accepted("passed-right", &[("lib/low.vet", low), ("lib/middle.vet", middle), ("app/main.vet", &right)], "app/main.vet");
    // The message of an example has the name for this file.
    let other = right.replace("  errors low.Bad\n", "  errors low.Bad\n  example 1 == 2 fails low.Bad.Low\n").replace("example 1 == 2", "example one()") + "\nfn one() -> Int {\n  return 1;\n}\n";
    let (out, _) = check("passed-example", &[("lib/low.vet", low), ("lib/middle.vet", middle), ("app/main.vet", &other)], &["app/main.vet"]);
    assert!(out.starts_with("error C005: this example expects `low.Bad.Low`, but no call in it declares `low.Bad`\n"), "{out}");
}

/// Bugs in another file than the start: quick builds take the line from a group of lines, and
/// deep recursion takes the function from its name in C, which is the same in two files here.
#[test]
fn native_reports_name_the_file() {
    let deep = "// One.\n\npub fn down(n: Int) -> Int {\n  if n == 0 {\n    return 0;\n  }\n  let rest = down(n - 1);\n  return rest + 1;\n}\n";
    let part = "use deep;\n\npub fn down(n: Int) -> Int {\n  if n == 0 {\n    return deep.down(9);\n  }\n  let rest = down(n - 1);\n  return rest + n % 2;\n}\n\npub fn divide(a: Int, b: Int) -> Int {\n  let sum = a + b;\n  return sum / b;\n}\n";
    let main = |call: &str| format!("use lib/part;\nuse lib/deep;\n\npub fn main()\n  effects Console\n{{\n  print(deep.down(3));\n  print({call});\n}}\n");
    for (i, (call, want)) in [
        ("part.divide(5, 0)", "error R002: division by zero: sum / b\n  at        lib/part.divide, line 13: sum / b\n  value     sum = 5\n  value     b = 0\n  blame     divide\n"),
        ("part.divide(9223372036854775807, 1)", "error R001: overflow: the result of a + b does not fit in an Int\n  at        lib/part.divide, line 12: a + b\n  value     a = 9223372036854775807\n  value     b = 1\n  blame     divide\n"),
        ("part.down(-1)", "error R006: "),
        ("deep.down(part.divide(-2, 1))", "error R006: "),
    ].into_iter().enumerate() {
        // The deep calls of a program with sanitizers need more memory for each call.
        if sanitized() && want.starts_with("error R006") {
            continue;
        }
        let main = main(call);
        let err = both(&format!("place-{i}"), &[("lib/deep.vet", deep), ("lib/part.vet", part), ("main.vet", &main)], "main.vet", "3\n", want);
        if cfg!(target_os = "macos") && want.starts_with("error R006") {
            let file = if call.starts_with("part") { "part" } else { "deep" };
            assert!(err.contains(&format!("\n  at        lib/{file}.down, line 7: down(n - 1)\n")) && err.ends_with("  blame     down\n"), "{err}");
        }
    }
}

/// The real program with five files: a type, a generic function, an error, a constant and an
/// enum of other files. Each input gives the same in the interpreter and in both native builds.
#[test]
fn the_ledger_works() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("programs/ledger");
    let names = ["text/digits.vet", "money.vet", "entry.vet", "tables.vet", "main.vet"];
    let texts: Vec<String> = names.iter().map(|n| std::fs::read_to_string(dir.join(n)).expect("readable")).collect();
    let files: Vec<(&str, &str)> = names.iter().zip(&texts).map(|(n, t)| (*n, &t[..])).collect();
    let dir = place("ledger", &files);
    assert_eq!(end(&vet(&dir, &[&["fmt", "--check"], &names[..]].concat())), (String::new(), String::new(), 0));
    let (out, err, code) = end(&vet(&dir, &["check", "main.vet"]));
    assert!(code == 0 && err.is_empty() && out.starts_with("checked 19 functions in 5 files with ") && out.contains(" inputs: no problems"), "{out}");
    for name in names {
        let (out, _, code) = end(&vet(&dir, &["check", name]));
        assert!(code == 0 && out.contains(" inputs: no problems"), "{name}: {out}");
    }
    let builds = [&["build", "main.vet", "-o", "ledger"][..], &["build", "--quick", "main.vet", "-o", "quick"]].map(|args| {
        assert_eq!(end(&vet(&dir, args)), (String::new(), String::new(), 0));
        dir.join(args[args.len() - 1])
    });
    let long: String = (0..2000).map(|i| format!("{} {}.{:02} name{}\n", if i % 3 == 0 { "+" } else { "-" }, i, i % 100, i % 40)).collect();
    let a_text = |t: &str| Value::Text(Chars::new(t.to_string()), NOWHERE);
    for (args, input, want, code) in [
        (&[][..], "", "in 0.00\nout 0.00\ntotal 0.00\n", 0),
        (&[], "+ 100 job\n- 12.50 food\n# June\n\n- 7.55 food", "job 100.00\nfood -20.05\nin 100.00\nout 20.05\ntotal 79.95\n", 0),
        (&["-e"], "+ 1.05 é\n- 1.05 é\n- 0.07 a b\n", "a b -0.07\nin 1.05\nout 1.12\ntotal -0.07\n", 0),
        // Each name and both sums can reach the limit.
        (&[], "+ 1000000000 a\n- 1000000000 b\n", "a 1000000000.00\nb -1000000000.00\nin 1000000000.00\nout 1000000000.00\ntotal 0.00\n", 0),
        (&["-x"], "", "", 1),
        (&[], "+ 1 a\n+ 1.5 b\n", "", 1),
        (&[], "+ 1000000000 a\n+ 0.01 b\n", "", 1),
        (&[], "+ 1000000000 a\n+ 0.01 a\n", "", 1),
        (&[], "+ 1 a\r\n+\n", "", 1),
        (&[], "+ 1", "", 1),
        (&[], "+ 1234567890123 a", "", 1),
        (&[], "+  a", "", 1),
        (&[], &long, "", -1),
    ] {
        let list = Value::List(Items::new(args.iter().map(|a| a_text(a)).collect()), NOWHERE);
        let seen = interpreted(&dir, "main.vet", vec![list, a_text(input)]).expect("it finishes");
        assert!(code < 0 || (&seen.0[..], seen.2) == (want, code), "{input}: {seen:?}");
        assert_eq!(seen.1.is_empty(), seen.2 == 0, "{seen:?}");
        for program in &builds {
            assert_eq!(ends(program, args, input.as_bytes()), seen, "{} {args:?} {input}", program.display());
        }
    }
}

/// A part of a quick build has functions of one file, so a change in one file leaves the parts
/// of all others as they are, also when lines and functions move.
#[test]
fn a_part_belongs_to_one_file() {
    let many = |name: &str, first: &str| {
        let own: String = (0..40).map(|i| format!("pub fn {name}{i}(n: Int) -> Int {{\n  return n % {};\n}}\n\n", i + 2)).collect();
        format!("{first}pub fn {name}_all<T>(take item: T) -> List<T> {{\n  return list [take item];\n}}\n\nfn same(n: Int) -> Int {{\n  return n;\n}}\n\n{own}")
    };
    let main = |uses: &str| format!("{uses}\nfn same(n: Int) -> Int {{\n  return n;\n}}\n\npub fn main()\n  effects Console\n{{\n  print(aa.aa0(1) + bb.bb0(1) + len(aa.aa_all(1)) + len(bb.bb_all(1)) + same(1));\n}}\n");
    let parts = |name: &str, a: &str| -> Vec<String> {
        let (b, main) = (many("bb", ""), main("use lib/aa;\nuse lib/bb;\n"));
        let dir = place(name, &[("lib/aa.vet", a), ("lib/bb.vet", &b), ("main.vet", &main)]);
        let path = dir.join("main.vet").to_string_lossy().into_owned();
        let (src, ast) = vet::files::load(&path, std::fs::read(&path).expect("readable"));
        let p = vet::types::check_types(&ast.expect("it parses")).expect("it checks");
        vet::parts::parts(&p, &src, 1).into_iter().map(|part| part.text).collect()
    };
    // The names of functions that a part defines.
    let defines = |part: &String| -> Vec<String> {
        let heads = part.lines().filter(|l| l.ends_with('{') && !l.starts_with(' ') && l.contains('('));
        heads.filter_map(|l| l.split('(').next()?.split([' ', '*']).next_back().map(str::to_string)).filter(|n| n.starts_with(['v', 'w', 'g'])).collect()
    };
    let before = parts("parts", &many("aa", ""));
    let mut seen = 0;
    for part in &before {
        let names = defines(part);
        let files = ["_aa", "_bb"].iter().filter(|f| names.iter().any(|n| n.contains(*f))).count() + usize::from(names.iter().any(|n| n.starts_with("v_")));
        assert!(files <= 1, "{names:?}");
        seen += usize::from(files == 1);
    }
    assert!(seen >= 6, "only {seen} parts have functions");
    // The same folder, because the names in C come from the path.
    let after = parts("parts", &many("aa", "// A line.\npub fn aa_new(n: Int) -> Int {\n  return n;\n}\n\n").replace("n % 9;", "n % 900;"));
    let is_same = |file: &str| {
        let of = |all: &[String]| all.iter().filter(|part| defines(part).iter().any(|n| n.contains(file))).cloned().collect::<Vec<_>>();
        of(&before) == of(&after)
    };
    assert!(is_same("_bb") && is_same("v_main"));
    assert!(!is_same("_aa"));
}

// ---------------------------------------------------------------- `vet check` and places

/// The line `replay` of a report is a command for the file with the function, and it finds the
/// same bug. Two files have a function with this name.
#[test]
fn a_replay_line_names_the_file() {
    let part = "pub fn share(n: Int) -> Int {\n  return 100 / n;\n}\n";
    let main = "use ../common/part;\n\nfn share(n: Int) -> Int {\n  return part.share(n % 50 + 1);\n}\n".to_string();
    let files = [("common/part.vet", part), ("app.v2/main.vet", &main[..])];
    let dir = place("replay", &files);
    let (out, err, code) = end(&vet(&dir, &["check", "app.v2/main.vet"]));
    assert_eq!((err.as_str(), code), ("", 1));
    assert_eq!(field(&out, "at"), "common/part.share, line 2: 100 / n");
    let replay = field(&out, "replay");
    let target = "common/part.share";
    assert!(replay.starts_with(&format!("vet check {target} --replay r1_")), "{replay}");
    let args: Vec<&str> = replay.split(' ').skip(1).collect();
    let again = end(&vet(&dir, &args));
    assert_eq!((&again.0, again.2), (&out, 1));
    // The bug that only `main` finds has a line for its function.
    let safe = part.replace("-> Int {", "-> Int\n  requires n > 0 && n < 40\n{");
    let dir = place("replay-main", &[("common/part.vet", &safe), files[1]]);
    let (out, _, _) = end(&vet(&dir, &["check", "app.v2/main.vet"]));
    assert_eq!(field(&out, "at"), "app.v2/main.share, line 4: part.share(n % 50 + 1)", "{out}");
    let replay = field(&out, "replay");
    let again = end(&vet(&dir, &replay.split(' ').skip(1).collect::<Vec<_>>()));
    assert_eq!((&again.0, again.2), (&out, 1), "{replay}");
}

/// Forms of the command line for a file in a folder. A path can have dots.
#[test]
fn check_takes_a_function_of_a_file_in_a_folder() {
    let ids = "pub fn next(n: Int) -> Int\n  requires n < 5\n{\n  return private(n);\n}\n\nfn private(n: Int) -> Int\n  requires n < 9\n{\n  return n + 1;\n}\n";
    let main = "use ../common/ids;\n\nfn f(n: Int) -> Int {\n  return ids.next(n % 5);\n}\n";
    let dir = place("targets", &[("common/ids.vet", ids), ("a.b/main.vet", main)]);
    let one = |at: &str, target: &str| {
        let got = end(&vet(&dir.join(at), &["check", target]));
        assert!(got.2 == 0 && got.0.starts_with("checked 1 function with "), "{target}: {got:?}");
    };
    one(".", "common/ids.next");
    one(".", "common/ids.private");
    one("a.b", "../common/ids.next");
    one(".", "a.b/main.f");
    one(".", "a.b/main.vet.f");
    let got = end(&vet(&dir, &["check", "a.b/main.next"]));
    assert_eq!((&got.1[..], got.2), ("vet: a.b/main.vet has no function `next`\n", 2));
    let whole = end(&vet(&dir, &["check", "a.b/main.vet"]));
    assert!(whole.0.starts_with("checked 3 functions in 2 files with "), "{whole:?}");
}

/// The inputs of a function are the same when its file is checked alone, so a new user of a
/// file changes nothing for it.
#[test]
fn a_used_file_has_the_same_report_alone() {
    let part = "pub fn find(read words: List<Text>, n: Int) -> Int\n  requires n >= 0\n  example find(list [\"ab\"], 0) == 2\n{\n  return len(words[n]);\n}\n";
    let main = "use part;\n\nfn g(n: Int) -> Int\n  example g(1) == 4\n{\n  return part.find(list [\"seven\", \"four\"], n % 2) + 777 - 777;\n}\n";
    let dir = place("alone", &[("part.vet", part), ("main.vet", main)]);
    let alone = end(&vet(&dir, &["check", "part.vet"])).0;
    let whole = end(&vet(&dir, &["check", "main.vet"])).0;
    assert!(alone.contains("part.find, line 5") && whole.starts_with(&alone), "{alone}\n{whole}");
    // What this costs: the text of an example helps only the functions of its own file. No
    // generated text has 37 bytes, so only an example near the function finds this bug.
    let long = "abcdefghijklmnopqrstuvwxyz01234567890";
    let bug = "pub fn pick(read t: Text, n: Int) -> Int {\n  if len(t) == 37 && n == 7 {\n    return 1 / (n - 7);\n  }\n  return 0;\n}\n";
    let example = format!("fn use_it() -> Int\n  example use_it() == 0\n{{\n  return PICK(\"{long}\", 6);\n}}\n");
    let one = format!("{bug}\n{}", example.replace("PICK", "pick"));
    let main = format!("use part;\n\n{}", example.replace("PICK", "part.pick"));
    let (out, code) = check("near", &[("t.vet", &one)], &["t.vet"]);
    assert!(code == 1 && out.starts_with("error R002"), "{out}");
    let (out, code) = check("far", &[("part.vet", bug), ("main.vet", &main)], &["main.vet"]);
    assert!(code == 0 && out.contains(": no problems"), "{out}");
}

/// Each place has the file of the place: the one of the bug, and the one where the value was
/// made. `func` stays the bare name.
#[test]
fn json_has_the_file_of_each_place() {
    let part = "pub fn share(n: Int) -> Int\n  requires n >= 0\n{\n  return 100 / n;\n}\n\npub fn zero() -> Int {\n  return 0;\n}\n".replace("requires n >= 0", "requires n >= 0 && n < 90");
    let main = "use lib/part;\n\nfn f() -> Int\n  example f() == 1\n{\n  let none = 90 - 90;\n  return part.share(none);\n}\n";
    let dir = place("json", &[("lib/part.vet", &part), ("main.vet", main)]);
    let (out, _, _) = end(&vet(&dir, &["check", "main.vet", "--json"]));
    let line = out.lines().next().expect("a report");
    assert!(line.contains("\"file\":\"lib/part.vet\",\"line\":4,") && line.contains("\"func\":\"share\""), "{line}");
    let made = "\"created\":{\"kind\":\"at\",\"file\":\"main.vet\",\"func\":\"f\",\"line\":6,";
    let input = "\"created\":{\"kind\":\"input\",\"file\":\"lib/part.vet\",\"func\":\"share\"}";
    assert!(line.contains(made) || line.contains(input), "{line}");
    let (out, _, _) = end(&vet(&dir, &["check", "main.f", "--json"]));
    assert!(out.contains(made), "{out}");
    let (out, _, _) = end(&vet(&dir, &["check", "lib/part.share", "--json"]));
    assert!(out.contains(input), "{out}");
}

// ---------------------------------------------------------------- build and fmt

/// The output of a build must not replace a file of the program.
#[test]
fn a_build_keeps_the_sources() {
    let main = "use lexer;\n\npub fn main()\n  effects Console\n{\n  print(lexer.MAX);\n}\n";
    let dir = place("keep", &with_main(main));
    for args in [&["build", "app/main.vet", "-o", "app/lexer.vet"][..], &["build", "app/main.vet", "--quick", "-o", "app/lexer.vet"], &["build", "app/main.vet", "--emit-c", "-o", "app/lexer.vet"]] {
        let got = end(&vet(&dir, args));
        assert!(got.2 == 2 && got.1.contains("the output app/lexer.vet would replace a file that app/main.vet uses"), "{got:?}");
    }
    assert_eq!(std::fs::read_to_string(dir.join("app/lexer.vet")).expect("still there"), LEXER);
}

/// `vet fmt` changes the files that it gets and looks at no other one.
#[test]
fn fmt_works_on_one_file() {
    let main = "use gone;\nuse   lexer;\nfn f()->Int{return lexer.MAX+gone.g();}\n";
    let dir = place("fmt", &with_main(main));
    let before = "pub  fn untidy() {\n}\n";
    std::fs::write(dir.join("app/lexer.vet"), before).expect("writable");
    assert_eq!(end(&vet(&dir, &["fmt", "app/main.vet"])), (String::new(), String::new(), 0));
    let text = std::fs::read_to_string(dir.join("app/main.vet")).expect("still there");
    assert_eq!(text, "use gone;\nuse lexer;\n\nfn f() -> Int {\n  return lexer.MAX + gone.g();\n}\n");
    assert_eq!(std::fs::read_to_string(dir.join("app/lexer.vet")).expect("still there"), before);
}
