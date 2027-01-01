// Compares the lexer that is written in Vet (`compiler/lexer.vet`) with `src/lexer.rs`:
// each token with its value, each comment, and the report with its place and its fix.
// The texts are all `.vet` files of the repository, one text for each report and each fix,
// and files with changed characters.
//
// Depends on: `vet::lexer`, which is the original, `tests/common/mod.rs`, Clang, and the
// `vet` binary, which builds and checks the program.
//
// - The program reads the source from the standard input and prints one line for each token:
//   the first byte, the byte after the last, and the kind. `printed` writes the same lines
//   from the result of the original, so a difference is a different line.
// - A line has no value for a name or a number, because the source has it at that place.
//   `printed` checks that this is true for the original.
// - The program prints no code for its report, so the code C001 is not compared.
// - `is_known_difference` is the only thing that the two do not have in common.
// - `VET_ROUNDS` sets how many changed files run, and `VET_SEED` where they start.

mod common;

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use common::*;
use vet::inputs::Rng;
use vet::lexer::{lex, Source, TokenKind, BYTE_ORDER_MARK};

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn build(name: &str) -> PathBuf {
    let out = folder(name).join("lexer");
    let made = vet(root(), &["build", "compiler/lexer.vet", "-o", out.to_str().expect("UTF-8")]);
    assert!(made.status.success(), "{}{}", text(&made.stdout), text(&made.stderr));
    out
}

/// What the program prints for this source, and its exit code. `name` says which source it is.
fn ported(program: &Path, name: &str, source: &str) -> (String, i32) {
    let mut child = Command::new(program).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("it starts");
    let mut pipe = child.stdin.take().expect("a pipe");
    let end = std::thread::scope(|s| {
        s.spawn(move || pipe.write_all(source.as_bytes()));
        child.wait_with_output().expect("it ends")
    });
    assert!(end.stderr.is_empty(), "{name}: `compiler/lexer.vet` stopped with a bug, so correct it:\n{}", text(&end.stderr));
    (text(&end.stdout), end.status.code().expect("no signal"))
}

/// As in a Vet program, because a value can have a line end and a line of the output not.
fn quoted(t: &str) -> String {
    let inside = t.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n").replace('\t', "\\t").replace('\r', "\\r");
    format!("\"{inside}\"")
}

/// The output that the program must have. The last line is the fix, or `None`.
fn printed(source: &str) -> (String, Option<String>) {
    let src = Source::new("t.vet", source);
    let lexed = lex(&src);
    let mut out = String::new();
    for t in &lexed.tokens {
        let here = &src.text[t.span.start as usize..t.span.end as usize];
        let kind = match &t.kind {
            TokenKind::Ident(name) => {
                assert_eq!(name, here);
                "Ident".to_string()
            }
            TokenKind::Int(n) => {
                assert_eq!(Ok(*n), here.parse());
                "Int".to_string()
            }
            TokenKind::Float(x) => {
                assert_eq!(Ok(*x), here.parse());
                "Float".to_string()
            }
            TokenKind::Text(value) => format!("Text {}", quoted(value)),
            TokenKind::Char(number) => format!("Char {number}"),
            other => format!("{other:?}"),
        };
        out.push_str(&format!("{} {} {kind}\n", t.span.start, t.span.end));
    }
    for c in &lexed.comments {
        assert_eq!(c.text, src.text[c.span.start as usize..c.span.end as usize]);
        out.push_str(&format!("{} {} comment\n", c.span.start, c.span.end));
    }
    let Some(report) = lexed.error else { return (out, None) };
    out.push_str(&format!("{} {} error {}\n", report.at.start, report.at.end, quoted(&report.message)));
    (out, report.fix.map(|fix| format!("fix {}\n", quoted(&fix))))
}

/// Rust knows which characters above ASCII are letters, and Vet has no table for that. The
/// port takes all of them as letters. This changes only the fix for a character literal
/// that is not closed, if a sign such as `€` follows its first character. The port then
/// gives `GENERAL_FIX`. Rust keeps its table, because its fix for `'a’` is the better one.
fn is_known_difference(source: &str) -> bool {
    let src = Source::new("t.vet", source);
    lex(&src).error.is_some_and(|r| {
        let next = src.text[r.at.end as usize..].chars().next();
        r.message == "a character literal is not closed" && next.is_some_and(|c| !c.is_ascii() && !c.is_alphanumeric())
    })
}

const GENERAL_FIX: &str = "write one character between `'`, or a text between `\"`";

/// The source around the byte `at`, because a whole file would hide the difference.
fn near(source: &str, at: usize) -> &str {
    const AROUND: usize = 30;
    // No position counts the byte order mark.
    let source = source.strip_prefix(BYTE_ORDER_MARK).unwrap_or(source);
    let mut start = at.min(source.len()).saturating_sub(AROUND);
    while !source.is_char_boundary(start) {
        start -= 1;
    }
    let mut end = (at + AROUND).min(source.len());
    while !source.is_char_boundary(end) {
        end += 1;
    }
    &source[start..end]
}

/// What to tell the person who changed only one of the two lexers. `None` if both outputs
/// are the same.
fn difference(name: &str, source: &str, got: &str, want: &str) -> Option<String> {
    if got == want {
        return None;
    }
    let (mut ours, mut theirs) = (got.lines(), want.lines());
    let mut at = 0;
    loop {
        let (a, b) = (ours.next(), theirs.next());
        // The first number of a line is its place in the source. A fix has none, and the
        // error before it has the same place.
        let place = b.or(a).and_then(|line| line.split(' ').next()?.parse().ok());
        at = place.unwrap_or(at);
        if a != b || a.is_none() {
            let [a, b] = [a, b].map(|line| line.unwrap_or("no more lines"));
            let near = near(source, at);
            return Some(format!("{name}, at byte {at}: `compiler/lexer.vet` gives\n  {a}\n`src/lexer.rs` gives\n  {b}\nchange both together. The source there: {near:?}"));
        }
    }
}

/// `name` says which source it is, and how to run it again.
fn compare(program: &Path, name: &str, source: &str) {
    let (got, code) = ported(program, name, source);
    let (lines, fix) = printed(source);
    let fix = if is_known_difference(source) { Some(format!("fix {}\n", quoted(GENERAL_FIX))) } else { fix };
    let want = lines + &fix.unwrap_or_default();
    if let Some(message) = difference(name, source, &got, &want) {
        panic!("{message}");
    }
    let has_error = lex(&Source::new("t.vet", source)).error.is_some();
    assert_eq!(code, i32::from(has_error), "{name}: the exit code of `compiler/lexer.vet` must be 1 after an error, and 0 without one");
}

/// All `.vet` files below this folder that belong to the repository. The folders that Git
/// ignores differ between computers, and the changed files must be the same everywhere.
fn vet_files(dir: &Path, found: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).expect("readable") {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or(".");
            if !name.starts_with('.') && name != "target" && name != "results" {
                vet_files(&path, found);
            }
        } else if path.extension().is_some_and(|e| e == "vet") {
            found.push(path);
        }
    }
}

/// The name and the text of each file.
fn sources() -> Vec<(String, String)> {
    let mut files = vec![];
    vet_files(root(), &mut files);
    // The order of a folder is not always the same, and the changed files depend on it.
    files.sort();
    assert!(files.len() > 80, "found only {} files", files.len());
    files.iter().map(|f| (f.display().to_string(), std::fs::read_to_string(f).expect("UTF-8"))).collect()
}

#[test]
fn a_difference_says_what_to_do() {
    let source = format!("{}let é = 1;{}", "a ".repeat(100), " b".repeat(100));
    let got = difference("seed 7", &source, "0 1 Ident\n204 206 error \"x\"\nfix \"y\"\n", "0 1 Ident\n204 206 error \"x\"\nfix \"z\"\n");
    let near = "a a a a a a a a a a a a a let é = 1; b b b b b b b b b b b ";
    let want = format!("seed 7, at byte 204: `compiler/lexer.vet` gives\n  fix \"y\"\n`src/lexer.rs` gives\n  fix \"z\"\nchange both together. The source there: {near:?}");
    assert_eq!(got, Some(want));
    // One of the two can stop first.
    let got = difference("a text", "a", "", "0 1 Ident\n").expect("a difference");
    assert!(got.contains("gives\n  no more lines\n`src/lexer.rs` gives\n  0 1 Ident\n"), "{got}");
    assert_eq!(difference("a text", "a", "0 1 Ident\n", "0 1 Ident\n"), None);
}

#[test]
fn check_accepts_the_program() {
    // Without a cache, which would be a folder in the repository.
    let got = vet_command(root(), &["check", "compiler/lexer.vet"]).env("VET_CACHE", "").output().expect("vet runs");
    let out = text(&got.stdout);
    assert!(out.ends_with(": no problems\n") && got.status.code() == Some(0), "{out}{}", text(&got.stderr));
    assert!(vet(root(), &["fmt", "--check", "compiler/lexer.vet"]).status.success(), "the layout is not the standard one");
}

#[test]
fn all_files_have_the_same_tokens() {
    let program = build("files");
    for (name, source) in sources() {
        compare(&program, &name, &source);
    }
}

/// Each kind of token, each report, and each way to choose a fix.
#[test]
fn chosen_texts_have_the_same_tokens() {
    let program = build("chosen");
    let words = "struct enum error fn pub effects errors requires ensures example fails debug let var if else while for in match return fail break continue catch true false list map";
    let signs = "( ) { } [ ] , : ; . .. -> => ? _ + - * / % = == != < <= > >= && || !";
    let number = |digits: &str| ["0".repeat(9), digits.to_string()].concat();
    // The first whole number that is infinite as an `f64`, and the one before it.
    let first_infinite = "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792";
    let last_finite = first_infinite.replace("497792", "497791");
    assert!(first_infinite.parse::<f64>().expect("a number").is_infinite() && last_finite.parse::<f64>().expect("a number").is_finite());
    let mut texts: Vec<String> = [words, signs, &signs.replace(' ', ""), "_a a_ _1 A9 __ lists List maps Map", "\u{feff}let", "let \u{feff}a", "\u{feff}", "", " \t\r\n", "é"].map(str::to_string).to_vec();
    for digits in ["18446744073709551615", "18446744073709551616", "9223372036854775808", "99999999999999999999", "0"] {
        texts.push(digits.to_string());
        texts.push(number(digits));
    }
    for digits in [first_infinite, &last_finite, &"9".repeat(308), &"9".repeat(400)] {
        for text in [format!("{digits}.0"), format!("{digits}.9999"), number(&format!("{digits}.5")), format!("{digits}..1")] {
            texts.push(text);
        }
    }
    texts.push(format!("0.{}", "0".repeat(400)));
    let more = [
        "0..5", "1.5.2", "1.", "1.x", "a.0", "12abc", "3.25", "1.0..2.0", "/", "a / b", "/ /", "//", "// é", "// a\r\nb", "// a\r\n// b\r", "// a\rb", "\r", "a\r\r\n", "// x\r",
        r#""a\"b\n\t\r\\é😀""#, r#""""#, "\"abc", "\"abc\n\"", "\"a\r\n\"", "\"a\rb\"", "\"a\\", "\"\\q\"", "\"\\é\"", "\"\\\n\"", "\"\\\r\n\"", "\"", "\"é",
        "'a'", r"'\n'", r"'\t'", r"'\r'", r"'\\'", r"'\''", "'\"'", "' '", "'é'", "'€'", "'😀'", "'a'..'z'", "'/'// '",
        "\"an error here\"", "''", "'''", "'ab'", "'hello, world'", "'\\nx'", "'a\"b'", "'a\\b'", "'a", "'a;", "'a\n'", "'a\r\n'", "'\\n", "'abc", "'", "'\n'", "'\\", "'\\\n'", r"'\0'", r"'\é'", r#"'\"'"#, "let a = 'ab';", "'a\rb'", "'\rb'",
        "'ab\r'", "'a€b", "'aéb", "'é", "'\\q", "'\t", "'a\t", "''a", "''''", "'\\''a", "'éé'",
        "let a = #;", "#define X 1", "#define", "# define X 1","a @ b", "a\u{0}", "a\u{7f}", "“a”", "a ^ b", "~", "$x", "`", "\\", "é = 1",
        "a & b", "1 & 2", "1.0 & 2", "\"a\" & b", "'a' & b", "true & b", "false & a", "f() & b", "a[0] & b", "} & b", "f()? & b", "return & b", "& b", "&", "&&&", "a | b", "| b", "match x { 1 | 2 => 3 }", "|", "|||",
        "g(&a);", "g(&xs[1..3])", "g(& xs [ 1 .. 3 ] )", "g(&xs[1])", "g(&(xs[1..3]))", "g(&[1, 2][0..1], b)", "let c = &xs[0..2];", "let c = &xs[0..2]\n;", "let c = &a", "g(&a", "g(&", "g(&]..[)", "g(&x..y])",
        "g(&mut a);", "g(1, &mut a.b[i + 1], 2);", "g(h(&mut a[k(1, 2)]));", "let c = &mut a;", "g(P { x: &mut a });", "g({ }, &mut a)", "g([1], (2), &mut a)", "g[1, &mut a]", "g(a) + &mut b",
        "fn f(n: &mut Int) { }", "fn f(a: Int, board: &mut [Int; 3], b: Int) { }", "fn f(\n  n: &mut Int\n) { }", "struct S { a: Int, n: &mut Int }", "fn f(a: Int) -> &mut Int { }", "g(&mut );", "g(&mut", "g(&mut a\n)", "g(&mut\ta)", "g(x &mut a)", "g(+ &mut a)", "g(fn: &mut a)", "g(&mut a;b)", "g(&mut  \u{a0}\u{3000}a\u{2003}\u{85}, b)", "(: &mut a)", "(&mut a\r, b)", "g(&mut é, b)",
        "for x in &xs { }", "for x in &xs[1..n] { }", "for x in &xs[1] { }", "for x in &xs", "for x in &", "for x in &xs[a..b]\n{", "for x in & xs { }", "for x in &mut xs { }", "for u in &mut b.rows { }", "for x in &mut xs[1..n] { }", "for x in &mut g[i] { }", "for x in &mut g[i][1..n] { }", "for x in &mut xs[a[0]..n] { }", "for x in &mut a[1..2][3..4] { }", "for x in &mut make_all() { }", "for x in &mut f(a[0..1]) { }", "for x in &mut { }", "for x in &mut", "for x in &mut a]b[1..2] { }", "for x in &mut [1..2 { }", "for x in &mut é[1..2] { }", "for x in &mut \u{2028}xs\u{1680} { }",
    ];
    texts.extend(more.map(str::to_string));
    // The last character with 1, 2 and 3 bytes and the first one with 2, 3 and 4, and both
    // sides of the numbers in the middle that are no characters.
    for c in ['\u{7f}', '\u{80}', '\u{7ff}', '\u{800}', '\u{d7ff}', '\u{e000}', '\u{ffff}', '\u{10000}', '\u{10ffff}'] {
        texts.extend([format!("'{c}'"), format!("\"{c}\" a"), format!("'{c}{c}'"), format!("a {c}")]);
    }
    // Each end of the ranges of white space, and the characters beside them. `trim` in Rust
    // and `trimmed` in the port take the white space from the argument.
    for (first, last) in [('\t', '\r'), (' ', ' '), ('\u{85}', '\u{85}'), ('\u{a0}', '\u{a0}'), ('\u{1680}', '\u{1680}'), ('\u{2000}', '\u{200a}'), ('\u{2028}', '\u{2029}'), ('\u{202f}', '\u{202f}'), ('\u{205f}', '\u{205f}'), ('\u{3000}', '\u{3000}')] {
        for number in [first as u32 - 1, first as u32, last as u32, last as u32 + 1] {
            let c = char::from_u32(number).expect("a character");
            texts.push(format!("g(&mut {c}a{c}, b)"));
        }
    }
    for text in &texts {
        // Behind other tokens, all positions move.
        for source in [text.clone(), format!("// é\nlet z = 'é';\n{text}"), format!("{text}\n")] {
            compare(&program, "a chosen text", &source);
        }
    }
}

/// What a change puts into a file: characters that start, end or break a token.
const PIECES: [&str; 50] = [
    "'", "\"", "\\", "\r", "\n", "\t", "&", "&mut ", "|", "(", ")", "[", "]", "{", "}", ",", ";", ":", ".", "..", "/", "//", "=", ">", "<", "!", "-", "_", "#", "@", "é", "€", "😀", "\u{feff}", "\u{0}", "\u{85}", " in &", " in &mut ", "a: &mut ",
    "'a", "'\\", "\\n", "0", "9", "18446744073709551616", "18446744073709551615", "1.", ".5", "\r\n", "x",
];

/// A piece of a file with one to three changes.
fn changed(rng: &mut Rng, files: &[(String, String)]) -> String {
    let (_, file) = &files[rng.below(files.len() as u64) as usize];
    let place = |rng: &mut Rng, t: &str| {
        let mut at = rng.below(t.len() as u64 + 1) as usize;
        while !t.is_char_boundary(at) {
            at -= 1;
        }
        at
    };
    // An error ends the lexer, so a change near the start of a long file would hide the
    // rest. Half of the texts start somewhere in a file, also inside a token.
    let from = if rng.below(2) == 0 { 0 } else { place(rng, file) };
    let mut out = file[from..].to_string();
    for _ in 0..1 + rng.below(3) {
        let at = place(rng, &out);
        let len = out[at..].chars().next().map_or(0, char::len_utf8);
        match rng.below(5) {
            0 => out.replace_range(at..at + len, ""),
            1 => out.truncate(at),
            2 => {
                // One byte with another value. If this breaks a character, it becomes U+FFFD.
                let mut bytes = out.into_bytes();
                if at < bytes.len() {
                    bytes[at] = rng.below(256) as u8;
                }
                out = String::from_utf8_lossy(&bytes).into_owned();
            }
            n => {
                let piece = PIECES[rng.below(PIECES.len() as u64) as usize];
                out.replace_range(at..at + if n == 3 { len } else { 0 }, piece);
            }
        }
    }
    out
}

fn setting(name: &str, normal: u64) -> u64 {
    std::env::var(name).map_or(normal, |n| n.parse().unwrap_or_else(|_| panic!("{name} is not a number")))
}

#[test]
fn changed_files_have_the_same_tokens() {
    const THREADS: u64 = 8;
    let program = build("changed");
    let files = sources();
    let (start, rounds) = (setting("VET_SEED", 0), setting("VET_ROUNDS", 10_000));
    let threads: Vec<u64> = (0..THREADS).collect();
    for_all(&threads, |thread| {
        let _core = Core::take();
        for seed in (start..start + rounds).filter(|s| s % THREADS == *thread) {
            compare(&program, &format!("VET_SEED={seed} VET_ROUNDS=1"), &changed(&mut Rng::new(seed), &files));
        }
    });
    // Without errors in many of them, the reports would not be tested.
    let broken = (start..start + rounds).filter(|s| lex(&Source::new("t.vet", &changed(&mut Rng::new(*s), &files))).error.is_some()).count() as u64;
    assert!(3 * broken > rounds, "only {broken} of {rounds} have an error");
}
