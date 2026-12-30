// Tests for the tools in `programs/tools` that have a real one on most computers: `uniq`,
// `cut` and `grep`. Each clone gets the same arguments and input as the real tool, and must
// give the same bytes and the same exit code. (`wc` is older: see `tests/main_input.rs`.)
// The outputs that the examples of all four state are compared with the real tools too.
//
// Depends on: `tests/common/mod.rs`, the `vet` binary, Clang, the parser of the library, which
// reads the examples, and the tools of macOS in `/usr/bin`.
//
// - Each tool has a table with the results of the tool of macOS 15. The clone must agree with
//   the table on every computer, so it is tested also where the comparison is not possible.
// - The real tool must agree with the same table before it is compared. Other systems have
//   other tools (GNU), and there the comparison is skipped with a reason. The reason goes
//   directly to the standard error, because `cargo test` hides what a passing test prints.
// - The differences that the header of a tool names are not in the inputs, except `cut -b`
//   in the middle of a character, which has its own check.

mod common;

use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::Duration;

use common::*;
use vet::ast::{Clause, ExprKind, Item};
use vet::lexer::Source;
use vet::parser::parse;
use vet::value::{Chars, Items, Value, NOWHERE};

/// Standard output, standard error and the exit code. Bytes, because `cut -b` of macOS can
/// write a part of a character.
type Seen = (Vec<u8>, Vec<u8>, i32);

/// Arguments, input, the expected standard output and the exit code.
type Row = (&'static [&'static str], &'static str, &'static str, i32);

/// The longest run needs far less than a second.
const TIME_LIMIT: Duration = Duration::from_secs(20);

/// Runs a program. A wrong clone can run forever or print without end, so this ends it after
/// some time, or when it prints much more than any tool here can.
fn see(program: &Path, args: &[&str], input: &str) -> Seen {
    // The folder of the test, because the second argument of the real `uniq` is a file to write.
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let mut command = Command::new(program);
    command.args(args).current_dir(dir).env("LC_ALL", "en_US.UTF-8");
    let mut child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("it starts");
    let (mut to, out, mut err) = (child.stdin.take().expect("a pipe"), child.stdout.take().expect("a pipe"), child.stderr.take().expect("a pipe"));
    // `uniq -c` of empty lines has the most output: 6 bytes for each byte of the input.
    let most = input.len() as u64 * 6 + 1000;
    let (ended, wait) = mpsc::channel();
    std::thread::scope(|s| {
        // A program that reads nothing closes the pipe.
        s.spawn(move || to.write_all(input.as_bytes()));
        let errors = s.spawn(move || {
            let mut bytes = vec![];
            err.read_to_end(&mut bytes).expect("readable");
            bytes
        });
        s.spawn(move || {
            let mut bytes = vec![];
            out.take(most + 1).read_to_end(&mut bytes).expect("readable");
            let _ = ended.send(bytes);
        });
        let start: String = input.chars().take(60).collect();
        let stdout = wait.recv_timeout(TIME_LIMIT).ok().filter(|bytes| bytes.len() as u64 <= most);
        let Some(stdout) = stdout else {
            // Without this, the threads and so the test would wait for the program.
            let _ = child.kill();
            let _ = child.wait();
            panic!("{} runs or prints without end: {args:?} {start:?}", program.display());
        };
        let status = child.wait().expect("it ends");
        (stdout, errors.join().expect("no panic"), status.code().expect("no signal"))
    })
}

/// Checks and builds the clone, and compares it with the table.
fn clone_of(tool: &str, table: &[Row]) -> PathBuf {
    let file = format!("{}/programs/tools/{tool}.vet", env!("CARGO_MANIFEST_DIR"));
    let code = std::fs::read_to_string(file).expect("readable");
    let dir = folder(&format!("{tool}-check"));
    std::fs::write(dir.join("t.vet"), &code).expect("writable");
    let got = end(&vet(&dir, &["check", "t.vet"]));
    assert!(got.0.ends_with(": no problems\n") && got.2 == 0, "{}", got.0);
    let got = end(&vet(&dir, &["fmt", "--check", "t.vet"]));
    assert_eq!(got.2, 0, "{tool}.vet is not in the standard layout");
    let program = build(tool, &code, "");
    if let Some(problem) = against(&program, table) {
        panic!("{tool}.vet: {problem}");
    }
    same_in_the_interpreter(&program, &code, table);
    program
}

/// `vet check` compares only the outputs that an example states, so this compares the rest.
fn same_in_the_interpreter(native: &Path, code: &str, table: &[Row]) {
    let src = Source::new("t.vet", code);
    let p = strip(&common::program(&src));
    let main = index_of(&p, "main");
    let a_text = |t: &str| Value::Text(Chars::new(t.to_string()), NOWHERE);
    for (args, input, ..) in table {
        let list = Value::List(Items::new(args.iter().map(|a| a_text(a)).collect()), NOWHERE);
        let want = expected(&p, &src, main, vec![list, a_text(input)], 1_000_000).expect("the program finishes");
        assert_eq!(ends(native, args, input.as_bytes()), want, "native code and the interpreter differ: {args:?} {input:?}");
    }
}

/// The first row that the program does not fulfil.
fn against(program: &Path, table: &[Row]) -> Option<String> {
    table.iter().find_map(|(args, input, stdout, code)| {
        let got = see(program, args, input);
        let same = got.0 == stdout.as_bytes() && got.2 == *code;
        (!same).then(|| format!("{args:?} with {input:?} gives {:?} and {}, not {stdout:?} and {code}", String::from_utf8_lossy(&got.0), got.2))
    })
}

/// The real tool, or nothing with a printed reason.
fn real(tool: &str, table: &[Row]) -> Option<PathBuf> {
    let program = Path::new("/usr/bin").join(tool);
    let reason = if program.exists() { against(&program, table) } else { Some("it does not exist".to_string()) };
    match reason {
        None => Some(program),
        Some(reason) => {
            let _ = writeln!(std::io::stderr(), "SKIPPED: {tool}.vet is not compared with {}: {reason}", program.display());
            None
        }
    }
}

/// Both programs agree. In a wrong use, each one has its own words for the message.
fn compare(ours: &Path, real: &Path, args: &[&str], input: &str, wrong_use: i32) {
    let (a, b) = (see(ours, args, input), see(real, args, input));
    let start: String = input.chars().take(60).collect();
    if b.2 == wrong_use {
        assert_eq!((&a.0, a.2), (&b.0, b.2), "{args:?} {start:?}");
        assert!(!a.1.is_empty() && !b.1.is_empty(), "a message for {args:?}");
    } else {
        assert_eq!((String::from_utf8_lossy(&a.0), &a), (String::from_utf8_lossy(&b.0), &b), "{args:?} {start:?}");
    }
}

/// Only to recognize the `wc` of macOS: the one of GNU has no spaces here.
const WC: &[Row] = &[(&["-l"], "a\n", "       1\n", 0)];

/// The examples of `main` that state what it prints: arguments, input, output and exit code.
fn output_examples(tool: &str) -> Vec<(Vec<String>, String, String, i32)> {
    let file = format!("{}/programs/tools/{tool}.vet", env!("CARGO_MANIFEST_DIR"));
    let src = Source::new("t.vet", &std::fs::read_to_string(file).expect("readable"));
    let ast = parse(&src).expect("it parses");
    let kind = |e: u32| &ast.exprs[e as usize].kind;
    let a_text = |e: u32| if let ExprKind::Text(t) = kind(e) { t.clone() } else { panic!("no text: {:?}", kind(e)) };
    let main = ast.items.iter().find_map(|i| if let Item::Fn(f) = i { (f.name.name == "main").then_some(f) } else { None }).expect("a main");
    main.clauses.iter().filter_map(|c| {
        let Clause::Example { expr, output: Some(output), .. } = c else { return None };
        let ExprKind::Binary { lhs, rhs, .. } = kind(*expr) else { panic!("no exit code") };
        let (ExprKind::Call { args, .. }, ExprKind::Int(code)) = (kind(*lhs), kind(*rhs)) else { panic!("no call or no number") };
        let ExprKind::List { items, .. } = kind(args[0]) else { panic!("no arguments") };
        Some((items.iter().map(|e| a_text(*e)).collect(), a_text(args[1]), output.prints.clone()?, *code as i32))
    }).collect()
}

/// An expected text that is copied from the clone would protect its bugs. So the real tool,
/// which knows nothing of Vet, has to give each of them too.
#[test]
fn output_examples_are_those_of_the_real_tools() {
    // In these two the header of the clone names a difference.
    let different = [("cut", "é\n"), ("grep", "a.c")];
    for (tool, table, count) in [("uniq", UNIQ, 7), ("cut", CUT, 12), ("grep", GREP, 9), ("wc", WC, 6)] {
        let examples = output_examples(tool);
        assert_eq!(examples.len(), count, "output examples of {tool}");
        let Some(real) = real(tool, table) else { continue };
        for (args, input, prints, code) in examples {
            let words: Vec<&str> = args.iter().map(String::as_str).collect();
            let got = see(&real, &words, &input);
            let is_same = got.0 == prints.as_bytes() && got.2 == code;
            let is_known = different.iter().any(|(t, word)| *t == tool && (input == *word || args == [*word]));
            assert_eq!(is_same, !is_known, "{tool} {args:?} {input:?}: {got:?}");
        }
    }
}

/// Random numbers from a fixed seed (xorshift).
struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % n
    }

    fn one<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }

    fn many(&mut self, items: &[&str], most: usize) -> String {
        (0..self.below(most + 1)).map(|_| self.one(items)).collect()
    }

    /// Each option with a chance of one in three, in one word or in several.
    fn options(&mut self, letters: &str) -> Vec<String> {
        let chosen: String = letters.chars().filter(|_| self.below(3) == 0).collect();
        match (chosen.is_empty(), self.below(2)) {
            (true, _) => vec![],
            (_, 0) => vec![format!("-{chosen}")],
            _ => chosen.chars().map(|c| format!("-{c}")).collect(),
        }
    }
}

/// Few different pieces, so that equal lines and hits are frequent. The characters above ASCII
/// have no large and small form, because `-i` of the clones knows only ASCII.
const PIECES: [&str; 12] = ["a", "A", "b", ":", "\n", "\n", "\na\n", " ", "\t", "€", "😀", "\u{a0}"];

const LONG: usize = 200_000;

// ---------------------------------------------------------------- uniq

const UNIQ: &[Row] = &[
    (&[], "", "", 0),
    (&["-c"], "", "", 0),
    (&[], "a\na\nb\na\n", "a\nb\na\n", 0),
    (&[], "a\na", "a\n", 0),
    (&["-c"], "a\nb", "   1 a\n   1 b", 0),
    (&["-c"], "\n\n\na\n", "   3 \n   1 a\n", 0),
    (&["-d"], "a\na\nb\nc\nc\n", "a\nc\n", 0),
    (&["-u"], "a\na\nb", "b", 0),
    (&["-d", "-u"], "a\na\nb\n", "a\n", 0),
    (&["-cdu"], "a\na\nb\n", "", 0),
    (&["-i", "-c"], "a\nA\nb\n", "   2 a\n   1 b\n", 0),
    (&["-i"], "A\na\n", "A\n", 0),
    (&["-i"], "Z\nz\nZ\n", "Z\n", 0),
    (&["-c", "--", "-"], "é\né\n", "   2 é\n", 0),
    (&["-x"], "a\n", "", 1),
    (&["no-such-file"], "a\n", "", 1),
];

#[test]
fn uniq_works_like_the_real_one() {
    let ours = clone_of("uniq", UNIQ);
    // Only for the clone: the real tool writes a file with the name `-`.
    let got = see(&ours, &["-", "-"], "a\n");
    assert!(got.0.is_empty() && !got.1.is_empty() && got.2 == 1, "{got:?}");
    let Some(real) = real("uniq", UNIQ) else { return };
    let mut random = Random(0x5eed_0001);
    for _ in 0..250 {
        let args = random.options("cdui");
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        compare(&ours, &real, &args, &random.many(&PIECES, 14), 1);
    }
    let long = format!("{}\n", "é語x".repeat(LONG));
    let many = "same\n".repeat(12_345);
    for input in [&[&long[..], &long, "b"].concat(), &many] {
        for args in [&[][..], &["-c"], &["-ci"], &["-u"]] {
            compare(&ours, &real, args, input, 1);
        }
    }
}

// ---------------------------------------------------------------- cut

const CUT: &[Row] = &[
    (&["-f", "1"], "", "", 0),
    (&["-d", ":", "-f", "2"], "a:b:c\nabc\n:\n\n", "b\nabc\n\n\n", 0),
    (&["-s", "-d", ":", "-f", "2"], "a:b:c\nabc\n:\n\n", "b\n\n", 0),
    (&["-d:", "-f3,1"], "a:b:c", "a:c\n", 0),
    (&["-d:", "-f1"], "a:b\nabc", "a\nabc", 0),
    (&["-sd:", "-f", "-2,4-"], "a:b:c:d:e\n", "a:b:d:e\n", 0),
    (&["-f", "2"], "a\tb", "b\n", 0),
    (&["-d", "é", "-f", "2-"], "aébéc\n", "béc\n", 0),
    (&["-d", "\n", "-f", "2"], "a:b\n", "\n", 0),
    (&["-c", "2-3,1"], "aéb", "aéb\n", 0),
    (&["-c", "2"], "€😀é\n", "😀\n", 0),
    (&["-c", "1-7"], "abcdef", "abcdef", 0),
    (&["-c", "1-6"], "abcdef", "abcdef\n", 0),
    (&["-b", "7-"], "abcdef", "", 0),
    (&["-b", "2-"], "\n\nabc", "\n\nbc\n", 0),
    (&["-b", "1-2"], "éa\n", "é\n", 0),
    (&["-b", "1", "-c", "2"], "ééé\n", "éé\n", 0),
    (&["-c", "3-1"], "abc\n", "\n", 0),
    (&["-c", "3-1-"], "abcdef\n", "bcdef\n", 0),
    (&["-c", "-5-3"], "abcdef\n", "abcde\n", 0),
    (&["-c", "5,2-"], "abcdef\n", "bcdef\n", 0),
    (&["-c", "-5,2-"], "abc", "abc", 0),
    (&["-b", "-5-2-"], "abcde", "abcde\n", 0),
    (&["-c", "1 3\t5"],"abcdef\n", "ace\n", 0),
    (&["-c", "1,,2"], "a\n", "", 1),
    (&["-c", "0"], "a\n", "", 1),
    (&["-c", "1x"], "a\n", "", 1),
    (&["-c", "1-2-3"], "a\n", "", 1),
    (&["-c", ""], "a\n", "", 1),
    (&["-d", "ab", "-f", "1"], "a\n", "", 1),
    (&["-d", "", "-f", "1"], "a\n", "", 1),
    (&["-c", "1", "-s"], "a\n", "", 1),
    (&["-c", "1", "-d", ":"], "a\n", "", 1),
    (&["-c", "1", "-f", "1"], "a\n", "", 1),
    (&["-f"], "a\n", "", 1),
    (&["-x"], "a\n", "", 1),
    (&[], "a\n", "", 1),
    (&["-f", "1", "-"], "a\n", "a\n", 0),
    (&["-f", "1", "no-such-file"], "a\n", "", 1),
];

fn random_list(random: &mut Random) -> String {
    let mut list = String::new();
    for i in 0..1 + random.below(3) {
        if i > 0 {
            list.push_str(random.one(&[",", ",", ",", " ", "\t"]));
        }
        let (a, b) = (1 + random.below(7), 1 + random.below(7));
        list.push_str(&match random.below(16) {
            0..=3 => format!("{a}"),
            4 | 5 => format!("{a}-{b}"),
            6..=8 => format!("{a}-"),
            9..=11 => format!("-{a}"),
            12 => format!("-{a}-{b}"),
            13 => format!("{a}-{b}-"),
            14 => format!("-{a}-{b}-"),
            _ =>random.one(&["", "0", "-", "x", "--3", "2--3", "3-0", "1-2-3", "+1", "007"]).to_string(),
        });
    }
    list
}

#[test]
fn cut_works_like_the_real_one() {
    let ours = clone_of("cut", CUT);
    // Only the clone refuses to cut a character. The lines before it are complete.
    let refused = "cuts a character of several bytes";
    let got = see(&ours, &["-b", "1"], "a\né\nb\n");
    assert_eq!((&got.0[..], got.2), (&b"a\n"[..], 1));
    assert!(String::from_utf8_lossy(&got.1).contains(&format!("line 2: the list {refused}")), "{got:?}");
    let Some(real) = real("cut", CUT) else { return };
    let mut random = Random(0x5eed_0002);
    let mut cut_characters = 0;
    for _ in 0..500 {
        let list = random_list(&mut random);
        // Often short: the end of a last line without a newline depends on its length.
        let most = [4, 20][random.below(2)];
        let input = random.many(&PIECES, most);
        let mut args = match random.below(4) {
            0 => vec!["-c", &list],
            1 => vec!["-b", &list],
            2 => vec!["-f", &list, "-d", random.one(&[":", "a", "€", " "])],
            _ => vec!["-f", &list],
        };
        if args[0] == "-f" && random.below(3) == 0 {
            args.insert(0, "-s");
        }
        let ours_got = see(&ours, &args, &input);
        if String::from_utf8_lossy(&ours_got.1).contains(refused) {
            // The real tool writes a broken character there, and the same bytes before it.
            let real_got = see(&real, &args, &input);
            assert!(args[0] == "-b" && ours_got.2 == 1 && real_got.2 == 0 && real_got.0.starts_with(&ours_got.0), "{args:?} {input:?}");
            assert!(std::str::from_utf8(&real_got.0).is_err() || real_got.0 != ours_got.0, "{args:?} {input:?}");
            cut_characters += 1;
        } else {
            compare(&ours, &real, &args, &input, 1);
        }
    }
    assert!(cut_characters < 60, "too many inputs without a comparison: {cut_characters}");
    let long = format!("{}\nshort:\n{}", "é語x:".repeat(LONG), ":".repeat(LONG));
    for args in [&["-c", "2-5,150000-"][..], &["-d:", "-f2,5-9,1000-"], &["-d:", "-f150000"], &["-b", "1-2,7-"]] {
        compare(&ours, &real, args, &long, 1);
    }
}

// ---------------------------------------------------------------- grep

const GREP: &[Row] = &[
    (&["-F", ""], "", "", 1),
    (&["-Fc", ""], "", "0\n", 1),
    (&["-F", "b"], "abc", "abc\n", 0),
    (&["-F", "x"], "abc\n", "", 1),
    (&["-Fn", ""], "a\n\n", "1:a\n2:\n", 0),
    (&["-F", "aab"], "aaab\nab\n", "aaab\n", 0),
    (&["-F", "-in", "B"], "abc\nABC\nx", "1:abc\n2:ABC\n", 0),
    (&["-F", "-cvn", "b"], "abc\nABC\nx", "2\n", 0),
    (&["-Fx", "abc"], "abcd\nabc\n", "abc\n", 0),
    (&["-Fxi", ""], "a\n\n", "\n", 0),
    (&["-Fxi", "AB"], "ab\n", "ab\n", 0),
    (&["-Fi", "Z"], "z\n", "z\n", 0),
    (&["-Fi", "z"], "Z\n", "Z\n", 0),
    (&["-Fvc", ""], "a\nb", "0\n", 1),
    (&["-F", "."], "abc\na.c\n", "a.c\n", 0),
    (&["-F", "é"], "é\ne\n", "é\n", 0),
    (&["b", "-n"], "abc\n", "1:abc\n", 0),
    (&["a+b"], "a+b\naab\n", "a+b\n", 0),
    (&["-F", "--", "-c", "-"], "a-c\n", "a-c\n", 0),
    (&["-F"], "a\n", "", 2),
    (&[], "a\n", "", 2),
    (&["-F", "a", "no-such-file"], "a\n", "", 2),
    // Without a hit, because the real tool writes the hits before it fails.
    (&["-F", "x", "-", "-"], "a\n", "", 2),
    (&["-F", "-Q", "a"], "a\n", "", 2),
];

#[test]
fn grep_works_like_the_real_one() {
    let ours = clone_of("grep", GREP);
    // The clone refuses a pattern, and says what to do.
    for text in ["a.c", "[a", "a*", "^a", "a$", "\\a"] {
        let got = see(&ours, &[text], "abc\n");
        assert!(got.0.is_empty() && got.2 == 2 && String::from_utf8_lossy(&got.1).contains("add -F"), "{text}: {got:?}");
    }
    assert_eq!(see(&ours, &["-F", "a\nb"], "a\n").2, 2);
    let Some(real) = real("grep", GREP) else { return };
    let mut random = Random(0x5eed_0003);
    let pieces: Vec<&str> = PIECES.iter().copied().filter(|p| !p.contains('\n')).collect();
    for _ in 0..250 {
        let mut args = random.options("cinvx");
        let text = random.many(&pieces, 3);
        let place = random.below(args.len() + 1);
        args.insert(place, text);
        if random.below(2) == 0 {
            args.insert(0, "-F".to_string());
        }
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        compare(&ours, &real, &args, &random.many(&PIECES, 20), 2);
    }
    let long = format!("{}b\nshort\n{}", "é語a".repeat(LONG), "aB".repeat(LONG));
    for args in [&["-F", "ab"][..], &["-Fin", "AB"], &["-Fvc", "ab"], &["-Fx", "short"]] {
        compare(&ours, &real, args, &long, 2);
    }
}
