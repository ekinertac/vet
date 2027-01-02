// Tests that `vet check` with remembered results prints exactly what it prints without them, and
// that a change runs exactly the functions that it can reach again.
//
// Related: src/remember.rs (what is tested), src/verify.rs (`verify_with`), src/cache.rs, and
// tests/remember.rs for what a result depends on.
//
// `random_changes_print_the_same` is the most important one: a mistake in a key shows only when
// a program changes. `VET_CHANGES=3000 cargo test --test store random` makes more changes than the
// usual run, and `VET_SEED=7` makes others.
//
// `RUNS_AGAIN` states for each kind of change which functions run again. So a key that misses
// something fails there by name, also when the random changes do not meet it.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use common::{end, folder, vet_command, End};
use vet::cache::Cache;
use vet::inputs::Rng;
use vet::lexer::{Source, Span};
use vet::parser::parse;
use vet::remember::{entry_name, Store, VERSION};
use vet::report::{to_json, to_text};
use vet::typed::Program;
use vet::types::check_types;
use vet::verify::{verify, verify_with, CheckOptions, Checked};

const MB: u64 = 1 << 20;

fn right(text: &str) -> Option<Program> {
    parse(&Source::new("t.vet", text)).and_then(|ast| check_types(&ast)).ok()
}

fn program(text: &str) -> Program {
    check_types(&parse(&Source::new("t.vet", text)).unwrap_or_else(|r| panic!("{r:#?}\n{text}"))).unwrap_or_else(|r| panic!("{r:#?}\n{text}"))
}

fn options(file: &str, seed: u64, only: Option<&str>, jobs: usize) -> CheckOptions {
    CheckOptions { file: file.to_string(), seed, only: only.map(str::to_string), replay: None, examples_only: false, jobs }
}

/// All that `vet check` prints comes from this.
fn shown(checked: &Checked, name: &str, text: &str) -> String {
    let src = Source::new(name, text);
    let mut out: String = checked.reports.iter().map(|r| to_text(r, &src) + &to_json(r, &src)).collect();
    out += &format!("{} {} {} {:?} {:?}", checked.functions, checked.examples, checked.inputs, checked.types, checked.gone);
    out
}

/// A folder with a program and its results.
struct Folder {
    dir: PathBuf,
}

impl Folder {
    fn new(name: &str) -> Folder {
        let f = Folder { dir: folder(name) };
        std::fs::write(f.file(), "").expect("writable");
        f
    }

    fn file(&self) -> PathBuf {
        self.dir.join("t.vet")
    }

    fn cache(&self) -> Cache {
        Cache::at(Some(self.dir.join("cache")), 100 * MB)
    }

    /// Checks with the store of this folder, compares with a check without it, and returns the
    /// functions that ran.
    fn check_as(&self, version: &str, p: &Program, opts: &CheckOptions) -> (Vec<String>, String) {
        let cache = self.cache();
        let store = Store::open(&cache, version, &self.file()).expect("a safe folder");
        let with = shown(&verify_with(p, opts, Some(&store)).expect("right options"), &opts.file, &p.text);
        let without = shown(&verify(p, opts).expect("right options"), &opts.file, &p.text);
        assert!(with == without, "with the store:\n{with}\n\nwithout it:\n{without}\n\n{}", p.text);
        (store.ran.take(), with)
    }

    fn check(&self, p: &Program, opts: &CheckOptions) -> (Vec<String>, String) {
        self.check_as(VERSION, p, opts)
    }

    fn ran(&self, text: &str) -> Vec<String> {
        self.check(&program(text), &options("t.vet", 0, None, 2)).0
    }
}

// ---------------------------------------------------------------- what runs again

/// `top` calls `middle`, and that calls `deep`. The bug of `deep` depends on everything that a
/// change below touches, and all three find it. `holds` depends on `Item` only through `Kind`,
/// and `cell` on `SIZE` only through `Board`. `ping` and `pong` call each other. `use_t` fails
/// only for the text "12345678", which no generated input meets, so it gets it from the example
/// of `gives`. In the same way `weigh` gets a list with a count of 5 from `loads`.
const SHOP: &str = "\
const LIMIT = 40;
const STEP = LIMIT / 8;

struct Item {
  count: Int,
  price: Int,
}

enum Kind {
  Empty,
  Full { item: Item },
}

struct Pair<A, B> {
  first: A,
  second: B,
}

const SIZE = 4;

struct Board {
  cells: [Int; SIZE],
}

fn deep(item: Item) -> Int
  requires item.price > 1
{
  return item.price / (item.count - STEP);
}

fn middle(item: Item) -> Int
  requires item.price > 2
{
  return deep(item);
}

fn top(kind: Kind) -> Int {
  return match kind {
    Kind.Empty => 0,
    Kind.Full { item } => middle(item),
  };
}

fn holds(kind: Kind) -> Int {
  return match kind {
    Kind.Empty => 0,
    Kind.Full { item } => 10 / (item.price - 7),
  };
}

fn alone(n: Int) -> Int {
  return 10 / (n - 3);
}

fn ping(n: Int) -> Int {
  if n <= 0 || n > 50 {
    return 10 / (n + 4);
  }
  return pong(n - 1);
}

fn pong(n: Int) -> Int {
  if n <= 0 || n > 50 {
    return 7;
  }
  return ping(n - 1);
}

fn first<T>(take pair: Pair<T, Int>) -> T {
  if pair.second == 6 {
    let bad = 1 / (pair.second - 6);
  }
  return take pair.first;
}

fn uses_first(n: Int) -> Text {
  return first(Pair { first: \"a\", second: n });
}

fn use_t(read t: Text) -> Int {
  var sum = 7;
  for i in 0..len(t) {
    sum = (sum * 31 + byte_at(t, i)) % 100003;
  }
  return 10 / (sum - 59368);
}

fn gives(n: Int) -> Int
  example gives(8) == 1
{
  if n != 8 {
    return 0;
  }
  return use_t(\"123456789\"[0..n]);
}

fn cell(board: Board) -> Int {
  return 10 / (board.cells[0] - 9);
}

fn weigh(read kinds: List<Kind>) -> Int {
  var sum = 0;
  for kind in kinds {
    let weight = match kind {
      Kind.Empty => 1,
      Kind.Full { item } => item.count % 1000 * 7919 + item.price % 1000,
    };
    sum = sum + weight;
  }
  return 10 / (sum - 39597);
}

fn loads(n: Int) -> Int
  example loads(3) == 0
  example loads(5) == 0
{
  return weigh(list [Kind.Full { item: Item { count: n, price: 2 } }]);
}

fn main()
  effects Console
{
  print(alone(4));
}
";

/// What changes, the old text, the new one, and the functions that run again.
type Case = (&'static str, &'static str, &'static str, &'static [&'static str]);

const DEEP: &[&str] = &["deep", "middle", "top"];

const RUNS_AGAIN: &[Case] = &[
    ("nothing", "", "", &[]),
    ("a line above", "fn deep(", "// new\n\nfn deep(", &[]),
    ("a comment behind a function", "return 10 / (n - 3);\n}", "return 10 / (n - 3);\n} // new", &[]),
    ("a body two calls away", "(item.count - STEP)", "(item.count - STEP - 1)", DEEP),
    ("a comment in a body", "  return deep(item);", "  // new\n  return deep(item);", &["middle", "top"]),
    ("a contract two calls away", "requires item.price > 1\n", "requires item.price > 2\n", DEEP),
    ("a rule two calls away that is broken", "requires item.price > 1\n", "requires item.price > 5\n", DEEP),
    ("a constant", "STEP = LIMIT / 8", "STEP = LIMIT / 4", DEEP),
    ("a constant of a constant", "LIMIT = 40", "LIMIT = 80", DEEP),
    ("a constant with the same value", "STEP = LIMIT / 8", "STEP = 5", &[]),
    ("a character with the same value", "STEP = LIMIT / 8", "STEP = '\\u'", DEEP),
    ("the order of the fields", "  count: Int,\n  price: Int,\n", "  price: Int,\n  count: Int,\n", &["deep", "middle", "top", "holds", "weigh", "loads"]),
    ("a comment in a struct", "  count: Int,\n", "  count: Int, // new\n", &[]),
    ("the order of the variants", "  Empty,\n  Full { item: Item },\n", "  Full { item: Item },\n  Empty,\n", &["top", "holds", "weigh", "loads"]),
    ("a constant that is only the length of an array", "SIZE = 4", "SIZE = 5", &["cell"]),
    ("a type with type parameters", "  first: A,\n  second: B,\n", "  second: B,\n  first: A,\n", &["first", "uses_first"]),
    ("a body with type parameters", "pair.second == 6", "pair.second >= 6", &["first", "uses_first"]),
    ("one of a circle", "return 10 / (n + 4)", "return 10 / (n + 5)", &["ping", "pong"]),
    ("the other of a circle", "return 7;", "return 8;", &["ping", "pong"]),
    ("the arguments from an example", "example gives(8) == 1", "example gives(7) == 0", &["use_t", "gives"]),
    ("the body that makes such arguments", "[0..n]", "[0..n + 1]", &["use_t", "gives"]),
    ("another text of equal length", "\"123456789\"", "\"223456789\"", &["use_t", "gives"]),
    ("another part of a list", "loads(3)", "loads(4)", &["weigh", "loads"]),
    ("a second example", "loads(5)", "loads(6)", &["weigh", "loads"]),
    ("two examples in the other order", "loads(3) == 0\n  example loads(5)", "loads(5) == 0\n  example loads(3)", &["weigh", "loads"]),
    ("a new name", "alone(", "solo(", &["solo", "main"]),
    ("a public function", "fn alone(", "pub fn alone(", &["alone", "main"]),
    ("a new function", "fn alone(", "fn more(n: Int) -> Int {\n  return n / n;\n}\n\nfn alone(", &["more"]),
    ("a removed function", "fn gives(n: Int) -> Int\n  example gives(8) == 1\n{\n  if n != 8 {\n    return 0;\n  }\n  return use_t(\"123456789\"[0..n]);\n}\n", "", &["use_t"]),
];

fn replaced(text: &str, old: &str, new: &str) -> String {
    assert!(text.contains(old), "{old:?} is not there");
    // `\u` stands for a character that a table in Rust shows badly.
    if old.is_empty() { text.to_string() } else { text.replace(old, &new.replace("\\u", "\u{5}")) }
}

#[test]
fn a_change_runs_only_the_functions_that_it_reaches() {
    for (what, old, new, again) in RUNS_AGAIN {
        let f = Folder::new("again");
        assert_eq!(f.ran(SHOP).len(), 15, "{what}: the first check");
        let text = replaced(SHOP, old, new);
        assert_eq!(f.ran(&text), *again, "{what}");
        assert_eq!(f.ran(&text), [""; 0], "{what}: the second check");
        // The results of the old text are still there.
        assert_eq!(f.ran(SHOP), [""; 0], "{what}: back again");
    }
}

/// Moves a function to the start. The first function that finds a bug tells of it, so another
/// report stays, but no result changes.
#[test]
fn an_order_is_no_part_of_a_result() {
    let f = Folder::new("order");
    let p = program(SHOP);
    let before = f.check(&p, &options("t.vet", 0, None, 2)).1;
    let mut texts: Vec<&str> = p.items.iter().map(|(_, at)| &SHOP[at.start as usize..at.end as usize]).collect();
    texts.reverse();
    let turned = program(&texts.join("\n\n"));
    let (ran, after) = f.check(&turned, &options("t.vet", 0, None, 2));
    assert_eq!(ran, [""; 0]);
    assert_ne!(before, after);
}

/// Each of these has results of its own, and none removes those of the others.
#[test]
fn a_seed_and_a_version_have_their_own_results() {
    let f = Folder::new("seed");
    let p = program(SHOP);
    let (zero, one) = (options("t.vet", 0, None, 2), options("t.vet", 1, None, 2));
    let first = f.check(&p, &zero);
    let other = f.check(&p, &one);
    assert_eq!((first.0.len(), other.0.len()), (15, 15));
    assert_ne!(first.1, other.1, "the seed changes nothing, so this test cannot see it");
    assert_eq!(f.check_as("another version", &p, &zero).0.len(), 15);
    for opts in [&zero, &one] {
        assert_eq!(f.check(&p, opts).0, [""; 0]);
    }
    // A single function has the same result as in a check of all.
    assert_eq!(f.check(&p, &options("t.vet", 0, Some("use_t"), 1)).0, [""; 0]);
    let changed = program(&SHOP.replace("(n - 3)", "(n - 2)"));
    assert_eq!(f.check(&changed, &options("t.vet", 0, Some("alone"), 1)).0, ["alone"]);
    assert_eq!(f.check(&changed, &zero).0, ["main"]);
}

/// The replay line has the path as it was typed.
#[test]
fn the_path_is_no_part_of_a_result() {
    let f = Folder::new("path");
    let p = program(SHOP);
    f.check(&p, &options("t.vet", 0, None, 2));
    for file in ["./t.vet", "other folder/t.vet", "it's.vet"] {
        let (ran, out) = f.check(&p, &options(file, 0, None, 2));
        assert_eq!(ran, [""; 0]);
        let shown = file.strip_suffix(".vet").expect("a file").replace('\'', "'\\''");
        assert!(out.contains(&format!("{shown}.alone")), "{out}");
    }
}

/// Old results stay for a while, but not without end.
#[test]
fn the_index_does_not_grow_without_end() {
    let f = Folder::new("grow");
    let size = || f.cache().get(&entry_name(VERSION, &f.file().canonicalize().expect("it is there"))).expect("an index").len();
    f.ran(SHOP);
    let first = size();
    for n in 100..160 {
        assert_eq!(f.ran(&SHOP.replace("LIMIT = 40", &format!("LIMIT = {}", n * 8))), DEEP);
    }
    assert!(size() < first * 12, "{first} {}", size());
}

/// Every kind of report has a form in the index: the second check runs nothing. A program with
/// several files has no index.
#[test]
fn each_program_of_the_repository_is_remembered() {
    let (mut folders, mut count) = (vec![Path::new(env!("CARGO_MANIFEST_DIR")).join("programs")], 0);
    while let Some(dir) = folders.pop() {
        for path in std::fs::read_dir(dir).expect("a folder").map(|e| e.expect("readable").path()) {
            if path.is_dir() {
                folders.push(path);
            } else if path.extension().is_some_and(|e| e == "vet") {
                let (_, ast) = vet::files::load(&path.to_string_lossy(), std::fs::read(&path).expect("readable"));
                let Some(p) = ast.ok().filter(|ast| ast.files.len() == 1).and_then(|ast| check_types(&ast).ok()) else { continue };
                let f = Folder::new("each");
                f.check(&p, &options("t.vet", 0, None, 4));
                assert_eq!(f.check(&p, &options("t.vet", 0, None, 4)).0, [""; 0], "{}", path.display());
                count += 1;
            }
        }
    }
    assert!(count > 50, "{count}");
}

/// The search for circles must not recurse, or a long chain would use up the stack.
#[test]
fn a_long_chain_of_calls_works() {
    let f = Folder::new("chain");
    let mut text = "fn f0(n: Int) -> Int {\n  return n;\n}\n".to_string();
    for i in 1..20_000 {
        text += &format!("fn f{i}(n: Int) -> Int {{\n  return f{}(n);\n}}\n", i - 1);
    }
    let one = |text: &str| f.check(&program(text), &options("t.vet", 0, Some("f19999"), 1)).0;
    assert_eq!(one(&text), ["f19999"]);
    assert_eq!(one(&text), [""; 0]);
    assert_eq!(one(&text.replacen("return n;", "return n + 0;", 1)), ["f19999"]);
}

// ---------------------------------------------------------------- damage

/// An index that is damaged behind the check of the cache, as a mistake in the format would make
/// it. Each cut and each changed byte gives a right answer or runs the function again.
#[test]
fn a_damaged_index_only_costs_time() {
    let f = Folder::new("damage");
    let text = "fn f(n: Int) -> Int\n  requires n >= 0\n{\n  let zero = 0;\n  if n == 5 {\n    return g(zero);\n  }\n  return n + 1;\n}\nfn g(n: Int) -> Int {\n  return 10 / n;\n}\nfn h(n: Int) -> Int\n  requires n >= 0\n{\n  return 10 / n;\n}\n";
    let p = program(text);
    let opts = options("t.vet", 0, None, 1);
    let want = f.check(&p, &opts).1;
    assert!(want.contains("created") && want.contains("`requires` on line"), "{want}");
    let name = entry_name(VERSION, &f.file().canonicalize().expect("it is there"));
    let index = f.cache().get(&name).expect("an index");
    let try_it = |bytes: &[u8]| {
        let cache = f.cache();
        cache.put(&name, bytes);
        let store = Store::open(&cache, VERSION, &f.file()).expect("a safe folder");
        // A changed letter or number can be in a remembered text. The cache finds that, and this
        // test goes around it. Here only a crash counts, also when the reports are printed.
        shown(&verify_with(&p, &opts, Some(&store)).expect("right options"), "t.vet", text)
    };
    for end in 0..index.len() {
        assert_eq!(try_it(&index[..end]), want, "cut at {end}");
    }
    for at in 0..index.len() {
        for new in [0, 255, index[at] ^ 1] {
            let mut bytes = index.clone();
            bytes[at] = new;
            try_it(&bytes);
        }
    }
    assert_eq!(try_it(&[index.clone(), index.clone()].concat()), want);
    assert_eq!(try_it(b"something else"), want);
}

/// The same for the file: here the cache finds each damage, so the output is always right.
#[test]
fn a_damaged_file_only_costs_time() {
    let dir = folder("file");
    std::fs::write(dir.join("t.vet"), SHOP).expect("writable");
    std::fs::write(dir.join("other.vet"), SHOP.replace("(n - 3)", "(n - 2)")).expect("writable");
    let run = |file: &str| end(&vet_command(&dir, &["check", file]).output().expect("vet runs"));
    let entries = || -> Vec<PathBuf> {
        let all = std::fs::read_dir(dir.join("cache/vet-cache")).expect("a folder").map(|e| e.expect("readable").path());
        all.filter(|p| p.extension().is_some_and(|e| e == "vet-part")).collect()
    };
    let want = run("t.vet");
    let index = entries().pop().expect("an index");
    let bytes = std::fs::read(&index).expect("readable");
    run("other.vet");
    let other = entries().into_iter().find(|p| *p != index).expect("an index for each file");
    let foreign = std::fs::read(other).expect("readable");
    let middle = bytes.len() / 2;
    let changed = [&bytes[..middle], &[bytes[middle] ^ 1], &bytes[middle + 1..]].concat();
    for damage in [vec![], bytes[..middle].to_vec(), changed, foreign, b"vet-c 1\n".to_vec()] {
        std::fs::write(&index, damage).expect("writable");
        assert_eq!(run("t.vet"), want);
        assert_eq!(std::fs::read(&index).expect("readable"), bytes, "the index is repaired");
    }
    std::fs::remove_file(&index).expect("it is there");
    std::fs::create_dir(&index).expect("a folder in its place");
    assert_eq!(run("t.vet"), want);
}

// ---------------------------------------------------------------- the command

/// The output, `--json` and the exit code with an empty and a full store, with none, and for
/// each number of jobs. Also for a program without an error, one that does not compile, and
/// the modes that do not use the store and so leave no folder.
#[test]
fn the_command_prints_the_same() {
    let clean = "fn f(n: Int) -> Bool {\n  return n == 1;\n}\n";
    let p = program(SHOP);
    let all = shown(&verify(&p, &options("t.vet", 0, None, 1)).expect("right options"), "t.vet", SHOP);
    let token = all.split_once("vet check t.alone --replay ").expect("`alone` has a bug").1.split_whitespace().next().expect("a token");
    let replay = ["t.alone", "--replay", token];
    for (name, text) in [("bugs", SHOP), ("clean", clean), ("compile", "fn f() -> Int {\n}\n")] {
        let dir = folder(&format!("command-{name}"));
        std::fs::write(dir.join("t.vet"), text).expect("writable");
        for args in [&["t.vet"][..], &["t.vet", "--json"], &["t.vet", "--seed", "9"], &["t.f"], &["t.alone"], &["t.vet", "--examples-only"], &replay] {
            let run = |jobs: &str, cache: &str| -> End {
                end(&vet_command(&dir, &[&["check"], args, &["--jobs", jobs]].concat()).env("VET_CACHE", cache).output().expect("vet runs"))
            };
            let want = run("1", "");
            let opens_it = name != "compile" && !args.contains(&"--replay") && !args.contains(&"--examples-only");
            if name == "bugs" && args.contains(&"--replay") {
                assert!(want.0.contains("division by zero: 10 / (n - 3)"), "{want:?}");
            }
            for jobs in ["1", "3", "10"] {
                let cache = dir.join(format!("cache-{jobs}"));
                let _ = std::fs::remove_dir_all(&cache);
                for state in ["empty", "full", "full again"] {
                    assert_eq!(run(jobs, cache.to_str().expect("UTF-8")), want, "{name} {args:?}, {jobs} jobs, {state}");
                }
                assert_eq!(cache.exists(), opens_it, "{name} {args:?}");
            }
        }
    }
}

/// Another value of each kind of constant runs its user again.
#[test]
fn a_constant_of_each_kind() {
    for (ty, use_it, old, new) in [
        ("Int", "n == C", "1", "2"),
        ("Int", "n == C", "'a'", "'b'"),
        ("Float", "to_float(n) == C", "0.5", "0.25"),
        ("Text", "to_text(n) == C", "\"a\"", "\"b\""),
        ("Bool", "(n == 1) == C", "true", "false"),
    ] {
        let f = Folder::new("constant");
        let text = |value: &str| format!("const C = {value};\n\nfn f(n: Int) -> Bool {{\n  return {use_it};\n}}\n");
        for (value, again) in [(old, &["f"][..]), (new, &["f"]), (old, &[])] {
            assert_eq!(f.ran(&text(value)), again, "{ty} {value}");
        }
    }
}

/// Several `vet check` work on the same index. The last one that writes wins, and all are right.
#[test]
fn several_checks_at_the_same_time() {
    let dir = folder("together");
    let texts: Vec<String> = (0..4).map(|n| SHOP.replace("(n - 3)", &format!("(n - {n})"))).collect();
    std::fs::write(dir.join("t.vet"), SHOP).expect("writable");
    let start = |cache: &str| -> Vec<std::process::Child> {
        // A link for each text would be another index, so all of them read the same file.
        (0..8).map(|n| {
            let mut c = vet_command(&dir, &["check", "t.vet", "--seed", &(n % 3).to_string()]);
            c.env("VET_CACHE", dir.join(cache)).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped());
            c.spawn().expect("vet runs")
        }).collect()
    };
    let without = |seed: usize| end(&vet_command(&dir, &["check", "t.vet", "--seed", &seed.to_string()]).env("VET_CACHE", "").output().expect("vet runs"));
    for text in texts {
        std::fs::write(dir.join("t.vet"), text).expect("writable");
        let want: Vec<End> = (0..3).map(without).collect();
        for (n, child) in start("cache").into_iter().enumerate() {
            assert_eq!(end(&child.wait_with_output().expect("it ends")), want[n % 3]);
        }
    }
    let left = std::fs::read_dir(dir.join("cache/vet-cache")).expect("a folder").filter(|e| e.as_ref().expect("readable").path().extension().is_some_and(|x| x == "vet-tmp")).count();
    assert_eq!(left, 0);
}

// ---------------------------------------------------------------- random changes

/// More than `SHOP`: lists, texts, errors, more bugs that a caller finds, and names in contracts.
const MARKET: &str = "\
const DASH = '-';
const MOST = 12;
const WORD = \"stop\";

error MarketError {
  Missing,
  TooMany { count: Int },
}

struct Line {
  start: Int,
  size: Int,
}

struct Stall {
  id: Int,
  lines: List<Line>,
  name: Text,
}

fn half(n: Int) -> Int
  ensures result < 6
{
  return n / 2;
}

fn is_small(n: Int) -> Bool {
  return half(n) < MOST;
}

fn end_of(line: Line) -> Int
  requires is_small(line.start)
{
  return line.start + 100 / (line.size - 4);
}

fn longest(read lines: List<Line>) -> Int
  example longest(list [Line { start: 1, size: 5 }, Line { start: 2, size: 14 }]) == 101
{
  var most = 0;
  for line in lines {
    if is_small(line.start) && end_of(line) > most {
      most = end_of(line);
    }
  }
  return most;
}

fn part(read text: Text, line: Line) -> Text
  requires line.start >= 0 && line.size >= 0
{
  return copy(text[line.start..line.start + line.size]);
}

fn is_flag(read text: Text) -> Bool
  example is_flag(\"-x\")
{
  return byte_at(text, 0) == DASH;
}

fn count_flags(read words: List<Text>) -> Int
  example count_flags(list [\"-a\", \"b\"]) == 1
{
  var count = 0;
  for word in words {
    if word == WORD {
      return count;
    }
    if is_flag(word) {
      count = count + 1;
    }
  }
  return count;
}

fn check(read stall: Stall) -> Int
  errors MarketError
{
  if len(stall.lines) == 0 {
    fail MarketError.Missing;
  }
  if len(stall.lines) > 3 {
    fail MarketError.TooMany { count: len(stall.lines) };
  }
  return longest(stall.lines) / stall.id;
}

fn safe(read stall: Stall) -> Int {
  return check(stall) catch {
    MarketError.Missing => 0,
    MarketError.TooMany { count } => 10 / (count - 5),
  };
}

fn last<T>(read items: List<T>) -> T {
  return copy(items[len(items) - 1]);
}

fn last_name(read stalls: List<Stall>) -> Text
  requires len(stalls) > 0
{
  let stall = last(stalls);
  return part(stall.name, Line { start: 0, size: 2 });
}

fn even(n: Int) -> Bool {
  if n <= 0 {
    return n == 0;
  }
  return odd(n - 1);
}

fn odd(n: Int) -> Bool {
  if n == 0 {
    return 1 / n == 1;
  }
  return even(n - 1);
}
";

/// Maps in parameters, results and examples, with a struct and a text as keys.
const PANTRY: &str = "\
const FIRST = 7;

enum Shelf {
  Top,
  Low,
}

struct Place {
  shelf: Shelf,
  row: Int,
}

fn count(read names: List<Text>) -> Map<Text, Int>
  example count(list [\"rice\", \"tea\", \"rice\"]) == map [\"tea\": 1, \"rice\": 2]
{
  var counts = map<Text, Int> [];
  for name in names {
    if has(counts, name) {
      counts[name] = counts[name] + 1;
    } else {
      insert(edit counts, copy(name), 1);
    }
  }
  return counts;
}

fn most(read counts: Map<Text, Int>) -> Int
  ensures result >= 0
{
  var best = 0;
  for name in counts {
    if counts[name] > best {
      best = counts[name];
    }
  }
  return best;
}

fn room(read used: Map<Place, Text>, place: Place) -> Int
  requires place.row < 9
{
  if has(used, place) {
    return 10 / (place.row - FIRST);
  }
  return len(used);
}

fn put(edit used: Map<Place, Text>, place: Place, read name: Text)
  ensures len(used) == old(len(used)) + 1
  example put(edit map [Place { shelf: Shelf.Top, row: 1 }: \"tea\"], Place { shelf: Shelf.Low, row: 1 }, \"rice\")
{
  insert(edit used, place, copy(name));
}

fn take_out(edit counts: Map<Text, Int>, read name: Text) -> Int {
  return match remove(edit counts, name) {
    Option.Some { value } => 10 / (value + 1),
    Option.None => most(counts) / 2,
  };
}

fn all(read names: List<Text>) -> Int {
  return 10 / (most(count(names)) - 2);
}
";

/// Types with a limit, also in functions that only get a value of one from somewhere else. `late`
/// fails for one value of `Hour`, which comes from an example, and only `LAST` and `Hour` decide
/// whether this argument and the value behind it exist. `asked` fails for 21, and its signature does
/// not say that it depends on `Hour`.
const CLOCK: &str = "\
const LAST = 23;
const STEP = 15;

type Hour = Int where self >= 0 && self <= LAST;

type Quarter = Int where self % STEP == 0 && self >= 0 && self < 60;

type Size = Int where self > 2 || self == 0;

struct Time {
  hour: Hour,
  minute: Quarter,
}

enum Alarm {
  Off,
  At { time: Time },
}

fn later(time: Time) -> Time {
  return Time { hour: time.hour + 1, minute: time.minute };
}

fn wrapped(time: Time) -> Time
  ensures result.minute == time.minute
{
  var hour = Int(time.hour) + 1;
  if hour == 24 {
    hour = 0;
  }
  return Time { hour: hour, minute: time.minute };
}

fn minutes(time: Time) -> Int
  ensures result < 1440
{
  return time.hour * 60 + time.minute;
}

fn late(alarm: Alarm) -> Int {
  return match alarm {
    Alarm.Off => 0,
    Alarm.At { time } => 10 / (minutes(time) - 1335),
  };
}

fn asked(n: Int) -> Int {
  return match Hour.from(n) { Option.Some { value } => 10 / (value - 21), Option.None => n % 7 };
}

fn sets(hour: Int) -> Int
  example sets(22) == 2
{
  if hour != 22 {
    return 0;
  }
  return late(Alarm.At { time: Time { hour: hour, minute: 15 } }) + 2;
}

fn sizes(read all: List<Size>) -> Int {
  var sum = 0;
  for size in all {
    sum = sum + size % 50;
  }
  return 20 / (sum - 9);
}

fn counts(read rooms: Map<Hour, Int>, hour: Hour) -> Int {
  if has(rooms, hour) {
    return 10 / (hour - 7);
  }
  return len(rooms);
}

fn largest<T>(read items: List<T>, read other: T) -> T
  where T: Order
{
  var best = copy(other);
  for item in items {
    if item > best {
      best = copy(item);
    }
  }
  return best;
}

fn last_hour(read times: List<Time>) -> Hour {
  var hours = list<Hour> [];
  for time in times {
    push(edit hours, time.hour);
  }
  return largest(hours, 5);
}
";

fn is_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// The text with another word in place of each `old`, inside `at`.
fn renamed(text: &str, at: Span, old: &str, new: &str) -> String {
    let (from, to) = (at.start as usize, at.end as usize);
    let mut out = text[..from].to_string();
    let mut rest = from;
    for (i, _) in text[from..to].match_indices(old).map(|(i, t)| (from + i, t)) {
        let is_whole = !text[..i].bytes().last().is_some_and(is_word) && !text[i + old.len()..].bytes().next().is_some_and(is_word);
        if is_whole {
            out += &text[rest..i];
            out += new;
            rest = i + old.len();
        }
    }
    out + &text[rest..]
}

struct Changes {
    rng: Rng,
    history: Vec<String>,
    count: usize,
}

impl Changes {
    fn pick<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        if items.is_empty() { None } else { items.get(self.rng.below(items.len() as u64) as usize) }
    }

    /// Another number in place of one inside `at`.
    fn number(&mut self, text: &str, at: Span) -> Option<String> {
        let bytes = text.as_bytes();
        let starts: Vec<usize> = (at.start as usize..at.end as usize).filter(|i| bytes[*i].is_ascii_digit() && (*i == 0 || !is_word(bytes[i - 1]))).collect();
        let from = *self.pick(&starts)?;
        let to = from + bytes[from..].iter().take_while(|b| b.is_ascii_digit()).count();
        let new = if self.rng.below(4) == 0 { self.rng.below(300) } else { self.rng.below(12) };
        Some(format!("{}{new}{}", &text[..from], &text[to..]))
    }

    /// A place where a line begins, inside `at` but not at its start.
    fn line(&mut self, text: &str, at: Span) -> Option<usize> {
        let starts: Vec<usize> = text[at.start as usize..at.end as usize].match_indices('\n').map(|(i, _)| at.start as usize + i + 1).collect();
        self.pick(&starts).copied()
    }

    /// One change of the text, right or not. `None` if this kind has no place.
    fn one(&mut self, text: &str, p: &Program) -> Option<(&'static str, String)> {
        self.count += 1;
        let n = self.count;
        let at_of = |name: &str| p.items.iter().find(|(item, _)| item == name).map(|(_, at)| *at);
        let functions: Vec<(String, Span)> = p.funcs[..p.declared as usize].iter().map(|f| (f.name.clone(), at_of(&f.name).expect("an item"))).collect();
        let others: Vec<(String, Span)> = p.items.iter().filter(|(name, _)| !functions.iter().any(|(f, _)| f == name)).cloned().collect();
        let (limits, others): (Vec<_>, Vec<_>) = others.into_iter().partition(|(name, _)| p.limits.iter().any(|l| l.name == *name));
        let (consts, types): (Vec<_>, Vec<_>) = others.into_iter().partition(|(name, at)| p.const_named(name, *at).is_some());
        let (name, at) = self.pick(&functions)?.clone();
        let (from, to) = (at.start as usize, at.end as usize);
        let lines_with = |words: &[&str]| -> Vec<(usize, usize)> {
            let mut start = from;
            text[from..to].split_inclusive('\n').map(|line| { start += line.len(); (start - line.len(), start) }).filter(|(a, b)| words.iter().any(|w| text[*a..*b].starts_with(w))).collect()
        };
        Some(match self.rng.below(if limits.is_empty() { 22 } else { 28 }) {
            0..=2 => ("body", self.number(text, at)?),
            3 => {
                const SAME: [&[&str]; 4] = [&[" < ", " <= ", " > ", " >= ", " == ", " != "], &[" + ", " - ", " * ", " / ", " % "], &[" && ", " || "], &[" 0 ", " 1 "]];
                let found: Vec<(usize, &str, &[&str])> = SAME.iter().flat_map(|all| all.iter().flat_map(move |op| text[from..to].match_indices(op).map(move |(i, _)| (from + i, *op, *all)))).collect();
                let (i, old, all) = *self.pick(&found)?;
                let new = self.pick(all)?;
                ("operator", format!("{}{new}{}", &text[..i], &text[i + old.len()..]))
            }
            4 => {
                let i = self.line(text, at)?;
                ("comment", format!("{}  // note {n}\n{}", &text[..i], &text[i..]))
            }
            5 => ("new line", format!("{}{}{}", &text[..from], ["\n", "// above\n", "\n\n"][n % 3], &text[from..])),
            6 | 7 => {
                let params: Vec<String> = p.funcs.iter().find(|f| f.name == name)?.params.iter().filter(|l| l.ty == vet::typed::INT).map(|l| l.name.clone()).collect();
                let param = self.pick(&params)?.clone();
                if self.rng.below(3) == 0 {
                    return Some(("signature", renamed(text, at, &param, &format!("{param}{n}"))));
                }
                let (i, _) = *lines_with(&["  requires", "  ensures", "  example", "{"]).first()?;
                let op = ["<", ">", "!=", ">="][self.rng.below(4) as usize];
                ("signature", format!("{}  requires {param} {op} {}\n{}", &text[..i], self.rng.below(20), &text[i..]))
            }
            8 => {
                let (a, b) = *self.pick(&lines_with(&["  requires", "  ensures"]))?;
                ("no contract", format!("{}{}", &text[..a], &text[b..]))
            }
            9 | 10 => {
                let (_, at) = *self.pick(&types)?;
                let mut lines: Vec<&str> = text[at.start as usize..at.end as usize].split('\n').collect();
                let i = 1 + self.rng.below(lines.len() as u64 - 2) as usize;
                let next = if i > 1 { i - 1 } else { (i + 1).min(lines.len() - 2) };
                lines.swap(i, next);
                ("struct", format!("{}{}{}", &text[..at.start as usize], lines.join("\n"), &text[at.end as usize..]))
            }
            11 | 12 => {
                let (_, at) = *self.pick(&consts)?;
                ("constant", self.number(text, at)?)
            }
            13 | 20 | 21 => {
                let all: Vec<(usize, usize)> = lines_with(&["  example"]);
                let (a, b) = *self.pick(&all)?;
                match self.rng.below(3) {
                    0 => ("example", format!("{}{}", &text[..a], &text[b..])),
                    1 => ("example", format!("{}{}", &text[..b], &text[a..])),
                    _ => ("example", self.number(text, Span { start: a as u32, end: b as u32 })?),
                }
            }
            14 => {
                let new = if self.rng.below(3) == 0 { "copied".to_string() } else { format!("{name}_more") };
                ("new function", format!("{}{}\n\n{}", &text[..from], renamed(&text[from..to], Span { start: 0, end: (to - from) as u32 }, &name, &format!("{new}{n}")), &text[from..]))
            }
            15 => ("removed function", format!("{}{}", &text[..from], text[to..].trim_start_matches('\n'))),
            16 => {
                let (name, _) = self.pick(&p.items)?;
                ("new name", renamed(text, Span { start: 0, end: text.len() as u32 }, name, &format!("{name}{}", n % 10)))
            }
            17 => {
                let (_, other) = *self.pick(&functions)?;
                let to_place = other.start as usize;
                if (from..to).contains(&to_place) {
                    return None;
                }
                let (a, b) = (from.min(to_place), from.max(to_place));
                let moved = format!("{}\n\n", &text[from..to]);
                ("moved function", if to_place < from {
                    format!("{}{moved}{}{}", &text[..a], &text[a..from], text[to..].trim_start_matches('\n'))
                } else {
                    format!("{}{}{moved}{}", &text[..a], text[to..b].trim_start_matches('\n'), &text[b..])
                })
            }
            22..=27 if !limits.is_empty() => {
                let (_, at) = *self.pick(&limits)?;
                let (from, to) = (at.start as usize, at.end as usize);
                match self.rng.below(3) {
                    0 => ("limit", self.number(text, at)?),
                    1 => ("limit", format!("{} && self != {};{}", &text[..to - 1], self.rng.below(12), &text[to..])),
                    _ => {
                        let found: Vec<(usize, &str)> = [" < ", " <= ", " > ", " >= ", " == ", " && ", " || "].iter().flat_map(|op| text[from..to].match_indices(op).map(move |(i, op)| (from + i, op))).collect();
                        let (i, old) = *self.pick(&found)?;
                        let new = if old == " && " { " || " } else if old == " || " { " && " } else { *self.pick(&[" < ", " <= ", " > ", " >= ", " == ", " != "])? };
                        ("limit", format!("{}{new}{}", &text[..i], &text[i + old.len()..]))
                    }
                }
            }
            _ => ("older text", self.pick(&self.history.clone())?.clone()),
        })
    }
}

#[test]
fn random_changes_print_the_same() {
    let number = |name: &str, usual: usize| std::env::var(name).map_or(usual, |n| n.parse().expect("a number"));
    let (count, seed) = (number("VET_CHANGES", 360), number("VET_SEED", 1));
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let read = |file: &str| std::fs::read_to_string(root.join(file)).expect("a program of the repository");
    let programs = [SHOP.to_string(), MARKET.to_string(), read("programs/bugs/27_initial.vet"), read("programs/bugs/06_win_rate.vet"), PANTRY.to_string(), CLOCK.to_string()];
    let kinds = std::sync::Mutex::new(BTreeMap::<&str, [usize; 3]>::new());
    let ran = std::sync::Mutex::new([0; 3]);
    std::thread::scope(|scope| {
        for (number, start) in programs.iter().enumerate() {
            let (kinds, ran, programs) = (&kinds, &ran, &programs);
            scope.spawn(move || {
                let f = Folder::new(&format!("random-{number}"));
                let mut changes = Changes { rng: Rng::new((seed * 100 + number) as u64), history: vec![], count: 0 };
                let mut text = start.clone();
                let mut p = program(&text);
                f.check(&p, &options("t.vet", 0, None, 1));
                for step in 0..count / programs.len() {
                    // After many changes little is left of a program.
                    if step % 40 == 39 {
                        text = start.clone();
                        p = program(&text);
                        changes.history.clear();
                    }
                    let (kind, new, new_p) = (0..500).find_map(|_| {
                        let (kind, new) = changes.one(&text, &p)?;
                        Some((kind, right(&new).filter(|p| new != text && p.declared > 1)?, new)).map(|(kind, p, new)| (kind, new, p))
                    }).expect("one of many changes is right");
                    changes.history.push(std::mem::replace(&mut text, new));
                    p = new_p;
                    let file = ["t.vet", "./t.vet"][step % 2];
                    let seed = u64::from(changes.rng.below(6) == 0);
                    let name = changes.pick(&p.funcs[..p.declared as usize]).expect("a function").name.clone();
                    let only = (changes.rng.below(8) == 0).then_some(name.as_str());
                    let (again, _) = f.check(&p, &options(file, seed, only, 1 + step % 3));
                    let mut kinds = kinds.lock().expect("no panic");
                    let entry = kinds.entry(kind).or_default();
                    entry[0] += 1;
                    entry[1] += usize::from(!again.is_empty());
                    entry[2] += usize::from(only.is_none() && again.len() < p.declared as usize);
                    let mut ran = ran.lock().expect("no panic");
                    ran[0] += 1;
                    ran[1] += again.len();
                    ran[2] += if only.is_some() { 1 } else { p.declared as usize };
                }
            });
        }
    });
    let (kinds, ran) = (kinds.into_inner().expect("no panic"), ran.into_inner().expect("no panic"));
    println!("{} changes, {} of {} functions ran: {kinds:?}", ran[0], ran[1], ran[2]);
    assert!(kinds.len() == 15 && ran[1] * 2 < ran[2] && ran[1] > ran[0] / 2, "{kinds:?} {ran:?}");
}

/// The version comes from the source of the compiler (`build.rs`). A number that a person must
/// change would be forgotten, and then a new compiler prints the results of the old one.
#[test]
fn the_version_is_a_hash_of_the_source() {
    assert!(VERSION.len() == 16 && VERSION.bytes().all(|b| b.is_ascii_hexdigit()), "{VERSION}");
}
