// Tests that `vet check` of a program with several files prints the same with remembered results
// as without them, and that a change runs exactly what it can reach.
//
// Related: tests/store.rs (the same for one file), src/remember.rs, src/cli.rs (`check_file`),
// tests/files.rs (programs with several files without a store).
//
// `random_changes_print_the_same` is the most important one. `VET_CHANGES=5000 cargo test --test
// store_files random` makes more changes than the usual run, and `VET_SEED=7` makes others. A
// change can break the program, and the next ones can repair it, because an agent works like that.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::sync::Mutex;

use common::{end, folder, vet_command};
use vet::cache::Cache;
use vet::cli::{check_file, Printed, Work};
use vet::files::SETTLED;
use vet::inputs::Rng;
use vet::lexer::Source;
use vet::parser::parse;
use vet::verify::CheckOptions;

/// Files by their path in the folder of the program.
type Texts = BTreeMap<String, String>;

const NUM: &str = "\
pub const LIMIT = 40;
pub const STEP = LIMIT / 8;
pub const COUNT = 3;

pub struct Item {
  count: Int,
  price: Int,
}

fn less(n: Int) -> Int {
  return n % 1000 - STEP;
}

pub fn share(item: Item) -> Int
  requires item.price > 1
{
  return item.price / less(item.count);
}

pub fn size(n: Int) -> Int {
  return n % 7;
}
";

const LEFT: &str = "\
use ../base/num;

pub const SIZE = 3;

pub struct Token {
  size: Int,
  item: num.Item,
}

pub error Bad {
  Low,
  High { n: Int },
}

pub fn step(n: Int) -> Int {
  return n % 100 + 1;
}

pub fn token(n: Int) -> Token
  errors Bad
{
  if n < 0 {
    fail Bad.Low;
  }
  if n > 5000 {
    fail Bad.High { n: n };
  }
  return Token { size: step(n), item: num.Item { count: n, price: SIZE } };
}
";

/// The same names as in `LEFT`.
const RIGHT: &str = "\
pub const SIZE = 3;

pub struct Token {
  size: Int,
}

pub fn step(n: Int) -> Int {
  return n % 100 + 2;
}

pub fn token(n: Int) -> Token {
  return Token { size: step(n) * SIZE };
}
";

/// Nobody uses it at first. Its path is the prefix that others have for `base/num.vet`.
const OTHER_NUM: &str = "\
pub const LIMIT = 9;

pub fn one(n: Int) -> Int {
  return n % 3;
}
";

/// `both` always has a bug, and with `l` and `r` exchanged it has none. Only `odd` names
/// another file in the circle of `even` and `odd`, and only `Row` names `COUNT`. The fix for
/// `limited` has the prefix `num`.
const MID: &str = "\
use base/num;
use left/part as l;
use right/part as r;

pub fn both(n: Int) -> Int {
  return 10 / (l.step(n) - r.step(n) * 2 + 3 + n % 100);
}

fn size_of(n: Int) -> Int
  errors l.Bad
{
  let token = l.token(n)?;
  return num.share(token.item) + token.size;
}

pub fn price_of(count: Int) -> Int {
  return size_of(count) catch {
    l.Bad.Low => 0,
    l.Bad.High { n } => 10 / (n % 1000 - 777),
  };
}

pub fn pair(n: Int) -> r.Token {
  return r.token(n);
}

pub fn weigh(token: r.Token) -> Int
  requires token != r.token(5)
{
  return token.size;
}

fn even(n: Int) -> Int {
  if n < 1 || n > 30 {
    return 0;
  }
  return odd(n - 1);
}

fn odd(n: Int) -> Int {
  if n < 1 {
    return num.size(n);
  }
  return even(n - 1);
}

struct Row {
  cells: [Int; num.COUNT],
}

fn first_cell(row: Row) -> Int {
  return row.cells[0];
}

fn limited(n: Int) -> Int
  ensures result != num.LIMIT
{
  return n % 100;
}
";

/// `sum_of` fails only for the text \"12345678\", which only the example of `gives` makes.
const WORDS: &str = "\
pub fn sum_of(read text: Text) -> Int {
  var sum = 7;
  for i in 0..len(text) {
    sum = (sum * 31 + byte_at(text, i)) % 100003;
  }
  return 10 / (sum - 59368);
}

pub fn gives(n: Int) -> Int
  example gives(8) == 1
{
  if n != 8 {
    return 0;
  }
  return sum_of(\"123456789\"[0..n]);
}

pub fn last<T>(read items: List<T>) -> T
  requires len(items) > 0
{
  return copy(items[len(items) - 1]);
}

pub fn last_word(read words: List<Text>) -> Text {
  return last(words);
}
";

/// `unseen` has values of a type whose file it does not name. The fix for `weighed` names
/// `p.token`, and only the `use` line says that it is `p`.
const MAIN: &str = "\
use mid;
use words;
use right/part as p;

fn weighed(n: Int) -> Int {
  return mid.weigh(mid.pair(n));
}

fn stepped(n: Int) -> Int {
  return p.step(n);
}

fn run(n: Int) -> Int
  requires n >= 0
{
  return mid.both(n) + mid.price_of(n);
}

fn unseen(n: Int) -> Int {
  let tokens = list [mid.pair(n)];
  let token = words.last(tokens);
  return 10 / (token.size - 9);
}

fn alone(n: Int) -> Int {
  return 10 / (n - 3);
}

fn main()
  effects Console
{
  print(alone(4));
  print(unseen(8));
}
";

const TOOL: &str = "\
use words;
use base/num;

fn tool(n: Int) -> Int
  example tool(9) == 1
{
  return words.gives(n) + num.size(n) / 2;
}
";

fn shop() -> Texts {
    [("base/num.vet", NUM), ("num.vet", OTHER_NUM),("left/part.vet", LEFT), ("right/part.vet", RIGHT), ("mid.vet", MID), ("words.vet", WORDS), ("main.vet", MAIN), ("tool.vet", TOOL)]
        .into_iter().map(|(name, text)| (name.to_string(), text.to_string())).collect()
}

/// A folder with a program and its results.
struct Folder {
    dir: PathBuf,
    /// What is on the disk.
    files: Texts,
}

impl Folder {
    fn new(name: &str) -> Folder {
        // The next check comes at once, and it must know the files by their stamps. The disks that
        // run tests count nanoseconds, so a change gives another stamp.
        SETTLED.store(0, Ordering::Relaxed);
        let dir = folder(name);
        Folder { dir, files: Texts::new() }
    }

    /// Writes only what differs.
    fn write(&mut self, files: &Texts) {
        for name in self.files.keys().filter(|name| !files.contains_key(*name)) {
            std::fs::remove_file(self.dir.join(name)).expect("it is there");
        }
        for (name, text) in files.iter().filter(|(name, text)| self.files.get(*name) != Some(text)) {
            let path = self.dir.join(name);
            std::fs::create_dir_all(path.parent().expect("a folder")).expect("writable");
            std::fs::write(path, text).expect("writable");
        }
        self.files = files.clone();
    }

    fn cache(&self) -> Cache {
        Cache::at(Some(self.dir.join("cache")), 100 << 20)
    }

    /// Checks with the store of this folder, compares with a check without it, and returns the
    /// functions that ran, without the folder.
    fn check(&self, file: &str, opts: CheckOptions, json: bool) -> (Vec<String>, Printed) {
        let (work, printed) = self.check_all(file, opts, json);
        (work.ran, printed)
    }

    fn work(&self, opts: CheckOptions) -> Work {
        self.check_all("main.vet", opts, false).0
    }

    fn check_all(&self, file: &str, opts: CheckOptions, json: bool) -> (Work, Printed) {
        let path = format!("{}/{file}", self.dir.display());
        let opts = |jobs: usize| CheckOptions { file: path.clone(), only: opts.only.clone(), replay: None, jobs, ..opts };
        let without = check_file(opts(2), json, || Cache::at(None, 0)).0;
        let (with, work) = check_file(opts(1), json, || self.cache());
        assert!(with == without, "with the store:\n{}{}{}\n\nwithout it:\n{}{}{}\n\n{:#?}", with.out, with.err, with.code, without.out, without.err, without.code, self.files);
        let folder = format!("{}/", self.dir.display());
        let short = |names: Vec<String>| names.iter().map(|name| name.replace(&folder, "")).collect();
        (Work { ran: short(work.ran), files: work.files.map(short) }, with)
    }

    fn ran(&self) -> Vec<String> {
        self.check("main.vet", options(), false).0
    }
}

fn options() -> CheckOptions {
    CheckOptions { file: String::new(), seed: 0, only: None, replay: None, examples_only: false, jobs: 1 }
}

// ---------------------------------------------------------------- what runs again

/// What changes, the changes (a file, the old text, the new one), and what runs again.
type Case = (&'static str, &'static [(&'static str, &'static str, &'static str)], &'static [&'static str]);

const ALL: usize = 26;

const RUNS_AGAIN: &[Case] = &[
    ("nothing", &[], &[]),
    ("a line above", &[("base/num.vet", "fn less", "// new\n\nfn less")], &[]),
    ("a body in the lowest file", &[("base/num.vet", "- STEP", "- STEP - 1")], &["base/num.less", "base/num.share", "mid.size_of", "mid.price_of", "main.run"]),
    ("a body that no other file reaches", &[("main.vet", "(n - 3)", "(n - 2)")], &["main.alone", "main.main"]),
    ("a constant of another constant", &[("base/num.vet", "LIMIT = 40", "LIMIT = 80")], &["base/num.less", "base/num.share", "mid.size_of", "mid.price_of", "mid.limited", "main.run"]),
    ("a constant with the name of another one", &[("right/part.vet", "SIZE = 3", "SIZE = 4")], &["right/part.token", "mid.pair", "mid.weigh", "main.weighed", "main.unseen", "main.main"]),
    ("a struct with the name of another one", &[("right/part.vet", "  size: Int,", "  more: Int,\n  size: Int,"), ("right/part.vet", "Token { size", "Token { more: 0, size")], &["right/part.token", "mid.pair", "mid.weigh", "main.weighed", "main.unseen", "main.main"]),
    ("a struct inside a struct of another file", &[("base/num.vet", "  count: Int,\n  price: Int,", "  price: Int,\n  count: Int,")], &["base/num.share", "left/part.token", "mid.size_of", "mid.price_of", "main.run"]),
    // Each `step` finds the result of the other one, because it has no report.
    ("two bodies change places", &[("left/part.vet", "n % 100 + 1", "n % 100 + 2"), ("right/part.vet", "n % 100 + 2", "n % 100 + 1")], &["left/part.token", "right/part.token", "mid.both", "mid.size_of", "mid.price_of", "mid.pair", "mid.weigh", "main.weighed", "main.stepped", "main.run", "main.unseen", "main.main"]),
    ("two prefixes change places", &[("mid.vet", "left/part as l", "left/part as x"), ("mid.vet", "right/part as r", "right/part as l"), ("mid.vet", "as x", "as r"), ("mid.vet", "l.token", "Q"), ("mid.vet", "r.token", "l.token"), ("mid.vet", "Q", "r.token"), ("mid.vet", "l.Bad", "r.Bad"), ("mid.vet", "r.Token", "l.Token")], &["mid.both", "mid.size_of", "mid.price_of", "mid.pair", "mid.weigh", "mid.limited", "main.weighed", "main.run", "main.unseen", "main.alone", "main.main"]),
    // The names in the reports of `mid.vet` and `main.vet` could be others now.
    ("a new `use` line", &[("mid.vet", "use base/num;\n", "use base/num;\nuse words as w;\n"), ("mid.vet", "pub fn both", "fn more(n: Int) -> Int {\n  return w.gives(n);\n}\n\npub fn both")], &["mid.more", "mid.both", "mid.size_of", "mid.price_of", "mid.limited", "main.weighed", "main.run", "main.unseen", "main.alone"]),
    ("another prefix", &[("main.vet", "part as p", "part as q"), ("main.vet", "p.step", "q.step")], &["main.weighed", "main.stepped", "main.run", "main.unseen", "main.alone"]),
    ("a body that a circle of calls reaches", &[("base/num.vet", "n % 7", "n % 5")], &["base/num.size", "mid.even", "mid.odd"]),
    ("the length of an array in a struct", &[("base/num.vet", "COUNT = 3", "COUNT = 4")], &["mid.first_cell"]),
    ("a comment in a contract",&[("base/num.vet", "price > 1\n", "price > 1 // new\n")], &["base/num.share", "mid.size_of", "mid.price_of", "main.run"]),
    ("a contract", &[("base/num.vet", "price > 1\n", "price > 2\n")], &["base/num.share", "mid.size_of", "mid.price_of", "main.run"]),
    ("the arguments of an example", &[("words.vet", "gives(8) == 1", "gives(7) == 0")], &["words.sum_of", "words.gives"]),
    ("a body with type parameters", &[("words.vet", "len(items) - 1]", "len(items) - 1 + 0]")], &["words.last", "words.last_word", "main.unseen", "main.main"]),
    ("a new function", &[("base/num.vet", "pub fn size", "pub fn step(n: Int) -> Int {\n  return n;\n}\n\npub fn size")], &["base/num.step"]),
    ("a new name", &[("base/num.vet", "less(", "lower(")], &["base/num.lower", "base/num.share", "mid.size_of", "mid.price_of", "main.run"]),
];

fn changed(files: &Texts, changes: &[(&str, &str, &str)]) -> Texts {
    let mut files = files.clone();
    for (file, old, new) in changes {
        let text = files.get_mut(*file).expect("a file");
        assert!(text.contains(old), "{old:?} is not in {file}");
        *text = text.replace(old, new);
    }
    files
}

#[test]
fn a_change_runs_only_the_functions_that_it_reaches() {
    let mut wrong = vec![];
    for (what, changes, again) in RUNS_AGAIN {
        let mut f = Folder::new("again");
        f.write(&shop());
        let (ran, printed) = f.check("main.vet", options(), false);
        assert_eq!(ran.len(), ALL, "{what}: the first check\n{}", printed.out);
        f.write(&changed(&shop(), changes));
        let (ran, printed) = f.check("main.vet", options(), false);
        assert!(!printed.out.contains("error C"), "{what}: {}", printed.out);
        if ran != *again {
            wrong.push(format!("{what}: {ran:?} and not {again:?}"));
        }
        assert_eq!(f.ran(), [""; 0], "{what}: the second check");
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// What changes, and the files that are checked completely. The others stay as the index has them.
const COMPLETE: &[Case] = &[
    ("nothing", &[], &[]),
    ("a line above", &[("base/num.vet", "fn less", "// new\n\nfn less")], &["base/num.vet"]),
    ("a comment in a body", &[("mid.vet", "  let token =", "  // new\n  let token =")], &["mid.vet", "main.vet"]),
    ("a body that others reach", &[("base/num.vet", "- STEP", "- STEP - 1")], &["base/num.vet", "mid.vet", "main.vet"]),
    ("a body of the start file", &[("main.vet", "(n - 3)", "(n - 2)")], &["main.vet"]),
    ("a mistake in a body", &[("left/part.vet", "n % 100 + 1", "n % 100 + 1.5")], &["left/part.vet", "mid.vet", "main.vet"]),
    ("a comment in a type", &[("right/part.vet", "  size: Int,", "  size: Int, // new")], &["right/part.vet"]),
    ("a signature that no other file names", &[("main.vet", "fn alone(n: Int)", "fn alone(m: Int)"), ("main.vet", "(n - 3)", "(m - 3)")], &["main.vet"]),
    ("a new private function", &[("base/num.vet", "fn less", "fn new() -> Int {\n  return 1;\n}\n\nfn less")], &["base/num.vet"]),
    ("a new `pub` function", &[("base/num.vet", "fn less", "pub fn new() -> Int {\n  return 1;\n}\n\nfn less")], &["base/num.vet", "left/part.vet", "mid.vet", "main.vet"]),
    ("the signature of a private function", &[("base/num.vet", "fn less(n: Int)", "fn less(m: Int)"), ("base/num.vet", "n % 1000", "m % 1000")], &["base/num.vet", "mid.vet", "main.vet"]),
    ("a body with type parameters", &[("words.vet", "len(items) - 1]", "len(items) - 1 + 0]")], &["words.vet", "main.vet"]),
    ("a missing `pub`", &[("right/part.vet", "pub fn step", "fn step")], &["right/part.vet", "mid.vet", "main.vet"]),
];

#[test]
fn only_files_that_a_change_reaches_are_checked() {
    let mut wrong = vec![];
    // A file with a broken example is checked each time.
    let first = changed(&shop(), &[("words.vet", "gives(8) == 1", "gives(7) == 0")]);
    for (what, changes, files) in COMPLETE {
        let mut f = Folder::new("complete");
        f.write(&first);
        assert_eq!(f.work(options()).files, None, "{what}: the first check");
        f.write(&changed(&first, changes));
        let complete = f.work(options()).files;
        if complete.as_ref().is_none_or(|complete| complete != files) {
            wrong.push(format!("{what}: {complete:?} and not {files:?}"));
        }
        // Back again. After a mistake the index still has the program of before.
        f.write(&first);
        assert!(f.work(options()).files.is_some(), "{what}: back");
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The name `l` leads to another file, and no text of a function changes.
#[test]
fn another_file_behind_a_prefix() {
    let mut f = Folder::new("prefix");
    let mut files = shop();
    files.insert("mid.vet".to_string(), "use left/part as l;\n\npub fn both(n: Int) -> Int {\n  return 10 / (l.step(n) - 2);\n}\n\npub fn price_of(n: Int) -> Int {\n  return n % 5;\n}\n".to_string());
    files.insert("main.vet".to_string(), "use mid;\n\nfn run(n: Int) -> Int {\n  return mid.both(n) + mid.price_of(n);\n}\n".to_string());
    f.write(&files);
    let first = f.check("main.vet", options(), false).1.out;
    f.write(&changed(&files, &[("mid.vet", "left/part", "right/part")]));
    let (ran, second) = f.check("main.vet", options(), false);
    assert_eq!(ran, ["right/part.step", "right/part.token", "mid.both", "main.run"]);
    // The first step gives 1 to 100, and the second one 2 to 101.
    assert!(first.contains("n = 1\n") && second.out.contains("n = 0\n"), "{first}\n{}", second.out);
}

/// Two files with one text, whose functions have the same bug: each report names its own file.
#[test]
fn two_equal_files() {
    let mut f = Folder::new("equal");
    let part = "pub fn step(n: Int) -> Int {\n  return 10 / (n - 3);\n}\n";
    let main = "use a/part as a;\nuse b/part as b;\n\nfn run(n: Int) -> Int {\n  return a.step(n) + b.step(n + 1);\n}\n";
    let files: Texts = [("a/part.vet", part), ("b/part.vet", part), ("main.vet", main)].map(|(n, t)| (n.to_string(), t.to_string())).into();
    f.write(&files);
    assert_eq!(f.ran(), ["a/part.step", "b/part.step", "main.run"]);
    assert_eq!(f.ran(), [""; 0]);
    // Only one of them keeps its text.
    f.write(&changed(&files, &[("a/part.vet", "n - 3", "n - 4")]));
    let (ran, printed) = f.check("main.vet", options(), false);
    assert_eq!(ran, ["a/part.step", "main.run"]);
    assert!(printed.out.contains("b/part.step --replay"), "{}", printed.out);
}

/// A file with another name, in the same folder and in another one, with the `use` lines that
/// it needs. A remembered report must name the new file.
#[test]
fn a_moved_file() {
    let mut f = Folder::new("moved");
    f.write(&shop());
    f.ran();
    for (new, path) in [("base/count.vet", "base/count as num"), ("deep/er/num.vet", "deep/er/num"), ("base/num.vet", "base/num")] {
        let mut files = shop();
        let text = files.remove("base/num.vet").expect("a file");
        files.insert(new.to_string(), text);
        for user in ["left/part.vet", "mid.vet"] {
            let text = files.get_mut(user).expect("a file");
            *text = text.replace("base/num;", &format!("{path};"));
        }
        f.write(&files);
        let (_, printed) = f.check("main.vet", options(), false);
        let name = new.strip_suffix(".vet").expect("a file");
        assert!(printed.out.contains(&format!("{name}.share --replay")), "{}", printed.out);
        assert_eq!(f.ran(), [""; 0]);
    }
}

/// `f` names only `Token`, but its inputs also have an `Item`.
#[test]
fn a_type_inside_a_type_of_another_file() {
    let mut f = Folder::new("inside");
    let files: Texts = [
        ("item.vet", "pub struct Item {\n  count: Int,\n}\n"),
        ("part.vet", "use item;\n\npub struct Token {\n  size: Int,\n  item: item.Item,\n}\n"),
        ("main.vet", "use part;\n\nfn f(t: part.Token) -> Int {\n  return 10 / (t.size % 100 - 7);\n}\n"),
    ].map(|(n, t)| (n.to_string(), t.to_string())).into();
    f.write(&files);
    assert_eq!(f.ran(), ["main.f"]);
    f.write(&changed(&files, &[("item.vet", "  count: Int,\n", "  count: Int,\n  price: Int,\n")]));
    assert_eq!(f.ran(), ["main.f"]);
}

/// The bug is in `lib/words.vet`, and only `gives` has the input. The report names `gives` for the
/// reader of `lib/words.vet`, who does not use that file. So the name depends on the other files,
/// on their paths, and on the path in the command.
#[test]
fn a_name_from_a_file_that_is_not_used() {
    let mut f = Folder::new("unseen");
    let words = &WORDS[..WORDS.find("\n\n").expect("more functions") + 1];
    let gives = "use lib/words;\n\nfn gives(n: Int) -> Int {\n  if n != 8 {\n    return 0;\n  }\n  return words.sum_of(\"123456789\"[0..n]);\n}\n";
    let files: Texts = [("lib/words.vet", words), ("main.vet", gives)].map(|(n, t)| (n.to_string(), t.to_string())).into();
    f.write(&files);
    let shown = |f: &Folder, start: &str| {
        let out = f.check(start, options(), false).1.out;
        out.split_once("n (input of ").unwrap_or_else(|| panic!("the test needs a report with this name\n{out}")).1.split_once(')').expect("the end").0.to_string()
    };
    assert_eq!(shown(&f, "main.vet"), "main.gives");
    f.check("main.vet", options(), true);
    shown(&f, "lib/../main.vet");
    // Now `lib/words.vet` needs another file with the name `main`.
    let mut more = files.clone();
    more.insert("deep/main.vet".to_string(), "pub fn one(n: Int) -> Int {\n  return n;\n}\n".to_string());
    more.insert("lib/words.vet".to_string(), format!("use ../deep/main as m;\n\n{words}\nfn more(n: Int) -> Int {{\n  return m.one(n);\n}}\n"));
    f.write(&more);
    assert_eq!(shown(&f, "main.vet"), format!("{}/main.gives", f.dir.display()));
    assert_eq!(shown(&f, "lib/../main.vet"), format!("{}/lib/../main.gives", f.dir.display()));
    f.write(&files);
    assert_eq!(shown(&f, "main.vet"), "main.gives");
}

/// The fix for `f` names `part.vet`, which `f` does not do. So it depends on the `use` lines of
/// the file, and without one on all other names in it.
#[test]
fn a_fix_has_the_prefixes_of_now() {
    let mut f = Folder::new("alias");
    let part = "pub struct Token {\n  size: Int,\n}\n\npub fn token(n: Int) -> Token {\n  return Token { size: n };\n}\n";
    let mid = "use part;\n\npub fn made(n: Int) -> part.Token {\n  return part.token(n);\n}\n\npub fn size(token: part.Token) -> Int\n  requires token != part.token(5)\n{\n  return token.size;\n}\n";
    let main = "fn f(n: Int) -> Int {\n  return mid.size(mid.made(n));\n}\n";
    for (uses, more, fix) in [
        ("use part;", "fn g(t: part.Token) -> Int {\n  return t.size;\n}\n", "`token != part.token(5)` before the call, where `token` is `mid.made(n)`\n"),
        ("use part as p;", "fn g(t: p.Token) -> Int {\n  return t.size;\n}\n", "`token != p.token(5)` before the call, where `token` is `mid.made(n)`\n"),
        ("", "", "`token != part.token(5)` before the call, where `token` is `mid.made(n)`, and add `use part;` at the top"),
        ("", "fn part(n: Int) -> Int {\n  return n;\n}\n", "`token != part_file.token(5)` before the call, where `token` is `mid.made(n)`, and add `use part as part_file;` at the top"),
    ] {
        f.write(&[("part.vet", part), ("mid.vet", mid), ("main.vet", &format!("use mid;\n{uses}\n\n{main}\n{more}"))].map(|(n, t)| (n.to_string(), t.to_string())).into());
        let out = f.check("main.vet", options(), false).1.out;
        assert!(out.contains(fix), "{fix}\n{out}");
    }
}

/// The fix for `b.vet` has a prefix or a text that looks like the name of a file that only
/// `main.vet` uses. That file must change nothing, with a store and without one.
#[test]
fn a_fix_does_not_depend_on_who_uses_the_file() {
    let sizes = "use lib/util;\n\npub fn size(n: Int) -> Int\n  ensures result != util.MAX\n{\n  return n % 100;\n}\n";
    let codes = "fn code(read name: Text) -> Int {\n  return len(name);\n}\n\npub fn size(n: Int) -> Int {\n  return 10 / (n - code(\"lib.Thing\"));\n}\n";
    let one = "pub fn one(n: Int) -> Int {\n  return n % 3;\n}\n";
    // Here `b.vet` needs both files with the name `util.vet`, one of them only through `c.vet`.
    let both = format!("use c;\n{}", sizes.replace("n % 100", "n % 100 + c.two(n) / 9"));
    let two = "use util;\n\npub fn two(n: Int) -> Int {\n  return util.one(n) * 2;\n}\n";
    for (i, (b, other, fix)) in [(sizes, "util", "`result != util.MAX`"), (&both, "util", "`result != util.MAX`"), (codes, "lib", "`n - code(\"lib.Thing\") != 0`")].into_iter().enumerate() {
        let mut f = Folder::new(&format!("fix-{i}"));
        let main = "use b;\n\nfn f(n: Int) -> Int {\n  return b.size(1) + n % 3;\n}\n";
        let files: Texts = [("lib/util.vet", "pub const MAX = 10;\n"), (&format!("{other}.vet"), one), ("c.vet", two), ("b.vet", b), ("main.vet", main)].map(|(n, t)| (n.to_string(), t.to_string())).into();
        f.write(&files);
        // Only with a path from the folder itself, `util.vet` is shown as `util`.
        let fix_of = |f: &Folder| {
            let out = by_command(f, 0);
            out.lines().find(|l| l.starts_with("  fix")).unwrap_or_else(|| panic!("no fix in\n{out}")).to_string()
        };
        let before = fix_of(&f);
        assert!(before.contains(fix) && !before.contains("add `use"), "{before}");
        f.write(&changed(&files, &[("main.vet", "use b;", &format!("use {other};\nuse b;")), ("main.vet", "n % 3", &format!("{other}.one(2)"))]));
        assert_eq!(fix_of(&f), before);
    }
}

/// The parser takes spaces and comments between the prefix and the name.
#[test]
fn a_name_over_two_lines() {
    for (i, between) in [" . ", ".\n    ", " // l.token\n    .", ". // right\n    "].iter().enumerate() {
        let mut f = Folder::new(&format!("lines-{i}"));
        let files = changed(&shop(), &[("mid.vet", "l.step", &format!("l{between}step"))]);
        f.write(&files);
        let (ran, printed) = f.check("main.vet", options(), false);
        assert_eq!(ran.len(), ALL, "{between:?}\n{}", printed.out);
        f.write(&changed(&files, &[("left/part.vet", "n % 100 + 1", "n % 100 + 3")]));
        let ran = f.ran();
        assert!(ran.contains(&"mid.both".to_string()), "{between:?} {ran:?}");
    }
}

/// Each start file has its own results, and a single function has those of the whole program.
#[test]
fn other_ways_to_ask() {
    let mut f = Folder::new("ways");
    f.write(&shop());
    assert_eq!(f.ran().len(), ALL);
    assert_eq!(f.check("tool.vet", options(), false).0.len(), 8);
    assert_eq!(f.check("tool.vet", options(), true).0, [""; 0]);
    let one = |name: &str| CheckOptions { only: Some(name.to_string()), ..options() };
    assert_eq!(f.check("main.vet", one("unseen"), false).0, [""; 0]);
    let other_seed = || CheckOptions { seed: 1, ..options() };
    assert_eq!(f.check("main.vet", other_seed(), false).0.len(), ALL);
    assert_eq!(f.check("main.vet", other_seed(), false).0, [""; 0]);
    assert_eq!(f.ran(), [""; 0]);
    f.write(&changed(&shop(), &[("words.vet", "len(items) - 1]", "len(items) - 1 + 0]")]));
    assert_eq!(f.check("main.vet", one("unseen"), false).0, ["main.unseen"]);
    assert_eq!(f.ran(), ["words.last", "words.last_word", "main.main"]);
}

// ---------------------------------------------------------------- random changes

fn is_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// The text with another word in place of each `old`.
fn renamed(text: &str, old: &str, new: &str) -> String {
    let (mut out, mut rest) = (String::new(), 0);
    for (i, _) in text.match_indices(old) {
        let is_whole = !text[..i].bytes().last().is_some_and(is_word) && !text[i + old.len()..].bytes().next().is_some_and(is_word);
        if is_whole && i >= rest {
            out += &text[rest..i];
            out += new;
            rest = i + old.len();
        }
    }
    out + &text[rest..]
}

/// A declaration in a file: its name, whether it is a function, and its place.
type Decl = (String, bool, usize, usize);

fn decls(text: &str) -> Vec<Decl> {
    let Ok(ast) = parse(&Source::new("t.vet", text)) else { return vec![] };
    ast.items.iter().filter_map(|i| Some((i.name()?.to_string(), matches!(i, vet::ast::Item::Fn(_)), i.span().start as usize, i.span().end as usize))).collect()
}

struct Changes {
    rng: Rng,
    count: u64,
    history: Vec<Texts>,
}

impl Changes {
    fn below(&mut self, n: usize) -> usize {
        self.rng.below(n as u64) as usize
    }

    fn pick<T: Clone>(&mut self, items: &[T]) -> Option<T> {
        if items.is_empty() { None } else { Some(items[self.below(items.len())].clone()) }
    }

    /// Another number in place of one in this range.
    fn number(&mut self, text: &str, from: usize, to: usize) -> Option<String> {
        let bytes = text.as_bytes();
        let starts: Vec<usize> = (from..to).filter(|i| bytes[*i].is_ascii_digit() && (*i == 0 || !is_word(bytes[i - 1]))).collect();
        let from = self.pick(&starts)?;
        let to = from + bytes[from..].iter().take_while(|b| b.is_ascii_digit()).count();
        Some(format!("{}{}{}", &text[..from], self.rng.below(12), &text[to..]))
    }

    /// The lines in this range that start with one of the words, with their ends.
    fn lines(text: &str, from: usize, to: usize, words: &[&str]) -> Vec<(usize, usize)> {
        let mut start = from;
        text[from..to].split_inclusive('\n').map(|line| { start += line.len(); (start - line.len(), start) }).filter(|(a, b)| words.iter().any(|w| text[*a..*b].starts_with(w))).collect()
    }

    /// One change of the files, right or not. `None` if this kind has no place.
    fn one(&mut self, files: &Texts) -> Option<(&'static str, Texts)> {
        self.count += 1;
        let n = self.count;
        let names: Vec<String> = files.keys().cloned().collect();
        let name = self.pick(&names)?;
        let text = &files[&name][..];
        let all = decls(text);
        let functions: Vec<Decl> = all.iter().filter(|d| d.1).cloned().collect();
        let (types, consts): (Vec<Decl>, Vec<Decl>) = all.iter().filter(|d| !d.1).cloned().partition(|d| text[d.2..d.3].contains('{'));
        let with = |new: String| Texts::from_iter(files.iter().map(|(n, t)| (n.clone(), if *n == name { new.clone() } else { t.clone() })));
        let uses = Changes::lines(text, 0, text.len(), &["use "]);
        let function = self.pick(&functions);
        let of_function = || function.clone().map(|(f, _, from, to)| (f, from, to));
        Some(match self.below(40) {
            0..=4 => {
                let (_, from, to) = of_function()?;
                ("body", with(self.number(text, from, to)?))
            }
            5 | 6 => {
                let (_, from, to) = of_function()?;
                let ops = [(" - ", " + "), (" + ", " - "), (" < ", " <= "), (" > ", " >= "), (" == ", " != "), ("/ ", "% ")];
                let (old, new) = self.pick(&ops)?;
                let places: Vec<usize> = text[from..to].match_indices(old).map(|(i, _)| from + i).collect();
                let at = self.pick(&places)?;
                ("operator", with(format!("{}{new}{}", &text[..at], &text[at + old.len()..])))
            }
            7 => {
                let (_, from, to) = of_function()?;
                let (_, at) = self.pick(&Changes::lines(text, from, to, &["  ", "{"]))?;
                ("comment", with(format!("{}  // note {n} l.step mid.both\n{}", &text[..at], &text[at..])))
            }
            8 => {
                let (_, _, from, _) = self.pick(&all)?;
                ("new line", with(format!("{}{}{}", &text[..from], ["\n", "// above\n", "\n\n"][n as usize % 3], &text[from..])))
            }
            9 | 10 => {
                let (_, from, to) = of_function()?;
                let (at, _) = *Changes::lines(text, from, to, &["  requires", "  ensures", "  example", "{"]).first()?;
                let op = self.pick(&["<", ">", "!=", ">="])?;
                ("contract", with(format!("{}  requires n {op} {}\n{}", &text[..at], self.below(9), &text[at..])))
            }
            11 => {
                let (_, from, to) = of_function()?;
                let (a, b) = self.pick(&Changes::lines(text, from, to, &["  requires", "  ensures"]))?;
                ("no contract", with(format!("{}{}", &text[..a], &text[b..])))
            }
            12 => {
                let (_, from, to) = of_function()?;
                let (old, new) = self.pick(&[("(n: Int", "(n: Int, more: Int"), (", more: Int", ""), ("-> Int", "-> Bool"), ("(n: Int", "(m: Int")])?;
                let text_of_function = &text[from..to];
                if !text_of_function.contains(old) {
                    return None;
                }
                ("signature", with(format!("{}{}{}", &text[..from], text_of_function.replacen(old, new, 1), &text[to..])))
            }
            13 | 14 => {
                let (_, _, from, to) = self.pick(&types)?;
                let mut lines: Vec<&str> = text[from..to].split('\n').collect();
                let new = format!("  more{n}: Int,");
                match self.below(3) {
                    0 if lines.len() > 3 => lines.swap(1, 2),
                    1 => lines.insert(1, &new),
                    _ => lines[1] = "  size: Text,",
                }
                ("struct", with(format!("{}{}{}", &text[..from], lines.join("\n"), &text[to..])))
            }
            15 | 16 => {
                let (_, _, from, to) = self.pick(&consts)?;
                ("constant", with(self.number(text, from, to)?))
            }
            17 | 18 => {
                let (f, from, to) = of_function()?;
                let examples = Changes::lines(text, from, to, &["  example"]);
                match self.pick(&examples) {
                    Some((a, b)) if self.below(3) == 0 => ("example", with(format!("{}{}", &text[..a], &text[b..]))),
                    Some((a, b)) => ("example", with(self.number(text, a, b)?)),
                    None => {
                        let (at, _) = *Changes::lines(text, from, to, &["{"]).first()?;
                        ("example", with(format!("{}  example {f}({}) == {}\n{}", &text[..at], self.below(9), self.below(3), &text[at..])))
                    }
                }
            }
            19 | 20 => {
                let (_, _, from, to) = self.pick(&all)?;
                let new = match text[from..to].strip_prefix("pub ") {
                    Some(rest) => rest.to_string(),
                    None => format!("pub {}", &text[from..to]),
                };
                ("pub", with(format!("{}{new}{}", &text[..from], &text[to..])))
            }
            21 => {
                let (f, from, to) = of_function()?;
                ("new function", with(format!("{}{}\n\n{}", &text[..from], renamed(&text[from..to], &f, &format!("{f}_{n}")), &text[from..])))
            }
            22 => {
                let (_, from, to) = of_function()?;
                ("removed function", with(format!("{}{}", &text[..from], text[to..].trim_start_matches('\n'))))
            }
            23 => {
                // To the end of its own or of another file, where the prefixes can be missing.
                let (_, from, to) = of_function()?;
                let mut files = with(format!("{}{}", &text[..from], text[to..].trim_start_matches('\n')));
                let place = if self.below(2) == 0 { name.clone() } else { self.pick(&names)? };
                files.get_mut(&place)?.push_str(&format!("\n{}\n", &text[from..to]));
                ("moved function", files)
            }
            24 | 25 => {
                let (old, _, _, _) = self.pick(&all)?;
                let new = self.pick(&["step".to_string(), "token".to_string(), "Token".to_string(), format!("{old}{}", n % 10)])?;
                let everywhere = self.below(4) > 0;
                ("new name", files.iter().map(|(n, t)| (n.clone(), if everywhere || *n == name { renamed(t, &old, &new) } else { t.clone() })).collect())
            }
            26 | 27 => {
                // A file with another name or in another folder, mostly with the lines that need it.
                let stem = name.strip_suffix(".vet")?;
                let last = stem.rsplit('/').next()?;
                let new = self.pick(&[format!("{stem}_{}", n % 5), format!("deep/{last}"), format!("left/{last}"), last.to_string()])?;
                if files.contains_key(&format!("{new}.vet")) || name == "main.vet" || name == "tool.vet" {
                    return None;
                }
                let mut files = files.clone();
                let text = files.remove(&name)?;
                files.insert(format!("{new}.vet"), text);
                if self.below(5) > 0 {
                    let alias = |line: &str| line.split_once(" as ").map_or(last.to_string(), |(_, name)| name.trim_end_matches(';').to_string());
                    for (user, text) in files.iter_mut() {
                        let folder = user.rsplit_once('/').map_or("", |(folder, _)| folder);
                        let path = |to: &str| if folder.is_empty() { to.to_string() } else { "../".repeat(folder.split('/').count()) + to };
                        let own = to_path(folder, stem);
                        *text = text.lines().map(|line| match line.strip_prefix("use ").map(|l| l.split([' ', ';']).next().unwrap_or("")) {
                            Some(p) if p == own || p == path(stem) => format!("use {} as {};\n", path(&new), alias(line)),
                            _ => format!("{line}\n"),
                        }).collect();
                    }
                }
                ("moved file", files)
            }
            28 => {
                let mut files = files.clone();
                files.remove(&name).filter(|_| name != "main.vet" && name != "tool.vet")?;
                ("removed file", files)
            }
            29 => {
                // A copy with equal names, and one user that changes to it.
                let stem = name.strip_suffix(".vet")?;
                let copy = format!("{stem}_{}", n % 5);
                let mut files = files.clone();
                files.insert(format!("{copy}.vet"), text.to_string());
                let last = stem.rsplit('/').next()?;
                for text in files.values_mut() {
                    *text = text.replace(&format!("{stem};"), &format!("{copy} as {last};")).replace(&format!("{stem} as"), &format!("{copy} as"));
                }
                ("copied file", files)
            }
            30 => {
                let (a, b) = self.pick(&uses)?;
                ("no use", with(format!("{}{}", &text[..a], &text[b..])))
            }
            31 | 32 => {
                // Maybe a circle, or a name that is taken, and mostly nothing that uses it.
                // A third of them with the file that is shown as `num`.
                let other = if self.below(3) == 0 && files.contains_key("num.vet") { "num.vet".to_string() } else { self.pick(&names)? };
                let folder = name.rsplit_once('/').map_or("", |(folder, _)| folder);
                let line = format!("use {} as new{};\n", to_path(folder, other.strip_suffix(".vet")?), n % 3);
                let function = decls(&files[&other]).into_iter().find(|d| d.1).map_or("step".to_string(), |d| d.0);
                let used = if self.below(3) > 0 { format!("\npub fn by_{n}(n: Int) -> Int {{\n  return new{}.{function}(n);\n}}\n", n % 3) } else { String::new() };
                ("new use", with(format!("{line}{text}{used}")))
            }
            33 => {
                let (a, b) = self.pick(&uses)?;
                let line = &text[a..b];
                let old = line.trim_end().trim_end_matches(';').rsplit(['/', ' ']).next()?;
                let new = self.pick(&["l", "r", "part", "other"])?;
                let path = line.split([' ', ';']).nth(1)?;
                let rest = format!("{}{}", &text[..a], &text[b..]);
                let rest = if self.below(4) > 0 { rest.replace(&format!("{old}."), &format!("{new}.")) } else { rest };
                ("alias", with(format!("use {path} as {new};\n{rest}")))
            }
            34 => {
                let (a, b) = self.pick(&uses)?;
                let (c, d) = self.pick(&uses)?;
                let paths = |a: usize, b: usize| text[a..b].split([' ', ';']).nth(1).map(str::to_string);
                let (one, two) = (paths(a, b)?, paths(c, d)?);
                if one == two {
                    return None;
                }
                let new: String = text.lines().map(|line| line.to_string() + "\n").map(|line| if line == text[a..b] { line.replace(&one, &two) } else if line == text[c..d] { line.replace(&two, &one) } else { line }).collect();
                ("exchanged paths", with(new))
            }
            35 => {
                let at = self.below(text.len());
                ("syntax", with(format!("{}{}", text.get(..at)?, text.get(at + 1..)?)))
            }
            _ => {
                let old = self.pick(&self.history.clone())?;
                // One file of then, or all of them.
                match (self.below(2), old.get(&name)) {
                    (0, Some(old)) => ("older file", with(old.clone())),
                    _ => ("older program", old),
                }
            }
        })
    }
}

/// The path for a `use` line in a file of this folder.
fn to_path(folder: &str, stem: &str) -> String {
    if folder.is_empty() {
        return stem.to_string();
    }
    match stem.strip_prefix(&format!("{folder}/")) {
        Some(rest) => rest.to_string(),
        None => "../".repeat(folder.split('/').count()) + stem,
    }
}

/// `vet check` as a command of another folder, with a path of its own, against one without a
/// store. Returns what it prints.
fn by_command(f: &Folder, step: usize) -> String {
    let (dir, file) = [("", "main.vet"), ("left", "../main.vet"), ("", "left/../main.vet"), ("right", ".././main.vet"), ("", "./main.vet")][step % 5];
    let dir = f.dir.join(dir);
    let args = ["check", file, "--json"];
    let args = &args[..2 + step / 5 % 2];
    let run = |cache: &Path| end(&vet_command(&dir, args).env("VET_CACHE", cache).output().expect("vet runs"));
    let (with, without) = (run(&f.dir.join("cache")), run(Path::new("")));
    assert!(with == without, "with the store:\n{}{}\n\nwithout it:\n{}{}\n\n{:#?}", with.0, with.1, without.0, without.1, f.files);
    with.0
}

#[test]
fn random_changes_print_the_same() {
    let number = |name: &str, usual: usize| std::env::var(name).map_or(usual, |n| n.parse().expect("a number"));
    let (count, seed) = (number("VET_CHANGES", 1600), number("VET_SEED", 1));
    let kinds = Mutex::new(BTreeMap::<&str, [usize; 3]>::new());
    let ran = Mutex::new([0; 3]);
    const WORKERS: usize = 4;
    std::thread::scope(|scope| {
        for worker in 0..WORKERS {
            let (kinds, ran) = (&kinds, &ran);
            scope.spawn(move || {
                let mut f = Folder::new(&format!("random-{worker}"));
                for part in ["left", "right"] {
                    std::fs::create_dir_all(f.dir.join(part)).expect("writable");
                }
                let mut changes = Changes { rng: Rng::new((seed * 100 + worker) as u64), count: 0, history: vec![] };
                // The last program without a compile error, and how many had one since.
                let (mut right, mut broken) = (shop(), 0);
                f.write(&right);
                f.check("main.vet", options(), false);
                for step in 0..count / WORKERS {
                    if step % 40 == 39 {
                        right = shop();
                        broken = 0;
                        changes.history.clear();
                        f.write(&right);
                    }
                    // A mistake stays for some steps, so that changes meet it.
                    let from = if broken > 2 { right.clone() } else { f.files.clone() };
                    let (kind, new) = (0..500).find_map(|_| changes.one(&from).filter(|(_, new)| *new != from)).expect("one of many kinds has a place");
                    f.write(&new);
                    let start = if changes.below(8) == 0 { "tool.vet" } else { "main.vet" };
                    let mut opts = options();
                    opts.seed = u64::from(changes.below(8) == 0);
                    if changes.below(10) == 0 {
                        let all: Vec<String> = decls(&new[start]).into_iter().filter(|d| d.1).map(|d| d.0).collect();
                        opts.only = changes.pick(&all);
                    }
                    let is_all = opts.only.is_none() && opts.seed == 0;
                    let (again, printed) = f.check(start, opts, changes.below(4) == 0);
                    // Often from the folder itself: then a file can be shown as a prefix of others.
                    if changes.below(3) == 0 {
                        by_command(&f, if step % 2 == 0 { 0 } else { step });
                    }
                    let is_right = !printed.out.contains("error C") && !printed.out.contains("\"code\":\"C") && printed.code != 2;
                    if is_right {
                        right = new;
                        broken = 0;
                        changes.history.push(right.clone());
                    } else {
                        broken += 1;
                    }
                    let mut kinds = kinds.lock().expect("no panic");
                    let entry = kinds.entry(kind).or_default();
                    entry[0] += 1;
                    entry[1] += usize::from(is_right);
                    entry[2] += usize::from(!again.is_empty());
                    let mut ran = ran.lock().expect("no panic");
                    if is_right && is_all {
                        ran[0] += 1;
                        ran[1] += again.len();
                    }
                    ran[2] += 1;
                }
            });
        }
    });
    let (kinds, ran) = (kinds.into_inner().expect("no panic"), ran.into_inner().expect("no panic"));
    println!("{} changes, {} right ones ran {} functions, by kind (all, right, with runs): {kinds:?}", ran[2], ran[0], ran[1]);
    // About a third is right, and most functions stay remembered.
    assert!(ran[0] * 4 > ran[2] && ran[1] < ran[0] * 8 && ran[1] > 0, "{kinds:?} {ran:?}");
}
