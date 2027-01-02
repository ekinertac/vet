// Tests that `vet check` and `vet run` of a program with several files do the same with remembered
// results as without them, and that a change reaches exactly what it can.
//
// Related: tests/store.rs (the same check for one file), src/skip.rs, src/remember.rs, src/cli.rs
// (`check_file`), src/quick.rs, tests/quick.rs (the finished parts and the image of `vet run`),
// tests/files.rs (programs with several files without a store).
//
// The random tests are the most important ones: `random_changes_print_the_same` for the check,
// `random_changes_make_the_same_parts` for `vet run` without Clang, and `random_changes_run_the_same`
// for its programs. `VET_CHANGES=5000 VET_RUNS=5000 cargo test --test store_files random` makes more
// changes than the usual run, and `VET_SEED=7` makes others. A change can break the program, and the
// next ones can repair it, because an agent works like that.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::Ordering;
use std::sync::Mutex;
use std::time::Duration;

use common::{end, feed, folder, vet_command, End};
use vet::cache::Cache;
use vet::cli::{check_file, Printed, Work};
use vet::files::SETTLED;
use vet::inputs::Rng;
use vet::lexer::Source;
use vet::parser::parse;
use vet::quick::names_of_parts;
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

    /// The same for a program that another `vet` can read now. It sees the old text or the new one, and
    /// never an empty file.
    fn replace(&mut self, files: &Texts) {
        for (name, text) in files.iter().filter(|(name, text)| self.files.get(*name) != Some(text)) {
            let new = self.dir.join("new.txt");
            std::fs::write(&new, text).expect("writable");
            std::fs::rename(&new, self.dir.join(name)).expect("writable");
        }
        self.files = files.clone();
    }

    /// The same with other ways to write a file, so that its stamp says little about its text.
    fn write_somehow(&mut self, files: &Texts, rng: &mut Rng) {
        let mut plain = Texts::new();
        for (name, text) in files {
            let is_new = self.files.get(name) != Some(text);
            let path = self.dir.join(name);
            let time = std::fs::metadata(&path).and_then(|m| m.modified()).ok();
            let Some(time) = time.filter(|_| is_new && rng.below(2) == 0) else {
                plain.insert(name.clone(), if is_new { text.clone() } else { self.files[name].clone() });
                continue;
            };
            match rng.below(3) {
                // The time of the old text.
                0 => {
                    std::fs::write(&path, text).expect("writable");
                    set_time(&path, time);
                }
                // Another file with the same name and time.
                1 => {
                    let other = self.dir.join("other.txt");
                    std::fs::write(&other, text).expect("writable");
                    set_time(&other, time);
                    std::fs::rename(&other, &path).expect("writable");
                }
                // A link. Later changes go through it.
                _ => {
                    let other = self.dir.join(format!("real-{}.txt", rng.next()));
                    std::fs::write(&other, text).expect("writable");
                    std::fs::remove_file(&path).expect("it is there");
                    std::os::unix::fs::symlink(&other, &path).expect("links work here");
                }
            }
            self.files.insert(name.clone(), text.clone());
            plain.insert(name.clone(), text.clone());
        }
        self.write(&plain);
        // A new time on an old text, also one that is still to come.
        for name in files.keys() {
            let now = std::time::SystemTime::now();
            match rng.below(36) {
                0 => set_time(&self.dir.join(name), now + Duration::from_secs(3600)),
                1 | 2 => set_time(&self.dir.join(name), now),
                _ => {}
            }
        }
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

fn set_time(path: &Path, time: std::time::SystemTime) {
    std::fs::File::options().write(true).open(path).and_then(|f| f.set_modified(time)).expect("a file");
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

/// The types of the keys and values of `MAPS`, and what it knows about them. `price` needs the text
/// "zebra" as a key.
const KINDS: &str = "\
pub enum Kind {
  Low,
  High,
}

pub struct Key {
  kind: Kind,
  name: Text,
}

pub struct Price {
  cents: Int,
  count: Int,
}

pub fn price(read m: Map<Key, Price>, read key: Key) -> Int
  requires has(m, key)
{
  if key.name == \"zebra\" {
    return 0;
  }
  return 1;
}

pub fn start() -> Map<Key, Price> {
  return map [Key { kind: Kind.Low, name: \"a\" }: Price { cents: 1, count: 2 }, Key { kind: Kind.High, name: \"b\" }: Price { cents: 3, count: 4 }];
}
";

/// `weigh` depends on the order of its entries. Its sum is 77005 for the map in the example of
/// `passes`, and only a small change of this map gives 77004.
const MAPS: &str = "\
use kinds;

fn kinds_of(read m: Map<kinds.Kind, Int>) -> Int {
  return 10 / (len(m) - 3);
}

fn cost(read m: Map<kinds.Key, kinds.Price>, read key: kinds.Key) -> Int {
  if !has(m, key) || m[key].cents != 7 {
    return 0;
  }
  return 10 / m[key].count;
}

fn share(read m: Map<kinds.Key, kinds.Price>, read key: kinds.Key) -> Int {
  if has(m, key) {
    return 1 / kinds.price(m, key);
  }
  return 0;
}

fn first_price(n: Int) -> Int {
  let m = kinds.start();
  for key in m {
    return 10 / (m[key].cents - 3);
  }
  return n;
}

fn weigh(read m: Map<Text, Int>) -> Int {
  var sum = 0;
  for key in m {
    sum = (sum * 31 + m[key]) % 100003;
  }
  return 10 / (sum - 77004);
}

fn passes(n: Int) -> Int
  example passes(0) == 0
{
  if n != 0 {
    return n;
  }
  return weigh(map [\"x\": 80, \"y\": 4, \"z\": 1]);
}
";

/// Each fact of another file, or of another function, that a result with a map depends on. All of
/// these changes also change what the check prints, so an old result would be wrong.
#[test]
fn facts_about_maps_are_in_the_keys() {
    let files: Texts = [("kinds.vet", KINDS), ("main.vet", MAPS)].into_iter().map(|(name, text)| (name.to_string(), text.to_string())).collect();
    let cases: &[Case] = &[
        ("the order of the fields of a key", &[("kinds.vet", "  kind: Kind,\n  name: Text,", "  name: Text,\n  kind: Kind,")], &["kinds.price", "kinds.start", "main.cost", "main.share", "main.first_price"]),
        ("a field more in a key", &[("kinds.vet", "  name: Text,", "  name: Text,\n  on: Bool,"), ("kinds.vet", "name: \"a\"", "name: \"a\", on: true"), ("kinds.vet", "name: \"b\"", "name: \"b\", on: true")], &["kinds.price", "kinds.start", "main.cost", "main.share", "main.first_price"]),
        ("a variant more in a key", &[("kinds.vet", "  High,", "  High,\n  Top,")], &["kinds.price", "kinds.start", "main.kinds_of", "main.cost", "main.share", "main.first_price"]),
        ("the order of the fields of a value", &[("kinds.vet", "  cents: Int,\n  count: Int,", "  count: Int,\n  cents: Int,")], &["kinds.price", "kinds.start", "main.cost", "main.share", "main.first_price"]),
        ("a literal that is a key", &[("kinds.vet", "zebra", "horse")], &["kinds.price", "main.share"]),
        ("a contract about a key", &[("kinds.vet", "requires has(m, key)", "requires has(m, key) && len(m) > 1")], &["kinds.price", "main.share"]),
        ("the order of a map that a function makes", &[("kinds.vet", "cents: 1", "cents: 9"), ("kinds.vet", "cents: 3", "cents: 1"), ("kinds.vet", "cents: 9", "cents: 3")], &["kinds.start", "main.first_price"]),
        ("the order of a map from an example", &[("main.vet", "\"x\": 80, \"y\": 4, \"z\": 1", "\"z\": 1, \"x\": 80, \"y\": 4")], &["main.weigh", "main.passes"]),
    ];
    let mut wrong = vec![];
    for (what, changes, again) in cases {
        let mut f = Folder::new("maps");
        f.write(&files);
        let (ran, before) = f.check("main.vet", options(), false);
        assert_eq!(ran.len(), 8, "{what}: the first check\n{}", before.out);
        f.write(&changed(&files, changes));
        let (ran, after) = f.check("main.vet", options(), false);
        assert!(!after.out.contains("error C"), "{what}: {}", after.out);
        if ran != *again || before.out == after.out {
            wrong.push(format!("{what}: {ran:?} and not {again:?}\n{}", after.out));
        }
        assert_eq!(f.ran(), [""; 0], "{what}: the second check");
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// `main.vet` never writes the name of the limited type: it has the values from a field, a result
/// and a type parameter. So only the types of other declarations say that it depends on the limit.
const LIMITS: [(&str, &str); 4] = [
    ("base.vet", "pub const MOST = 9;\n"),
    ("unit.vet", "use base;\n\nconst LEAST = 0;\n\npub type Low = Int where self >= LEAST && self <= base.MOST;\n\npub type Other = Int where self > 0;\n\npub struct Cell {\n  at: Low,\n}\n\npub fn low(n: Int) -> Low {\n  return n % 7;\n}\n\npub fn cell(n: Int) -> Cell {\n  return Cell { at: 3 };\n}\n\npub fn other(n: Int) -> Other {\n  return n % 4 * (n % 4) + 1;\n}\n"),
    ("pick.vet", "pub fn first<T>(read items: List<T>) -> T\n  requires len(items) > 0\n{\n  return copy(items[0]);\n}\n"),
    (
        "main.vet",
        "use unit;\nuse pick;\n\nfn next(cell: unit.Cell) -> Int {\n  var at = cell.at;\n  at = at + 1;\n  return at;\n}\n\nfn twice(n: Int) -> Int {\n  var at = unit.cell(n).at;\n  at = at * 3;\n  return at;\n}\n\nfn divided(cell: unit.Cell) -> Int {\n  return 10 / (cell.at - 11);\n}\n\nfn picked(n: Int) -> Int {\n  var at = pick.first(list [unit.cell(n).at]);\n  at = at + 6;\n  return at;\n}\n\nfn others(n: Int) -> Int {\n  var at = unit.other(n);\n  at = at - 1;\n  return at;\n}\n\nfn alone(n: Int) -> Int {\n  return 10 / (n - 3);\n}\n\nfn main(read args: List<Text>)\n  effects Console\n{\n  let n = len(args);\n  print(twice(n) + picked(n));\n}\n",
    ),
];

fn limits() -> Texts {
    LIMITS.into_iter().map(|(name, text)| (name.to_string(), text.to_string())).collect()
}

/// A change of a limit, also only through a constant, and what it means for `vet run`.
const LIMIT_CHANGES: &[(&str, &[(&str, &str, &str)], &str)] = &[
    ("the limit of a type", &[("unit.vet", "self <= base.MOST", "self < base.MOST")], "error R019: 9 is outside the limit of `unit.Low`: self >= LEAST && self < base.MOST"),
    ("a limit with the same numbers", &[("unit.vet", "self <= base.MOST", "self < base.MOST + 1")], "18"),
    ("a limit without an end", &[("unit.vet", "self <= base.MOST", "self != 1000 + base.MOST")], "18"),
    ("a constant of a third file", &[("base.vet", "MOST = 9", "MOST = 8")], "error R019: 9 is outside the limit of `unit.Low`: self >= LEAST && self <= base.MOST"),
    ("a larger constant of a third file", &[("base.vet", "MOST = 9", "MOST = 11")], "18"),
    ("a constant that nobody else sees", &[("unit.vet", "LEAST = 0", "LEAST = 3")], "18"),
    // Another size in memory. `main.vet` stays, and its code must use the new one.
    ("a limit for two bytes", &[("unit.vet", "self <= base.MOST", "self <= base.MOST + 300")], "18"),
    ("a limit for four bytes with a sign", &[("unit.vet", "self >= LEAST", "self >= LEAST - 70000")], "18"),
    ("a constant for eight bytes", &[("base.vet", "MOST = 9", "MOST = 5000000000")], "18"),
];

#[test]
fn facts_about_limits_are_in_the_keys() {
    // Those that have a value of the type, and not `others` and `alone`.
    let again = ["unit.low", "unit.cell", "main.next", "main.twice", "main.divided", "main.picked", "main.main"];
    let mut wrong = vec![];
    for (what, changes, _) in LIMIT_CHANGES {
        let mut f = Folder::new("limited-types");
        f.write(&limits());
        let (ran, before) = f.check("main.vet", options(), false);
        assert_eq!(ran.len(), 11, "{what}: the first check\n{}", before.out);
        f.write(&changed(&limits(), changes));
        let (ran, after) = f.check("main.vet", options(), false);
        assert!(!after.out.contains("error C"), "{what}: {}", after.out);
        // The first two cases have other reports too, because these show the text of the limit.
        if ran != again || before.out == after.out {
            wrong.push(format!("{what}: {ran:?}\n{}", after.out));
        }
        assert_eq!(f.ran(), [""; 0], "{what}: the second check");
        f.write(&limits());
        assert_eq!(f.ran(), [""; 0], "{what}: back");
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The same for the finished parts of `vet run`. `main.vet` is as before, and its code has the check.
#[test]
fn a_changed_limit_reaches_the_program_that_runs() {
    let mut f = Folder::new("run-limits");
    for (what, changes, text) in LIMIT_CHANGES {
        f.write(&limits());
        assert_eq!(f.run("main.vet", 0, false).0, "18\n", "{what}");
        f.write(&changed(&limits(), changes));
        let (out, err, _) = f.run("main.vet", 0, true);
        assert!(format!("{out}{err}").contains(text), "{what}: {out}{err}");
    }
}

/// Functions that only ask with `from`. No signature names the type, no value of it leaves the
/// function, and no check is in the code. So the limit must be in the keys for the question alone.
const ASKED: [(&str, &str); 3] = [
    ("base.vet", "pub const MOST = 9;\n"),
    ("unit.vet", "use base;\n\npub type Low = Int where self >= 0 && self <= base.MOST;\n"),
    ("main.vet", "use unit;\n\nfn is_low(n: Int) -> Bool {\n  return unit.Low.from(n) != Option.None;\n}\n\nfn divided(n: Int) -> Int {\n  return match unit.Low.from(n) { Option.Some { value } => 10 / (value - 11), Option.None => 1 };\n}\n\nfn alone(n: Int) -> Int {\n  return n % 5;\n}\n\nfn main(read args: List<Text>)\n  effects Console\n{\n  let n = len(args);\n  print(is_low(n + 9));\n  print(is_low(n + 11));\n  print(is_low(n + 300));\n  print(divided(n + 9));\n}\n"),
];

#[test]
fn a_changed_limit_reaches_a_function_that_only_asks() {
    let files: Texts = ASKED.into_iter().map(|(name, text)| (name.to_string(), text.to_string())).collect();
    let first = "true\nfalse\nfalse\n-5\n";
    let mut run = Folder::new("asked-run");
    for (what, changes, printed, has_bug) in [
        ("a smaller constant", &[("base.vet", "MOST = 9", "MOST = 8")][..], "false\nfalse\nfalse\n1\n", false),
        ("a constant with room for the bug", &[("base.vet", "MOST = 9", "MOST = 11")], "true\ntrue\nfalse\n-5\n", true),
        ("another condition", &[("unit.vet", "self >= 0", "self >= 0 && self % 2 == 0")], "false\nfalse\nfalse\n1\n", false),
        // The stored value has another size then.
        ("two bytes", &[("unit.vet", "self <= base.MOST", "self <= base.MOST + 300")], "true\ntrue\ntrue\n-5\n", true),
        ("eight bytes", &[("unit.vet", "self <= base.MOST", "self <= base.MOST + 5000000000")],"true\ntrue\ntrue\n-5\n", true),
    ] {
        let mut f = Folder::new("asked");
        f.write(&files);
        let (ran, before) = f.check("main.vet", options(), false);
        assert!(ran.len() == 4 && !before.out.contains("error"), "{what}: {ran:?}\n{}", before.out);
        f.write(&changed(&files, changes));
        // `check` compares with a check that has no old results.
        let (ran, after) = f.check("main.vet", options(), false);
        assert_eq!(ran, ["main.is_low", "main.divided", "main.main"], "{what}\n{}", after.out);
        assert_eq!(after.out.contains("error R002"), has_bug, "{what}\n{}", after.out);
        run.write(&files);
        assert_eq!(run.run("main.vet", 0, false).0, first, "{what}");
        run.write(&changed(&files, changes));
        assert_eq!(run.run("main.vet", 0, false).0, printed, "{what}");
    }
}

/// An `Int` that becomes a limited type in another file, and the other way round. The text of
/// `main.vet` stays, but it must have its checks and its mistakes.
#[test]
fn a_type_of_another_file_gets_or_loses_its_limit() {
    let files: Vec<(&str, &str)> = LIMITS.to_vec();
    let (_, printed) = after("no-limit", &files, &[("unit.vet", "pub struct Cell {\n  at: Low,", "pub struct Cell {\n  at: Int,")]);
    assert!(!printed.out.contains("main.next, line 6: at + 1\n  value     at + 1 = 10"), "{}", printed.out);
    let (_, printed) = after("other-limit", &files, &[("unit.vet", "pub struct Cell {\n  at: Low,", "pub struct Cell {\n  at: Other,")]);
    assert!(printed.out.contains("main.next, line 6: at + 1") && printed.out.contains("R001"), "{}", printed.out);
    let low = [("low.vet", "pub struct Low {\n  n: Int,\n}\n\npub fn given(n: Int) -> Int {\n  return n;\n}\n"), ("main.vet", "use low;\n\nfn f(edit n: Int) -> Int {\n  return low.given(n);\n}\n")];
    let (_, printed) = after("new-limit", &low, &[("low.vet", "pub struct Low {\n  n: Int,\n}", "pub type Low = Int where self > 4;"), ("low.vet", "given(n: Int)", "given(n: Low)")]);
    assert!(printed.out.contains("error R019: ") && printed.out.contains("blame     caller") && printed.out.contains("main.f, line 4: n"), "{}", printed.out);
}

/// `main.vet` is as before, but its map is now wrong, or its prefix leads to another `Key`.
#[test]
fn a_key_from_another_file_can_become_another_type() {
    let low = "pub struct Key {\n  n: Int,\n}\n\npub fn size(key: Key) -> Int {\n  return key.n % 5;\n}\n";
    let main = "use low as k;\n\nfn f(read m: Map<k.Key, Int>, key: k.Key) -> Int {\n  if has(m, key) {\n    return 10 / (k.size(key) - 3);\n  }\n  return 0;\n}\n";
    let other = low.replace("  n: Int,", "  on: Bool,\n  n: Int,");
    let files = [("low.vet", low), ("other.vet", other.as_str()), ("main.vet", main)];
    let (_, printed) = after("no-key", &files, &[("low.vet", "  n: Int,", "  n: Int,\n  part: Float,")]);
    assert!(printed.out.contains("error C003") && printed.out.contains("cannot be the key of a map"), "{}", printed.out);
    let (_, printed) = after("other-key", &files, &[("main.vet", "use low", "use other")]);
    assert!(printed.out.contains("R002") && printed.out.contains("on: false"), "{}", printed.out);
}

/// Both functions are remembered, and the file with the literal is not read: its key comes from the
/// index.
#[test]
fn a_map_has_the_keys_of_a_file_that_is_not_checked() {
    let part = "pub fn rare(read m: Map<Text, Int>) -> Int {\n  if has(m, \"zebra\") {\n    return 0;\n  }\n  return 1;\n}\n";
    let main = "use part;\n\nfn f(read m: Map<Text, Int>) -> Int {\n  return 1 / part.rare(m);\n}\n";
    let ([_, files], printed) = after("map-keys", &[("part.vet", part), ("main.vet", main)], &[("main.vet", "1 / ", "2 / ")]);
    assert_eq!(files, some(&["main.vet"]));
    assert!(printed.out.contains("m = map [\"zebra\": 0]"), "{}", printed.out);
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

/// Writes a program, checks it twice, changes it, and checks it again. Returns the files that the
/// last two checks looked at, and what the last one prints.
fn after(name: &str, files: &[(&str, &str)], changes: &[(&str, &str, &str)]) -> ([Option<Vec<String>>; 2], Printed) {
    let mut f = Folder::new(name);
    let files: Texts = files.iter().map(|(n, t)| (n.to_string(), t.to_string())).collect();
    f.write(&files);
    let printed = f.check("main.vet", options(), false).1;
    assert!(!printed.out.contains("error C"), "{}", printed.out);
    let same = f.work(options()).files;
    f.write(&changed(&files, changes));
    let (work, printed) = f.check_all("main.vet", options(), false);
    ([same, work.files], printed)
}

fn some(files: &[&str]) -> Option<Vec<String>> {
    Some(files.iter().map(|f| f.to_string()).collect())
}

/// A report from an example, and one whose fix adds a `use` line, have no form in the index.
#[test]
fn a_file_with_a_report_that_has_no_form_is_checked_each_time() {
    let broken = "pub fn one(n: Int) -> Int\n  example one(1) == 3\n{\n  return n % 5;\n}\n";
    let main = "use part;\n\nfn f(n: Int) -> Int {\n  return part.one(n);\n}\n";
    let ([same, after_change], printed) = after("broken", &[("part.vet", broken), ("main.vet", main)], &[("main.vet", "(n);", "(n) + 1;")]);
    assert_eq!((same, after_change), (some(&["part.vet"]), some(&["part.vet", "main.vet"])));
    assert!(printed.out.contains("R004") || printed.out.contains("example"), "{}", printed.out);

    let part = "pub struct Token {\n  size: Int,\n}\n\npub fn token(n: Int) -> Token {\n  return Token { size: n };\n}\n";
    let mid = "use part;\n\npub fn made(n: Int) -> part.Token {\n  return part.token(n);\n}\n\npub fn size(token: part.Token) -> Int\n  requires token != part.token(5)\n{\n  return token.size;\n}\n";
    let main = "use mid;\n\nfn f(n: Int) -> Int {\n  return mid.size(mid.made(n));\n}\n";
    let ([same, _], printed) = after("top", &[("part.vet", part), ("mid.vet", mid), ("main.vet", main)], &[("part.vet", "size: n }", "size: n + 0 }")]);
    assert_eq!(same, some(&["main.vet"]));
    assert!(printed.out.contains("and add `use part;` at the top"), "{}", printed.out);
}

/// The inputs of `f` have the texts of the functions that it calls, also those of an example. The
/// file of these is not checked, and it has no examples in the small program.
#[test]
fn inputs_have_the_texts_of_a_file_that_is_not_checked() {
    let by_bytes = "len(t) == 5 && byte_at(t, 0) == 122 && byte_at(t, 1) == 101 && byte_at(t, 2) == 98 && byte_at(t, 3) == 114 && byte_at(t, 4) == 97";
    for (i, (example, test)) in [("", "t == \"zebra\""), ("\n  example rare(\"zebra\") == 0", by_bytes)].iter().enumerate() {
        let part = format!("pub fn rare(read t: Text) -> Int{example}\n{{\n  if {test} {{\n    return 0;\n  }}\n  return 1;\n}}\n");
        let main = "use part;\n\nfn f(read t: Text) -> Int {\n  return 1 / part.rare(t);\n}\n";
        let ([_, files], printed) = after(&format!("texts-{i}"), &[("part.vet", &part), ("main.vet", main)], &[("main.vet", "1 / ", "2 / ")]);
        assert_eq!(files, some(&["main.vet"]));
        assert!(printed.out.contains("t = \"zebra\""), "{i}\n{}", printed.out);
    }
}

/// Only a body in `far.vet` waits for keys. The functions of `main.vet` that reach it still get keys,
/// also `g`, whose runs do not come there: its token says so, and `main` cannot have the input.
#[test]
fn a_function_waits_through_files_that_are_not_checked() {
    let files = [
        ("far.vet", "pub fn key() -> Int\n  effects Console\n{\n  var left = 50;\n  match wait_byte(edit left) {\n    Option.Some { value } => {\n      return value;\n    }\n    Option.None => {}\n  }\n  return 0;\n}\n\npub fn low(n: Int) -> Int {\n  return n % 5;\n}\n"),
        ("mid.vet", "use far;\n\npub fn asked(n: Int) -> Int\n  effects Console\n{\n  return far.key() + far.low(n);\n}\n"),
        ("main.vet", "use mid;\n\nfn f() -> Int\n  effects Console\n{\n  return 10 / (mid.asked(0) - 113);\n}\n\nfn g(n: Int) -> Int\n  effects Console\n{\n  if n % 5 == 9 {\n    return mid.asked(n);\n  }\n  return 10 / (n - 5);\n}\n\nfn main()\n  effects Console\n{\n  print(1);\n}\n"),
    ];
    for (i, (change, texts)) in [
        (("main.vet", "10 /", "20 /"), &["wait_byte = 'q' end", "n = 5\n", "wait_byte = end"][..]),
        // The run of `f` is remembered, so nothing asks for the body of `asked`.
        (("main.vet", "n - 5", "n - 6"), &["wait_byte = 'q' end", "n = 6\n", "wait_byte = end"]),
        (("main.vet", "fn main()", "fn main(read input: Text)"), &["n = 5\n"]),
        (("main.vet", "print(1)", "print(mid.asked(len(stdin)))"), &["error C002", "use the bytes from `wait_byte`"]),
        (("main.vet", "print(1)", "print(len(stdin))"), &["error C002", "use the bytes from `wait_byte`"]),
        (("main.vet", "fn main()\n  effects Console\n{\n  print(1)", "fn main(read input: Text)\n  effects Console\n{\n  print(mid.asked(len(input)))"), &["error C015"]),
        // From the lowest file up, where every file is complete.
        (("far.vet", "return n % 5", "return n % 5 + 1"), &["wait_byte = 'p' end", "n = 5\n"]),
    ].into_iter().enumerate() {
        let ([same, files], printed) = after(&format!("keys-{i}"), &files, &[change]);
        assert_eq!(same, some(&[]));
        assert!(files.is_some_and(|files| change.0 == "far.vet" || files == ["main.vet"]), "{i}");
        texts.iter().for_each(|text| assert!(printed.out.contains(text), "{i}: no {text} in\n{}", printed.out));
    }
}

/// The fix for the input depends on the whole program. Here nobody calls `key`, and its file is so far
/// away that the small program does not even have its declarations.
#[test]
fn a_fix_knows_that_a_function_far_away_waits() {
    let files = [
        ("c.vet", "pub fn key() -> Int\n  effects Console\n{\n  var left = 50;\n  match wait_byte(edit left) {\n    Option.Some { value } => {\n      return value;\n    }\n    Option.None => {}\n  }\n  return 0;\n}\n\npub fn low(n: Int) -> Int {\n  return n % 5;\n}\n"),
        ("b.vet", "use c;\n\npub fn low(n: Int) -> Int {\n  return c.low(n);\n}\n"),
        ("a.vet", "use b;\n\npub fn low(n: Int) -> Int {\n  return b.low(n);\n}\n"),
        ("o.vet", "use a;\n\npub fn low(n: Int) -> Int {\n  return a.low(n);\n}\n"),
        ("main.vet", "use o;\n\nfn f(n: Int) -> Int {\n  return o.low(n);\n}\n\nfn main()\n  effects Console\n{\n  print(1);\n}\n"),
    ];
    let ([_, files], printed) = after("far-keys", &files, &[("main.vet", "print(1)", "print(len(stdin))")]);
    assert_eq!(files, some(&["main.vet"]));
    assert!(printed.out.contains("use the bytes from `wait_byte`"), "{}", printed.out);
}

/// The inputs of `f` have the characters of the functions that it calls too. A text gets them more
/// often than the numbers of a source.
#[test]
fn inputs_have_the_characters_of_a_file_that_is_not_checked() {
    let part = "pub fn rare(read t: Text) -> Int {\n  if len(t) > 2 && byte_at(t, 0) == '^' && byte_at(t, 1) == '|' && byte_at(t, 2) == '~' {\n    return 0;\n  }\n  return 1;\n}\n";
    let main = "use part;\n\nfn f(read t: Text) -> Int {\n  return 1 / part.rare(t);\n}\n";
    let ([_, files], printed) = after("chars", &[("part.vet", part), ("main.vet", main)], &[("main.vet", "1 / ", "2 / ")]);
    assert_eq!(files, some(&["main.vet"]));
    assert!(printed.out.contains("R002") && printed.out.contains("t = \"^|~"), "{}", printed.out);
}

/// The fix for `first` needs a name that is free in it. The body that has the taken one is in a file
/// that is not checked, and only its remembered report comes from there.
#[test]
fn a_new_name_is_free_in_a_file_that_is_not_checked() {
    let part = "pub fn first(read t: Text, at: Int) -> Text\n  requires at >= 0 && at <= len(t)\n{\n  let at2 = at;\n  return copy(t[0..at2]);\n}\n\npub fn low(n: Int) -> Int {\n  return n % 5;\n}\n";
    let main = "use part;\n\nfn f(n: Int) -> Int {\n  return part.low(n);\n}\n";
    let ([same, files], printed) = after("free", &[("part.vet", part), ("main.vet", main)], &[("main.vet", "(n);", "(n) + 1 - 1;")]);
    assert_eq!((same, files), (some(&[]), some(&["main.vet"])));
    assert!(printed.out.contains("cut at `at3`"), "{}", printed.out);
}

/// The bug is in `words.vet`, and the run of `gives` finds it. For the reader of `words.vet` it is
/// `user.gives`, until `side.vet` uses another file with this name. Nothing that `gives` names
/// changes.
#[test]
fn a_report_with_another_name_for_a_file_is_made_again() {
    let sum_of = &WORDS[..WORDS.find("\n\n").expect("more functions") + 1];
    let words = format!("use side;\n\n{sum_of}\npub fn other(n: Int) -> Int {{\n  return side.low(n);\n}}\n");
    let files = [
        ("far/user.vet", "pub fn one(n: Int) -> Int {\n  return n % 3;\n}\n"),
        ("side.vet", "pub fn low(n: Int) -> Int {\n  return n % 5;\n}\n"),
        ("words.vet", &words),
        ("user.vet", "use words;\n\npub fn gives(n: Int) -> Int {\n  if n != 8 {\n    return 0;\n  }\n  return words.sum_of(\"123456789\"[0..n]);\n}\n"),
        ("main.vet", "use user;\n\nfn g(n: Int) -> Int {\n  if n == 2 {\n    return user.gives(7);\n  }\n  return n;\n}\n"),
    ];
    let ([same, files], printed) = after("names", &files, &[("side.vet", "pub fn low", "use far/user as u;\n\nfn more(n: Int) -> Int {\n  return u.one(n);\n}\n\npub fn low")]);
    assert_eq!(same, some(&[]));
    assert!(printed.out.contains("store_files-names/user.gives)"), "{}", printed.out);
    assert!(files.is_some_and(|files| files.contains(&"user.vet".to_string())));
}

/// `g` prints through another file now and does not say so. Its text is the same, and the mistake is
/// only there: a caller that was right stays right.
#[test]
fn another_file_behind_a_prefix_that_prints() {
    let files = [
        ("a.vet", "pub fn step(n: Int) -> Int {\n  return n;\n}\n"),
        ("b.vet", "pub fn step(n: Int) -> Int\n  effects Console\n{\n  print(n);\n  return n;\n}\n"),
        ("mid.vet", "use a as l;\n\npub fn g(n: Int) -> Int {\n  return l.step(n);\n}\n"),
        ("main.vet", "use mid;\n\nfn f(n: Int) -> Int {\n  return mid.g(n);\n}\n"),
    ];
    let (_, printed) = after("prints", &files, &[("mid.vet", "use a", "use b")]);
    assert!(printed.out.contains("mid.g, line") && !printed.out.contains("main.f, line"), "{}", printed.out);
}

/// The same with an error that `g` does not declare. Its text can be the same, and `main.vet` is
/// checked also then.
#[test]
fn another_file_behind_a_prefix_that_fails() {
    let pad = "pub fn pad(n: Int) -> Int {\n  return n % 3;\n}\n";
    for (i, call) in ["l.step(n)", "l.step(n)?"].iter().enumerate() {
        // Both files stay in the program. One that is gone would be a reason of its own.
        let mid = "use a as l;\nuse b as r;\n\npub fn g(n: Int) -> Int {\n  return l.step(n);\n}\n\npub fn h(n: Int) -> Int {\n  return g(n) + r.step(n) catch {\n    r.Bad.Low => 0,\n  };\n}\n";
        let files = [
            // Without an overflow, because a report would be one more reason to check `main.vet`.
            ("a.vet", "pub fn step(n: Int) -> Int {\n  return n % 5;\n}\n"),
            ("b.vet", "pub error Bad {\n  Low,\n}\n\npub fn step(n: Int) -> Int\n  errors Bad\n{\n  if n == 3 {\n    fail Bad.Low;\n  }\n  return n % 5;\n}\n"),
            ("p.vet", pad), ("q.vet", pad), ("r.vet", pad),
            ("mid.vet", mid),
            ("main.vet", "use mid;\nuse p;\nuse q;\nuse r;\n\nfn f(n: Int) -> Int {\n  return mid.g(n) + p.pad(n) + q.pad(n) + r.pad(n);\n}\n\nfn k(n: Int) -> Int {\n  return mid.h(n);\n}\n"),
        ];
        let ([_, files], printed) = after(&format!("fails-{i}"), &files, &[("mid.vet", "use a as l;\nuse b as r;", "use b as l;\nuse a as r;"), ("mid.vet", "l.step(n)", call)]);
        assert!(printed.out.contains("error C00") && printed.out.contains("mid.g, line") && !printed.out.contains("main."), "{}", printed.out);
        assert_eq!(files, some(&["mid.vet", "main.vet"]), "a new call in `main.vet` could need what `g` does now");
    }
}

/// Small files that `main.vet` uses, so that a few others are not most of the program.
fn with_pads(files: &[(&'static str, &str)]) -> Vec<(&'static str, String)> {
    let pads = ["o.vet", "p.vet", "q.vet", "r.vet", "s.vet", "t.vet", "v.vet", "w.vet"];
    let uses: String = pads.iter().map(|p| format!("use {};\n", p.trim_end_matches(".vet"))).collect();
    let calls: String = pads.iter().map(|p| format!("\nfn pad_{0}(n: Int) -> Int {{\n  return {0}.pad(n);\n}}\n", p.trim_end_matches(".vet"))).collect();
    let pad = |name: &&'static str| (*name, "pub fn pad(n: Int) -> Int {\n  return n % 3;\n}\n".to_string());
    pads.iter().map(pad).chain(files.iter().map(|(name, text)| (*name, if *name == "main.vet" { format!("{uses}{text}{calls}") } else { text.to_string() }))).collect()
}

/// `old.Item` and `new.Item` have the same text, and they are two types. Only a `use` line changes,
/// two files away from the mistake.
#[test]
fn a_type_with_the_text_of_another_one() {
    let item = "pub struct Item {\n  n: Int,\n}\n";
    let files = with_pads(&[
        ("old.vet", item), ("new.vet", item),
        ("f.vet", "use old as p;\n\npub fn made(n: Int) -> p.Item {\n  return p.Item { n: n };\n}\n"),
        ("u.vet", "use f;\nuse old;\n\npub fn is_made(n: Int) -> Bool {\n  return f.made(n) == (old.Item { n: 3 });\n}\n"),
        ("main.vet", "use u;\nuse new;\n\nfn g(n: Int) -> Bool {\n  return u.is_made(n);\n}\n\nfn h(item: new.Item) -> Int {\n  return item.n;\n}\n"),
    ]);
    let files: Vec<(&str, &str)> = files.iter().map(|(n, t)| (*n, &t[..])).collect();
    let ([same, files], printed) = after("twin-types", &files, &[("f.vet", "use old", "use new")]);
    assert!(printed.out.contains("error C003") && printed.out.contains("/new.Item` and `old.Item`"), "{}", printed.out);
    assert_eq!((same, files), (some(&[]), some(&["f.vet", "u.vet", "main.vet"])));
}

/// The same with two errors, where it is no mistake: another arm of `catch` handles the error now,
/// and no text of a function says so.
#[test]
fn an_error_with_the_text_of_another_one() {
    let step = "pub error Bad {\n  Low,\n}\n\npub fn step(n: Int) -> Int\n  errors Bad\n{\n  if n % 2 != 0 {\n    fail Bad.Low;\n  }\n  return n % 5;\n}\n";
    let files = with_pads(&[
        ("old.vet", step), ("new.vet", step),
        ("f.vet", "use new as x;\nuse old as y;\n\npub fn made(n: Int) -> Int\n  errors x.Bad, y.Bad\n{\n  if n < 0 {\n    return y.step(n)?;\n  }\n  return x.step(n)?;\n}\n"),
        ("u.vet", "use f;\nuse old;\nuse new;\n\npub fn caught(n: Int) -> Int {\n  return f.made(n) catch {\n    old.Bad.Low => 10 / (n % 9 - 4),\n    new.Bad.Low => 0,\n  };\n}\n"),
        ("main.vet", "use u;\n\nfn g(n: Int) -> Int {\n  return u.caught(n);\n}\n"),
    ]);
    let files: Vec<(&str, &str)> = files.iter().map(|(n, t)| (*n, &t[..])).collect();
    // `caught(13)` divides by zero as soon as `made` calls `old.step` for it. Before that there is no
    // report, whose key would have the names of the files.
    let ([same, complete], printed) = after("twin-errors", &files, &[("f.vet", "use new as x;\nuse old as y;", "use old as x;\nuse new as y;")]);
    assert!(printed.out.contains("R002"), "{}", printed.out);
    assert_eq!((same, complete), (some(&[]), some(&["f.vet", "u.vet", "main.vet"])));

    // Files with one name: both errors are `z.Bad`, and only the folder is another one. In the second
    // case one of them is above the folder of the start file.
    for (name, start, twins) in [("twin-names", "main.vet", ["a/z", "b/z"]), ("twin-above", "a/start.vet", ["a/z", "z"])] {
        let mut f = Folder::new(name);
        for part in ["a", "b"] {
            std::fs::create_dir_all(f.dir.join(part)).expect("writable");
        }
        // The path of a file from the one that uses it.
        let path = |twin: &str| match (start, twin.strip_prefix("a/")) {
            ("main.vet", _) => twin.to_string(),
            (_, Some(near)) => near.to_string(),
            _ => format!("../{twin}"),
        };
        let folder = start.trim_end_matches("main.vet").trim_end_matches("start.vet");
        let text = |from: &str| files.iter().find(|(name, _)| *name == from).expect("it is there").1;
        let (old, new) = (path(twins[0]), path(twins[1]));
        let program = |x: &str, y: &str| -> Texts {
            let mut all: Texts = files.iter().filter(|(name, _)| !["old.vet", "new.vet", "main.vet"].contains(name)).map(|(name, text)| (format!("{folder}{name}"), text.to_string())).collect();
            all.insert(format!("{}.vet", twins[0]), step.to_string());
            all.insert(format!("{}.vet", twins[1]), step.to_string());
            all.insert(format!("{folder}f.vet"), text("f.vet").replace("use new as x;\nuse old as y;", &format!("use {x} as x;\nuse {y} as y;")));
            all.insert(format!("{folder}u.vet"), text("u.vet").replace("use old;\nuse new;", &format!("use {old} as old;\nuse {new} as new;")));
            all.insert(start.to_string(), text("main.vet").to_string());
            all
        };
        for (x, y, is_bug) in [(&new, &old, false), (&old, &new, true), (&new, &old, false)] {
            f.write(&program(x, y));
            let (_, printed) = f.check_all(start, options(), false);
            assert_eq!(printed.out.contains("R002"), is_bug, "{name}, x is {x}: {}", printed.out);
        }
    }
}

/// A `use` line of `m.vet` leads to a function that can fail, and `main.vet` has a new call of a
/// function two files behind it. `m.e` has a mistake now, but the new call is right.
#[test]
fn a_new_caller_behind_a_changed_use_line() {
    let files = with_pads(&[
        ("left.vet", "pub fn step(n: Int) -> Int {\n  return n % 5;\n}\n"),
        ("right.vet", "pub error Bad {\n  Low,\n}\n\npub fn step(n: Int) -> Int\n  errors Bad\n{\n  if n == 3 {\n    fail Bad.Low;\n  }\n  return n % 5;\n}\n"),
        ("m.vet", "use left as l;\n\nfn e(n: Int) -> Int {\n  return l.step(n);\n}\n\npub fn f(n: Int) -> Int {\n  return e(n);\n}\n"),
        ("u.vet", "use m;\n\npub fn g(n: Int) -> Int {\n  return m.f(n);\n}\n\npub fn other(n: Int) -> Int {\n  return n % 4;\n}\n"),
        ("main.vet", "use u;\nuse left;\nuse right;\n\nfn a(n: Int) -> Int {\n  return left.step(n) + u.other(n);\n}\n\nfn b(n: Int) -> Int\n  errors right.Bad\n{\n  return right.step(n)?;\n}\n"),
    ]);
    let files: Vec<(&str, &str)> = files.iter().map(|(n, t)| (*n, &t[..])).collect();
    for (i, mark) in ["?", ""].iter().enumerate() {
        let new = format!("fn c(n: Int) -> Int\n  errors right.Bad\n{{\n  return u.g(n){mark};\n}}\n\nfn a(");
        let ([same, _], printed) = after(&format!("caller-{i}"), &files, &[("m.vet", "use left", "use right"), ("main.vet", "fn a(", &new)]);
        assert_eq!(same, some(&[]));
        assert!(printed.out.contains("m.e, line") && !printed.out.contains("cannot fail") && !printed.out.contains("error C008"), "{}", printed.out);
    }
}

/// A message for a wrong name in `main.vet` also reads the files behind the used ones.
#[test]
fn a_mistake_reads_files_that_did_not_change() {
    let mut f = Folder::new("mistakes");
    f.write(&shop());
    f.ran();
    for (wrong, message) in [
        ("mid.size(n)", "passes nothing on"),
        ("mid.LIMIT", "passes nothing on"),
        ("mid.share(n)", "passes nothing on"),
        ("mid.nothing(n)", "unknown function `mid.nothing`"),
        ("mid.even(n)", "`even` is private in"),
        ("mid.price_of(1.5)", "expected `Int`, found `Float`"),
        ("mid.weigh(mid.pair(n), 2)", "mid.weigh"),
        ("mid.pair(n).sizes", "sizes"),
        ("words.last(list [1.5])", "Float"),
        ("words.last(3)", "expected `List<T>`, found `Int`"),
        ("num.size(n)", "num"),
        ("true", "Bool"),
    ] {
        f.write(&changed(&shop(), &[("main.vet", "mid.both(n) + ", &format!("{wrong} + "))]));
        let (work, printed) = f.check_all("main.vet", options(), false);
        assert!(printed.out.contains("error C") && printed.out.contains(message), "{wrong}\n{}", printed.out);
        // `words.vet` has a broken example. The parser finds a wrong prefix before that counts.
        let files = if wrong.starts_with("num") { some(&["main.vet"]) } else { some(&["words.vet", "main.vet"]) };
        assert_eq!(work.files, files, "{wrong}");
    }
    // The index still has the right program.
    f.write(&shop());
    assert_eq!(f.ran(), [""; 0]);
}

/// `mid.vet` names `low.vet` only in a body that `f` does not reach, so usually nobody needs the
/// declarations of `low.vet`.
#[test]
fn a_mistake_reads_a_file_that_only_a_body_uses() {
    let files = [
        ("low.vet", "pub fn one(n: Int) -> Int {\n  return n % 9;\n}\n"),
        ("mid.vet", "use low;\n\npub fn two(n: Int) -> Int {\n  return n % 2;\n}\n\npub fn three(n: Int) -> Int {\n  return low.one(n) * 3;\n}\n"),
        ("main.vet", "use mid;\n\nfn f(n: Int) -> Int {\n  return mid.two(n);\n}\n"),
    ];
    let ([_, files], printed) = after("behind", &files, &[("main.vet", "mid.two", "mid.one")]);
    assert!(printed.out.contains("passes nothing on") && printed.out.contains("write `low.one`"), "{}", printed.out);
    assert_eq!(files, some(&["main.vet"]));
}

/// `is_even` without `pub` is nothing for other files, but a contract shows it.
#[test]
fn a_private_function_in_a_contract_is_a_declaration() {
    let part = "pub fn is_even(n: Int) -> Bool {\n  return n % 2 == 0;\n}\n\npub fn half(n: Int) -> Int\n  requires is_even(n)\n{\n  return n / 2;\n}\n";
    let main = "use part;\n\nfn f(n: Int) -> Int\n  requires part.is_even(n)\n{\n  return part.half(n);\n}\n";
    let (_, printed) = after("private", &[("part.vet", part), ("main.vet", main)], &[("part.vet", "pub fn is_even", "fn is_even")]);
    assert!(printed.out.contains("error C023"), "{}", printed.out);
    // And with only the contract as a user.
    let main = "use part;\n\nfn f(n: Int) -> Int {\n  return part.half(n * 2);\n}\n";
    let (_, printed) = after("private-2", &[("part.vet", part), ("main.vet", main)], &[("part.vet", "pub fn is_even", "fn is_even")]);
    assert!(printed.out.contains("error C023"), "{}", printed.out);
}

/// The stamp of a text says little if somebody sets the times, and a link has none of its own.
#[test]
fn a_new_text_is_never_taken_for_the_old_one() {
    let part = |n: u32| format!("pub fn one(n: Int) -> Int {{\n  return 10 / (n - {n});\n}}\n");
    let mut f = Folder::new("stamps");
    let main = "use part;\n\nfn f(n: Int) -> Int {\n  return part.one(n) % 5;\n}\n".to_string();
    f.write(&[("part.vet".to_string(), part(1)), ("main.vet".to_string(), main)].into());
    let path = f.dir.join("part.vet");
    let other = f.dir.join("other.vet");
    let set = |f: &mut Folder, n: u32, write: &dyn Fn(&str)| {
        write(&part(n));
        f.files.insert("part.vet".to_string(), part(n));
        let (work, printed) = f.check_all("main.vet", options(), false);
        assert!(printed.out.contains(&format!("n = {n}\n")), "{n}\n{}", printed.out);
        work.files
    };
    set(&mut f, 1, &|_| ());
    let time = std::fs::metadata(&path).and_then(|m| m.modified()).expect("a file");
    let all = some(&["part.vet", "main.vet"]);
    // As long as the old text, and with its time.
    assert_eq!(set(&mut f, 2, &|text| { std::fs::write(&path, text).expect("writable"); set_time(&path, time) }), all);
    // Another file with this name and this time.
    assert_eq!(set(&mut f, 3, &|text| { std::fs::write(&other, text).expect("writable"); set_time(&other, time); std::fs::rename(&other, &path).expect("writable") }), all);
    // The old text with another time.
    assert_eq!(set(&mut f, 3, &|_| set_time(&path, time + Duration::from_secs(5))), some(&[]));
    // A link, another text behind it, and the link to another file.
    let link = |to: &Path| { std::fs::remove_file(&path).expect("it is there"); std::os::unix::fs::symlink(to, &path).expect("links work here") };
    assert_eq!(set(&mut f, 4, &|text| { std::fs::write(&other, text).expect("writable"); link(&other) }), all);
    assert_eq!(set(&mut f, 5, &|text| std::fs::write(&other, text).expect("writable")), all);
    let third = f.dir.join("third.vet");
    assert_eq!(set(&mut f, 6, &|text| { std::fs::write(&third, text).expect("writable"); link(&third) }), all);
    // Two names for one file.
    let two = "use part;\nuse third;\n\nfn f(n: Int) -> Int {\n  return part.one(n) % third.one(n + 1);\n}\n".to_string();
    f.write(&[("part.vet".to_string(), part(6)), ("main.vet".to_string(), two)].into());
    f.ran();
    set(&mut f, 7, &|text| std::fs::write(&third, text).expect("writable"));
}

/// The index counts the copies of types and functions only from above. Before the limit of a
/// program could be reached, a check counts all of them again.
#[test]
fn the_count_of_copies_does_not_stay_too_high() {
    let types: String = (0..700).map(|i| format!("struct S{i} {{\n  n: Int,\n}}\n")).collect();
    let calls: String = (0..700).map(|i| format!("    sum = sum + part.size(list [S{i} {{ n: {i} }}]);\n")).collect();
    let main = |n: usize| format!("use part;\n\n{types}\nfn f(n: Int) -> Int {{\n  var sum = {n};\n  if n == 3 {{\n{calls}  }}\n  return sum;\n}}\n");
    let part = "pub fn size<T>(read items: List<T>) -> Int {\n  return len(items);\n}\n";
    let mut f = Folder::new("copies");
    let ways: Vec<bool> = (0..20).map(|n| {
        f.write(&[("part.vet".to_string(), part.to_string()), ("main.vet".to_string(), main(n))].into());
        let (work, printed) = f.check_all("main.vet", options(), false);
        assert_eq!(printed.code, 0, "{}", printed.out);
        work.files.is_some()
    }).collect();
    assert!(!ways[0] && ways[1] && ways[2..].contains(&false) && ways.iter().filter(|w| **w).count() > 12, "{ways:?}");
}

/// The limit counts types and functions each for itself. Half of it from both together is far away
/// from it.
#[test]
fn types_and_functions_have_their_own_limit() {
    const COUNT: usize = 5_400;
    let types: String = (0..COUNT).map(|i| format!("struct S{i} {{\n  n: Int,\n}}\n")).collect();
    let calls: String = (0..COUNT).map(|i| format!("    sum = sum + size(Box {{ value: S{i} {{ n: {i} }} }});\n")).collect();
    let part = format!("struct Box<T> {{\n  value: T,\n}}\n\nfn size<T>(read box: Box<T>) -> Int {{\n  return 1;\n}}\n\n{types}\npub fn f(n: Int) -> Int {{\n  var sum = n % 5;\n  if n == 3 {{\n{calls}  }}\n  return sum;\n}}\n\npub fn low(n: Int) -> Int {{\n  return n % 5;\n}}\n");
    // No run comes to `f`, so its copies are not made again.
    let main = "use part;\n\nfn g(n: Int) -> Int {\n  return part.low(n % 2);\n}\n";
    let ([same, files], printed) = after("limits", &[("part.vet", &part), ("main.vet", main)], &[("main.vet", "n % 2", "n % 3")]);
    assert_eq!((same, files), (some(&[]), some(&["main.vet"])), "{}", printed.out);
}

/// Something with a type parameter, and a number that needs a copy of it for the type `S#`.
type Copied = (&'static str, &'static str);

const BOXES: Copied = ("struct Box<T> {\n  value: T,\n}\n\n", "Box { value: S# { n: # } }.value.n");
const CALLS: Copied = ("fn one<T>(read value: T) -> Int {\n  return 1;\n}\n\n", "one(S# { n: # })");

/// So many types, and lines that need a copy for each.
fn copied(of: Copied, count: usize) -> (String, String) {
    ((0..count).map(|i| format!("struct S{i} {{\n  n: Int,\n}}\n")).collect(), (0..count).map(|i| format!("    sum = sum + {};\n", of.1.replace('#', &i.to_string()))).collect())
}

/// A file with ten copies less than the limit.
fn part_of_limit(of: Copied) -> String {
    let (types, sums) = copied(of, 10_000 - 10);
    format!("{}{types}\npub fn f(n: Int) -> Int {{\n  var sum = n % 5;\n  if n == 3 {{\n{sums}  }}\n  return sum;\n}}\n\npub fn low(n: Int) -> Int {{\n  return n % 5;\n}}\n", of.0)
}

fn main_of_limit(of: Copied, more: usize) -> String {
    let (types, sums) = copied(of, more);
    format!("use part;\n\n{}{types}\nfn g(n: Int) -> Int {{\n  var sum = part.low(n);\n  if n == 3 {{\n{sums}  }}\n  return sum;\n}}\n\nfn main() {{}}\n", of.0)
}

/// A small program has few copies of types, and the whole one has too many. The last one that is
/// allowed, and the first one that is not.
#[test]
fn one_type_too_many_in_another_file() {
    let part = part_of_limit(BOXES);
    let mut f = Folder::new("type-limit");
    let mut check = |more: usize| {
        f.write(&[("part.vet".to_string(), part.clone()), ("main.vet".to_string(), main_of_limit(BOXES, more))].into());
        f.check_all("main.vet", options(), false)
    };
    check(1);
    for (more, is_right) in [(2, true), (11, false), (10, true), (11, false), (3, true)] {
        let printed = check(more).1;
        assert_eq!(!printed.out.contains("error C013"), is_right, "{more} more: {}", &printed.out[..printed.out.len().min(2000)]);
    }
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

/// The same with only a part of the files checked. Two files between `main.vet` and the changed line
/// have no new text, so only the behaviour hashes show that `run` does something else.
#[test]
fn another_file_behind_a_prefix_far_away() {
    let step = |n: u32| format!("pub fn step(n: Int) -> Int {{\n  return n % 100 + {n};\n}}\n");
    let files = [
        ("a.vet", &step(1)[..]), ("b.vet", &step(2)), ("c.vet", &step(3)),
        ("low.vet", "use a as l;\nuse b as r;\n\npub fn one(n: Int) -> Int {\n  return l.step(n);\n}\n\npub fn two(n: Int) -> Int {\n  return r.step(n);\n}\n"),
        ("mid.vet", "use low;\n\npub fn both(n: Int) -> Int {\n  return low.one(n) * 1000 + low.two(n);\n}\n"),
        ("main.vet", "use mid;\nuse c;\n\nfn run(n: Int) -> Int {\n  return 10 / (mid.both(n) - 8009) + c.step(n);\n}\n"),
    ];
    // At first `run(7)` gives 8009.
    let ([same, files], printed) = after("far", &files, &[("low.vet", "use a as l;\nuse b as r;", "use b as l;\nuse a as r;"), ("main.vet", "8009", "8009")]);
    assert_eq!((same, files), (some(&[]), some(&["low.vet", "mid.vet", "main.vet"])));
    assert!(!printed.out.contains("R002"), "{}", printed.out);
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
/// reader of `lib/words.vet`, who does not use that file. So the name depends on the path in the
/// command, and on no other file with the same last name.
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
    let (usual, other) = (format!("{}/main.gives", f.dir.display()), format!("{}/lib/../main.gives", f.dir.display()));
    assert_eq!(shown(&f, "main.vet"), usual);
    f.check("main.vet", options(), true);
    assert_eq!(shown(&f, "lib/../main.vet"), other);
    // Now `lib/words.vet` needs another file with the name `main`.
    let mut more = files.clone();
    more.insert("deep/main.vet".to_string(), "pub fn one(n: Int) -> Int {\n  return n;\n}\n".to_string());
    more.insert("lib/words.vet".to_string(), format!("use ../deep/main as m;\n\n{words}\nfn more(n: Int) -> Int {{\n  return m.one(n);\n}}\n"));
    f.write(&more);
    assert_eq!(shown(&f, "main.vet"), usual);
    assert_eq!(shown(&f, "lib/../main.vet"), other);
    f.write(&files);
    assert_eq!(shown(&f, "main.vet"), usual);
    // Another name for the start file has the same index, and nothing in it counts.
    std::os::unix::fs::symlink(f.dir.join("main.vet"), f.dir.join("link.vet")).expect("links work here");
    assert!(f.check_all("main.vet", options(), false).0.files.is_some());
    assert_eq!(f.check_all("link.vet", options(), false).0.files, None);
    assert_eq!(shown(&f, "link.vet"), format!("{}/link.gives", f.dir.display()));
    assert_eq!(shown(&f, "main.vet"), usual);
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

/// Only `rarely(4)` comes to the bodies of two other files. `first` is there for each call with
/// other types, and it calls a function that no other file can see.
const RARE: &str = "\
use base/num;
use words as w;

pub fn rarely(n: Int) -> Int {
  if n != 4 {
    return 0;
  }
  return num.size(n) + w.sum_of(\"ab\");
}

fn start(n: Int) -> Int {
  return n % 2;
}

pub fn first<T>(read items: List<T>) -> T
  requires len(items) > 1
{
  return copy(items[start(len(items))]);
}
";

/// Three files with the same names. The first two differ only in a body, and `step` of the third one
/// can fail.
const TWINS: [&str; 3] = ["way/old", "way/new", "way/rough"];

fn twin(step: &str) -> String {
    format!("pub struct Item {{\n  n: Int,\n}}\n\npub error Bad {{\n  Low,\n}}\n\npub fn step(n: Int) -> Int{step}\n}}\n\npub fn hard(n: Int) -> Int\n  errors Bad\n{{\n  if n % 2 != 0 {{\n    fail Bad.Low;\n  }}\n  return n % 5;\n}}\n")
}

/// `key` waits and `quiet` does not. Their signatures say the same.
const KEY: &str = "\
pub fn key(n: Int) -> Int
  effects Console
{
  var left = n % 50 + 60;
  match wait_byte(edit left) {
    Option.Some { value } => {
      return value;
    }
    Option.None => {}
  }
  return 0;
}

pub fn quiet(n: Int) -> Int
  effects Console
{
  print(n);
  return 7 - n % 3;
}
";

/// The program of the random test. It has a long way through files with one small thing each, so
/// that a few changes are not most of the program. Nobody calls `low_of` in `way/u.vet`, and no run
/// of `hears` waits for a key.
fn random_shop() -> Texts {
    let mut files = changed(&shop(), &[
        ("main.vet", "use words;\n", "use words;\nuse deep/rare;\nuse way/c;\nuse way/d;\nuse way/u;\nuse way/new as twin;\nuse way/rough;\nuse way/ask;\nuse way/look;\nuse way/box;\nuse way/same;\nuse way/unit;\nuse way/grid;\n"),
        ("main.vet", "fn alone", "fn cells(n: Int) -> Int\n  requires n >= 0 && n < 9\n{\n  let size = same.same(unit.cell(n), unit.cell(1)).size;\n  return grid.moved(unit.cell(n)) + grid.sized(n) + unit.low(n) * size;\n}\n\nfn copies(n: Int) -> Int {\n  return same.same(box.make(n), box.make(3)).inner.n;\n}\n\nfn looks(n: Int) -> Bool {\n  return look.look(n) == box.make(3);\n}\n\nfn seldom(n: Int) -> Int {\n  return rare.rarely(n) + rare.first(list [n, 2]) + c.third(n) + d.fourth(d.made(n));\n}\n\nfn twins(n: Int) -> Int {\n  if u.is_made(n) {\n    return twin.step(n);\n  }\n  return rough.step(n) catch {\n    rough.Bad.Low => 0,\n  };\n}\n\nfn listen(n: Int) -> Int\n  effects Console\n{\n  if n % 4 != 1 {\n    return 10 / (n - 40);\n  }\n  return 20 / (ask.asked(n) - 103);\n}\n\nfn hears(n: Int) -> Int\n  effects Console\n{\n  if n % 5 == 9 {\n    return ask.asked(n);\n  }\n  return 10 / (n - 41);\n}\n\nfn alone"),
    ]);
    files.insert("way/key.vet".to_string(), KEY.to_string());
    for (stem, step) in TWINS.iter().zip([" {\n  return n % 9;", " {\n  return n % 8;", "\n  errors Bad\n{\n  if n == 3 {\n    fail Bad.Low;\n  }\n  return n % 7;"]) {
        files.insert(format!("{stem}.vet"), twin(step));
    }
    files.insert("deep/rare.vet".to_string(), RARE.replace("use ", "use ../"));
    for (name, text) in [
        ("way/a.vet", "use ../base/num;\n\npub fn first(n: Int) -> Int {\n  return num.size(n) + 1;\n}\n"),
        ("way/b.vet", "use a;\n\npub fn second(n: Int) -> Int\n  ensures result < a.first(6) + 1\n{\n  return a.first(n + 1);\n}\n"),
        ("way/c.vet", "use b;\n\npub fn third(n: Int) -> Int {\n  return 20 / b.second(n);\n}\n"),
        ("way/d.vet", "use ../right/part as r;\n\npub struct Pair {\n  token: r.Token,\n  n: Int,\n}\n\npub fn made(n: Int) -> Pair {\n  return Pair { token: r.token(n), n: n % 50 };\n}\n\npub fn fourth(pair: Pair) -> Int\n  requires pair.n > 0 - 51\n{\n  return 10 / (pair.token.size - pair.n);\n}\n"),
        ("way/e.vet", "pub const FAR = 5;\n"),
        // `look` shows a value with a type from `far/c.vet`, which it does not use. Two others have
        // the name `c` too, and a change can put `right/c.vet` behind `look`.
        ("far/c.vet", "pub struct T {\n  n: Int,\n}\n"),
        ("right/c.vet", "pub fn one() -> Int {\n  return 1;\n}\n"),
        ("way/box.vet", "use ../far/c as t;\n\npub struct Box {\n  inner: t.T,\n}\n\npub fn make(n: Int) -> Box {\n  return Box { inner: t.T { n: n % 20 } };\n}\n"),
        ("way/look.vet", "use box;\n\npub fn look(n: Int) -> box.Box\n  ensures result == box.make(3)\n{\n  return box.make(n);\n}\n"),
        // The copy of `same` for `box.Box` is in the code of `main.vet`, with the names of this file.
        ("way/same.vet", "pub fn same<T>(read item: T, read other: T) -> T\n  where T: Equal\n  ensures result == other\n{\n  return copy(item);\n}\n\nfn own() -> Int {\n  return 7;\n}\n"),
        // `grid` and `main.vet` have values with a limit, and neither says so.
        ("way/unit.vet", "pub const TOP = 9;\n\nconst END = TOP + 2;\n\npub type Low = Int where self >= 0 && self <= TOP;\n\npub type Odd = Int where self % 2 == 1 && self < END;\n\npub struct Cell {\n  at: Low,\n  size: Odd,\n  last: Low,\n}\n\npub fn cell(n: Int) -> Cell\n  requires n >= 0 && n < 10\n{\n  return Cell { at: n, size: n % 3 * 2 + 1, last: 9 - n };\n}\n\npub fn low(n: Low) -> Low {\n  return (n + 3) % 10;\n}\n"),
        ("way/grid.vet", "use unit;\n\npub fn moved(cell: unit.Cell) -> Int {\n  var at = cell.at;\n  at = at + 1;\n  return at;\n}\n\npub fn sized(n: Int) -> Int\n  requires n >= 0 && n < 10\n{\n  var size = unit.cell(n).size;\n  size = size + 2;\n  return size;\n}\n\npub fn total(read cells: List<unit.Cell>) -> Int {\n  var all = 0;\n  for cell in cells {\n    all = all + unit.low(cell.at) * cell.size % 50;\n  }\n  return 10 / (all - 31);\n}\n"),
        ("way/ask.vet", "use key;\n\npub fn asked(n: Int) -> Int\n  effects Console\n{\n  return key.key(n);\n}\n"),
        ("way/f.vet", "use old as p;\n\npub fn made(n: Int) -> p.Item {\n  return p.Item { n: n % 5 };\n}\n"),
        // Here no declaration has the prefix, so only the body says what changed.
        ("way/g.vet", "use old as p;\n\nfn lower(n: Int) -> Int {\n  return p.step(n);\n}\n\npub fn low(n: Int) -> Int {\n  return lower(n);\n}\n"),
        // With the two files exchanged, `caught` divides by zero.
        ("way/h.vet", "use new as x;\nuse old as y;\n\npub fn made(n: Int) -> Int\n  errors x.Bad, y.Bad\n{\n  if n < 0 {\n    return y.hard(n)?;\n  }\n  return x.hard(n)?;\n}\n"),
        ("way/u.vet", "use f;\nuse g;\nuse h;\nuse old;\nuse new;\n\npub fn caught(n: Int) -> Int {\n  return h.made(n) catch {\n    old.Bad.Low => 10 / (n % 9 - 4),\n    new.Bad.Low => 0,\n  };\n}\n\npub fn is_made(n: Int) -> Bool {\n  return f.made(n) == (old.Item { n: 3 });\n}\n\npub fn low_of(n: Int) -> Int {\n  return g.low(n);\n}\n"),
    ] {
        files.insert(name.to_string(), text.to_string());
    }
    files
}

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

    /// A new function in `user` that calls one of a used file, and that handles an error or not.
    /// `line` is the start of the `use` line.
    fn new_call(&mut self, files: &mut Texts, user: &str, line: &str) -> Option<()> {
        let text = files.get(user)?;
        let folder = user.rsplit_once('/').map_or("", |(folder, _)| folder);
        let (a, b) = self.pick(&Changes::lines(text, 0, text.len(), &[line]))?;
        let path = text[a..b].split([' ', ';']).nth(1)?;
        let prefix = text[a..b].trim_end().trim_end_matches(';').rsplit(['/', ' ']).next()?;
        let used = files.iter().find(|(name, _)| to_path(folder, name.trim_end_matches(".vet")) == path)?.1;
        let functions: Vec<String> = decls(used).into_iter().filter(|d| d.1 && used[d.2..].starts_with("pub ")).map(|d| d.0).collect();
        let (function, n) = (self.pick(&functions)?, self.count);
        let (errors, mark) = self.pick(&[("", ""), ("", "?"), ("\n  errors rough.Bad", ""), ("\n  errors rough.Bad", "?"), ("\n  effects Console", "")])?;
        let call = format!("\nfn call_{n}(n: Int) -> Int{errors}\n{{\n  return {prefix}.{function}(n){mark};\n}}\n");
        files.get_mut(user)?.push_str(&call);
        Some(())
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
        Some(match self.below(60) {
            57..=59 => {
                // A limit, or a constant in one. The files with its values stay as they are.
                let mut files = files.clone();
                let text = files.get_mut("way/unit.vet")?;
                // The last four change the size in memory, and with it how C passes a `Cell`.
                let changes = [("self >= 0", "self >= 1"), ("self <= TOP;", "self <= TOP + 300;"), ("self <= TOP;", "self <= TOP + 5000000000;"), ("self < END;", "self < END * 9000;"), ("self < END;", "self != END;"), ("self <= TOP", "self < TOP"), ("self < END", "self <= END"), ("self % 2 == 1", "self % 2 != 0"), ("self <= TOP;", "self <= TOP && self != 4;"), ("at: Low", "at: Int"), ("size: Odd", "size: Low")];
                if self.below(3) == 0 {
                    let all: Vec<Decl> = decls(text).into_iter().filter(|d| !d.1 && !text[d.2..d.3].contains('{')).collect();
                    let (_, _, from, to) = self.pick(&all)?;
                    *text = self.number(text, from, to)?;
                } else {
                    let (old, new) = self.pick(&changes)?;
                    *text = if text.contains(old) { text.replace(old, new) } else { text.replace(new, old) };
                }
                ("limit", files)
            }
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
                // Other changes can leave an empty file.
                let at = self.below(text.len().max(1));
                ("syntax", with(format!("{}{}", text.get(..at)?, text.get(at + 1..)?)))
            }
            36..=38 => {
                // A wrong type, a name that is not there, or one that is maybe in a file behind the
                // used one. The message for it reads the declarations of these files.
                let (_, from, to) = of_function()?;
                let other = self.pick(&names)?;
                let far = self.pick(&decls(&files[&other]))?.0;
                let used = self.pick(&uses).and_then(|(a, b)| text[a..b].trim_end().trim_end_matches(';').rsplit(['/', ' ']).next());
                let wrong = match (self.below(3), used) {
                    (0, _) => "1.5".to_string(),
                    (1, _) | (_, None) => format!("{far}_"),
                    (_, Some(used)) => format!("{used}.{far}"),
                };
                let places: Vec<usize> = text[from..to].match_indices("return ").map(|(i, _)| from + i + 7).collect();
                let at = self.pick(&places)?;
                ("mistake", with(format!("{}{wrong} + {}", &text[..at], &text[at..])))
            }
            39 => {
                let (_, from, to) = of_function()?;
                let (at, _) = self.pick(&Changes::lines(text, from, to, &["  return"]))?;
                ("effect", with(format!("{}  print(1);\n{}", &text[..at], &text[at..])))
            }
            40 => {
                // A used file gets a `use` line for its user.
                let folder = |name: &str| name.rsplit_once('/').map_or("", |(folder, _)| folder).to_string();
                let stem = name.strip_suffix(".vet")?;
                let used: Vec<String> = names.iter().filter(|other| {
                    let path = to_path(&folder(&name), other.trim_end_matches(".vet"));
                    text.contains(&format!("use {path};")) || text.contains(&format!("use {path} as"))
                }).cloned().collect();
                let used = self.pick(&used)?;
                let mut files = files.clone();
                files.get_mut(&used)?.insert_str(0, &format!("use {} as back;\n", to_path(&folder(&used), stem)));
                ("circle", files)
            }
            41..=44 => {
                // Another file behind a prefix, with equal declarations or nearly so, and sometimes
                // a new caller of what is behind it. The declarations of no other file change.
                let user = self.pick(&["way/f.vet", "way/g.vet", "way/g.vet", "way/h.vet", "way/u.vet", "main.vet"])?;
                let mut files = files.clone();
                let text = files.get_mut(user)?;
                if user == "way/h.vet" {
                    *text = text.replace("use new as x", "use new as z").replace("use old as y", "use new as y").replace("use new as z", "use old as x");
                    return Some(("twin", files));
                }
                let folder = user.rsplit_once('/').map_or("", |(folder, _)| folder);
                let (a, b) = self.pick(&Changes::lines(text, 0, text.len(), &["use "]))?;
                let path = text[a..b].split([' ', ';']).nth(1)?;
                let prefix = text[a..b].trim_end().trim_end_matches(';').rsplit(['/', ' ']).next()?;
                let old = TWINS.iter().find(|stem| to_path(folder, stem) == path)?;
                let new = self.pick(&TWINS).filter(|new| new != old)?;
                let line = format!("use {} as {prefix};\n", to_path(folder, new));
                text.replace_range(a..b, &line);
                if self.below(2) == 0 {
                    self.new_call(&mut files, "main.vet", "use way/u");
                }
                ("twin", files)
            }
            45..=47 => {
                let mut files = files.clone();
                let user = if self.below(2) == 0 { "main.vet" } else { &name };
                self.new_call(&mut files, user, "use ")?;
                ("new call", files)
            }
            48 | 49 => {
                let changes = [("way/ask.vet", "key.key(", "key.quiet("), ("main.vet", "(n - 41)", "(n - 42)"),("main.vet", "fn main()", "fn main(read input: Text)"), ("main.vet", "print(alone", "print(len(stdin));\n  print(alone")];
                let (file, old, new) = self.pick(&changes)?;
                let mut files = files.clone();
                let text = files.get_mut(file)?;
                *text = if text.contains(new) { text.replace(new, old) } else { text.replace(old, new) };
                ("keys", files)
            }
            50 | 51 => {
                // A `use` line that no declaration names, for a file with the last name of another one.
                // Or for the file of a type that only a copy for another file has.
                let changes = [
                    ("way/box.vet", "use ../right/c as more;\n", "n % 20", "n % 20 * more.one()"),
                    ("way/same.vet", "use box as q;\n", "return 7;", "return q.make(7).inner.n;"),
                ];
                let (file, line, old, new) = self.pick(&changes)?;
                let mut files = files.clone();
                let text = files.get_mut(file)?;
                *text = if text.contains(line) { text.replace(line, "").replace(new, old) } else { format!("{line}{}", text.replace(old, new)) };
                ("far use", files)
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
/// store. Returns what it prints. The index is only for one of these paths at a time, so the usual
/// one has a store of its own.
fn by_command(f: &Folder, step: usize) -> String {
    let (dir, file) = [("", "main.vet"), ("left", "../main.vet"), ("", "left/../main.vet"), ("right", ".././main.vet"), ("", "./main.vet")][step % 5];
    let dir = f.dir.join(dir);
    let args = ["check", file, "--json"];
    let args = &args[..2 + step / 5 % 2];
    let run = |cache: &Path| end(&vet_command(&dir, args).env("VET_CACHE", cache).output().expect("vet runs"));
    let (with, without) = (run(&f.dir.join(if step == 0 { "cache-of-command" } else { "cache" })), run(Path::new("")));
    assert!(with == without, "with the store:\n{}{}\n\nwithout it:\n{}{}\n\n{:#?}", with.0, with.1, without.0, without.1, f.files);
    with.0
}

/// A number for a longer run by hand.
fn number(name: &str, usual: usize) -> usize {
    std::env::var(name).map_or(usual, |n| n.parse().expect("a number"))
}

const WORKERS: usize = 4;

/// Changes the program of `random_shop` or of another one so often, in a folder for each thread. `look` gets the
/// folder, the kind of the last change and the number of the step, and says whether the program is
/// without a compile error.
fn random_changes(name: &str, count: usize, random_shop: fn() -> Texts, look: impl Fn(&Folder, &mut Changes, &'static str, usize) -> bool + Sync) {
    let seed = number("VET_SEED", 1);
    std::thread::scope(|scope| {
        for worker in 0..WORKERS {
            let look = &look;
            scope.spawn(move || {
                let mut f = Folder::new(&format!("{name}-{worker}"));
                for part in ["left", "right"] {
                    std::fs::create_dir_all(f.dir.join(part)).expect("writable");
                }
                let mut changes = Changes { rng: Rng::new((seed * 100 + worker) as u64), count: 0, history: vec![] };
                // The last program without a compile error, and how many had one since.
                let (mut right, mut broken) = (random_shop(), 0);
                f.write(&right);
                look(&f, &mut changes, "nothing", 0);
                for step in 0..count / WORKERS {
                    if step % 40 == 39 {
                        right = random_shop();
                        broken = 0;
                        changes.history.clear();
                        f.write(&right);
                    }
                    // Sometimes nothing checks the program between two changes.
                    let is_checked = changes.below(5) > 0;
                    // A mistake stays for some steps, so that changes meet it.
                    let from = if broken > 1 { right.clone() } else { f.files.clone() };
                    let mut change = |from: &Texts| (0..500).find_map(|_| changes.one(from).filter(|(_, new)| new != from)).expect("one of many kinds has a place");
                    let (kind, mut new) = change(&from);
                    // Two changes at once: one can be a mistake, and the other one behind it.
                    if step % 5 == 0 {
                        new = change(&new).1;
                    }
                    f.write_somehow(&new, &mut changes.rng);
                    if !is_checked {
                        continue;
                    }
                    if look(&f, &mut changes, kind, step) {
                        right = new;
                        broken = 0;
                        changes.history.push(right.clone());
                    } else {
                        broken += 1;
                    }
                }
            });
        }
    });
}

#[test]
fn random_changes_print_the_same() {
    let kinds = Mutex::new(BTreeMap::<&str, [usize; 3]>::new());
    // Right ones, functions that ran, all of them, and those that did not check every file.
    let ran = Mutex::new([0; 4]);
    random_changes("random", number("VET_CHANGES", 1600), random_shop, |f, changes, kind, step| {
        let start = if changes.below(8) == 0 { "tool.vet" } else { "main.vet" };
        let mut opts = options();
        opts.seed = u64::from(changes.below(20) == 0);
        if changes.below(10) == 0 {
            let all: Vec<String> = decls(&f.files[start]).into_iter().filter(|d| d.1).map(|d| d.0).collect();
            opts.only = changes.pick(&all);
        }
        let is_all = opts.only.is_none() && opts.seed == 0;
        let (work, printed) = f.check_all(start, opts, changes.below(4) == 0);
        let again = work.ran;
        // Often from the folder itself: then a file can be shown as a prefix of others.
        if changes.below(3) == 0 {
            by_command(f, if step % 6 == 0 { step + 1 } else { 0 });
        }
        let is_right = !printed.out.contains("error C") && !printed.out.contains("\"code\":\"C") && printed.code != 2;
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
        ran[3] += usize::from(work.files.is_some());
        is_right
    });
    let (kinds, ran) = (kinds.into_inner().expect("no panic"), ran.into_inner().expect("no panic"));
    println!("{} checks, {} of them not of all files, {} right ones ran {} functions, by kind (all, right, with runs): {kinds:?}", ran[2], ran[3], ran[0], ran[1]);
    // About a quarter is right, most of the 69 functions stay remembered, and about half of the
    // checks do not look at all files.
    assert!(ran[0] * 5 > ran[2] && ran[1] < ran[0] * 14 && ran[1] > 0 && ran[3] * 5 > ran[2] * 2, "{kinds:?} {ran:?}");
}

// ---------------------------------------------------------------- the parts for `vet run`

impl Folder {
    /// The parts that `vet run` would start, or the compile errors, with the index of this folder.
    /// They must be the same as without an index. Also the complete files.
    fn parts(&self, file: &str) -> (Result<Vec<String>, String>, Option<Vec<String>>) {
        let path = format!("{}/{file}", self.dir.display());
        let (with, files) = names_of_parts(&path, &Cache::at(Some(self.dir.join("cache-of-parts")), 100 << 20));
        let empty = self.dir.join("empty");
        let _ = std::fs::remove_dir_all(&empty);
        let (without, all) = names_of_parts(&path, &Cache::at(Some(empty), 100 << 20));
        assert_eq!(all, None);
        assert!(with == without, "{files:?} are complete\nwith an index:\n{with:?}\n\nwithout it:\n{without:?}\n\n{:#?}", self.files);
        let folder = format!("{}/", self.dir.display());
        (with, files.map(|names| names.iter().map(|name| name.replace(&folder, "")).collect()))
    }
}

/// As `COMPLETE`, for `vet run`. A body reaches only its own file, because the others have only calls
/// to it.
const COMPLETE_FOR_RUN: &[Case] = &[
    ("nothing", &[], &[]),
    ("a line above", &[("base/num.vet", "fn less", "// new\n\nfn less")], &["base/num.vet"]),
    ("a body that others reach", &[("base/num.vet", "- STEP", "- STEP - 1")], &["base/num.vet"]),
    ("a mistake in a body", &[("left/part.vet", "n % 100 + 1", "n % 100 + 1.5")], &["left/part.vet", "mid.vet", "main.vet"]),
    // A declaration in `mid.vet` names `num`, so `main.vet` can have something of it too.
    ("a contract", &[("base/num.vet", "price > 1\n", "price > 2\n")], &["base/num.vet", "left/part.vet", "mid.vet", "main.vet"]),
    ("a comment in a contract", &[("base/num.vet", "price > 1\n", "price > 1 // new\n")], &["base/num.vet", "left/part.vet", "mid.vet", "main.vet"]),
    ("a contract that no other declaration names", &[("mid.vet", "requires token != r.token(5)", "requires token != r.token(6)")], &["mid.vet", "main.vet"]),
    ("a body with type parameters", &[("words.vet", "len(items) - 1]", "len(items) - 1 + 0]")], &["words.vet", "main.vet"]),
    // The copies in `main.vet` have the line inside the function.
    ("a line in a body with type parameters", &[("words.vet", "  return copy(items[len(items) - 1]);", "\n  return copy(items[len(items) - 1]);")], &["words.vet", "main.vet"]),
    ("another length of an array in a struct", &[("base/num.vet", "COUNT = 3", "COUNT = 4")], &["base/num.vet", "left/part.vet", "mid.vet", "main.vet"]),
    ("no `main`", &[("main.vet", "fn main()", "fn other()")], &["main.vet"]),
    ("a new prefix in a far file", &[("base/num.vet", "pub const LIMIT = 40", "use ../right/part as more;\n\npub const LIMIT = 40")], &["base/num.vet"]),
    // The same declarations, but from another file.
    ("another file behind a prefix", &[("main.vet", "use right/part as p;", "use left/part as p;")], &["main.vet"]),
];

#[test]
fn only_files_that_a_change_reaches_are_built() {
    let mut wrong = vec![];
    for (what, changes, files) in COMPLETE_FOR_RUN {
        let mut f = Folder::new("built");
        f.write(&shop());
        assert_eq!(f.parts("main.vet").1, None, "{what}: the first build");
        f.write(&changed(&shop(), changes));
        let (found, complete) = f.parts("main.vet");
        if complete.as_ref().is_none_or(|complete| complete != files) {
            wrong.push(format!("{what}: {complete:?} and not {files:?}"));
        }
        let again = f.parts("main.vet").1;
        if found.is_ok() && again != Some(vec![]) {
            wrong.push(format!("{what}: {again:?} a second time"));
        }
        f.write(&shop());
        assert!(f.parts("main.vet").1.is_some(), "{what}: back");
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A text with the mark that stands for a line in the C text changes the parts of all files.
#[test]
fn the_mark_of_a_line_makes_all_parts_new() {
    let mut f = Folder::new("mark");
    f.write(&shop());
    f.parts("main.vet").0.expect("no mistake");
    for (text, files) in [("fn alone", some(&["main.vet"])), ("// \u{fdd0}0\nfn alone", None), ("// \u{fdd0}1\nfn alone", None), ("// 2\nfn alone", some(&["main.vet"]))] {
        f.write(&changed(&shop(), &[("main.vet", "fn alone", text), ("main.vet", "n - 3", "n - 2")]));
        assert_eq!(f.parts("main.vet").1, files, "{text}");
    }
}

/// A rule looks at `main` and whether something far behind it waits for keys. Only a body says so.
#[test]
fn a_far_body_that_waits_is_a_mistake_in_main() {
    let mut f = Folder::new("far-key");
    let main = "use mid;\n\nfn main(read input: Text)\n  effects Console\n{\n  print(mid.half(len(input)));\n}\n";
    let mid = "use key;\n\npub fn half(n: Int) -> Int\n  effects Console\n{\n  return key.quiet(n) / 2;\n}\n";
    let files: Texts = with_pads(&[("key.vet", KEY), ("mid.vet", mid), ("main.vet", main)]).into_iter().map(|(name, text)| (name.to_string(), text)).collect();
    f.write(&files);
    f.parts("main.vet").0.expect("no mistake");
    f.write(&changed(&files, &[("key.vet", "  print(n);\n", "  key(n);\n")]));
    let (found, files) = f.parts("main.vet");
    assert!(found.is_err_and(|text| text.contains("main.main")) && files.is_some());
}

#[test]
fn random_changes_make_the_same_parts() {
    // All, the right ones, and those of each that did not look at all files.
    let counts = Mutex::new([0; 4]);
    random_changes("random-parts", number("VET_CHANGES", 1600), random_shop, |f, changes, _, _| {
        let (parts, files) = f.parts(if changes.below(8) == 0 { "tool.vet" } else { "main.vet" });
        let mut counts = counts.lock().expect("no panic");
        for (count, is_one) in counts.iter_mut().zip([true, parts.is_ok(), files.is_some(), parts.is_ok() && files.is_some()]) {
            *count += usize::from(is_one);
        }
        parts.is_ok()
    });
    let [all, right, short, both] = counts.into_inner().expect("no panic");
    println!("{all} builds, {right} of them right, {short} not of all files, {both} of these right");
    assert!(right * 5 > all && short * 2 > all && both * 2 > right);
}

// ---------------------------------------------------------------- `vet run` as a command

const STORE: &str = "cache-of-runs";

impl Folder {
    fn run_command(&self, file: &str, count: usize, cache: &Path) -> Command {
        let mut c = vet_command(&self.dir, &["run", file]);
        c.args(vec!["x"; count]).env("VET_CACHE", cache);
        c
    }

    /// What `vet run` does with `count` arguments and two keys. It must be the same as without an
    /// index and an image. Then only finished parts are in the cache, and their names are hashes of
    /// their whole C text. With `is_empty` there are none of these either.
    fn run(&self, file: &str, count: usize, is_empty: bool) -> End {
        let run = |cache: &str| end(&feed(&mut self.run_command(file, count, &self.dir.join(cache)), b"gh"));
        let with = run(STORE);
        let plain = if is_empty { "no-parts" } else { "only-parts" };
        let without = run(plain);
        assert!(with == without, "{file} with {count} arguments\nwith an index:\n{with:?}\n\nwithout it:\n{without:?}\n\n{:#?}", self.files);
        for entry in entries(&self.dir.join(plain)) {
            // The numbers at the start of a cache entry and of an object of macOS.
            if is_empty || !std::fs::read(&entry).expect("readable").get(16..20).is_some_and(|b| b == [0xcf, 0xfa, 0xed, 0xfe]) {
                std::fs::remove_file(entry).expect("it is ours");
            }
        }
        with
    }
}

/// The finished parts, the index, the image and the version of Clang.
fn entries(cache: &Path) -> Vec<PathBuf> {
    let mut all: Vec<PathBuf> = std::fs::read_dir(cache.join("vet-cache")).into_iter().flatten().map(|e| e.expect("readable").path()).collect();
    all.retain(|path| path.extension().is_some_and(|e| e == "vet-part"));
    all.sort();
    all
}

const BASE: &str = "\
pub const COUNT = 3;
pub const STEP = 10;

pub struct Item {
  n: Int,
}

pub fn made(n: Int) -> Item {
  return Item { n: n };
}

pub fn small(n: Int) -> Int {
  return n + 1;
}

pub fn half(n: Int) -> Int
  requires n != 4
{
  return n / 2;
}

pub fn first<T>(read items: List<T>, at: Int) -> T {
  return copy(items[at]);
}
";

const ROWS: &str = "\
use base as b;

pub struct Row {
  item: b.Item,
  cells: [Int; b.COUNT],
}

pub fn row(n: Int) -> Row {
  return Row { item: b.made(n), cells: [b.STEP; b.COUNT] };
}

pub fn size(all: Row) -> Int {
  return len(all.cells) * 1000 + all.cells[0];
}

pub fn halves(n: Int) -> Int {
  return b.half(n) + b.half(n + 1);
}
";

const CAUGHT: &str = "\
use old as x;
use new as y;

pub fn made(n: Int) -> Int
  errors x.Bad, y.Bad
{
  if n < 0 {
    return y.hard(n)?;
  }
  return x.hard(n)?;
}
";

/// Each number of arguments runs another part of the program.
const START: &str = "\
use base;
use rows;
use caught;
use old;
use new;
use old as twin;

fn next(n: Int) -> Int {
  return caught.made(n) catch {
    old.Bad.Low => 100,
    new.Bad.Low => 200,
  };
}

fn main(read args: List<Text>)
  effects Console
{
  let n = len(args);
  if n == 0 {
    print(rows.size(rows.row(7)));
    print(rows.row(7).item.n);
  }
  if n == 1 {
    print(base.small(1));
    print(base.first(list [5, 6], 1));
    print(base.first(list [\"a\", \"b\"], 0));
  }
  if n == 2 {
    print(rows.halves(8));
  }
  if n == 3 {
    print(next(1));
    print(twin.step(17));
  }
  if n == 4 {
    print(base.first(list [1], n));
  }
  if n == 5 {
    var left = 500;
    for i in 0..3 {
      match wait_byte(edit left) {
        Option.Some { value } => {
          print(value);
        }
        Option.None => {
          print(0);
        }
      }
    }
  }
  if n == 6 {
    for i in 0..100000 {
      print(\"a line of some length \");
    }
  }
}
";

fn program() -> Texts {
    let (old, new) = (twin(" {\n  return n % 9;"), twin(" {\n  return n % 8;"));
    with_pads(&[("base.vet", BASE), ("rows.vet", ROWS), ("caught.vet", CAUGHT), ("old.vet", &old), ("new.vet", &new), ("main.vet", START)])
        .into_iter().map(|(name, text)| (name.to_string(), text)).collect()
}

/// A change, the number of arguments, and a piece of the output before it and after it.
type RunCase = (&'static str, &'static [(&'static str, &'static str, &'static str)], usize, &'static str, &'static str);

const RUNS: &[RunCase] = &[
    ("the length of an array in a far type", &[("base.vet", "COUNT = 3", "COUNT = 5")], 0, "3010\n7\n", "5010\n7\n"),
    ("a far constant", &[("base.vet", "STEP = 10", "STEP = 20")], 0, "3010\n7\n", "3020\n7\n"),
    ("a field before the others of a far type", &[("base.vet", "  n: Int,\n}", "  more: Float,\n  n: Int,\n}"), ("base.vet", "{ n: n }", "{ more: 1.5, n: n }")], 0, "3010\n7\n", "3010\n7\n"),
    ("the order of fields", &[("rows.vet", "  item: b.Item,\n  cells: [Int; b.COUNT],\n", "  cells: [Int; b.COUNT],\n  item: b.Item,\n")], 0, "3010\n7\n", "3010\n7\n"),
    ("a small function", &[("base.vet", "n + 1;", "n + 2;")], 1, "2\n6\na\n", "3\n6\na\n"),
    ("a function with a type parameter", &[("base.vet", "items[at]", "items[1 - at]")], 1, "2\n6\na\n", "2\n5\nb\n"),
    ("a contract of a far function", &[("base.vet", "n != 4", "n != 9")], 2, "8\n", "error R012: contract broken: n != 9"),
    ("the same contract with other spaces", &[("base.vet", "n != 4", "n  != 9")], 2, "8\n", "n  != 9"),
    ("no contract", &[("base.vet", "  requires n != 4\n", "")], 2, "8\n", "8\n"),
    ("a line above a function with a type parameter", &[("base.vet", "pub fn first", "\n\npub fn first")], 4, "base.first, line 23: items[at]", "base.first, line 25: items[at]"),
    ("a line in a function with a type parameter", &[("base.vet", "  return copy", "  // why\n  return copy")], 4, "base.first, line 23: items[at]", "base.first, line 24: items[at]"),
    ("two files exchanged, with equal errors", &[("caught.vet", "use old as x;\nuse new as y;", "use new as x;\nuse old as y;")], 3, "100\n8\n", "200\n8\n"),
    ("another file with an equal function", &[("main.vet", "use old as twin;", "use new as twin;")], 3, "100\n8\n", "100\n1\n"),
    ("a new function", &[("base.vet", "n + 1;\n}", "more(n);\n}\n\nfn more(n: Int) -> Int {\n  return n * 7;\n}")], 1, "2\n6\na\n", "7\n6\na\n"),
    ("a mistake", &[("base.vet", "n + 1;", "n + 1.5;")], 1, "2\n6\na\n", "error C"),
    ("a mistake in a far file", &[("base.vet", "pub fn half(n: Int)", "pub fn half(n: Int, m: Int)")], 1, "2\n6\na\n", "rows.halves"),
    ("a program that waits for keys", &[("main.vet", "print(value);", "print(value + 1);")], 5, "103\n104\n0\n", "104\n105\n0\n"),
    ("a program that prints much", &[("main.vet", "a line of some", "one line of some")], 6, "a line of some length \na line", "one line of some length \none line"),
    ("no `main`", &[("main.vet", "fn main(read args: List<Text>)", "fn start(read args: List<Text>)")], 1, "2\n6\na\n", "error C015"),
    ("the mark of a line in a text", &[("main.vet", "list [\"a\"", "list [\"\u{fdd0}0123456789abcdef7\"")], 1, "2\n6\na\n", "\u{fdd0}0123456789abcdef7\n"),
];

#[test]
fn a_change_reaches_the_program_that_runs() {
    let mut f = Folder::new("runs");
    for (what, changes, count, before, after) in RUNS {
        f.write(&program());
        let first = f.run("main.vet", *count, false);
        assert!(format!("{}{}", first.0, first.1).contains(before), "{what}: {first:?}");
        f.write(&changed(&program(), changes));
        let second = f.run("main.vet", *count, true);
        assert!(format!("{}{}", second.0, second.1).contains(after), "{what}: {second:?}");
        f.write(&program());
        assert_eq!(f.run("main.vet", *count, false), first, "{what}: back");
    }
}

/// The same text at another path, and another text at the same one.
#[test]
fn files_with_new_names_run() {
    let mut f = Folder::new("run-names");
    f.write(&program());
    let first = f.run("main.vet", 3, false);
    let mut files = changed(&program(), &[("caught.vet", "use old as x", "use older as x"), ("main.vet", "use old;", "use older as old;")]);
    files.insert("older.vet".to_string(), files["old.vet"].clone());
    f.write(&files);
    assert_eq!(f.run("main.vet", 3, false), first);
    // The errors have their place from the path: the one that is caught has another file now.
    let files = changed(&files, &[("main.vet", "use new;", "use old as new;"), ("caught.vet", "use new as y", "use old as y")]);
    f.write(&files);
    assert_eq!(f.run("main.vet", 3, false), first);
    // `old.vet` and `new.vet` exchange their texts.
    let mut files = program();
    let (old, new) = (files["old.vet"].clone(), files["new.vet"].clone());
    files.insert("old.vet".to_string(), new);
    files.insert("new.vet".to_string(), old);
    f.write(&files);
    assert_eq!(f.run("main.vet", 3, false).0, "100\n1\n");
}

/// `mid.made` gives a value of the other file with the same name and the same text. Nothing in
/// `main.vet` says so, and it compares such values.
#[test]
fn twins_in_two_folders_run() {
    let item = "pub struct Item {\n  n: Int,\n}\n";
    let mid = "use a/z;\n\npub fn made(n: Int) -> z.Item {\n  return z.Item { n: n };\n}\n";
    let main = "use mid;\n\nfn main()\n  effects Console\n{\n  print(mid.made(1) == mid.made(2));\n}\n";
    let mut f = Folder::new("run-folders");
    let program = |folder: &str| -> Texts {
        // Only the one that `mid.vet` uses is in the program.
        let mid = mid.replace("a/z", &format!("{folder}/z"));
        with_pads(&[("a/z.vet", item), ("b/z.vet", item), ("mid.vet", &mid), ("main.vet", main)]).into_iter().map(|(name, text)| (name.to_string(), text)).collect()
    };
    for folder in ["a", "b", "a"] {
        f.write(&program(folder));
        f.parts("main.vet").0.expect("no mistake");
        assert_eq!(f.run("main.vet", 0, false), ("false\n".to_string(), String::new(), 0));
    }
}

/// `mid.vet` shows a value with a type from a file that it does not use. A `use` line in `b.vet` that
/// no declaration names changes nothing in `mid.vet`, also if the new file has the same last name.
#[test]
fn a_private_use_line_in_a_far_file_changes_no_other_text() {
    let mut f = Folder::new("run-far-use");
    let program: Texts = [
        ("x/c.vet", "pub struct T {\n  n: Int,\n}\n"),
        ("y/c.vet", "pub fn one() -> Int {\n  return 1;\n}\n"),
        ("b.vet", "use x/c;\n\npub struct Box {\n  inner: c.T,\n}\n\npub fn make(n: Int) -> Box {\n  return Box { inner: c.T { n: n } };\n}\n"),
        ("mid.vet", "use b;\n\npub fn look(n: Int) -> b.Box\n  ensures result == b.make(3)\n{\n  return b.make(n);\n}\n"),
        ("main.vet", "use mid;\nuse b;\n\nfn main()\n  effects Console\n{\n  print(mid.look(4) == b.make(3));\n}\n"),
    ].into_iter().map(|(name, text)| (name.to_string(), text.to_string())).collect();
    f.write(&program);
    let first = f.run("main.vet", 0, false);
    assert!(first.1.contains("inner: x/c.T { n: 4 }"), "{first:?}");
    f.check("main.vet", options(), false);
    f.write(&changed(&program, &[("b.vet", "use x/c;\n", "use x/c;\nuse y/c as d;\n"), ("b.vet", "n: n }", "n: n * d.one() }")]));
    assert_eq!(f.run("main.vet", 0, true), first);
    f.check("main.vet", options(), false);
    assert_eq!(f.parts("main.vet").1, None, "the first build of this index");
    f.write(&program);
    assert_eq!(f.parts("main.vet").1, some(&["b.vet"]));
}

/// The copy of `same` in `main.vet` shows its values for the reader of `part.vet`. So a new `use` line
/// there can change a name in the copy, also if no declaration has the prefix.
#[test]
fn a_copy_shows_names_for_the_file_of_its_function() {
    let mut f = Folder::new("run-copy-names");
    let program: Texts = [
        ("x/c.vet", "pub struct T {\n  n: Int,\n}\n\npub fn one() -> Int {\n  return 1;\n}\n"),
        ("part.vet", "pub fn same<T>(read item: T, read other: T) -> T\n  where T: Equal\n  ensures result == other\n{\n  return copy(item);\n}\n"),
        ("main.vet", "use part;\nuse x/c;\n\nfn main()\n  effects Console\n{\n  print(part.same(c.T { n: 1 }, c.T { n: 2 }).n);\n}\n"),
    ].into_iter().map(|(name, text)| (name.to_string(), text.to_string())).collect();
    f.write(&program);
    let first = f.run("main.vet", 0, false);
    assert!(first.1.contains("value     result = x/c.T { n: 1 }"), "{first:?}");
    let part = format!("use x/c as q;\n\n{}\nfn own() -> Int {{\n  return q.one();\n}}\n", program["part.vet"]);
    f.write(&changed(&program, &[("part.vet", &program["part.vet"], &part)]));
    let second = f.run("main.vet", 0, true);
    assert!(second.1.contains("value     result = q.T { n: 1 }"), "{second:?}");
    f.write(&program);
    assert_eq!(f.run("main.vet", 0, false), first);
}

/// A program with one recursive function can blame it for a full stack without a look at the stack. A
/// body in another file ends that.
#[test]
fn two_files_with_one_recursive_function_each() {
    let mut f = Folder::new("run-recursive");
    let down = "pub fn down(n: Int) -> Int {\n  if n == 0 {\n    return 0;\n  }\n  let rest = down(n - 1);\n  return rest + 1;\n}\n";
    let up = "pub fn up(n: Int) -> Int {\n  return n;\n}\n";
    let main = "use low;\nuse high;\n\nfn main(read args: List<Text>)\n  effects Console\n{\n  if len(args) == 0 {\n    print(low.down(0 - 1));\n  }\n  print(high.up(0 - 1));\n}\n";
    let program: Texts = with_pads(&[("low.vet", down), ("high.vet", up), ("main.vet", main)]).into_iter().map(|(name, text)| (name.to_string(), text)).collect();
    f.write(&program);
    let blamed = |f: &Folder, count: usize| {
        let (_, err, code) = f.run("main.vet", count, false);
        assert!(code == 101 && err.starts_with("error R006"), "{err}");
        err
    };
    assert!(blamed(&f, 0).contains("at        low.down, line 5"));
    f.write(&changed(&program, &[("high.vet", "  return n;", "  let rest = up(n - 1);\n  return rest + 1;")]));
    // Elsewhere the report has no place when there are two.
    if cfg!(target_os = "macos") {
        assert!(blamed(&f, 0).contains("at        low.down, line 5"));
        assert!(blamed(&f, 1).contains("at        high.up, line 2"));
    }
}

/// `one_type_too_many_in_another_file` for `vet run`, and the same for functions: the small program has
/// few copies, and the whole one has too many.
#[test]
fn one_copy_too_many_for_a_program_that_runs() {
    for (of, name) in [(BOXES, "run-type-limit"), (CALLS, "run-function-limit")] {
        let mut f = Folder::new(name);
        let mut build = |more: usize| {
            let files = with_pads(&[("part.vet", &part_of_limit(of)), ("main.vet", &main_of_limit(of, more))]);
            f.write(&files.into_iter().map(|(name, text)| (name.to_string(), text)).collect());
            f.parts("main.vet")
        };
        build(1).0.expect("no mistake");
        for (more, is_right) in [(2, true), (11, false), (10, true), (11, false), (3, true)] {
            let found = build(more).0;
            assert_eq!(found.is_ok(), is_right, "{name}, {more} more");
            assert!(is_right || found.is_err_and(|text| text.contains("error C013")), "{name}, {more} more");
        }
    }
}

/// Two files have a copy of one function for the same type. Each has the check of its `requires` too,
/// and it stays right when only one of the files is new. Not for `Int`: that is no copy.
#[test]
fn two_files_share_a_copy_with_a_contract() {
    let mut f = Folder::new("run-shared-copy");
    let last = "pub fn last<T>(read items: List<T>) -> T\n  requires len(items) > 1\n{\n  return copy(items[len(items) - 1]);\n}\n";
    let user = "use lists;\n\npub fn sum(n: Int) -> Float {\n  return lists.last(list [0.5; n]) + 1.0;\n}\n";
    let main = "use one;\nuse two;\n\nfn main(read args: List<Text>)\n  effects Console\n{\n  let n = len(args);\n  if n < 3 {\n    print(one.sum(n));\n  }\n  print(two.sum(n % 3));\n}\n";
    let program: Texts = with_pads(&[("lists.vet", last), ("one.vet", user), ("two.vet", user), ("main.vet", main)]).into_iter().map(|(name, text)| (name.to_string(), text)).collect();
    let see = |f: &Folder, count: usize, out: &str, place: &str| {
        let got = f.run("main.vet", count, false);
        assert!(got.0 == out && got.1.contains(place) && got.1.is_empty() == place.is_empty(), "{count}: {got:?}");
    };
    for one in ["1", "5"] {
        f.write(&changed(&program, &[("one.vet", "+ 1", &format!("+ {one}"))]));
        see(&f, 2, &format!("{one}.5\n1.5\n"), "");
        see(&f, 1, "", "at        one.sum, line 4: lists.last(list [0.5; n])");
        see(&f, 4, "", "at        two.sum, line 4: lists.last(list [0.5; n])");
    }
    f.write(&changed(&program, &[("lists.vet", "len(items) > 1", "len(items) > 2")]));
    see(&f, 2, "", "at        one.sum, line 4");
    see(&f, 5, "", "contract broken: len(items) > 2");
}

/// A file with two names on the disk has the first one that the program uses. Another file can change
/// which one that is, and the C names of its functions have it.
#[test]
fn a_file_with_two_names() {
    let mut f = Folder::new("run-links");
    let low = "pub struct Item {\n  n: Int,\n}\n\npub fn low(n: Int) -> Item {\n  return Item { n: n + 1 };\n}\n";
    let mid = "use second;\n\npub fn mid(n: Int) -> Int {\n  return second.low(n).n;\n}\n";
    let main = "use first;\nuse mid;\n\nfn main()\n  effects Console\n{\n  print(mid.mid(first.low(1).n));\n}\n";
    let program: Texts = with_pads(&[("first.vet", low), ("mid.vet", mid), ("main.vet", main)]).into_iter().map(|(name, text)| (name.to_string(), text)).collect();
    f.write(&program);
    std::os::unix::fs::symlink(f.dir.join("first.vet"), f.dir.join("second.vet")).expect("links work here");
    for (changes, out) in [(&[][..], "3\n"), (&[("main.vet", "use first;\n", ""), ("main.vet", "first.low(1).n", "1")], "2\n"), (&[], "3\n")] {
        f.write(&changed(&program, changes));
        assert_eq!(f.run("main.vet", 0, false).0, out);
        f.parts("main.vet").0.expect("no mistake");
    }
}

/// The index names finished parts that turn out to be damaged only when they are needed.
#[test]
fn damaged_parts_of_several_files() {
    let mut f = Folder::new("run-damaged");
    f.write(&program());
    let first = f.run("main.vet", 3, false);
    for entry in entries(&f.dir.join(STORE)) {
        let mut bytes = std::fs::read(&entry).expect("readable");
        // Not the index, and not the version of Clang.
        if bytes.get(16..20).is_some_and(|b| b == [0xcf, 0xfa, 0xed, 0xfe]) {
            *bytes.last_mut().expect("not empty") ^= 1;
            std::fs::write(&entry, bytes).expect("writable");
        }
    }
    assert_eq!(f.run("main.vet", 3, false), first);
}

/// The objects of parts in the image can be gone. When so much is new that a new image is due, they are
/// built again once, and then the new image has them.
#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn a_new_image_without_the_old_objects() {
    let mut f = Folder::new("run-image");
    let store = f.dir.join(STORE);
    let run = |f: &Folder| end(&f.run_command("main.vet", 2, &store).output().expect("vet runs"));
    let objects = || -> Vec<PathBuf> {
        let is_object = |e: &PathBuf| std::fs::read(e).expect("readable").get(16..20).is_some_and(|b| b == [0xcf, 0xfa, 0xed, 0xfe]);
        entries(&store).into_iter().filter(is_object).collect()
    };
    f.write(&shop_to_run());
    let first = run(&f);
    assert!(objects().len() > 64, "{first:?}");
    for count in [7, 11] {
        objects().into_iter().for_each(|object| std::fs::remove_file(object).expect("it is ours"));
        f.write(&changed(&shop_to_run(), &[("rows.vet", "(n) * 3", &format!("(n) * {count}"))]));
        assert_eq!(run(&f), first);
        assert!(objects().len() > 100, "all of them are there again");
    }
    objects().into_iter().for_each(|object| std::fs::remove_file(object).expect("it is ours"));
    assert_eq!(run(&f), first);
    assert_eq!(objects().len(), 0, "the image has all parts");
}

/// The cache is too small for the program. Each run leaves old parts behind, and only those go away, also
/// when the parts of the program are only in the image and look old.
#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn the_parts_of_a_large_program_stay() {
    let mut f = Folder::new("run-limit");
    let store = f.dir.join(STORE);
    let run = |f: &Folder| end(&f.run_command("main.vet", 2, &store).env("VET_CACHE_MB", "1").output().expect("vet runs"));
    let size = || entries(&store).iter().map(|e| std::fs::metadata(e).expect("it is there").len()).sum::<u64>();
    f.write(&shop_to_run());
    let first = run(&f);
    let needed = size();
    assert!(needed > 1 << 20, "{first:?} {needed}");
    for round in 0..40 {
        // About as many parts as an image can miss.
        let rows: Vec<(String, String)> = (1..40).map(|i| (format!("return (row_{}(n) * 3", 700 + i), format!("return (row_{}(n) * {}", 700 + i, 11 + round * 10))).collect();
        f.write(&changed(&shop_to_run(), &rows.iter().map(|(old, new)| ("rows.vet", &old[..], &new[..])).collect::<Vec<_>>()));
        assert_eq!(run(&f), first);
        assert!(size() < needed + (3 << 20) / 2, "round {round}: {} and {needed}", size());
        // All but the objects: the index, the image and the version of Clang.
        let is_object = |e: &PathBuf| std::fs::read(e).expect("readable").get(16..20).is_some_and(|b| b == [0xcf, 0xfa, 0xed, 0xfe]);
        assert_eq!(entries(&store).iter().filter(|e| !is_object(e)).count(), 3, "round {round}");
        let old = std::time::SystemTime::now() - Duration::from_secs(1_000_000);
        entries(&store).iter().for_each(|e| set_time(e, old));
    }
    let before = entries(&store);
    let image = before.iter().find(|e| std::fs::read(e).expect("readable").starts_with(&0x1000_0000_0000u64.to_le_bytes())).expect("an image");
    std::fs::remove_file(image).expect("it is ours");
    assert_eq!(run(&f), first);
    assert_eq!(entries(&store), before, "nothing was missing");
}

/// The index has the parts for the flags and the Clang of before. They are still in the cache, so they
/// would start.
#[test]
fn other_flags_or_another_clang_run_nothing_old() {
    let mut f = Folder::new("run-flags");
    f.write(&program());
    let first = f.run("main.vet", 1, false);
    let bin = f.dir.join("bin");
    std::fs::create_dir(&bin).expect("writable");
    std::fs::write(bin.join("clang"), "#!/bin/sh\nexec /usr/bin/clang \"$@\"\n").expect("writable");
    std::fs::set_permissions(bin.join("clang"), std::os::unix::fs::PermissionsExt::from_mode(0o755)).expect("it is ours");
    let flags = format!("{} -DANOTHER", common::flags());
    for (name, value) in [("VET_CFLAGS", flags), ("PATH", format!("{}:/usr/bin:/bin", bin.display()))] {
        let store = f.dir.join(STORE);
        let before = entries(&store);
        for new in [true, false] {
            assert_eq!(end(&f.run_command("main.vet", 1, &store).env(name, &value).output().expect("vet runs")), first, "{name}");
            let parts = entries(&store).into_iter().filter(|e| !before.contains(e)).count();
            // At least one for each of the files, and the runtime.
            assert!(parts >= program().len(), "{name}, {new}: {parts}");
        }
    }
}

/// The next run must see the last text, also if the one before read a part of the old files.
#[test]
fn a_change_while_a_build_runs() {
    let mut f = Folder::new("run-during");
    f.write(&program());
    f.run("main.vet", 1, false);
    for round in 0..30 {
        let step = |n: usize| changed(&program(), &[("base.vet", "n + 1;", &format!("n + {n};")), ("rows.vet", "* 1000", &format!("* {}", 1000 + n))]);
        f.write(&step(round * 2 + 10));
        let slow = f.run_command("main.vet", 1, &f.dir.join(STORE)).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("vet runs");
        std::thread::sleep(Duration::from_millis(round as u64 * 2));
        f.replace(&step(round * 2 + 11));
        assert_eq!(f.run("main.vet", 1, false).0, format!("{}\n6\na\n", round * 2 + 12));
        let slow = end(&slow.wait_with_output().expect("it ends"));
        assert!([11, 12].iter().any(|n| slow.0 == format!("{}\n6\na\n", round * 2 + n)), "{slow:?}");
        assert_eq!(f.run("main.vet", 0, false).0, format!("{}\n7\n", (1000 + round * 2 + 11) * 3 + 10));
    }
}

/// How many pieces `main` of `shop_to_run` has, one for each number of arguments.
const ARMS: usize = 16;

/// `random_shop` with a `main` that calls much of it, and so many more functions that there is an
/// image.
fn shop_to_run() -> Texts {
    let calls: [&str; ARMS] = ["print(looks(n + 3));", "print(copies(n + 3));", "print(alone(n));", "print(unseen(n));", "print(weighed(n));", "print(stepped(n));", "print(run(n));", "print(seldom(n));", "print(twins(n));", "print(u.low_of(n));", "print(listen(n));", "print(u.caught(n));", "print(words.gives(n));", "print(mid.price_of(n * 2000));", "print(rows.row_800(n));", "print(cells(n));"];
    let arms: String = calls.iter().enumerate().map(|(i, call)| format!("  if len(args) == {i} {{\n    for n in 0..9 {{\n      {call}\n    }}\n  }}\n")).collect();
    let mut files = changed(&random_shop(), &[
        ("main.vet", "fn main()\n  effects Console\n{\n  print(alone(4));\n  print(unseen(8));\n}\n", &format!("fn main(read args: List<Text>)\n  effects Console\n{{\n{arms}}}\n")),
        ("main.vet", "use mid;\n", "use mid;\nuse rows;\n"),
    ]);
    let rows: String = (1..=800).map(|i| format!("\npub fn row_{i}(n: Int) -> Int {{\n  return (row_{}(n) * 3 + {}) % 1000;\n}}\n", i - 1, i % 17)).collect();
    files.insert("rows.vet".to_string(), format!("pub fn row_0(n: Int) -> Int {{\n  return n;\n}}\n{rows}"));
    files
}

/// After each change, `vet run` must do the same as without the index and the image. This is the
/// test that would see old code. Sometimes an entry of the cache is damaged, or a build is killed,
/// or two run at the same time.
#[test]
fn random_changes_run_the_same() {
    // All, without a compile error, of these with the code 0, and truly empty caches.
    let counts = Mutex::new([0; 4]);
    random_changes("random-run", number("VET_RUNS", 160), shop_to_run, |f, changes, kind, step| {
        let store = f.dir.join(STORE);
        let all = entries(&store);
        match changes.below(24) {
            0 => {
                if let Some(entry) = changes.pick(&all) {
                    std::fs::remove_file(entry).expect("it is ours");
                }
            }
            1 => {
                if let Some(entry) = changes.pick(&all) {
                    let mut bytes = std::fs::read(&entry).expect("readable");
                    let at = changes.below(bytes.len().max(1));
                    if let Some(byte) = bytes.get_mut(at) {
                        *byte ^= 1 << changes.below(8);
                    }
                    std::fs::write(entry, bytes).expect("writable");
                }
            }
            2 => {
                let mut child = f.run_command("main.vet", 0, &store).stdout(Stdio::null()).stderr(Stdio::null()).spawn().expect("vet runs");
                std::thread::sleep(Duration::from_millis(changes.below(60) as u64));
                let _ = child.kill();
                child.wait().expect("it ends");
            }
            _ => {}
        }
        let other = (changes.below(12) == 0).then(|| f.run_command("main.vet", 0, &store).stdout(Stdio::null()).stderr(Stdio::null()).spawn().expect("vet runs"));
        let is_empty = step % 50 == 7;
        // After a far `use` line, mostly a piece with a value that it could name in another way.
        // After a changed limit, mostly the piece that has its checks.
        let arm = match kind {
            "limit" if step % 4 > 0 => ARMS - 1,
            "far use" if step % 4 > 0 => changes.below(2),
            _ => changes.below(ARMS),
        };
        let first = f.run("main.vet", arm, is_empty);
        let is_right = first.2 != 1 && first.2 != 2;
        if is_right {
            for _ in 0..2 {
                f.run("main.vet", changes.below(ARMS), false);
            }
        }
        if let Some(mut other) = other {
            other.wait().expect("it ends");
        }
        let mut counts = counts.lock().expect("no panic");
        for (count, is_one) in counts.iter_mut().zip([true, is_right, first.2 == 0, is_empty]) {
            *count += usize::from(is_one);
        }
        is_right
    });
    let [all, right, ended, empty] = counts.into_inner().expect("no panic");
    println!("{all} programs, {right} without a compile error, {ended} ended with 0, {empty} times against an empty cache");
    assert!(right * 5 > all && ended * 20 > all);
}
