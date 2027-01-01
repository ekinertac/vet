// Tests for the quick build: which parts a change builds again, that a part from the cache is
// always the right one, and what happens when the cache or the start in memory does not work.
// Also the C output of large programs, as far as it depends on the whole program.
//
// That a quick program does the same as an optimized one is not tested here: `assert_same` in
// `tests/common/mod.rs` runs both, so nearly all tests of native code do it.
//
// How it counts: `Folder` puts a script with the name `clang` first in PATH. It writes a line
// for each start and then starts the real one.

mod common;

use std::collections::HashSet;
use std::fmt::Write as _;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, SystemTime};

use common::*;
use vet::cache::{key, Cache};
use vet::emit_c::emit_c;
use vet::inputs::Rng;
use vet::lexer::Source;
use vet::parts::runtime_part;
use vet::quick::{clang_state, object_key};

// ---------------------------------------------------------------- helpers

/// A folder with a program, a cache and a `clang` that counts.
struct Folder {
    dir: PathBuf,
}

impl Folder {
    fn new(name: &str) -> Folder {
        let f = Folder { dir: folder(name) };
        f.write_clang("");
        f
    }

    /// `more` runs before the real Clang.
    fn write_clang(&self, more: &str) {
        let (bin, log) = (self.dir.join("bin"), self.dir.join("log"));
        std::fs::create_dir_all(&bin).expect("a folder");
        let script = format!("#!/bin/sh\necho \"$@\" >> '{}'\n{more}\nexec /usr/bin/clang \"$@\"\n", log.display());
        std::fs::write(bin.join("clang"), script).expect("writable");
        std::fs::set_permissions(bin.join("clang"), std::fs::Permissions::from_mode(0o755)).expect("it is ours");
    }

    fn cache(&self) -> PathBuf {
        self.dir.join("cache/vet-cache")
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut c = vet_command(&self.dir, args);
        c.env("PATH", format!("{}:/usr/bin:/bin", self.dir.join("bin").display()));
        c
    }

    /// Runs the program. The result has the starts of Clang for it, without the linker.
    fn run_with(&self, code: &str, change: impl FnOnce(&mut Command)) -> (End, usize) {
        std::fs::write(self.dir.join("t.vet"), code).expect("writable");
        let _ = std::fs::remove_file(self.dir.join("log"));
        let _core = Core::take();
        let mut c = self.command(&["run", "t.vet"]);
        change(&mut c);
        let got = end(&c.output().expect("vet runs"));
        let log = std::fs::read_to_string(self.dir.join("log")).unwrap_or_default();
        let (links, builds): (Vec<&str>, Vec<&str>) = log.lines().partition(|line| line.contains(" -o /"));
        // A sanitizer needs the linker.
        if cfg!(all(target_os = "macos", target_arch = "aarch64")) && !sanitized() {
            assert!(links.is_empty(), "a program file was made, so the start in memory did not work: {log}");
        }
        (got, builds.len())
    }

    fn run(&self, code: &str) -> (End, usize) {
        self.run_with(code, |_| {})
    }

    /// The finished parts and the version of Clang.
    fn entries(&self) -> Vec<PathBuf> {
        let mut all: Vec<PathBuf> = std::fs::read_dir(self.cache()).into_iter().flatten().map(|e| e.expect("readable").path()).collect();
        all.retain(|p| p.extension().is_some_and(|e| e == "vet-part"));
        all.sort();
        all
    }

    fn set_mode(&self, mode: u32) {
        std::fs::set_permissions(self.cache(), std::fs::Permissions::from_mode(mode)).expect("it is ours");
    }
}

/// A test that fails must not leave a folder that nobody can delete.
impl Drop for Folder {
    fn drop(&mut self) {
        if cfg!(target_os = "macos") {
            let _ = Command::new("/bin/chmod").arg("-N").args([self.dir.join("cache"), self.cache()]).stderr(Stdio::null()).status();
        }
        let _ = std::fs::set_permissions(self.cache(), std::fs::Permissions::from_mode(0o700));
    }
}

fn printed(text: &str) -> End {
    (text.to_string(), String::new(), 0)
}

/// 60 functions in a chain, a struct, a list of it, and a function with a type parameter.
/// Each function has a report with its line. `f7` is the one that the tests change.
fn chain() -> String {
    let mut code = "struct Point {\n  x: Int,\n  y: Int,\n}\n\nfn twice<T>(read x: T) -> List<T> {\n  return list [copy(x), copy(x)];\n}\n\n".to_string();
    for i in 0..60 {
        let next = if i == 59 { "n".to_string() } else { format!("f{}(n)", i + 1) };
        let _ = match i % 10 {
            3 => writeln!(code, "fn f{i}(n: Int) -> Int {{\n  let p = Point {{ x: n, y: {i} }};\n  return p.y + {next};\n}}\n"),
            5 => writeln!(code, "fn f{i}(n: Int) -> Int {{\n  let all = twice(n);\n  return len(all) + {next};\n}}\n"),
            8 => writeln!(code, "fn f{i}(n: Int) -> Int {{\n  let texts = list [to_text(n)];\n  let rows = list [list [n]];\n  return {i} * len(texts) * len(rows) + {next};\n}}\n"),
            _ => writeln!(code, "fn f{i}(n: Int) -> Int {{\n  let step = {i};\n  return step + {next};\n}}\n"),
        };
    }
    code + "pub fn main()\n  effects Console\n{\n  print(f0(1));\n}\n"
}

const CHAIN: i64 = 1 + 59 * 60 / 2 - (5 + 15 + 25 + 35 + 45 + 55) + 6 * 2;

// ---------------------------------------------------------------- which parts are built

#[test]
fn a_second_run_starts_no_clang() {
    let f = Folder::new("second");
    let (got, first) = f.run(&chain());
    assert_eq!(got, printed(&format!("{CHAIN}\n")));
    // The version, the runtime and at least two parts.
    assert!((4..=20).contains(&first), "{first} starts");
    assert_eq!(f.run(&chain()), (printed(&format!("{CHAIN}\n")), 0));
    // A comment changes no code. The lines stand only in the last part of their file.
    let (got, starts) = f.run(&format!("// A new line.\n{}", chain()));
    assert_eq!((got, starts), (printed(&format!("{CHAIN}\n")), 1));
}

/// Each change builds the parts that it must, and no others. The number on the right is the
/// most that can be right: the part of the function, the part with the lines of the file, and the
/// neighbour of a new or a removed boundary.
#[test]
fn a_change_builds_only_its_parts() {
    let f = Folder::new("changes");
    let base = chain();
    let (_, all) = f.run(&base);
    let change = |from: &str, to: &str| {
        assert_eq!(base.matches(from).count(), 1, "{from}");
        base.replace(from, to)
    };
    let changes = [
        ("a number", change("let step = 7;", "let step = 107;"), 100, 1),
        ("a line", change("let step = 7;", "let step = 7;\n  let more = 10;").replace("return step + f8(n)", "return step + more + f8(n)"), 10, 2),
        // Every later temporary gets another number in the optimized build.
        ("a type that is new", change("let step = 7;", "let step = 7 + len(list [2.5, 3.5]);"), 2, 3),
        // `[Int; 9]` and `List<Point>` come before all other uses of types.
        ("a type at the start", change("let step = 0;", "let all = [n; 9];\n  let points = list [Point { x: 1, y: 2 }];\n  let step = len(all) + len(points);"), 10, 4),
        // The second type of `f8` now comes before the first one. Both have a function that frees
        // them, but these are the same two functions as before.
        ("a later type first", change("let step = 0;", "let step = len(list [list [n]]);"), 1, 1),
        ("a new function", change("fn f7(", "fn new_one(n: Int) -> Int {\n  return n * 3;\n}\n\nfn f7("), 0, 3),
        ("a new use of a copy", change("let step = 7;", "let step = 7 + len(twice(2.5));"), 2, 5),
        // `f6` calls it.
        ("a signature", change("fn f7(n: Int)", "fn f7(n: Int, more: Int)").replace("+ f7(n)", "+ f7(n, 1)").replace("let step = 7;", "let step = 7 + more;"), 1, 3),
    ];
    for (name, code, more, most) in changes {
        let (got, starts) = f.run(&code);
        assert_eq!(got, printed(&format!("{}\n", CHAIN + more)), "{name}");
        assert!((1..=most).contains(&starts) && starts < all / 2 + 1, "{name}: {starts} starts of {all}");
        // The old parts are still there.
        assert_eq!(f.run(&base), (printed(&format!("{CHAIN}\n")), 0), "back after {name}");
    }
    // A new field changes each function that has the struct, and gives them its real size.
    let field = base.replace("  y: Int,\n}", "  y: Int,\n  z: Int,\n}").replace(" }};", " };");
    let mut wide = String::new();
    for line in field.lines() {
        let line = if line.contains("let p = Point") { line.replace(" };", ", z: n };") } else { line.replace("return p.y", "return p.y + p.z - n") };
        wide += &format!("{line}\n");
    }
    let (got, starts) = f.run(&wide);
    assert_eq!(got, printed(&format!("{CHAIN}\n")));
    assert!(starts >= 2 && starts < all, "{starts} of {all}");
}

/// A part from the cache reports the line of today. The bug is in the last function, so all
/// the others stand before it.
#[test]
fn a_report_has_the_new_line_without_a_new_part() {
    let f = Folder::new("lines");
    let code = |before: &str, inside: &str| {
        let chain = chain().replace("let step = 7;", &format!("{inside}let step = 7;"));
        let bugs = "pub fn part(n: Int, d: Int) -> Int\n  requires n > 0\n  ensures result > 0\n{\n  return n / d;\n}\n\nfn deep(n: Int) -> Int {\n  return 1 + deep(n + 1) % 7;\n}\n\n";
        let (start, main) = chain.split_once("pub fn main()").expect("a main");
        let main = main.replace("print(f0(1));", "print(f0(1));\n  print(part(6, 3));\n  print(KIND);");
        format!("{before}{start}{bugs}pub fn main(){main}")
    };
    let mut starts = vec![];
    for kind in ["part(6, 0)", "part(0, 1)", "part(-0 + 1, 2)", "deep(1)"] {
        for (before, inside) in [("", ""), ("// one\n// two\n", ""), ("", "\n\n"), ("\n", "// three\n")] {
            let code = code(before, inside).replace("KIND", kind);
            let (got, started) = f.run(&code);
            starts.push(started);
            let line = |what: &str| code.lines().position(|l| l.contains(what)).expect("a line") + 1;
            let want = match kind {
                "part(6, 0)" => format!("error R002: division by zero: n / d\n  at        t.part, line {}: n / d\n  value     n = 6\n  value     d = 0\n  blame     part\n", line("return n / d")),
                "part(0, 1)" => format!("error R012: contract broken: n > 0\n  at        t.main, line {}: part(0, 1)\n  value     n = 0\n  blame     caller\n", line("print(part(0, 1))")),
                "deep(1)" => format!("error R006: calls are nested too deeply: the stack is full\n  at        t.deep, line {}: deep(n + 1)\n  blame     deep\n", line("1 + deep(n + 1)")),
                _ => format!("error R013: contract broken: result > 0\n  at        t.part, line {}: result > 0\n  value     result = 0\n  blame     part\n", line("ensures result > 0")),
            };
            if sanitized() && kind == "deep(1)" {
                continue;
            }
            assert_eq!(got, (format!("{CHAIN}\n2\n"), want, 101), "{kind} {before:?} {inside:?}");
        }
    }
    // Only the part of the change and the last one.
    assert!(starts[1..4].iter().all(|n| (1..=3).contains(n)), "{starts:?}");
}

/// The mark for a line is no secret, so a program can print it or have it in its source.
#[test]
fn the_mark_of_a_line_in_a_program() {
    let raw = "  var t = \"\";\n  for i in 0..3 {\n    push(edit t, 1);\n  }\n  append(edit t, \"0123456789abcdef7\");\n  print_error(t);\n  print(t);\n";
    assert_eq!(assert_same("mark-raw", &main_with(raw)).0, "\u{1}\u{1}\u{1}0123456789abcdef7\n");
    let source = "  let t = \"\u{fdd0}0123456789abcdef7\";\n  print(t);\n  let zero = 0;\n  print(len(t) / zero);\n";
    let (out, err) = assert_same("mark-source", &main_with(source));
    assert_eq!(out, "\u{fdd0}0123456789abcdef7\n");
    assert!(err.contains("line 7: len(t) / zero"), "{err}");
}

/// Names of the user that look like the ones of the emitter, and numbers with letters.
#[test]
fn names_that_look_like_numbers_of_types() {
    let code = "struct T5 {\n  T3: Int,\n  eq5: Float,\n  v_copy3: Text,\n}\n\nfn eq5(read T4: T5) -> Int {\n  let copy5 = \"T5 eq5 g7_x\";\n  print_all(copy5);\n  return T4.T3 + len(copy5);\n}\n\n\
        fn print_all(read R2_x: Text)\n  effects Console\n{\n  print(R2_x);\n}\n\n";
    let code = code.replace("-> Int {\n  let", "-> Int\n  effects Console\n{\n  let");
    let body = "  let g7 = T5 { T3: 5, eq5: 100000000000000000000.0, v_copy3: \"free3\" };\n  print(eq5(g7));\n  print(g7.eq5);\n  print(g7.v_copy3);\n  print(g7 == copy(g7));\n  print(byte_at(\"a\\\"T5\\\\\", 1) == '\"');\n  print(\"\\\"T5\\\\\");";
    assert_eq!(assert_same("names", &format!("{code}{}", main_with(body))).0, "T5 eq5 g7_x\n16\n1e20\nfree3\ntrue\ntrue\n\"T5\\\n");
}

// ---------------------------------------------------------------- the key

#[test]
fn each_part_of_the_key_counts() {
    let base = ["1.0", "clang", "-O0 -c", "int x;"];
    let of = |k: [&str; 4]| object_key(k[0], k[1], k[2], k[3]);
    let mut seen = vec![of(base)];
    for i in 0..4 {
        for change in ["", "other", &format!("{} ", base[i])] {
            let mut k = base;
            k[i] = change;
            seen.push(of(k));
        }
    }
    // The same characters, cut at another place.
    seen.push(of(["1.0c", "lang", "-O0 -c", "int x;"]));
    seen.push(of(["1.0", "clang", "-O0 -cint", " x;"]));
    seen.sort();
    seen.dedup();
    assert_eq!(seen.len(), 15);
    assert!(seen.iter().all(|k| k.len() == 32));
}

/// Another Clang, other flags or another variable for Clang: all parts are built again.
#[test]
fn another_clang_or_flag_builds_everything() {
    let f = Folder::new("key");
    let (want, all) = f.run(&chain());
    let parts = all - 1;
    // The flags come from a variable, so the last value counts.
    assert_eq!(f.run_with(&chain(), |c| { c.env("VET_CFLAGS", format!("{} -DOTHER", flags())); }), (want.clone(), parts));
    assert_eq!(f.run_with(&chain(), |c| { c.env("MACOSX_DEPLOYMENT_TARGET", "14.0"); }), (want.clone(), all));
    assert_eq!(f.run(&chain()), (want.clone(), 0));
    // A Clang with another size.
    f.write_clang("# a new version");
    assert_eq!(f.run(&chain()), (want.clone(), all));
    // With another time only, as after an update with the same size.
    let clang = std::fs::File::options().append(true).open(f.dir.join("bin/clang")).expect("a file");
    clang.set_modified(SystemTime::now() - Duration::from_secs(1000)).expect("it is ours");
    assert_eq!(f.run(&chain()), (want.clone(), all));
    // The script stays, and the Clang that it says it starts is another one.
    let real = f.dir.join("real");
    std::fs::create_dir(&real).expect("a folder");
    std::fs::write(real.join("clang"), "one").expect("writable");
    f.write_clang(&format!("if [ \"$1\" = --version ]; then echo 'InstalledDir: {}'; exit; fi", real.display()));
    assert_eq!(f.run(&chain()), (want.clone(), all));
    assert_eq!(f.run(&chain()), (want.clone(), 0));
    std::fs::write(real.join("clang"), "another").expect("writable");
    assert_eq!(f.run(&chain()), (want.clone(), parts));
    make_older(&real.join("clang"), 1000);
    assert_eq!(f.run(&chain()), (want.clone(), parts));
    // At another path, with the same size and time.
    std::fs::rename(f.dir.join("bin"), f.dir.join("bin2")).expect("it is ours");
    let path = format!("{}:/usr/bin:/bin", f.dir.join("bin2").display());
    assert_eq!(f.run_with(&chain(), |c| { c.env("PATH", path); }), (want, all));
}

/// `xcode-select` changes only a link, and `/usr/bin/clang` stays the same file.
#[test]
fn the_choice_of_xcode_select_is_in_the_key() {
    let dir = folder("choice");
    let link = dir.join("link");
    let state = || clang_state(Path::new("/usr/bin/clang"), &link);
    let mut seen = vec![state()];
    for to in ["/Applications/Xcode.app/Contents/Developer", "/Library/Developer/CommandLineTools"] {
        let _ = std::fs::remove_file(&link);
        std::os::unix::fs::symlink(to, &link).expect("a link");
        seen.push(state());
        assert_eq!(state(), seen[seen.len() - 1]);
    }
    seen.dedup();
    assert_eq!(seen.len(), 3);
}

/// With one of these, Clang would write code for a phone. They change nothing in any build.
#[test]
fn a_variable_for_another_system_changes_nothing() {
    let f = Folder::new("systems");
    let (want, _) = f.run(&chain());
    for name in ["IPHONEOS", "TVOS", "WATCHOS", "XROS", "DRIVERKIT", "BRIDGEOS"] {
        let set = |c: &mut Command| { c.env(format!("{name}_DEPLOYMENT_TARGET"), "12.0"); };
        assert_eq!(f.run_with(&chain(), set), (want.clone(), 0), "{name}");
    }
    let set = |c: &mut Command| { c.env("IPHONEOS_DEPLOYMENT_TARGET", "12.0").env("XROS_DEPLOYMENT_TARGET", "1.0"); };
    assert_eq!(f.run_with(&chain(), |c| { set(c); c.env("VET_CACHE", ""); }).0, want);
    for args in [&["build", "t.vet"][..], &["build", "--quick", "t.vet"]] {
        let _core = Core::take();
        let mut c = f.command(args);
        set(&mut c);
        assert_eq!(end(&c.output().expect("vet runs")), printed(""), "{args:?}");
        assert_eq!(end(&Command::new(f.dir.join("t")).output().expect("it starts")), want, "{args:?}");
    }
}

// ---------------------------------------------------------------- the image

/// 1,000 functions, each the double of the last one and more, without large numbers. That is more
/// than the 64 parts without which there is no image. `numbers` are in the functions, and the last
/// one is called with an argument of the program.
fn large(numbers: impl Fn(usize) -> usize) -> String {
    let mut code = "struct Row {\n  name: Text,\n  n: Int,\n}\n\nfn g0(n: Int) -> Int {\n  return n;\n}\n\n".to_string();
    for i in 1..=1000 {
        let _ = match i % 10 {
            4 => writeln!(code, "fn g{i}(n: Int) -> Int {{\n  let rows = list [Row {{ name: to_text(n), n: {} }}];\n  return (rows[0].n + g{}(n)) % 1000;\n}}\n", numbers(i), i - 1),
            _ => writeln!(code, "fn g{i}(n: Int) -> Int {{\n  return (g{}(n) * 2 + {}) % 1000;\n}}\n", i - 1, numbers(i)),
        };
    }
    code + "fn down(n: Int) -> Int {\n  return down(n + 1) + 1;\n}\n\npub fn main(read args: List<Text>)\n  effects Console\n{\n  if len(args) > 0 {\n    print(down(1));\n  }\n  print(g1000(1));\n}\n"
}

/// What `large` prints.
fn sum(numbers: impl Fn(usize) -> usize) -> End {
    let n = (1..=1000).fold(1, |n, i| (if i % 10 == 4 { n } else { n * 2 } + numbers(i)) % 1000);
    printed(&format!("{n}\n"))
}

impl Folder {
    /// The image, which is much larger than each part.
    fn image(&self) -> Option<PathBuf> {
        self.entries().into_iter().find(|e| std::fs::read(e).expect("readable").starts_with(&0x1000_0000_0000u64.to_le_bytes()))
    }
}

#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn an_image_and_the_parts_that_changed() {
    let f = Folder::new("image");
    let first = |i: usize| i;
    let (got, all) = f.run(&large(first));
    assert_eq!(got, sum(first));
    assert!(all > 70, "{all}");
    let image = f.image().expect("more than 64 parts");
    let bytes = std::fs::read(&image).expect("readable");
    // Its parts are not needed any more.
    for entry in f.entries().iter().filter(|e| **e != image && std::fs::metadata(e).expect("there").len() > 2000) {
        std::fs::remove_file(entry).expect("it is ours");
    }
    assert_eq!(f.run(&large(first)), (sum(first), 0));
    // One after the other, and back. The image stays as it was.
    for changed in [500, 504, 1, 1000] {
        let other = |i: usize| if i == changed { i + 7 } else { i };
        assert_eq!(f.run(&large(other)), (sum(other), 1), "{changed}");
        assert_eq!(f.run(&large(other)), (sum(other), 0), "{changed}");
        assert_eq!(f.run(&large(first)), (sum(first), 0), "{changed}");
    }
    assert!(std::fs::read(&image).expect("readable") == bytes);
    // The names of functions come from the image too, and from a new part.
    for code in [large(first), large(first).replace("down(n + 1) + 1", "down(n + 1) + 2")] {
        std::fs::write(f.dir.join("t.vet"), code).expect("writable");
        let got = end(&f.command(&["run", "t.vet", "x"]).output().expect("vet runs"));
        assert!(got.1.contains("error R006") && got.1.contains("t.down, line 4111"), "{got:?}");
    }
    // Most parts are new.
    let second = |i: usize| i * 3;
    let (got, starts) = f.run(&large(second));
    assert_eq!(got, sum(second));
    assert!(starts > 64, "{starts}");
    assert_eq!(f.image(), Some(image.clone()));
    assert!(std::fs::read(&image).expect("readable") != bytes);
    assert_eq!(f.run(&large(second)), (sum(second), 0));
}

#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn an_image_that_is_damaged_or_of_another_program() {
    let f = Folder::new("image-damage");
    let first = |i: usize| i;
    f.run(&large(first));
    let image = f.image().expect("more than 64 parts");
    let whole = std::fs::read(&image).expect("readable");
    let middle = whole.len() / 2;
    let mut one_bit = whole.clone();
    one_bit[middle] ^= 1;
    for damaged in [vec![], whole[..middle].to_vec(), vec![0; whole.len()], one_bit, [&whole[..], b"x"].concat()] {
        std::fs::write(&image, damaged).expect("writable");
        assert_eq!(f.run(&large(first)), (sum(first), 0));
        // It was made again from the parts.
        assert!(std::fs::read(&image).expect("readable") == whole);
    }
    let second = |i: usize| i * 3;
    f.run(&large(second));
    // Right, but for the program of before.
    std::fs::write(&image, &whole).expect("writable");
    assert_eq!(f.run(&large(second)), (sum(second), 0));
    assert!(std::fs::read(&image).expect("readable") != whole);
    std::fs::remove_file(&image).expect("it is ours");
    std::fs::create_dir(&image).expect("writable");
    assert_eq!(f.run(&large(second)), (sum(second), 0));
    std::fs::remove_dir(&image).expect("it is ours");
}

/// Two that write the image and others that read it.
#[test]
fn an_image_for_many_at_the_same_time() {
    let f = Folder::new("image-together");
    let numbers = [1, 3, 5].map(|k| move |i: usize| i * k);
    numbers.iter().for_each(|n| assert_eq!(f.run(&large(n)).0, sum(n)));
    for round in 0..4 {
        let running: Vec<_> = (0..6).map(|i| {
            // The same path, so the same image. The one before can still read its text, so the new one
            // comes in one step.
            std::fs::write(f.dir.join("new.vet"), large(numbers[(round + i) % 3])).expect("writable");
            std::fs::rename(f.dir.join("new.vet"), f.dir.join("t.vet")).expect("it is ours");
            let child = f.command(&["run", "t.vet"]).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("vet runs");
            std::thread::sleep(Duration::from_millis(30));
            child
        }).collect();
        let want = numbers.map(sum);
        for child in running {
            let got = end(&child.wait_with_output().expect("it ends"));
            assert!(want.contains(&got), "{got:?}");
        }
    }
    assert_eq!(f.run(&large(numbers[1])), (sum(numbers[1]), 0));
}

// ---------------------------------------------------------------- a cache that does not work

#[test]
fn damaged_entries_are_built_again() {
    let f = Folder::new("damaged");
    let (want, all) = f.run(&chain());
    let entries = f.entries();
    assert_eq!(entries.len(), all);
    let whole: Vec<Vec<u8>> = entries.iter().map(|e| std::fs::read(e).expect("readable")).collect();
    let damages: [(&str, &dyn Fn(&[u8]) -> Vec<u8>); 5] = [
        ("empty", &|_| vec![]),
        ("short", &|b| b[..b.len() / 2].to_vec()),
        ("zeros", &|b| vec![0; b.len()]),
        ("one bit", &|b| {
            let mut b = b.to_vec();
            let middle = b.len() / 2;
            b[middle] ^= 1;
            b
        }),
        ("longer", &|b| [b, &[0]].concat()),
    ];
    for (name, damage) in damages {
        for (entry, bytes) in entries.iter().zip(&whole) {
            std::fs::write(entry, damage(bytes)).expect("writable");
        }
        assert_eq!(f.run(&chain()), (want.clone(), all), "{name}");
        assert_eq!(f.run(&chain()), (want.clone(), 0), "after {name}");
    }
    // A whole entry under the name of another one.
    for (i, entry) in entries.iter().enumerate() {
        std::fs::write(entry, &whole[(i + 1) % whole.len()]).expect("writable");
    }
    assert_eq!(f.run(&chain()), (want, all));
}

#[test]
fn a_folder_that_cannot_be_used() {
    let f = Folder::new("folder");
    let (want, all) = f.run(&chain());
    // Nobody can write: what is there still helps.
    f.set_mode(0o500);
    assert_eq!(f.run(&chain()), (want.clone(), 0));
    let changed = chain().replace("let step = 7;", "let step = 107;");
    for _ in 0..2 {
        assert_eq!(f.run(&changed), (printed(&format!("{}\n", CHAIN + 100)), 1));
    }
    // Others can write, so somebody could have put code there. It is not even read.
    for open in [0o777, 0o770, 0o702] {
        f.set_mode(open);
        assert_eq!(f.run(&chain()), (want.clone(), all), "{open:o}");
    }
    f.set_mode(0o700);
    assert_eq!(f.run(&chain()), (want.clone(), 0));
    // The same for the folder above it: there, others could put another one in its place.
    let above = |mode: u32| std::fs::set_permissions(f.dir.join("cache"), std::fs::Permissions::from_mode(mode)).expect("it is ours");
    above(0o777);
    assert_eq!(f.run(&chain()), (want.clone(), all));
    // As `/tmp`: only the owner can replace a folder in it.
    above(0o1777);
    assert_eq!(f.run(&chain()), (want.clone(), 0));
    above(0o755);
    // Access lists do not show in the mode. The one that forbids is on each home folder.
    if cfg!(target_os = "macos") {
        let list = |change: &str, folder: &Path| assert!(Command::new("/bin/chmod").arg(change).args(if change == "-N" { &[][..] } else { &["everyone deny delete"] }).arg(folder).status().expect("chmod runs").success());
        list("+a", &f.cache());
        assert_eq!(f.run(&chain()), (want.clone(), 0));
        list("-N", &f.cache());
        for folder in [f.cache(), f.dir.join("cache")] {
            assert!(Command::new("/bin/chmod").args(["+a", "everyone allow add_file,delete_child"]).arg(&folder).status().expect("chmod runs").success());
            assert_eq!(f.run(&chain()), (want.clone(), all), "{folder:?}");
            list("-N", &folder);
        }
        assert_eq!(f.run(&chain()), (want.clone(), 0));
    }
    // Through a link, a file in its place, no permission above it, and no cache at all.
    std::fs::create_dir(f.dir.join("linked")).expect("a folder");
    std::os::unix::fs::symlink(f.cache(), f.dir.join("linked/vet-cache")).expect("a link");
    std::fs::write(f.dir.join("file"), "x").expect("writable");
    for other in ["linked", "file", "file/below", ""] {
        let other = if other.is_empty() { PathBuf::new() } else { f.dir.join(other) };
        for _ in 0..2 {
            assert_eq!(f.run_with(&chain(), |c| { c.env("VET_CACHE", &other); }), (want.clone(), all), "{other:?}");
        }
    }
    // A folder that is not there yet is made for the user alone.
    let new = f.dir.join("a/b/c");
    assert_eq!(f.run_with(&chain(), |c| { c.env("VET_CACHE", &new); }), (want.clone(), all));
    let mode = |path: &Path| path.metadata().expect("it is there").permissions().mode() & 0o777;
    assert_eq!(mode(&new.join("vet-cache")), 0o700);
    for file in std::fs::read_dir(new.join("vet-cache")).expect("readable") {
        assert_eq!(mode(&file.expect("readable").path()), 0o600);
    }
    // Without HOME there is no place, and nothing breaks.
    assert_eq!(f.run_with(&chain(), |c| { c.env_remove("VET_CACHE").env_remove("HOME"); }), (want, all));
}

/// The default place, in a home folder of this test.
#[test]
fn the_default_folder() {
    let f = Folder::new("home");
    let home = f.dir.join("home");
    let (_, all) = f.run_with(&chain(), |c| { c.env_remove("VET_CACHE").env_remove("XDG_CACHE_HOME").env("HOME", &home); });
    let place = home.join(if cfg!(target_os = "macos") { "Library/Caches/vet-cache" } else { ".cache/vet-cache" });
    // Also the file with the total.
    assert_eq!(std::fs::read_dir(place).expect("it is there").count(), all + 1);
}

#[test]
fn many_at_the_same_time() {
    let f = Folder::new("together");
    std::fs::write(f.dir.join("t.vet"), chain()).expect("writable");
    let other = chain().replace("let step = 7;", "let step = 107;");
    std::fs::write(f.dir.join("other.vet"), other).expect("writable");
    let start = |i: usize| f.command(&["run", if i % 2 == 0 { "t.vet" } else { "other.vet" }]).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("vet runs");
    let running: Vec<_> = (0..8).map(start).collect();
    for (i, child) in running.into_iter().enumerate() {
        let got = end(&child.wait_with_output().expect("it ends"));
        assert_eq!(got, printed(&format!("{}\n", CHAIN + if i % 2 == 0 { 0 } else { 100 })), "{i}");
    }
    assert_eq!(f.run(&chain()).1, 0);
    // Only the entries and the total, which is right although all of them wrote it.
    assert_eq!(std::fs::read_dir(f.cache()).expect("readable").count(), f.entries().len() + 1);
    assert!(total(&f.cache()) >= size(&f.cache()));
}

/// A kill during the build. Nothing half done is used, and the program is right after it.
#[test]
fn a_kill_in_the_middle() {
    let f = Folder::new("kill");
    let (want, _) = f.run(&chain());
    for wait in [20, 60, 120, 200] {
        std::fs::remove_dir_all(f.cache()).expect("it is ours");
        let mut child = f.command(&["run", "t.vet"]).stdout(Stdio::null()).stderr(Stdio::null()).spawn().expect("vet runs");
        std::thread::sleep(Duration::from_millis(wait));
        let _ = child.kill();
        let _ = child.wait();
        // No count here: a Clang of the killed run can still write its line into the log.
        assert_eq!(f.run(&chain()).0, want, "after {wait} ms");
        assert_eq!(f.run(&chain()), (want.clone(), 0), "after {wait} ms");
    }
}

/// Clang stops in the middle: its error is shown, and nothing of it is kept.
#[test]
fn a_clang_that_fails() {
    let f = Folder::new("fails");
    f.write_clang("case \"$*\" in *-O0*) echo 'no more memory' >&2; printf half; exit 1;; esac");
    for _ in 0..2 {
        let ((out, err, code), _) = f.run(&chain());
        assert_eq!((out.as_str(), code), ("", 2));
        assert!(err.starts_with("vet: Clang could not build") && err.contains("no more memory"), "{err}");
    }
}

// ---------------------------------------------------------------- the size of the cache

/// The blocks of the disk that all entries use.
fn size(folder: &Path) -> u64 {
    let files = std::fs::read_dir(folder).expect("readable").map(|e| e.expect("readable"));
    files.filter(|e| e.file_name().to_string_lossy().ends_with(".vet-part")).map(|e| e.metadata().expect("readable").len().next_multiple_of(4096)).sum()
}

/// What the cache believes.
fn total(folder: &Path) -> u64 {
    let text = std::fs::read_to_string(folder.join("total.vet-cache")).expect("readable");
    text.split_once(' ').expect("two numbers").0.parse().expect("a number")
}

fn make_older(file: &Path, seconds: u64) {
    std::fs::File::open(file).expect("it is there").set_modified(SystemTime::now() - Duration::from_secs(seconds)).expect("it is ours");
}

/// `VET_CACHE` can name a folder with files of the user, with names that look like ours. They
/// stay as they are, also when everything must be cleaned.
#[test]
fn files_of_the_user_stay() {
    let f = Folder::new("user-files");
    let hash = "0123456789abcdef0123456789abcdef";
    let names = ["draft.tmp", "cleaned", hash, "1-1.tmp", "a-1.vet-tmp", "1-.vet-tmp", "x.vet-part", "0123456789ABCDEF0123456789abcdef.vet-part", "total"];
    std::fs::create_dir_all(f.cache()).expect("a folder");
    f.set_mode(0o700);
    let above = f.dir.join("cache");
    // In the folder above, not even our exact names are ours.
    let ours = [format!("{hash}.vet-part"), "1-1.vet-tmp".to_string(), "total.vet-cache".to_string()];
    let inside = names.iter().map(|n| f.cache().join(n));
    let files: Vec<PathBuf> = inside.chain(names.iter().map(|n| above.join(n))).chain(ours.iter().map(|n| above.join(n))).collect();
    for file in &files {
        std::fs::write(file, "of the user").expect("writable");
        make_older(file, 1_000_000);
    }
    // A folder and a link with our names are not ours either.
    std::fs::create_dir(f.cache().join(format!("{}.vet-part", hash.replace('0', "f")))).expect("a folder");
    std::os::unix::fs::symlink(&files[0], f.cache().join("7-7.vet-tmp")).expect("a link");
    for megabytes in ["0", "200"] {
        let (got, _) = f.run_with(&chain(), |c| { c.env("VET_CACHE_MB", megabytes); });
        assert_eq!(got, printed(&format!("{CHAIN}\n")));
        for file in &files {
            assert_eq!(std::fs::read_to_string(file).expect("it is there"), "of the user", "{file:?}");
        }
        assert!(f.cache().join("7-7.vet-tmp").is_symlink());
    }
}

/// Also when each run adds only a little.
#[test]
fn the_limit_holds_after_each_run() {
    let dir = folder("limit-each").join("cache");
    let inside = dir.join("vet-cache");
    let limit = 1_000_000;
    let mut most = 0;
    for i in 0..400usize {
        let cache = Cache::at(Some(dir.clone()), limit);
        cache.put(&key(&[&i.to_le_bytes()]), &vec![1; 500 + i % 7 * 3000]);
        cache.clean();
        let now = size(&inside);
        assert!(now <= limit, "{now} after run {i}");
        assert_eq!(total(&inside), now);
        most = most.max(now);
    }
    assert!(most > limit / 10 * 9, "it removed too much: {most}");
    // A number that is wrong, damaged or old, and files that nobody counted.
    let more = |i: usize| {
        for j in 0..100usize {
            std::fs::write(inside.join(format!("{}.vet-part", key(&[&i.to_le_bytes(), &j.to_le_bytes()]))), vec![0; 20_000]).expect("writable");
        }
    };
    for (i, text) in ["", "x y", "5", "99999999999 99999999999", "18446744073709551615 0", "0 5"].into_iter().enumerate() {
        more(i);
        std::fs::write(inside.join("total.vet-cache"), text).expect("writable");
        let cache = Cache::at(Some(dir.clone()), limit);
        cache.put(&key(&[b"new", text.as_bytes()]), &[1; 500]);
        cache.clean();
        assert!(size(&inside) <= limit && total(&inside) == size(&inside), "{text:?}");
    }
    // One run that adds much and is killed before its end has counted nearly all of it.
    let cache = Cache::at(Some(dir.clone()), limit);
    for i in 0..200usize {
        cache.put(&key(&[b"kill", &i.to_le_bytes()]), &[1; 20_000]);
    }
    assert!(size(&inside) <= limit / 10 * 11, "{}", size(&inside));
}

#[test]
fn old_entries_go_away() {
    let above = folder("limit").join("cache");
    let dir = above.join("vet-cache");
    // Each entry has 10,016 bytes and needs 12,288.
    let open = || Cache::at(Some(above.clone()), 120_000);
    let name = |i: usize| key(&[&i.to_le_bytes()]);
    let old = |i: usize, seconds: u64| make_older(&dir.join(format!("{}.vet-part", name(i))), seconds);
    for i in 0..9 {
        open().put(&name(i), &[i as u8; 10_000]);
        old(i, 1_000_000 - i as u64 * 1000);
    }
    open().clean();
    assert_eq!((0..9).filter(|i| open().get(&name(*i)).is_some()).count(), 9, "nothing goes away below the limit");
    // `get` made all of them new, so set the times again. Then somebody uses number 0.
    for i in 0..9 {
        old(i, 1_000_000 - i as u64 * 1000);
    }
    assert_eq!(open().get(&name(0)), Some(vec![0; 10_000]));
    std::fs::write(dir.join("1-1.vet-tmp"), "young").expect("writable");
    std::fs::write(dir.join("1-2.vet-tmp"), "old").expect("writable");
    make_older(&dir.join("1-2.vet-tmp"), 7200);
    open().put(&name(9), &[9; 10_000]);
    open().clean();
    let left: Vec<usize> = (0..10).filter(|i| dir.join(format!("{}.vet-part", name(*i))).exists()).collect();
    // Three quarters of the limit.
    assert_eq!(left, [0, 4, 5, 6, 7, 8, 9]);
    assert!(dir.join("1-1.vet-tmp").exists() && !dir.join("1-2.vet-tmp").exists());
}

/// What the present program needs is no part of the limit, and it always stays.
#[test]
fn the_entries_of_the_present_program_stay() {
    let above = folder("limit-kept").join("cache");
    let dir = above.join("vet-cache");
    let limit = 120_000;
    let open = || Cache::at(Some(above.clone()), limit);
    let name = |program: &str, i: usize| key(&[program.as_bytes(), &i.to_le_bytes()]);
    let count = |program: &str| (0..30).filter(|i| dir.join(format!("{}.vet-part", name(program, *i))).exists()).count();
    let build = |program: &str, count: usize| {
        let cache = open();
        cache.keep(&name(program, 0), (0..count).map(|i| name(program, i)).collect());
        for i in 0..count {
            cache.put(&name(program, i), &[1; 10_000]);
            // The entries of the program are the oldest ones.
            make_older(&dir.join(format!("{}.vet-part", name(program, i))), 1_000_000);
        }
        cache.clean();
        count
    };
    // Three times the limit.
    assert_eq!((build("large", 30), count("large")), (30, 30));
    build("large", 30);
    // `vet check` has no list, and it leaves room for the program.
    for i in 0..8 {
        open().put(&name("check", i), &[2; 10_000]);
        open().clean();
    }
    assert_eq!((count("large"), count("check")), (30, 8));
    // Old forms of the program add up to the limit and more, and only they go away.
    for i in 0..40 {
        let cache = open();
        cache.keep(&name("large", 0), (0..30).map(|i| name("large", i)).collect());
        cache.put(&name("other", i), &[2; 10_000]);
        cache.clean();
        assert!(count("large") == 30 && size(&dir) <= 30 * 12_288 + limit, "after {i}: {} of {} bytes", count("large"), size(&dir));
        assert_eq!(total(&dir), size(&dir));
    }
    // Now another program is the present one, and it is small.
    build("small", 3);
    assert!(count("small") == 3 && size(&dir) <= 3 * 12_288 + limit, "{}", size(&dir));
    // No limit for what is there counts as nothing to keep.
    let cache = Cache::at(Some(above.clone()), 0);
    cache.keep(&name("none", 0), HashSet::from([name("none", 0)]));
    cache.put(&name("none", 0), &[1; 10_000]);
    assert_eq!(size(&dir), 0);
}

/// To list the folder takes some ms, so a program above the limit must not do it in each run.
#[test]
fn a_large_program_does_not_list_the_folder_each_time() {
    let above = folder("limit-lists").join("cache");
    let dir = above.join("vet-cache");
    let names: HashSet<String> = (0..30usize).map(|i| key(&[&i.to_le_bytes()])).collect();
    let run = |new: &[&String]| {
        let cache = Cache::at(Some(above.clone()), 120_000);
        cache.keep("large", names.clone());
        new.iter().for_each(|name| cache.put(name, &[1; 10_000]));
        cache.clean();
    };
    // The second one has the size of the whole program from its list.
    run(&names.iter().collect::<Vec<_>>());
    run(&[&key(&[b"more"])]);
    // Only a list would see that this file is gone.
    std::fs::remove_file(dir.join(format!("{}.vet-part", key(&[&7usize.to_le_bytes()])))).expect("it is there");
    let before = total(&dir);
    run(&[&key(&[&8usize.to_le_bytes()])]);
    assert_eq!(total(&dir), before + 12_288);
}

/// The image of a very large program is larger than the limit. When another program runs, it goes, and
/// the older parts of small programs stay.
#[test]
fn an_entry_above_the_limit_goes_before_older_ones() {
    let above = folder("limit-image").join("cache");
    let file = |name: &str| above.join("vet-cache").join(format!("{name}.vet-part"));
    let (old, image, now) = (key(&[b"old"]), key(&[b"image"]), key(&[b"now"]));
    let cache = Cache::at(Some(above.clone()), 120_000);
    cache.put(&old, &[1; 10_000]);
    make_older(&file(&old), 1_000);
    cache.put(&image, &[1; 200_000]);
    cache.keep("small", HashSet::from([now.clone()]));
    cache.put(&now, &[1; 10_000]);
    cache.clean();
    assert!(file(&now).exists() && file(&old).exists() && !file(&image).exists());
}

/// The same through `vet run`, with a limit that one program goes over.
#[test]
fn a_program_that_is_larger_than_the_cache() {
    let f = Folder::new("small");
    let want = f.run_with(&chain(), |c| { c.env("VET_CACHE_MB", "0"); }).0;
    assert_eq!(want, printed(&format!("{CHAIN}\n")));
    assert_eq!(f.entries().len(), 0);
    assert_eq!(f.run_with(&chain(), |c| { c.env("VET_CACHE_MB", "0"); }).0, want);
    // The parts and the image need more than this, and the next run finds all of them.
    let run = |numbers: fn(usize) -> usize| {
        let (got, starts) = f.run_with(&large(numbers), |c| { c.env("VET_CACHE_MB", "1"); });
        assert_eq!(got, sum(numbers));
        starts
    };
    assert!(run(|i| i) > 64);
    let needed = size(&f.cache());
    assert!(needed > 1 << 20, "{needed}");
    assert_eq!(run(|i| i), 0);
    // Changes leave old parts behind, and those have the limit.
    for numbers in [|i: usize| i * 3, |i| i * 5, |i| i * 7, |i| i * 9] {
        assert!(run(numbers) > 64);
        assert!(size(&f.cache()) <= needed / 10 * 11 + (1 << 20), "{} and {needed}", size(&f.cache()));
        assert_eq!(run(numbers), 0);
    }
    // A small program does not keep the large one.
    std::fs::write(f.dir.join("small.vet"), chain()).expect("writable");
    assert_eq!(end(&f.command(&["run", "small.vet"]).env("VET_CACHE_MB", "1").output().expect("vet runs")), want);
    let small = size(&f.cache());
    assert!(small <= 3 << 19, "{small}");
}

// ---------------------------------------------------------------- other ways to start

fn built(f: &Folder, args: &[&str]) -> Output {
    let _core = Core::take();
    f.command(args).output().expect("vet runs")
}

/// `vet build --quick` makes a normal program file, also with reports that need the table of
/// lines and the names of functions.
#[test]
fn a_quick_program_file() {
    let f = Folder::new("file");
    let code = format!("fn deep(n: Int) -> Int {{\n  return 1 + deep(n + 1) % 7;\n}}\n\nfn deeper(n: Int) -> Int {{\n  return 1 + deeper(n + 1) % 7;\n}}\n\n{}", chain().replace("effects Console\n{\n", "effects Console\n{\n  print(len(twice(\"a\")));\n"));
    let bug = format!("{}  let zero = 0;\n  print(1 / zero);\n}}\n", code.trim_end().strip_suffix('}').expect("the end of main"));
    let stack = bug.replace("print(1 / zero)", "print(deep(1))");
    for (code, want) in [
        (&code, (format!("2\n{CHAIN}\n"), String::new(), 0)),
        (&bug, (format!("2\n{CHAIN}\n"), format!("error R002: division by zero: 1 / zero\n  at        t.main, line {}: 1 / zero\n  value     zero = 0\n  blame     main\n", bug.lines().count() - 1), 101)),
        (&stack, (format!("2\n{CHAIN}\n"), "error R006: calls are nested too deeply: the stack is full\n  at        t.deep, line 2: deep(n + 1)\n  blame     deep\n".to_string(), 101)),
    ] {
        std::fs::write(f.dir.join("t.vet"), code).expect("writable");
        for args in [&["build", "--quick", "t.vet"][..], &["build", "t.vet", "-o", "t", "--quick"]] {
            let _ = std::fs::remove_file(f.dir.join("t"));
            assert_eq!(end(&built(&f, args)), printed(""), "{args:?}");
            if sanitized() && want.1.contains("R006") {
                continue;
            }
            assert_eq!(end(&Command::new(f.dir.join("t")).output().expect("it starts")), want);
        }
    }
    assert_eq!(built(&f, &["build", "--quick", "--emit-c", "t.vet"]).status.code(), Some(2));
    assert_eq!(built(&f, &["build", "--quick", "t.vet", "-o", "no/such/folder/t"]).status.code(), Some(2));
}

/// What the start in memory refuses goes to the linker: here code that must run before `main`,
/// and a function that nobody has. The first program is right. The second has the message of the
/// linker and no crash.
#[test]
fn what_cannot_start_in_memory_is_linked() {
    let f = Folder::new("linked");
    let code = main_with("  print(1);\n  let zero = 0;\n  print(1 / zero);");
    std::fs::write(f.dir.join("t.vet"), code).expect("writable");
    let header = f.dir.join("more.h");
    let start = |text: &str| {
        std::fs::write(&header, text).expect("writable");
        let _core = Core::take();
        let mut c = f.command(&["run", "t.vet"]);
        c.env("VET_CFLAGS", format!("{} -include {}", flags(), header.display())).env("TMPDIR", &f.dir);
        // The text of the header is not in the key, because `VET_CFLAGS` is only for tests.
        c.env("VET_CACHE", "");
        end(&c.output().expect("vet runs"))
    };
    let (out, err, code) = start("int dprintf(int, const char *, ...);\nstatic __attribute__((constructor)) void early(void) { dprintf(1, \"early\\n\"); }\n");
    // Each part has the function.
    assert!(out.starts_with("early\n") && out.ends_with("early\n1\n") && code == 101, "{out}{err}");
    assert!(err.starts_with("error R002") && err.contains("line 6: 1 / zero"), "{err}");
    let (out, err, code) = start("void nobody_has_this(void);\nstatic __attribute__((used)) void call(void) { nobody_has_this(); }\n");
    assert!(out.is_empty() && code == 2 && err.contains("nobody_has_this"), "{err}");
    let left: Vec<_> = std::fs::read_dir(&f.dir).expect("readable").map(|e| e.expect("readable").file_name()).filter(|n| n.to_string_lossy().starts_with("vet-run")).collect();
    assert!(left.is_empty(), "{left:?}");
}

#[test]
fn release_stands_before_the_file() {
    let f = Folder::new("options");
    std::fs::write(f.dir.join("t.vet"), main_with("  print(1);")).expect("writable");
    assert_eq!(end(&built(&f, &["run", "--release", "t.vet"])).0, "1\n");
    let log = std::fs::read_to_string(f.dir.join("log")).expect("Clang started");
    assert!(log.contains("-O3") && !log.contains("-O0"), "{log}");
    assert!(!f.cache().exists(), "an optimized build uses no cache");
    for args in [&["run", "--release"][..], &["run", "--release", "--release", "t.vet"], &["run", "--quick", "t.vet"], &["build", "--release", "t.vet"]] {
        assert_eq!(built(&f, args).status.code(), Some(2), "{args:?}");
    }
    assert_eq!(built(&f, &["run", "--release", "--help"]).status.code(), Some(0));
}

// ---------------------------------------------------------------- the stack

/// Functions that need little memory after optimization and much without. Each program must
/// reach 10,000 calls in both kinds of build, as in the interpreter (P5).
#[test]
fn ten_thousand_calls_fit_without_optimization() {
    if sanitized() {
        return;
    }
    let mut sums = String::new();
    let mut arrays = String::new();
    let mut texts = String::new();
    for i in 0..60 {
        let _ = writeln!(sums, "  x = (x * {} + n) % 1000;", i + 3);
        let _ = writeln!(arrays, "  x = x + changed(a, {i})[{i}] % 3;");
        let _ = writeln!(texts, "  x = x + len(to_text(x)) % 2;");
    }
    let changed = |size: u32| format!("fn changed(a: [Int; {size}], n: Int) -> [Int; {size}] {{\n  var b = a;\n  b[n] = n;\n  return b;\n}}\n");
    let down = |more: &str, body: &str, call: &str| format!("fn down(n: Int{more}) -> Int {{\n  if n == 0 {{\n    return 0;\n  }}\n  var x = 1;\n{body}  return x % 5 + down({call}) % 1000;\n}}\n");
    for (name, code, first) in [
        // Together with `main`, `down(0)` and `changed`, these are 10,000 calls.
        ("sums", down("", &sums, "n - 1"), "9997"),
        ("texts", down("", &texts, "n - 1"), "9997"),
        ("arrays", changed(60) + &down(", a: [Int; 60]", &arrays, "n - 1, a"), "9997, [1; 60]"),
    ] {
        assert_same(&format!("deep-{name}"), &format!("{code}{}", main_with(&format!("  print(down({first}));"))));
    }
    // 60 arrays of 4,000 bytes in each call. Without any optimization they do not fit. The
    // interpreter copies each one, which takes too long.
    let dir = folder("deep-large");
    let code = changed(500) + &down(", a: [Int; 500]", &arrays, "n - 1, a") + &main_with("  print(down(9997, [1; 500]));");
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let [quick, release] = BUILDS.map(|args| end(&vet(&dir, args)));
    assert_eq!(quick, release);
    assert_eq!((quick.1.as_str(), quick.2), ("", 0));
}

/// The tests here reach these sizes only in some functions. With a smaller stack, others would get
/// R006 too early. With a smaller guard, a call could jump over it and write somewhere else.
#[test]
fn the_sizes_of_the_stack_and_the_guard() {
    let runtime = runtime_part();
    for line in ["#define VET_STACK ((size_t)2 << 30)", "#define VET_GUARD ((size_t)1 << 28)"] {
        assert_eq!(runtime.lines().filter(|l| *l == line).count(), 1, "{line}");
    }
    assert_eq!(runtime.matches("#define VET_STACK ").count(), 1);
}

/// A frame that is larger than the guard below the stack: the report comes, and no crash.
#[test]
fn a_frame_larger_than_the_guard() {
    if sanitized() {
        return;
    }
    let mut body = String::new();
    for i in 0..300 {
        let _ = writeln!(body, "  var a{i} = [n; 130000];\n  a{i}[n % 1000] = {i};");
    }
    body += "  var r = down(n + 1);\n";
    for i in 0..300 {
        let _ = writeln!(body, "  r = r + a{i}[r % 9] % 2;");
    }
    let code = format!("fn down(n: Int) -> Int {{\n{body}  return r;\n}}\n{}", main_with("  print(\"before\");\n  print(down(0));"));
    let dir = folder("huge-frame");
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    for args in BUILDS {
        let (out, err, code) = end(&vet(&dir, args));
        assert_eq!((out.as_str(), code), ("before\n", 101), "{args:?} {err}");
        assert!(err.starts_with("error R006: calls are nested too deeply: the stack is full\n  at        t.down, line 602"), "{err}");
    }
}

// ---------------------------------------------------------------- the text of large programs

/// An optimized program has nothing of the quick build in its text.
#[test]
fn the_optimized_text_has_only_its_own_runtime() {
    let code = chain();
    let src = Source::new("t.vet", &code);
    let c = emit_c(&program(&src), &src);
    assert!(!c.contains("VET_QUICK") && !c.contains("vet_group") && !c.contains("vet_is_report"));
    assert!(c.contains("#define VET_STACK ((size_t)1 << 30)\n") && c.contains("static void vet_err_str(vet_str s) {\n  vet_err(s.text, s.size);\n}\n"));
    // The other blocks of the runtime stay.
    assert!(c.contains("#ifdef VET_COUNT\n") && c.matches("\n#if").count() == c.matches("\n#endif").count());
}

/// The functions in the table for R006, each with the line that its row names.
fn recursive_rows(c: &str) -> Vec<(String, usize)> {
    let rows = c.split_once("static const vet_recursive recursive[] = {\n").map_or("", |(_, rest)| rest.split_once("};").expect("the end of the table").0);
    rows.lines()
        .map(|row| {
            let name = row.split('"').nth(1).expect("a name").to_string();
            let line = row.split_once(", line ").expect("a place").1;
            (name, line.split(|c: char| !c.is_ascii_digit()).next().and_then(|n| n.parse().ok()).expect("a line"))
        })
        .collect()
}

/// Random call graphs, against a walk from each function. The table must have exactly the
/// functions that can reach themselves, and the line of the call only if one leads back.
#[test]
fn the_table_of_recursive_functions_is_complete() {
    let mut rng = Rng::new(7);
    let (mut some, mut none, mut several) = (0, 0, 0);
    for _ in 0..300 {
        let count = 1 + (rng.next() % 9) as usize;
        let calls: Vec<Vec<usize>> = (0..count).map(|_| (0..rng.next() % 3).map(|_| (rng.next() % count as u64) as usize).collect()).collect();
        let mut code = String::new();
        let mut lines = vec![vec![]; count];
        let mut line = 1;
        for (f, to) in calls.iter().enumerate() {
            let _ = writeln!(code, "fn f{f}(n: Int) -> Int {{\n  var x = n;");
            for (i, to) in to.iter().enumerate() {
                let _ = writeln!(code, "  x = f{to}(x);");
                lines[f].push(line + 2 + i);
            }
            code += "  return x;\n}\n";
            line += 4 + to.len();
        }
        code += "pub fn main() {\n  let x = f0(1);\n}\n";
        let reaches = |start: usize, end: usize| {
            let (mut seen, mut rest) = (vec![false; count], vec![start]);
            while let Some(f) = rest.pop() {
                if !std::mem::replace(&mut seen[f], true) {
                    rest.extend(&calls[f]);
                }
            }
            seen[end]
        };
        let mut wanted = vec![];
        for f in 0..count {
            let back: Vec<usize> = (0..calls[f].len()).filter(|i| reaches(calls[f][*i], f)).collect();
            match back[..] {
                [] => none += 1,
                [only] => {
                    some += 1;
                    wanted.push((format!("v_f{f}"), lines[f][only]));
                }
                _ => {
                    several += 1;
                    wanted.push((format!("v_f{f}"), lines[f][0] - 2));
                }
            }
        }
        let src = Source::new("t.vet", &code);
        assert_eq!(recursive_rows(&emit_c(&program(&src), &src)), wanted, "{code}");
    }
    assert!(some > 100 && none > 100 && several > 100, "{some} {none} {several}");
}
