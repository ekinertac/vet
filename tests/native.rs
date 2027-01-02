// Tests for native code: a program that `vet run` or `vet build` makes must print,
// return and report exactly what the interpreter does.
//
// Calls the `vet` binary, and `emit_c` with `build_with` for the tests that put
// hundreds of calls into one C program. The interpreter gives the expected text.
//
// How to read the helpers:
// - `assert_same` and its helpers are in `tests/common/mod.rs`.
// - `compare_calls` compares single functions. It adds one Vet function `case_N` for
//   each call to the source, which prints the whole result. So the results are
//   compared in full, and not in the short form of a report.
//
// With a sanitizer in `VET_CFLAGS`, the tests that fill the stack do nothing, because
// the sanitizer owns the signal.

mod common;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;

use common::*;
use vet::emit_c::emit_c;
use vet::inputs::{draw, Range, Rng};
use vet::interp::{call, Limits, Outcome, MAX_DEPTH};
use vet::lexer::Source;
use vet::native::build_with;
use vet::typed::{Program, Ty, TyId,BOOL, FLOAT, INT, TEXT, UNIT};
use vet::value::{float_text, Value};

// ---------------------------------------------------------------- helpers

fn vet_files(dir: &str) -> Vec<PathBuf> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("programs").join(dir);
    let mut found: Vec<PathBuf> = std::fs::read_dir(&folder)
        .expect("the programs folder exists")
        .map(|e| e.expect("readable").path())
        .filter(|p| p.extension().is_some_and(|x| x == "vet"))
        .collect();
    found.sort();
    assert!(found.len() >= 12, "found only {} programs in {dir}", found.len());
    found
}

// ---------------------------------------------------------------- calls of single functions

/// The value as a Vet expression that parses.
fn literal(p: &Program, ty: TyId, v: &Value) -> String {
    let braces = |fields: &[vet::typed::FieldDef], values: &[Value]| {
        let all: Vec<String> = fields.iter().zip(values).map(|(f, v)| format!("{}: {}", f.name, literal(p, f.ty, v))).collect();
        format!(" {{ {} }}", all.join(", "))
    };
    match (v, p.types[ty as usize]) {
        // A variable for an `edit` and an array get the type from this.
        (Value::Int(n, _), Ty::Limited(_)) => format!("{}({n})", p.type_name(ty)),
        (Value::Int(n, _), _) => n.to_string(),
        (Value::Bool(b, _), _) => b.to_string(),
        // The backslash is first, because the other escapes have one.
        (Value::Text(t, _), _) => {
            let escapes = [("\\", "\\\\"), ("\"", "\\\""), ("\n", "\\n"), ("\t", "\\t"), ("\r", "\\r")];
            format!("\"{}\"", escapes.iter().fold(t.as_str().to_string(), |t, (c, escape)| t.replace(c, escape)))
        }
        // `{}` never writes an exponent.
        (Value::Float(f, _), _) => {
            let t = f.to_string();
            if t.contains('.') { t } else { format!("{t}.0") }
        }
        (Value::Array(items), Ty::Array { elem, .. }) => format!("[{}]", items.iter().map(|v| literal(p, elem, v)).collect::<Vec<_>>().join(", ")),
        (Value::List(items, _), Ty::List { elem }) => format!("list<{}> [{}]", p.type_name(elem), items.as_slice().iter().map(|v| literal(p, elem, v)).collect::<Vec<_>>().join(", ")),
        (Value::Map(entries, _), Ty::Map { key, value }) => {
            let all: Vec<String> = entries.iter().map(|(k, v)| format!("{}: {}", literal(p, key, k), literal(p, value, v))).collect();
            format!("map<{}, {}> [{}]", p.type_name(key), p.type_name(value), all.join(", "))
        }
        (Value::Struct(values), Ty::Struct(s)) => {
            let def = &p.structs[s as usize];
            format!("{}{}", def.name, braces(&def.fields, values))
        }
        (Value::Enum { variant, fields }, Ty::Enum(e) | Ty::Error(e)) => {
            let def = &p.enums[e as usize];
            let variant = &def.variants[*variant as usize];
            let fields = if fields.is_empty() { String::new() } else { braces(&variant.fields, fields) };
            format!("{}.{}{fields}", def.name, variant.name)
        }
        other => panic!("no literal for {other:?}"),
    }
}

/// Vet statements that print every part of `value`.
fn show(ty: TyId, value: &str) -> String {
    match ty {
        UNIT => "print(\"done\");".to_string(),
        INT | FLOAT | BOOL | TEXT => format!("print({value});"),
        _ => format!("show_{ty}({value});"),
    }
}

fn pattern(p: &Program, e: u32, variant: usize) -> (String, String) {
    let def = &p.enums[e as usize];
    let v = &def.variants[variant];
    let names: Vec<&str> = v.fields.iter().map(|f| f.name.as_str()).collect();
    let fields = if names.is_empty() { String::new() } else { format!(" {{ {} }}", names.join(", ")) };
    // A pattern has no `<Int>`, because the matched value gives it.
    let name = def.name.split('<').next().expect("a name");
    (format!("{name}.{}{fields}", v.name), names.join(", "))
}

/// `show_N` for each type of the program.
fn show_functions(p: &Program) -> String {
    let mut out = String::new();
    // A type without a size holds a type parameter, so no value has it.
    for (i, ty) in p.types.iter().enumerate().filter(|(i, _)| p.sizes[*i] > 0) {
        let body = match *ty {
            // The length shows where a list inside a list ends.
            Ty::Array { elem, .. } | Ty::List { elem } => format!("  print(len(all));\n  for place in 0..len(all) {{\n    {}\n  }}\n", show(elem, "all[place]")),
            // The loop also shows the order of the keys.
            Ty::Map { key, value } => format!("  print(len(all));\n  for key in all {{\n    {}\n    {}\n  }}\n", show(key, "key"), show(value, "all[key]")),
            Ty::Struct(s) => p.structs[s as usize].fields.iter().map(|f| format!("  {}\n", show(f.ty, &format!("all.{}", f.name)))).collect(),
            Ty::Enum(e) => {
                let mut arms = String::new();
                for (n, v) in p.enums[e as usize].variants.iter().enumerate() {
                    let fields: String = v.fields.iter().map(|f| format!("      {}\n", show(f.ty, &f.name))).collect();
                    let _ = write!(arms, "    {} => {{\n      print(\"{}\");\n{fields}    }}\n", pattern(p, e, n).0, v.name);
                }
                format!("  match all {{\n{arms}  }}\n")
            }
            Ty::Limited(_) => "  print(all);\n".to_string(),
            _ => continue,
        };
        let _ = write!(out, "fn show_{i}({})\n  effects Console\n{{\n{body}}}\n", looks(p, "all", i as TyId));
    }
    out
}

/// A parameter that only looks at its value.
fn looks(p: &Program, name: &str, ty: TyId) -> String {
    format!("{}{name}: {}", if p.is_owned(ty) { "read " } else { "" }, p.type_name(ty))
}

/// `failed_F_E_V` for each error that function `f` can fail with: prints the error
/// and gives a value for the `catch`.
fn failure_functions(p: &Program, f: u32, rng: &mut Rng) -> String {
    let func = &p.funcs[f as usize];
    let mut out = String::new();
    for e in &func.errors {
        for (n, v) in p.enums[*e as usize].variants.iter().enumerate() {
            let params: Vec<String> = v.fields.iter().map(|f| looks(p, &f.name, f.ty)).collect();
            let fields: String = v.fields.iter().map(|f| format!("  {}\n", show(f.ty, &f.name))).collect();
            let (ret, end) = if func.ret == UNIT {
                (String::new(), String::new())
            } else {
                (format!(" -> {}", p.type_name(func.ret)), format!("  return {};\n", literal(p, func.ret, &draw(p, func.ret, Range::Small, rng))))
            };
            let _ = write!(out, "fn failed_{f}_{e}_{n}({}){ret}\n  effects Console\n{{\n  print(\"{}\");\n{fields}{end}}}\n", params.join(", "), v.name);
        }
    }
    out
}

/// Calls every function of the file that prints nothing with `inputs` random
/// inputs, in native code and in the interpreter. Returns the numbers of compared
/// calls and of bugs among them.
fn compare_calls(path: &Path, inputs: usize) -> (usize, usize) {
    // More steps find no more inputs, only slower ones.
    const STEPS: u64 = 60_000;
    let name = path.file_stem().expect("a name").to_string_lossy().into_owned();
    let mut code = std::fs::read_to_string(path).expect("readable");
    let p = program(&Source::new("t.vet", &code));
    let stripped = strip(&p);
    let mut rng = Rng::new(p.funcs.len() as u64);
    if p.funcs.iter().all(|f| f.name != "main") {
        code.push_str("fn main() {\n}\n");
    }
    code.push_str(&show_functions(&p));
    let mut cases = 0;
    for (i, f) in p.funcs.iter().enumerate().filter(|(_, f)| !f.uses_console && f.name != "main") {
        code.push_str(&failure_functions(&p, i as u32, &mut rng));
        let wanted = if f.params.is_empty() { 1 } else { inputs };
        let mut found = 0;
        for round in 0..40 * inputs {
            if found == wanted {
                break;
            }
            let range = if round % 4 == 3 { Range::Full } else { Range::Small };
            let args: Vec<Value> = f.params.iter().map(|l| draw(&p, l.ty, range, &mut rng)).collect();
            // A copy owns memory, and a literal does not: only then a lost text counts.
            let mut vars = String::new();
            // What an `edit` parameter left in the variable, also after an error.
            let mut left = String::new();
            let given: Vec<String> = f.params.iter().zip(&args).enumerate().map(|(n, (l, v))| {
                let value = literal(&p, l.ty, v);
                let value = if p.is_owned(l.ty) { format!("copy({value})") } else { value };
                if !l.is_edit() {
                    return value;
                }
                let _ = writeln!(vars, "  var a{n} = {value};");
                let _ = writeln!(left, "  {}", show(l.ty, &format!("a{n}")));
                format!("edit a{n}")
            }).collect();
            // Native code has no step limit, so an endless call must not get into it.
            match call(&stripped, i as u32, args, &Limits { steps: STEPS, depth: MAX_DEPTH }, &mut String::new()) {
                Outcome::NotFinished => continue,
                Outcome::Bug(r) if r.code == "R006" => continue,
                _ => {}
            }
            let mut arms = String::new();
            for e in &f.errors {
                for n in 0..p.enums[*e as usize].variants.len() {
                    let (pattern, names) = pattern(&p, *e, n);
                    let _ = writeln!(arms, "    {pattern} => failed_{i}_{e}_{n}({names}),");
                }
            }
            let catch = if arms.is_empty() { String::new() } else { format!(" catch {{\n{arms}  }}") };
            let run = format!("{}({}){catch}", f.name, given.join(", "));
            let body = if f.ret == UNIT { format!("  {run};\n  print(\"done\");\n") } else { format!("  let got = {run};\n  {}\n", show(f.ret, "got")) };
            let _ = write!(code, "fn case_{cases}()\n  effects Console\n{{\n{vars}{body}{left}}}\n");
            cases += 1;
            found += 1;
        }
        assert_eq!(found, wanted, "{name}: too few inputs of `{}` finish", f.name);
    }
    if cases == 0 {
        return (0, 0);
    }

    let src = Source::new("t.vet", &code);
    let p = program(&src);
    let stripped = strip(&p);
    let mut batch = vec![];
    let mut want = String::new();
    let mut bugs = vec![];
    for i in 0..cases {
        let (out, err, status) = expected(&stripped, &src, index_of(&p, &format!("case_{i}")), vec![], 2 * STEPS).expect("the call finished before");
        if status == 0 {
            batch.push(i);
            let _ = write!(want, "{i}\n{out}");
        } else {
            bugs.push((i, out, err));
        }
    }
    let names: Vec<String> = (0..cases).map(|i| format!("case_{i}")).collect();
    let exe = folder(&format!("calls-{}-{name}", path.parent().and_then(Path::file_name).expect("a folder").to_string_lossy())).join("t");
    let _core = Core::take();
    build_cases(&src, &names, &batch, &exe, "").unwrap_or_else(|e| panic!("{name}: {e}"));
    let got = Command::new(&exe).output().expect("the program starts");
    assert_eq!((text(&got.stdout), text(&got.stderr), got.status.code()), (want, String::new(), Some(0)), "{name}");
    for (i, out, err) in &bugs {
        let got = Command::new(&exe).arg(i.to_string()).output().expect("the program starts");
        let at = code.find(&format!("fn case_{i}(")).expect("the case");
        assert_eq!((text(&got.stdout), text(&got.stderr), got.status.code()), (out.clone(), err.clone(), Some(101)), "{name}: {}", &code[at..code.len().min(at + 300)]);
    }
    (cases, bugs.len())
}

/// `compare_calls` for a whole folder.
fn compare_folder(dir: &str, inputs: usize) -> (usize, usize) {
    let total = Mutex::new((0, 0));
    for_all(&vet_files(dir), |path| {
        let (calls, bugs) = compare_calls(path, inputs);
        let mut t = total.lock().expect("no panic");
        t.0 += calls;
        t.1 += bugs;
    });
    let total = total.into_inner().expect("no panic");
    println!("{dir}: compared {} calls, {} of them end with a bug", total.0, total.1);
    total
}

// ---------------------------------------------------------------- programs

#[test]
fn ok_programs_match_interpreter() {
    let dir = folder("ok");
    for_all(&vet_files("ok"), |path| {
        let name = path.file_stem().expect("a name").to_string_lossy().into_owned();
        let want = std::fs::read_to_string(path.with_extension("out")).expect("an .out file");
        let made = vet(&dir, &["build", &path.to_string_lossy(), "-o", &name]);
        assert_eq!((text(&made.stdout), text(&made.stderr), made.status.code()), (String::new(), String::new(), Some(0)), "{name}");
        let got = Command::new(dir.join(&name)).output().expect("the program starts");
        assert_eq!((text(&got.stdout), text(&got.stderr), got.status.code()), (want, String::new(), Some(0)), "{name}");
    });
}

/// The speed tests with lists, texts and maps, with small sizes, because the interpreter is slow.
/// `bench/run.py` compares the full ones only with Rust.
#[test]
fn speed_programs_match_interpreter() {
    let programs = [
        ("sort", include_str!("../bench/sort.vet"), "const COUNT = 2000000;", "const COUNT = 2000;", 12),
        ("words", include_str!("../bench/words.vet"), "const SIZE = 4000000;", "const SIZE = 2000;", 105),
        ("lexer", include_str!("../bench/lexer.vet"), "const SIZE = 8000000;", "const SIZE = 1000;", 92),
        ("mapwords", include_str!("../bench/mapwords.vet"), "const SIZE = 4000000;", "const SIZE = 2000;", 210),
        ("mapnumbers", include_str!("../bench/mapnumbers.vet"), "const NUMBERS = 2000000;", "const NUMBERS = 2000;", 15),
    ];
    for_all(&programs, |(name, code, size, small, lines)| {
        assert_eq!(code.matches(size).count(), 1, "{name} has no `{size}`");
        // The 5,000 words or 500,000 keys of each round are most of the steps.
        let code = code.replace(size, small).replace("const WORDS = 5000;", "const WORDS = 500;").replace("const KEYS = 500000;", "const KEYS = 500;");
        let (out, err) = assert_same(name, &code);
        assert_eq!((out.lines().count(), err.as_str()), (*lines, ""), "{name}");
    });
}

#[test]
fn random_calls_match() {
    let (calls, _) = compare_folder("ok", 50);
    assert!(calls >= 500, "only {calls} calls");
}

#[test]
fn fixed_programs_match_interpreter() {
    let (calls, _) = compare_folder("fixed", 30);
    assert!(calls >= 600, "only {calls} calls");
}

#[test]
fn planted_bugs_match_interpreter() {
    let (_, bugs) = compare_folder("bugs", 30);
    assert!(bugs >= 100, "only {bugs} bugs");
}

// ---------------------------------------------------------------- order and names

/// C adds gaps, so these types use 24 bytes for 10 bytes of data, and their
/// arguments are pointers. Their parts must still arrive and compare as values.
#[test]
fn types_with_gaps_are_passed_as_values() {
    let types = "struct Gap {\n  a: Bool,\n  n: Int,\n  b: Bool,\n}\nenum Kind {\n  A,\n  B { on: Bool, n: Int, off: Bool },\n}\n";
    let functions = "fn sum(g: Gap, k: Kind) -> Int {\n  var h = g;\n  h.n = h.n + 1;\n  return match k {\n    Kind.A => h.n,\n    Kind.B { on, n, off } => match on && !off && g.a && !g.b {\n      true => h.n * n,\n      false => 0,\n    },\n  };\n}\nfn same(x: Gap, y: Gap, k: Kind, l: Kind) -> Bool {\n  return x == y && k == l;\n}\n";
    let body = "  let g = Gap { a: true, n: 6, b: false };\n  let k = Kind.B { on: true, n: 5, off: false };\n  print(sum(g, k));\n  print(g.n);\n  print(sum(g, Kind.A));\n  print(same(g, g, k, k));\n  print(same(g, Gap { a: true, n: 6, b: true }, k, k));\n  print(same(g, g, k, Kind.B { on: true, n: 5, off: true }));";
    let (out, err) = assert_same("gaps", &format!("{types}{functions}{}", main_with(body)));
    assert_eq!((out.as_str(), err.as_str()), ("35\n6\n7\ntrue\nfalse\nfalse\n", ""));
}

#[test]
fn argument_order() {
    let code = "fn say(n: Int) -> Int\n  effects Console\n{\n  print(n);\n  return n;\n}\n\
        fn three(a: Int, b: Int, c: Int) -> Int {\n  return a - b * c;\n}\n\
        struct P {\n  a: Int,\n  b: [Int; 2],\n}\n";
    let body = "  print(three(say(1), say(2), three(say(3), say(4), say(5))));\n  \
        let p = P { b: [say(6), say(7)], a: say(8) };\n  print(p.a + p.b[0]);\n  \
        var g = [[0; 3]; 3];\n  g[say(1)][say(2)] = say(9) + g[say(0)][say(1)];\n  print(g[1][2]);\n  \
        print(say(1) < say(2) && say(3) > say(4) || say(5) == say(5));\n  \
        for i in say(1)..say(3) {\n    print(i * 100);\n  }";
    let (out, _) = assert_same("order", &format!("{code}{}", main_with(body)));
    assert!(out.starts_with("1\n2\n3\n4\n5\n"), "{out}");
    // An index is checked before the value is evaluated.
    let err = report("order-bug", &format!("{code}{}", main_with("  var a = [1, 2];\n  a[say(2)] = say(3) / say(0);")));
    assert!(err.starts_with("error R003"), "{err}");
}

#[test]
fn c_names_are_safe() {
    let code = "struct struct_ {\n  double: Int,\n  int: Int,\n  tag: Int,\n  u: Int,\n  a: [Int; 2],\n}\n\
        enum union {\n  void,\n  static { register: Int, tag: Int },\n  u,\n}\n\
        error errno {\n  EOF { NULL: Int },\n}\n\
        fn double(int: Int) -> Int {\n  return int * 2;\n}\n\
        fn printf(char: Int) -> Int\n  errors errno\n{\n  if char > 3 {\n    fail errno.EOF { NULL: char };\n  }\n  return char;\n}\n\
        fn sqrt_(short: Float) -> Float {\n  return sqrt(short);\n}\n\
        fn v_x(v_y: Int) -> Int {\n  let vet_out = v_y;\n  let t1 = vet_out + 1;\n  let t2 = t1 + 1;\n  return t2;\n}\n\
        fn vet_start(site: Int) -> Int {\n  return site;\n}\n\
        fn read(s: Int) -> Int {\n  return vet_start(s) + v_x(s);\n}\n\
        fn i_3(i: Int) -> Int {\n  return i;\n}\n\
        fn long(goto: struct_) -> Int {\n  return goto.double + goto.int + goto.tag + goto.u + goto.a[1];\n}\n\
        fn exit(inline: union) -> Int {\n  return match inline {\n    union.void => 1,\n    union.static { register, tag } => register + tag,\n    union.u => 3,\n  };\n}\n\
        fn malloc() {\n}\n";
    let body = "  let signed = 4;\n  let memcpy = double(signed);\n  print(memcpy);\n  \
        print(printf(3) catch {\n    errno.EOF { NULL } => -NULL,\n  });\n  print(printf(4) catch {\n    errno.EOF { NULL } => -NULL,\n  });\n  \
        print(sqrt_(16.0));\n  print(read(5));\n  let i = 1;\n  let z = 2;\n  let y = i_3(i) + z;\n  print(y);\n  \
        print(long(struct_ { double: 1, int: 2, tag: 3, u: 4, a: [5, 6] }));\n  print(exit(union.void));\n  print(exit(union.static { register: 5, tag: 6 }));\n  \
        print(exit(union.u));\n  print(union.u == union.u);\n  malloc();\n  \
        if y > 0 {\n    let auto = 1;\n    print(auto);\n  }\n  if y > 1 {\n    let auto = 2.5;\n    print(auto);\n  }";
    assert_same("names", &format!("{code}{}", main_with(body)));
}

#[test]
fn text_is_escaped() {
    let quote = "\"";
    let body = format!(
        "  print({quote}100% %s %n %d{quote});\n  print({quote}\\{quote}q\\{quote} back\\\\slash \\t tab \\r\\n line{quote});\n  \
         print({quote}??/ ??= ??( ??' /* x */ // y{quote});\n  print({quote}çöğüş 漢字 🙂 1\u{1}2{quote});\n  \
         print({quote}nul \u{0} after{quote});\n  print({quote}{quote});\n  print({quote}\\\\{quote});\n  print({quote}é1f{quote});"
    );
    let (out, _) = assert_same("text", &main_with(&body));
    assert!(out.contains("??/ ??= ??(") && out.contains("nul \0 after\n\n\\\né1f\n"), "{out:?}");
    // The `at` line shows the first line of the source, with its comment.
    let code = "fn f(a: Int) -> Int {\n  return a / // 100% \"ö\" ??/ \\\n    0;\n}\n";
    let err = report("text-report", &format!("{code}{}", main_with("  print(f(1));")));
    assert!(err.contains("line 2: a / // 100% \"ö\" ??/ \\\n"), "{err}");
}

// ---------------------------------------------------------------- numbers

#[test]
fn lowest_int() {
    let body = "  let low = -9223372036854775808;\n  print(low);\n  print(low + 9223372036854775807);\n  print(low == -9223372036854775808);\n  \
        print(low / 2);\n  print(low % 10);\n  print(low / 1);\n  print(to_int(-9223372036854775808.0) == low);\n  print(to_float(low));\n  \
        match low {\n    -9223372036854775808 => {\n      print(\"lowest\");\n    }\n    9223372036854775807 => {\n      print(\"highest\");\n    }\n    _ => {\n      print(\"other\");\n    }\n  }\n  \
        for i in 9223372036854775805..9223372036854775807 {\n    print(i);\n  }\n  for i in low..-9223372036854775806 {\n    print(i);\n  }\n  \
        for i in 9223372036854775807..low {\n    print(i);\n  }";
    let (out, _) = assert_same("lowest", &main_with(body));
    assert!(out.starts_with("-9223372036854775808\n-1\ntrue\n"), "{out}");
}

#[test]
fn overflow_exits_101() {
    let one = |e: &str| format!("fn f(a: Int, b: Int) -> Int {{\n  return {e};\n}}\n");
    let run = |name: &str, e: &str, a: &str, b: &str| report(name, &format!("{}{}", one(e), main_with(&format!("  print(\"before\");\n  print(f({a}, {b}));"))));
    let (max, min) = ("9223372036854775807", "-9223372036854775808");
    let err = run("over-add", "a + b", max, "1");
    assert_eq!(
        err,
        "error R001: overflow: the result of a + b does not fit in an Int\n  at        t.f, line 2: a + b\n  \
         value     a = 9223372036854775807\n  value     b = 1\n  blame     f\n"
    );
    let cases = [
        ("a - 1", min, "1"),
        ("a * a", max, "1"),
        ("-a", min, "1"),
        ("a / -1", min, "1"),
        ("a % b", min, "-1"),
        ("a / b", "7", "0"),
        ("(a + 1) % (b - 1)", "7", "1"),
        ("10 / 0", "7", "1"),
        ("-9223372036854775808 / -1", "7", "1"),
        ("9223372036854775807 + 1", "7", "1"),
    ];
    let numbered: Vec<_> = cases.iter().enumerate().collect();
    for_all(&numbered, |(i, (e, a, b))| {
        run(&format!("over-{i}"), e, a, b);
    });
}

#[test]
fn index_and_conversion_bugs() {
    let code = "struct S {\n  g: [[Int; 3]; 2],\n}\nfn at(s: S, i: Int, j: Int) -> Int {\n  return s.g[i][j];\n}\n\
        fn put(i: Int) -> S {\n  var s = S { g: [[0; 3]; 2] };\n  s.g[1][i] = 4;\n  return s;\n}\nfn whole(f: Float) -> Int {\n  return to_int(f / 1.0);\n}\n";
    let cases = [
        "at(put(1), 1, 3)",
        "at(put(1), -1, 3)",
        "at(put(1), 0, 9223372036854775807)",
        "put(3).g[0][0]",
        "at(put(1), 0, -9223372036854775808)",
        "put(0).g[2][0]",
        "[1, 2][len([1, 2])]",
        "whole(9223372036854775808.0)",
        "whole(-9223372036854777856.0)",
        "whole(0.0 / 0.0)",
        "whole(-1.0 / 0.0)",
        "to_int(10000000000000000000000.0)",
    ];
    let numbered: Vec<_> = cases.iter().enumerate().collect();
    for_all(&numbered, |(i, e)| {
        report(&format!("index-{i}"), &format!("{code}{}", main_with(&format!("  print(\"before\");\n  print({e});"))));
    });
    let body = "  print(whole(9223372036854774784.0));\n  print(whole(-9223372036854775808.0));\n  print(whole(-0.9));";
    assert_same("whole", &format!("{code}{}", main_with(body)));
}

/// The C runtime makes the text of a float in its own way, so many are compared.
#[test]
fn floats_print_the_same() {
    let mut values = vec![0.0, -0.0, 0.5, 1.0, 0.1, 1e15, 1e16, 1e17, 123456789012345680.0, 1e-5, 9.5e-5, 1e-6, 5e-324, f64::MIN_POSITIVE, f64::MAX, f64::MIN];
    values.extend([f64::NAN, f64::INFINITY, f64::NEG_INFINITY]);
    values.extend((-1074..1024).map(|e| 2f64.powi(e)));
    values.extend((-320..309).map(|e| format!("1e{e}").parse::<f64>().expect("a float")));
    let mut rng = Rng::new(7);
    values.extend((0..20_000).map(|_| f64::from_bits(rng.next())));
    values.extend((0..5_000).map(|_| (rng.next() % 1_000_000) as f64 / 1000.0));
    let want: String = values.iter().map(|f| format!("{}\n", float_text(*f))).collect();
    let src = Source::new("t.vet", "fn main() {\n}\n");
    let c = emit_c(&program(&src), &src);
    let (c, _) = c.rsplit_once("int main(void)").expect("the start of the program");
    let bits: Vec<String> = values.iter().map(|f| format!("{}ULL", f.to_bits())).collect();
    let c = format!(
        "{c}static const uint64_t bits[] = {{{}}};\nstatic void all(void) {{\n  for (size_t i = 0; i < sizeof bits / sizeof *bits; i++) {{\n    \
         double f;\n    memcpy(&f, &bits[i], sizeof f);\n    vet_print_float(f);\n  }}\n}}\nint main(void) {{\n  return vet_start(all);\n}}\n",
        bits.join(", ")
    );
    let exe = folder("floats").join("t");
    let _core = Core::take();
    build_with(&c, &exe, &flags()).unwrap_or_else(|e| panic!("{e}"));
    let got = Command::new(&exe).output().expect("the program starts");
    for (i, (a, b)) in text(&got.stdout).lines().zip(want.lines()).enumerate() {
        assert_eq!(a, b, "{:e}", values[i]);
    }
    assert_eq!(text(&got.stdout).lines().count(), values.len());
}

// ---------------------------------------------------------------- memory

/// Runs C code as the `main` of an empty program. Returns stderr and the exit code.
fn run_c(name: &str, body: &str, more_flags: &str) -> (String, Option<i32>) {
    let src = Source::new("t.vet", "fn main() {\n}\n");
    let c = emit_c(&program(&src), &src);
    let (c, _) = c.rsplit_once("int main(void)").expect("the start of the program");
    let site = "static const vet_site site = {{\"head\\n\", 5}, {\"\", 0}, {\"\", 0}, {\"\", 0}, {\"end\\n\", 4}};";
    let c = format!("{c}{site}\nstatic void body(void) {{\n  {body}\n}}\nint main(void) {{\n  return vet_start(body);\n}}\n");
    let exe = folder(name).join("t");
    let _core = Core::take();
    build_with(&c, &exe, &format!("{} {more_flags}", flags())).unwrap_or_else(|e| panic!("{e}"));
    let got = Command::new(&exe).output().expect("the program starts");
    (text(&got.stderr), got.status.code())
}

/// With one free in each case, Clang needed more than 20 seconds for 1,200 cases of a
/// `match` on a made text. So the number of cases must not change the number of frees.
#[test]
fn a_matched_text_is_freed_once() {
    let frees = |count: i64| {
        let cases: String = (0..count).map(|i| format!("    \"{i}\" => {i},\n")).collect();
        let src = Source::new("t.vet", &format!("fn f(n: Int) -> Int {{\n  return match to_text(n) {{\n{cases}    _ => -1,\n  }};\n}}\nfn main() {{\n  let x = f(1);\n}}\n"));
        emit_c(&program(&src), &src).matches("vet_free_text(").count()
    };
    assert_eq!(frees(1), frees(50));
}

/// The memory ends with the cut character, so the address sanitizer finds a look behind it.
/// The start code always keeps a free byte there, so a program cannot test this.
#[test]
fn a_cut_character_at_the_end_of_the_memory() {
    for (bytes, valid) in [("C3", 0), ("E2, 0x82", 0), ("F0, 0x9F, 0x98", 0), ("F0", 0), ("61, 0xE2", 1), ("C3, 0xA9", 2)] {
        let size = bytes.split(',').count();
        let body = format!("uint8_t all[] = {{0x{bytes}}}; uint8_t *t = malloc({size}); memcpy(t, all, {size}); size_t at = vet_find_not_utf8(t, {size}); free(t); if (at != {valid}) exit(1);");
        assert_eq!(run_c("cut-character", &body, ""), (String::new(), Some(0)), "{bytes}");
    }
}

/// Clang may believe that no length is over this limit, so no block may be larger.
#[test]
fn larger_blocks_are_refused() {
    let body = "if (vet_is_refused(VET_MOST_BYTES)) exit(1); vet_alloc(VET_MOST_BYTES + 1, &site);";
    assert_eq!(run_c("most-bytes", body, ""), ("head\nend\n".to_string(), Some(101)));
    let body = "void *a = vet_alloc(8, &site); vet_grow(a, 1, 1, (int64_t)(VET_MOST_BYTES / 8) + 1, 8, &site);";
    assert_eq!(run_c("most-grown", body, ""), ("head\nend\n".to_string(), Some(101)));
}

/// The sanitizers do not see a false assumption, so all other tests trust this stop.
#[test]
fn a_wrong_length_stops_a_test() {
    for (len, code) in [("0", Some(0)), ("(int64_t)VET_MOST_BYTES", Some(0)), ("-1", None), ("(int64_t)VET_MOST_BYTES + 1", None)] {
        let body = format!("volatile int64_t len = {len}; vet_len(len);");
        assert_eq!(run_c("wrong-length", &body, ""), (String::new(), code), "{len}");
    }
}

/// Clang removes checks that the limit of a length makes needless. All others must stay.
#[test]
fn overflow_with_a_length_is_found() {
    let functions = "fn far(read xs: List<Int>, read t: Text, more: Int) -> Int {\n  var sum = 0;\n  for i in 0..len(xs) {\n    for j in 0..len(t) {\n      sum = (i + j) * (i + j + more) / 2 + i + 1;\n    }\n  }\n  return sum;\n}\n";
    let good = "  print(far(xs, t, 1));\n  print(9223372036854775804 + len(xs));\n  print(-9223372036854775805 - len(t) + len(xs) - 3);\n";
    for (name, bad) in [("plus", "9223372036854775805 + len(xs)"), ("minus", "-9223372036854775807 - len(t)"), ("times", "4611686018427387904 * len(t)"), ("inside", "far(xs, t, 9223372036854775804)"), ("product", "far(xs, t, 4611686018427387903)")] {
        let body = format!("  let xs = list [1, 2, 3];\n  let t = to_text(12);\n{good}  print({bad});");
        let (out, err) = assert_same(&format!("length-{name}"), &format!("{functions}{}", main_with(&body)));
        assert_eq!(out, "9\n9223372036854775807\n-9223372036854775807\n", "{name}");
        assert!(err.starts_with("error R001: overflow"), "{name}: {err}");
    }
}

/// All other tests trust this count, so it must see a leak and a second free.
#[test]
fn lost_memory_is_counted() {
    let use_it = "volatile uint8_t *a = vet_alloc(8, &site); a[0] = 1;";
    assert_eq!(run_c("lost", use_it, ""), ("vet: 1 blocks were not freed\n".to_string(), Some(102)));
    assert_eq!(run_c("not-lost", &format!("{use_it} vet_free((void *)a);"), ""), (String::new(), Some(0)));
    assert_eq!(run_c("no-memory", "vet_free(vet_alloc(8, &site)); vet_free(vet_alloc(9, &site));", "-DVET_LIMIT=8"), ("head\nend\n".to_string(), Some(101)));
}

/// Memory for elements of any size: a literal is copied and stays as it is, the old
/// elements come along, and each way to ask for too much is R008.
#[test]
fn memory_grows() {
    let numbers = "int64_t two[2] = {7, 8}; int64_t *a = vet_grow(two, 2, 0, 4, 8, &site); a[2] = 9; a = vet_grow(a, 3, 4, 1000, 8, &site); a[999] = 1; \
                   bool ok = a[0] == 7 && a[1] == 8 && a[2] == 9 && two[0] == 7; vet_free(a); if (!ok) exit(1);";
    assert_eq!(run_c("grow", numbers, ""), (String::new(), Some(0)));
    let sizes = "if (vet_next_cap(0, 1) != 4 || vet_next_cap(0, 9) != 9 || vet_next_cap(4, 5) != 8 || vet_next_cap(8, 17) != 17 || vet_next_cap(INT64_MAX - 1, INT64_MAX) != INT64_MAX) exit(1);";
    assert_eq!(run_c("next-cap", sizes, ""), (String::new(), Some(0)));
    let text = "vet_text t = vet_literal(\"12345678\", 8); vet_append(&t, (vet_str){\"\", 0}, &site); if (t.cap != 0) exit(1); vet_append(&t, (vet_str){\"9\", 1}, &site); vet_free_text(t);";
    assert_eq!(run_c("append", text, ""), (String::new(), Some(0)));
    let no_memory = ("head\nend\n".to_string(), Some(101));
    // First new memory, then more of it, then a size that no computer has, then one that
    // is more than a number can hold.
    assert_eq!(run_c("append-limit", text, "-DVET_LIMIT=8"), no_memory);
    let more = "vet_text t = vet_literal(\"\", 0); for (int i = 0; i < 9; i++) vet_append(&t, (vet_str){\"9\", 1}, &site); vet_free_text(t);";
    assert_eq!(run_c("append-more-limit", more, "-DVET_LIMIT=8"), no_memory);
    assert_eq!(run_c("append-more", more, "-DVET_LIMIT=16"), (String::new(), Some(0)));
    for next in ["INT64_MAX", "INT64_MAX / 8 + 1", "INT64_MAX / 4"] {
        let huge = format!("void *a = vet_alloc(32, &site); a = vet_grow(a, 4, 4, {next}, 8, &site); vet_free(a);");
        assert_eq!(run_c("grow-huge", &huge, ""), no_memory, "{next}");
    }
}

// ---------------------------------------------------------------- contracts

#[test]
fn public_contract_is_kept() {
    let code = "pub fn half(n: Int) -> Int\n  requires n >= 0\n  ensures result < 100\n{\n  return n / 2;\n}\n\
        fn use_it(k: Int) -> Int {\n  return half(k - 1);\n}\n";
    let err = report("public-requires", &format!("{code}{}", main_with("  print(use_it(5));\n  print(use_it(0));")));
    assert_eq!(err, "error R012: contract broken: n >= 0\n  at        t.use_it, line 8: half(k - 1)\n  value     n = -1\n  blame     caller\n");
    let err = report("public-ensures", &format!("{code}{}", main_with("  print(use_it(500));")));
    assert_eq!(err, "error R013: contract broken: result < 100\n  at        t.half, line 3: result < 100\n  value     result = 249\n  blame     half\n");
}

#[test]
fn private_contract_is_removed() {
    let code = "fn half(n: Int) -> Int\n  requires n >= 0\n  ensures result < 100\n{\n  return n / 2;\n}\n";
    let (out, _) = assert_same("private", &format!("{code}{}", main_with("  print(half(-4));\n  print(half(1000));")));
    assert_eq!(out, "-2\n500\n");
}

#[test]
fn debug_contract_is_removed() {
    let code = "pub fn half(n: Int) -> Int\n  debug requires n >= 0\n  requires n > -10\n  debug ensures result < 100\n  ensures result < 1000\n{\n  return n / 2;\n}\n";
    let (out, _) = assert_same("debug", &format!("{code}{}", main_with("  print(half(-4));\n  print(half(1000));")));
    assert_eq!(out, "-2\n500\n");
    let err = report("debug-other", &format!("{code}{}", main_with("  print(half(-10));")));
    assert!(err.contains("contract broken: n > -10"), "{err}");
}

/// Values of every type, names from a `match` in the contract that did or did not
/// run, bugs inside a contract, and a contract that breaks another one.
#[test]
fn contract_reports_match() {
    let code = "struct P {\n  x: Int,\n  f: Float,\n  ok: Bool,\n}\n\
        enum E {\n  None,\n  One { n: Int },\n  Two { p: P, items: [Int; 12] },\n}\n\
        struct Big {\n  e: E,\n  rows: [[Int; 9]; 9],\n}\n\
        fn all(b: Big) -> Bool {\n  return b.rows[0][0] == 1;\n}\n\
        pub fn big(b: Big) -> Int\n  requires all(b)\n{\n  return 1;\n}\n\
        pub fn kept(b: Big) -> Big\n  ensures result.e == E.None && result.rows[1][1] == 5\n{\n  return b;\n}\n\
        pub fn pick(e: E, k: Int) -> Int\n  requires match e {\n    E.None => k > 0,\n    E.One { n } => n > k,\n    E.Two { p, items } => p.x > k && items[k] == 0,\n  }\n{\n  return k;\n}\n\
        pub fn low(p: P, q: P) -> Int\n  requires p.x > 0 && p.x > q.x || p.ok\n{\n  return p.x;\n}\n\
        pub fn outer(n: Int) -> Int\n  requires low(P { x: n, f: 0.5, ok: false }, P { x: 0, f: 0.0, ok: false }) > 0\n  ensures low(P { x: result, f: 0.5, ok: false }, P { x: 0, f: 0.0, ok: false }) > 0\n{\n  return n - 5;\n}\n";
    let p = "P { x: 1, f: 2.5, ok: true }";
    let two = format!("E.Two {{ p: {p}, items: [7; 12] }}");
    let cases = [
        "big(Big { e: E.None, rows: [[0; 9]; 9] })".to_string(),
        format!("big(Big {{ e: {two}, rows: [[0; 9]; 9] }})"),
        format!("kept(Big {{ e: {two}, rows: [[3; 9]; 9] }}).rows[0][0]"),
        "kept(Big { e: E.None, rows: [[3; 9]; 9] }).rows[0][0]".to_string(),
        "pick(E.None, 0)".to_string(),
        "pick(E.One { n: 3 }, 4)".to_string(),
        format!("pick({two}, 4)"),
        format!("pick({two}, 0)"),
        format!("pick({two}, -4)"),
        "low(P { x: 0, f: 1.5, ok: false }, P { x: 1, f: 1.5, ok: false })".to_string(),
        "outer(0)".to_string(),
        "outer(5)".to_string(),
    ];
    let numbered: Vec<_> = cases.iter().enumerate().collect();
    for_all(&numbered, |(i, e)| {
        report(&format!("contract-{i}"), &format!("{code}{}", main_with(&format!("  print({e});"))));
    });
    let body = format!("  print(pick(E.One {{ n: 5 }}, 4));\n  print(outer(6));\n  print(low({p}, {p}));");
    assert_same("contract-ok", &format!("{code}{}", main_with(&body)));
}

/// Nothing calls `main`, so its contract names `main` itself.
#[test]
fn contract_on_main() {
    let dir = folder("main-contract");
    std::fs::write(dir.join("t.vet"), "pub fn main()\n  requires 1 > 2\n{\n}\n").expect("writable");
    for args in BUILDS {
        let got = vet(&dir, args);
        assert_eq!(text(&got.stderr), "error R012: contract broken: 1 > 2\n  at        t.main, line 1: main\n  blame     caller\n");
        assert_eq!(got.status.code(), Some(101));
    }
}

// ---------------------------------------------------------------- statements and values

/// Legal programs that a careless translation gets wrong or that make Clang warn.
#[test]
fn odd_programs() {
    let code = "enum Color {\n  Red,\n  Green,\n  Blue,\n}\n\
        fn turned(a: [Int; 2]) -> [Int; 2] {\n  return [a[1], a[0]];\n}\n\
        fn nothing() {\n}\n\
        fn early(n: Int) {\n  if n > 0 {\n    return;\n  }\n  nothing();\n}\n\
        fn forever() -> Int {\n  while true {\n    return 3;\n  }\n}\n\
        fn never(n: Int) -> Int {\n  return never(n);\n}\n\
        fn both(b: Bool) -> Int {\n  match b {\n    false => {\n      return 0;\n    }\n    true => {\n      return 1;\n    }\n  }\n}\n\
        fn name(c: Color) -> Int {\n  return match c {\n    Color.Blue => 3,\n    _ => 0,\n  };\n}\n\
        fn one(c: Color) -> Int {\n  return match c {\n    _ => 9,\n  };\n}\n";
    let body = "  var a = [1, 2];\n  a = a;\n  a = [a[1], a[0]];\n  print(a[0]);\n  a = turned(a);\n  print(a[0]);\n  a[0] = a[0];\n  a[0] = a[1];\n  print(a[0]);\n  \
        var x = 5;\n  x = x;\n  print(x == x);\n  print(x < x);\n  print(5 == 5);\n  print(1.5 != 1.5);\n  print(true == true);\n  \
        let unused = 1;\n  var unread = 1;\n  unread = 2;\n  while false {\n    print(1);\n  }\n  nothing();\n  early(1);\n  early(0);\n  print(forever());\n  \
        if false {\n    print(never(1));\n  }\n  print(both(true));\n  print(both(false));\n  print(name(Color.Blue) + name(Color.Red) + one(Color.Green));\n  \
        for i in 0..5 {\n    match i {\n      1 => {\n        continue;\n      }\n      3 => {\n        break;\n      }\n      _ => {\n      }\n    }\n    print(i);\n  }\n  \
        var n = 0;\n  while true {\n    n = n + 1;\n    match n > 3 {\n      true => {\n        for j in 0..3 {\n          match j {\n            1 => {\n              break;\n            }\n            _ => {\n              print(j);\n            }\n          }\n        }\n        break;\n      }\n      _ => {\n        continue;\n      }\n    }\n  }\n  print(n);\n  \
        var grid = [[1, 2], [3, 4]];\n  grid = [grid[1], grid[0]];\n  print(grid[0][0]);\n  grid[1] = grid[0];\n  print(grid[1][1]);\n  print(grid == [[3, 4], [3, 4]]);\n  \
        let k = 1;\n  let kk = match k {\n    0 => [0, 0],\n    1 => grid[0],\n    _ => [9, 9],\n  };\n  print(kk[1]);\n  \
        var c = Color.Red;\n  match c {\n    Color.Red => {\n      c = Color.Blue;\n    }\n    Color.Blue => {\n      print(\"wrong\");\n    }\n    Color.Green => {\n    }\n  }\n  print(c == Color.Blue);\n  \
        for i in 0..1 {\n  }\n  print([1.0, 0.0 / 0.0] == [1.0, 0.0 / 0.0]);\n  return;";
    assert_same("odd", &format!("{code}{}", main_with(body)));
}

#[test]
fn errors_match() {
    let code = "error A {\n  One,\n  Two { items: [Int; 5], n: Int },\n}\nerror B {\n  Three { ok: Bool },\n  Four,\n}\n\
        fn low(n: Int) -> [Int; 3]\n  errors A, B\n{\n  if n == 1 {\n    fail A.One;\n  }\n  if n == 2 {\n    fail A.Two { items: [n; 5], n: n };\n  }\n  if n == 3 {\n    fail B.Three { ok: n > 0 };\n  }\n  if n == 4 {\n    fail B.Four;\n  }\n  return [n, n, n];\n}\n\
        fn mid(n: Int) -> Int\n  errors B, A\n{\n  return low(n)?[2] + low(n + 1)?[0];\n}\n\
        pub fn unit(n: Int)\n  errors B, A\n  requires n < 9\n{\n  let x = mid(n)?;\n  if x > 14 {\n    let e = B.Four;\n    fail e;\n  }\n}\n\
        pub fn checked(n: Int) -> [Int; 3]\n  errors A, B\n  ensures result[0] < 7\n{\n  return low(n)?;\n}\n\
        fn say(n: Int) -> Int\n  effects Console\n{\n  print(n);\n  return n;\n}\n";
    let body = "  for i in -1..9 {\n    print(mid(i) catch {\n      B.Four => 104,\n      A.One => 101,\n      B.Three { ok } => match ok {\n        true => 103,\n        false => 0,\n      },\n      A.Two { n, items } => say(n) + items[4],\n    });\n    \
        print(mid(i) catch {\n      B.Four => 4,\n      _ => 0,\n    });\n    unit(i) catch {\n      A.One => nothing(),\n      _ => nothing(),\n    };\n  }\n  \
        let got = checked(3) catch {\n    A.One => [0, 0, 0],\n    A.Two { items } => [items[0], 0, 0],\n    B.Three { ok } => [5, 5, 5],\n    B.Four => [1, 1, 1],\n  };\n  print(got[2]);\n  \
        print(checked(0) catch {\n    _ => [1, 1, 1],\n  } == [0, 0, 0]);\n  let bad = checked(7) catch {\n    _ => [1, 1, 1],\n  };\n  print(bad[0]);";
    let err = report("errors", &format!("{code}fn nothing() {{\n}}\n{}", main_with(body)));
    assert!(err.starts_with("error R013: contract broken: result[0] < 7"), "{err}");
}

/// 200 levels of parentheses, operators, blocks and accesses pass Clang's own limits.
#[test]
fn deep_nesting() {
    let deep = |n: usize, open: &str, inner: &str, close: &str| format!("{}{inner}{}", open.repeat(n), close.repeat(n));
    let mut body = String::from("  var a = 1;\n  let t = true;\n");
    let _ = writeln!(body, "  print({});", deep(90, "(1 + ", "a", ")"));
    let _ = writeln!(body, "  print({}1);", "a - ".repeat(190));
    let _ = writeln!(body, "  print({});", deep(90, "(t && ", "t", ")"));
    let _ = writeln!(body, "  print({}t);", "t && ".repeat(190));
    let _ = writeln!(body, "{}", deep(190, "if t {\n", "a = a + 1;\n", "}\n"));
    let _ = writeln!(body, "  if a == 0 {{\n    print(0);\n  }}{} else {{\n    print(a);\n  }}", " else if a == 1 {\n    print(1);\n  }".repeat(180));
    let nested = deep(60, "match a {\n0 => 0,\n_ => ", "a", ",\n}");
    let _ = writeln!(body, "  print({nested});");
    let _ = writeln!(body, "  let rows = {};\n  print(rows{});", deep(150, "[", "7", "]"), "[0]".repeat(150));
    assert_same("deep", &main_with(&body));
}

/// `if cond { x = x + n; }` has no branch in C. It must still add only when `cond` is
/// true, and an overflow must stop the program only then, with the same report.
#[test]
fn conditional_add() {
    let max = "9223372036854775807";
    let body = format!(
        "  var x = 0;\n  let n = 7;\n  var f = -0.0;\n  for i in 0..10 {{\n    if i % 3 == 0 {{\n      x = x + 1;\n    }}\n    if i % 2 == 0 {{\n      x = x - n;\n    }}\n    if x < -20 {{\n      x = x + x;\n    }}\n    \
         if i > 100 {{\n      f = f + 0.0;\n    }}\n    if i == 9 {{\n      x = n - x;\n    }}\n    if i == 8 {{\n      x = x + i;\n    }} else {{\n      x = x - 1;\n    }}\n    print(x);\n  }}\n  print(f);\n  \
         if true {{\n    x = x + 1;\n  }}\n  if false {{\n    x = x + 1;\n  }}\n  print(x);\n  \
         var high = {max};\n  var low = -{max} - 1;\n  for i in 0..3 {{\n    if i == 7 {{\n      high = high + 1;\n    }}\n    if i == 8 {{\n      low = low - n;\n    }}\n  }}\n  print(high);\n  print(low);"
    );
    let (_, err) = assert_same("add_if", &main_with(&body));
    assert_eq!(err, "");
    let err = report("add_if_high", &main_with(&format!("  var x = {max} - 2;\n  for i in 0..9 {{\n    if i % 2 == 1 {{\n      x = x + 1;\n    }}\n    print(i);\n  }}")));
    assert!(err.starts_with("error R001") && err.contains(&format!("value     x = {max}\n")), "{err}");
    let err = report("add_if_low", &main_with(&format!("  var x = 5 - {max};\n  let n = 4;\n  for i in 0..9 {{\n    if i > 5 {{\n      x = x - n;\n    }}\n    print(i);\n  }}")));
    assert!(err.starts_with("error R001") && err.contains("value     n = 4\n"), "{err}");
}

/// Clang writes these loops out completely and removes the copies of the array. The
/// results must stay the same, and so must the place and the values of a bug that only
/// one pair of elements has.
#[test]
fn small_loops_over_structs() {
    let code = "struct Item {\n  a: Int,\n  b: Int,\n  c: Float,\n}\n\
        fn step(items: [Item; 5]) -> [Item; 5] {\n  var next = items;\n  for i in 0..len(next) {\n    for j in i + 1..len(next) {\n      \
        let d = next[i].a - next[j].a;\n      next[i].b = next[i].b + d * next[j].b;\n      next[j].b = next[j].b - d;\n      next[j].c = next[j].c + next[i].c / to_float(d);\n    }\n  }\n  \
        for i in 0..len(next) {\n    next[i].a = next[i].a * 3 + next[i].b;\n  }\n  return next;\n}\n";
    let start = "  var items = [Item { a: 1, b: 2, c: 0.5 }; 5];\n  for i in 0..5 {\n    items[i].a = i * i;\n  }\n";
    let show = "  for i in 0..5 {\n    print(items[i].a);\n    print(items[i].b);\n    print(items[i].c);\n  }";
    let (out, err) = assert_same("small_loops", &format!("{code}{}", main_with(&format!("{start}  for n in 0..3 {{\n    items = step(items);\n  }}\n{show}"))));
    assert_eq!((out.lines().count(), err.as_str()), (15, ""));
    let err = report("small_loops_bug", &format!("{code}{}", main_with(&format!("{start}  for n in 0..100 {{\n    items = step(items);\n  }}\n{show}"))));
    assert!(err.starts_with("error R001"), "{err}");
}

/// Values of 1 MiB, several in one function, and in 50 nested calls.
#[test]
fn large_values() {
    let code = "struct Big {\n  a: [Int; 130000],\n}\n\
        fn fill(n: Int) -> Big {\n  var b = Big { a: [n; 130000] };\n  b.a[n] = -1;\n  return b;\n}\n\
        fn sum(b: Big) -> Int {\n  var s = 0;\n  for i in 0..len(b.a) {\n    s = s + b.a[i];\n  }\n  return s;\n}\n\
        fn nest(b: Big, n: Int) -> Int {\n  if n == 0 {\n    return b.a[0];\n  }\n  var c = b;\n  c.a[0] = c.a[0] + 1;\n  return nest(c, n - 1) + c.a[n];\n}\n";
    let body = "  let x = fill(1);\n  let y = fill(2);\n  var z = x;\n  z.a[5] = 9;\n  print(sum(x) + sum(y) + sum(z));\n  print(x == y);\n  print(x == x);\n  \
        z = fill(3);\n  print(sum(fill(4)) + z.a[3]);\n  print(nest(x, 50));";
    assert_same("large", &format!("{code}{}", main_with(body)));
}

// ---------------------------------------------------------------- the stack

/// Runs a program whose calls fill the stack. The text of R006 is not that of the
/// interpreter, because the limit is another one (ruling P28).
fn stack_report(name: &str, code: &str) -> Option<String> {
    if sanitized() {
        return None;
    }
    let dir = folder(name);
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let [quick, release] = BUILDS.map(|args| {
        let got = vet(&dir, args);
        assert_eq!((text(&got.stdout).as_str(), got.status.code()), ("before\n", Some(101)), "{args:?} {}", text(&got.stderr));
        text(&got.stderr)
    });
    // Which of two functions was running can differ.
    assert_eq!(quick.lines().next(), release.lines().next());
    assert_eq!(quick.lines().count(), release.lines().count(), "{quick}{release}");
    Some(quick)
}

#[test]
fn deep_recursion_is_r006() {
    let code = "fn down(n: Int) -> Int {\n  return 1 + down(n + 1) % 7;\n}\n";
    let Some(err) = stack_report("stack", &format!("{code}{}", main_with("  print(\"before\");\n  print(down(0));"))) else { return };
    assert_eq!(err, "error R006: calls are nested too deeply: the stack is full\n  at        t.down, line 2: down(n + 1)\n  blame     down\n");
}

/// Two functions call each other, and the report names one of them. A third one is
/// recursive too, but does not run.
#[test]
fn deep_mutual_recursion() {
    let code = "fn ping(n: Int) -> Int {\n  return 1 + pong(n + 1) % 7;\n}\nfn pong(n: Int) -> Int {\n  return 2 + ping(n + 1) % 5;\n}\n\
        fn other(n: Int) -> Int {\n  if n == 0 {\n    return 0;\n  }\n  return 1 + other(n - 1) % 3;\n}\n";
    let Some(err) = stack_report("stack-two", &format!("{code}{}", main_with("  print(\"before\");\n  print(other(5) + ping(0));"))) else { return };
    let (ping, pong) = ("  at        t.ping, line 2: pong(n + 1)\n  blame     ping\n", "  at        t.pong, line 5: ping(n + 1)\n  blame     pong\n");
    assert!(err.ends_with(ping) || err.ends_with(pong) || err.lines().count() == 1, "{err}");
    if cfg!(target_os = "macos") {
        assert!(err.lines().count() == 3, "{err}");
    }
}

/// One call uses several MiB, so it can jump over a small guard page.
#[test]
fn deep_recursion_with_large_frames() {
    let code = "fn down(n: Int) -> Int {\n  var a = [n; 130000];\n  var b = [n + 1; 130000];\n  var c = [n + 2; 130000];\n  \
        a[n % 1000] = 1;\n  b[a[n % 7]] = 2;\n  c[b[n % 9]] = 3;\n  let r = down(n + 1);\n  return a[r % 5] + b[r % 6] + c[r % 7];\n}\n";
    let Some(err) = stack_report("stack-large", &format!("{code}{}", main_with("  print(\"before\");\n  print(down(0));"))) else { return };
    assert!(err.starts_with("error R006") && err.contains("line 8: down(n + 1)"), "{err}");
}

#[test]
fn ten_thousand_calls_with_a_few_values_fit() {
    let code = "fn down(n: Int, items: [Int; 100]) -> Int {\n  if n == 0 {\n    return items[3];\n  }\n  var next = items;\n  next[n % 100] = n;\n  return down(n - 1, next) + next[n % 7] % 2;\n}\n";
    assert_same("stack-fits", &format!("{code}{}", main_with("  print(down(9000, [1; 100]));")));
}

// ---------------------------------------------------------------- output

#[test]
fn much_output_arrives_complete() {
    let (out, err) = assert_same("much", &main_with("  for i in 0..50000 {\n    print(i);\n  }\n  let zero = 0;\n  print(1 / zero);"));
    assert_eq!(out.lines().count(), 50_000);
    assert!(err.starts_with("error R002"), "{err}");
}

#[test]
fn closed_stdout_is_quiet() {
    let dir = folder("pipe");
    std::fs::write(dir.join("t.vet"), main_with("  while true {\n    print(1);\n  }")).expect("writable");
    let _core = Core::take();
    let mut child = vet_command(&dir, &["run", "t.vet"]).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("vet runs");
    let mut first = [0; 2];
    std::io::Read::read_exact(child.stdout.as_mut().expect("a pipe"), &mut first).expect("output");
    drop(child.stdout.take());
    let end = child.wait_with_output().expect("it ends");
    assert_eq!((text(&end.stderr).as_str(), end.status.code()), ("", Some(0)));
    assert_eq!(&first, b"1\n");
}

/// The report of a bug still arrives when nobody reads stdout.
#[test]
fn bug_with_closed_stdout() {
    let dir = folder("pipe-bug");
    std::fs::write(dir.join("t.vet"), main_with("  print(1);\n  let zero = 0;\n  print(1 / zero);")).expect("writable");
    let made = vet(&dir, &["build", "t.vet", "-o", "t"]);
    assert_eq!(made.status.code(), Some(0), "{}", text(&made.stderr));
    let got = Command::new("sh").current_dir(&dir).args(["-c", "exec ./t >&-"]).output().expect("sh runs");
    assert!(text(&got.stderr).starts_with("error R002"), "{}", text(&got.stderr));
    assert_eq!(got.status.code(), Some(101));
}

// ---------------------------------------------------------------- command line

#[test]
fn missing_clang_is_exit_2() {
    let dir = folder("no-clang");
    std::fs::write(dir.join("t.vet"), main_with("  print(1);")).expect("writable");
    for args in [&["run", "t.vet"][..], &["build", "t.vet", "-o", "t"]] {
        let got = vet_command(&dir, args).env("PATH", "").output().expect("vet runs");
        assert_eq!(got.status.code(), Some(2), "{args:?}");
        assert!(text(&got.stderr).contains("Clang"), "{}", text(&got.stderr));
        assert!(got.stdout.is_empty());
    }
    // C text needs no Clang.
    let got = vet_command(&dir, &["build", "t.vet", "-o", "t.c", "--emit-c"]).env("PATH", "").output().expect("vet runs");
    assert_eq!(got.status.code(), Some(0), "{}", text(&got.stderr));
    assert!(std::fs::read_to_string(dir.join("t.c")).expect("the C file").contains("int main(void)"));
}

#[test]
fn compile_errors_come_first() {
    let dir = folder("errors-first");
    std::fs::write(dir.join("bad.vet"), "pub fn main()\n  effects Console\n{\n  print(x);\n}\n").expect("writable");
    std::fs::write(dir.join("syntax.vet"), "fn main( {\n}\n").expect("writable");
    std::fs::write(dir.join("none.vet"), "fn f() -> Int {\n  return 1;\n}\n").expect("writable");
    for command in ["run", "build"] {
        for (file, words) in [("bad.vet", "error C002"), ("syntax.vet", "error C001"), ("none.vet", "`main`")] {
            // Without Clang, so the test also shows that Clang was not needed.
            let got = vet_command(&dir, &[command, file]).env("PATH", "").output().expect("vet runs");
            assert_eq!(got.status.code(), Some(1), "{command} {file}");
            assert!(text(&got.stderr).contains(words), "{command} {file}: {}", text(&got.stderr));
            assert!(got.stdout.is_empty(), "{command} {file}");
        }
        let got = vet(&dir, &[command, "missing.vet"]);
        assert_eq!(got.status.code(), Some(2), "{command}");
    }
}

#[test]
fn build_writes_where_it_is_told() {
    let dir = folder("build");
    let source = main_with("  print(1);");
    std::fs::create_dir(dir.join("sub")).expect("a folder");
    std::fs::write(dir.join("sub/t.vet"), &source).expect("writable");
    // The default is the name of the program, in the current folder.
    assert_eq!(vet(&dir, &["build", "sub/t.vet"]).status.code(), Some(0));
    let got = Command::new(dir.join("t")).output().expect("the program starts");
    assert_eq!(text(&got.stdout), "1\n");
    assert_eq!(vet(&dir, &["build", "sub/t.vet", "--emit-c"]).status.code(), Some(0));
    assert!(dir.join("t.c").exists());
    // The source is never overwritten.
    for out in ["sub/t.vet", "./sub/../sub/t.vet"] {
        assert_eq!(vet(&dir, &["build", "sub/t.vet", "-o", out]).status.code(), Some(2));
    }
    assert_eq!(std::fs::read_to_string(dir.join("sub/t.vet")).expect("readable"), source);
    for args in [&["build"][..], &["run"], &["run", "--fast", "sub/t.vet"], &["build", "sub/t.vet", "-o"], &["build", "sub/t.vet", "sub/t.vet"],&["run", "sub/t"]] {
        assert_eq!(vet(&dir, args).status.code(), Some(2), "{args:?}");
    }
    assert_eq!(vet(&dir, &["build", "sub/t.vet", "-o", "no/such/folder/t"]).status.code(), Some(2));
}

/// A `vet run` in a process group of its own. The end of the value kills the whole
/// group, so a test that fails leaves no program behind.
struct Group(std::process::Child);

impl Drop for Group {
    fn drop(&mut self) {
        let _ = Command::new("sh").args(["-c", &format!("kill -KILL -{}", self.0.id())]).stderr(Stdio::null()).status();
        let _ = self.0.wait();
    }
}

/// The signal goes only to the process that the caller started, as a time limit does
/// it. The program is in a long loop then, and it must end too. As long as any
/// process has the pipe open, stdout has no end, so its end shows that none is left.
/// The loop ends alone after about five minutes, in case the test itself is killed. The
/// limit is far below that, or the end of the loop would look like a killed program, and
/// far above the milliseconds of a kill, because a busy computer once needed over 10 s.
/// Each round needs the number of the round before, so Clang cannot make it shorter.
/// No HUP and no INT: `nohup`, and a shell that starts a command with `&`, let it ignore
/// them, each child inherits that, and std cannot undo it. A Vet program handles only the
/// signals of a bad memory access, so every other one that ends it tests the same.
#[test]
fn a_killed_run_leaves_nothing() {
    use std::io::Read;
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    let dir = folder("killed");
    // More than the buffer of the program, so the first part arrives before the loop.
    let source = main_with(
        "  for i in 0..9000 {\n    print(\"1234567\");\n  }\n  var x = 1;\n  for i in 0..100000000000 {\n    x = (x * 48271 + 11) % 2147483647;\n  }\n  print(x);",
    );
    std::fs::write(dir.join("t.vet"), source).expect("writable");
    for_all(&[("KILL", 9), ("TERM", 15)], |(name, number)| {
        let tmp = dir.join(name);
        std::fs::create_dir(&tmp).expect("a folder");
        let mut command = vet_command(&dir, &["run", "t.vet"]);
        command.env("TMPDIR", &tmp).process_group(0).stdout(Stdio::piped());
        let mut run = Group(command.spawn().expect("vet runs"));
        let mut out = run.0.stdout.take().expect("a pipe");
        out.read_exact(&mut [0; 1 << 16]).expect("output");
        let sent = Command::new("kill").args([format!("-{name}"), run.0.id().to_string()]).status().expect("kill runs");
        assert!(sent.success());
        let (send, ended) = std::sync::mpsc::channel();
        std::thread::spawn(move || send.send(out.read_to_end(&mut vec![]).is_ok()));
        assert_eq!(ended.recv_timeout(std::time::Duration::from_secs(120)), Ok(true), "{name}: the program still runs");
        assert_eq!(run.0.wait().expect("it ended").signal(), Some(*number));
        let left: Vec<_> = std::fs::read_dir(&tmp).expect("readable").collect();
        assert!(left.is_empty(), "{name} left {left:?}");
    });
}

#[test]
fn run_cleans_up() {
    let dir = folder("clean");
    // The program removes itself, so it holds this path as C text.
    let tmp = dir.join("a \"b\" \\n ??' \u{e7}1");
    std::fs::create_dir(&tmp).expect("a folder");
    std::fs::write(dir.join("ok.vet"), main_with("  print(1);")).expect("writable");
    std::fs::write(dir.join("bug.vet"), main_with("  let zero = 0;\n  print(1 / zero);")).expect("writable");
    // With `-g`, Clang on macOS writes a folder `program.dSYM` next to the program.
    let debug = format!("{} -g", flags());
    for (file, code, change) in [("ok.vet", 0, None), ("bug.vet", 101, None), ("ok.vet", 2, Some(("PATH", ""))), ("ok.vet", 0, Some(("VET_CFLAGS", &debug)))] {
        let mut c = vet_command(&dir, &["run", file]);
        c.env("TMPDIR", &tmp);
        if let Some((name, value)) = change {
            c.env(name, value);
        }
        assert_eq!(c.output().expect("vet runs").status.code(), Some(code), "{file} {change:?}");
        let left: Vec<_> = std::fs::read_dir(&tmp).expect("readable").collect();
        assert!(left.is_empty(), "{file} {change:?} left {left:?}");
    }
}
