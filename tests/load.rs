// Tests for `src/load.rs`, which starts a quick program in memory: each form of code and data that
// it accepts, one at a time, and the forms that it must leave to the linker.
//
// Most parts here are assembly, because then the test and not Clang chooses the form. Each
// program returns 0 or the number of the check that failed. `tests/quick.rs` has the
// tests of whole Vet programs.

#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

use std::ffi::{c_char, c_int};
use std::io::Write;
use std::process::{Command, Stdio};

use vet::load::load;

/// The finished part. `language` is `c` or `assembler`.
fn part(language: &str, more: &[&str], text: &str) -> Vec<u8> {
    let mut clang = Command::new("/usr/bin/clang");
    // An assembler has no use for these.
    if language == "c" {
        clang.args(["-O0", "-fno-common"]);
    }
    clang.args(["-Wall", "-Werror"]).args(more).args(["-x", language, "-c", "-", "-o", "-"]);
    let mut child = clang.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("Clang starts");
    child.stdin.take().expect("a pipe").write_all(text.as_bytes()).expect("Clang reads");
    let out = child.wait_with_output().expect("it ends");
    assert!(out.status.success(), "{text}");
    out.stdout
}

fn c(text: &str) -> Vec<u8> {
    part("c", &[], text)
}

fn assembly(text: &str) -> Vec<u8> {
    part("assembler", &[], &format!("{text}\n.subsections_via_symbols\n"))
}

/// The result of `main`, or `None` if the linker must do it.
fn run(parts: Vec<Vec<u8>>) -> Option<c_int> {
    let main = load(Vec::leak(parts))?;
    // SAFETY: each `main` here has this type or ignores the arguments.
    let main: extern "C" fn(c_int, *const *const c_char) -> c_int = unsafe { std::mem::transmute(main) };
    Some(main(0, std::ptr::null()))
}

const NOTHING: &str = "int main(void) { return 0; }";

#[test]
fn calls_and_variables_of_other_parts() {
    let first = c("extern int number; extern const char *names[]; int next(int); int (*pointer(void))(int);\n\
        unsigned long strlen(const char *); int strcmp(const char *, const char *);\n\
        int main(void) {\n  if (next(4) != 5) return 1;\n  if (number != 7) return 2;\n  number = 8;\n  if (next(0) != 8) return 3;\n\
        if (pointer() != next) return 4;\n  if (strcmp(names[1], \"two\") != 0) return 5;\n  unsigned long (*far)(const char *) = strlen;\n  return far(names[2]) == 5 && strlen(\"\") == 0 ? 0 : 6;\n}\n");
    let second = c("int number = 7; int next(int n) { return n == 0 ? number : n + 1; }\nint (*pointer(void))(int) { return next; }\nconst char *names[] = {\"one\", \"two\", \"three\"};\n");
    assert_eq!(run(vec![first.clone(), second.clone()]), Some(0));
    assert_eq!(run(vec![second, first]), Some(0));
}

/// A load counts its offset in units of its size, and an `add` in bytes.
#[test]
fn each_size_of_a_load_and_a_store() {
    for (size, load, store, register, data) in
        [(1, "ldrb", "strb", "w0", ".byte"), (2, "ldrh", "strh", "w0", ".short"), (4, "ldr", "str", "w0", ".long"), (8, "ldr", "str", "x0", ".quad")]
    {
        // Not at the start of a page, so that the offset is not 0. The other values are wrong.
        let code = format!(
            ".text\n.globl _get, _set, _place\n.p2align 2\n\
             _get:\n  adrp x8, value@PAGE\n  {load} {register}, [x8, value@PAGEOFF]\n  ret\n\
             _set:\n  adrp x8, value@PAGE\n  {store} {register}, [x8, value@PAGEOFF]\n  ret\n\
             _place:\n  adrp x0, value@PAGE\n  add x0, x0, value@PAGEOFF\n  ret\n\
             .data\n.p2align 3\n  .space 1000, 9\nvalue:\n  {data} 77\n  .space 8, 9\n"
        );
        let main = c(&format!(
            "long get(void); void set(long); unsigned char *place(void);\nint main(void) {{\n  if (get() != 77) return 1;\n  set(99);\n  if (get() != 99) return 2;\n  unsigned char *p = place();\n  return p[0] == 99 && p[-1] == 9 && p[{size}] == 9 ? 0 : 3;\n}}\n"
        ));
        assert_eq!(run(vec![main, assembly(&code)]), Some(0), "{size} bytes");
    }
}

/// `-O2` as for the runtime, which has all of these.
#[test]
fn numbers_in_addresses_zeros_and_constants() {
    let text = "static long table[2000]; static const long fixed[] = {1, 2, 3, 4, 5, 6, 7, 8};\n\
        static __attribute__((noinline)) long *at(void) { return &table[1500]; }\n\
        static __attribute__((noinline)) const long *in(int n) { return &fixed[n]; }\n\
        int main(void) {\n  for (int i = 0; i < 2000; i++) if (table[i] != 0) return 1;\n  table[1500] = 5;\n  if (*at() != 5 || at() - table != 1500) return 2;\n  return *in(6) == 7 ? 0 : 3;\n}\n";
    assert_eq!(run(vec![part("c", &["-O2"], text)]), Some(0));
    let number = ".text\n.globl _main\n.p2align 2\n_main:\n  adrp x8, value@PAGE+4096\n  add x8, x8, value@PAGEOFF+4096\n  ldr w9, [x8]\n  sub w0, w9, #42\n  ret\n.data\n.p2align 3\nvalue:\n  .space 4096, 9\n  .long 42\n";
    assert_eq!(run(vec![assembly(number)]), Some(0));
    let sixteen = ".text\n.globl _main\n.p2align 2\n_main:\n  adrp x8, value@PAGE\n  add x8, x8, value@PAGEOFF\n  ldr x9, [x8, #8]\n  and x10, x8, #15\n  add x9, x9, x10\n  sub w0, w9, #42\n  ret\n.section __TEXT,__literal16,16byte_literals\n.p2align 4\nvalue:\n  .quad 1, 42\n";
    assert_eq!(run(vec![assembly(sixteen)]), Some(0));
}

/// The runtime asks for the name of a function for R006. The system does not know this code.
#[test]
fn names_of_functions() {
    let text = "typedef struct { const char *file; void *base; const char *name; void *start; } info;\n\
        int dladdr(const void *, info *); int strcmp(const char *, const char *); unsigned long strlen(const char *);\n\
        static int inner(int n) { return n + 1; }\nint outer(int n) { return inner(n) + 1; }\n\
        int main(void) {\n  info i;\n  if (!dladdr((char *)inner + 8, &i) || strcmp(i.name, \"inner\") != 0 || i.start != (void *)inner) return 1;\n\
        if (!dladdr((void *)outer, &i) || strcmp(i.name, \"outer\") != 0) return 2;\n  return dladdr((void *)strlen, &i) || dladdr(0, &i) ? 3 : outer(-2);\n}\n";
    assert_eq!(run(vec![c(text)]), Some(0));
}

#[test]
fn everything_else_is_for_the_linker() {
    let data = |text: &str| assembly(&format!(".data\n.p2align 3\n.globl _x\n_x:\n  .quad 1, 2\n{text}\n"));
    let code = |text: &str| assembly(&format!(".text\n.p2align 2\n{text}\n  ret\n.data\n.p2align 4\nvalue:\n  .quad 1, 2\n"));
    // Without the strange part, and with a form next to it that is right.
    assert_eq!(run(vec![c(NOTHING), data("  .quad _x")]), Some(0));
    for (name, other) in [
        ("a function before main", c("static __attribute__((constructor)) void early(void) {}\n")),
        ("a variable of a thread", c("_Thread_local int n = 3; int *f(void) { return &n; }\n")),
        ("a symbol that nobody has", c("int nobody_has_this(void); int f(void) { return nobody_has_this(); }\n")),
        ("two with one name", c("int main(void) { return 1; }\n")),
        ("a variable that parts share", part("c", &["-fcommon"], "int shared;\n")),
        ("tables for a debugger", part("c", &["-g"], "int f(void) { return 1; }\n")),
        ("a pointer into something", data("  .quad _x + 8")),
        ("the distance of two places", data("  .quad _main - _x")),
        ("half a pointer", data("  .long _x@GOT - .")),
        ("a number below an address", code("  adrp x8, value@PAGE-8\n  add x8, x8, value@PAGEOFF-8")),
        ("16 bytes at once", code("  adrp x8, value@PAGE\n  ldr q0, [x8, value@PAGEOFF]")),
        ("a large alignment", assembly(".data\n.p2align 5\n  .quad 1\n")),
        ("a section with another name", assembly(".section __OTHER,__data\n  .quad 1\n")),
        ("another processor", part("c", &["-arch", "x86_64"], "int f(void) { return 1; }\n")),
        ("no part", b"something else, and long enough for a head".to_vec()),
        ("nothing", vec![]),
    ] {
        assert_eq!(run(vec![c(NOTHING), other]), None, "{name}");
    }
    assert_eq!(run(vec![c("int f(void) { return 1; }\n")]), None, "no main");
}

/// The cache finds damage before this. But a part that ends too early must not stop `vet`.
#[test]
fn a_part_that_is_cut() {
    let whole = c("static int n = 3; const char *name = \"x\"; int main(void) { return n - 3; }\n");
    assert_eq!(run(vec![whole.clone()]), Some(0));
    for size in (0..whole.len() - 40).step_by(7) {
        assert_eq!(run(vec![whole[..size].to_vec()]), None, "{size} of {} bytes", whole.len());
    }
}
