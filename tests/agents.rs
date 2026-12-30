// Quick tests that the Vet files of the agent benchmark in `agents/` still work with the
// language. The benchmark has its own Python tests (`python3 -m unittest` in `agents`), but
// they need 65 s and a Mac, so nobody ran them, and a change of the language broke them
// without a sign (issue 89). Here the part that a change of the language can break runs
// in a few seconds, without Clang and without a model.
//
// - Each solution in `agents/solutions` compiles and prints what `agents/tasks/NN/expected.txt`
//   says. The interpreter runs it, as `vet run` would, without the contracts of private
//   functions.
// - Each solution in `agents/functions` and `agents/fixtures` passes `vet check` with its
//   generated inputs. The Vet group of the benchmark reads that report.
// - The Vet driver that `agents/grade.py` writes around each of these solutions, and the stub
//   of the signatures, compile. A new built-in function can take the name of a helper in the
//   driver, and then each session of the Vet group would fail for a reason that no model can
//   see. Python writes the driver, so this part needs `python3`; without it the test says
//   so and passes. The Python and Rust drivers are only compiled by `agents/test_bugs.py`.
//
// Depends on: the `vet` binary, `python3`, `agents/grade.py`, `tests/common/mod.rs`.
// Related: `agents/test_run.py` and `agents/test_bugs.py` run the whole harness with a fake
// model and need a Mac and `rustc`.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

use common::{expected, folder, for_all, index_of, program, strip, text, vet};
use vet::lexer::Source;
use vet::stack::on_big_stack;

fn agents() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("agents")
}

/// The folders of the tasks with a function benchmark: `agents/functions/*` and `agents/fixtures/*`.
fn task_folders() -> Vec<PathBuf> {
    let mut folders = vec![];
    for group in ["functions", "fixtures"] {
        for entry in std::fs::read_dir(agents().join(group)).expect("the folder exists") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                folders.push(path);
            }
        }
    }
    folders.sort();
    assert!(folders.len() >= 4, "found only {folders:?}");
    folders
}

#[test]
fn solutions_print_the_expected_output() {
    let numbers: Vec<u32> = (1..=20).collect();
    for_all(&numbers, |n| {
        let name = format!("{n:02}");
        let file = agents().join("solutions").join(format!("{name}.vet"));
        let code = std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("{file:?}: {e}"));
        let want = std::fs::read_to_string(agents().join("tasks").join(&name).join("expected.txt")).expect("expected.txt");
        let src = Source::new("main.vet", &code);
        // The same program as `vet run` builds: no contracts on private functions.
        let got = on_big_stack(|| {
            let p = strip(&program(&src));
            expected(&p, &src, index_of(&p, "main"), vec![], 50_000_000)
        })
        .expect("a thread");
        let got = got.unwrap_or_else(|| panic!("solution {name} does not finish"));
        // A bug report of the interpreter is in the second part, and the exit code is not 0.
        assert_eq!((got.1.as_str(), got.2), ("", 0), "solution {name} stops");
        assert_eq!(got.0.trim_end(), want.trim_end(), "solution {name} prints another result");
    });
}

#[test]
fn solutions_of_the_function_tasks_pass_vet_check() {
    let folders = task_folders();
    for_all(&folders, |folder_| {
        let dir = folder(&format!("check-{}", folder_.file_name().expect("a name").to_string_lossy()));
        std::fs::copy(folder_.join("solution.vet"), dir.join("main.vet")).expect("copy");
        let out = vet(&dir, &["check", "main.vet"]);
        assert!(out.status.success(), "{folder_:?} does not pass `vet check`:\n{}", text(&out.stdout));
    });
}

/// Writes the Vet driver and the stub of each task, in the form that the benchmark builds them.
/// `agents/grade.py` is the only place that knows this form, so Python writes the files.
const WRITE_DRIVERS: &str = r#"
import sys
from pathlib import Path
agents, out = Path(sys.argv[1]), Path(sys.argv[2])
sys.path.insert(0, str(agents))
import grade
mark = "k0123456789ab"
for group in ("functions", "fixtures"):
    for folder in sorted((agents / group).iterdir()):
        if not folder.is_dir():
            continue
        task = grade.Task(folder)
        solution = (folder / "solution.vet").read_text()
        driver = grade.without_main(grade.with_pub(solution, task), mark) + "\n" + grade.vet_driver(task, mark, 0)
        (out / f"driver-{task.name}.vet").write_text(driver)
        (out / f"stub-{task.name}.vet").write_text(grade.stub("vet", task))
        # The Python driver and solution have no compiler step, so a syntax error is the fault to find.
        compile((folder / "solution.py").read_text(), "solution.py", "exec")
compile(grade.PYTHON_DRIVER, "driver.py", "exec")
"#;

#[test]
fn drivers_and_stubs_compile() {
    if Command::new("python3").arg("--version").output().is_err() {
        eprintln!("skipped: `python3` is not installed, so the drivers of agents/grade.py cannot be written");
        return;
    }
    let dir = folder("drivers");
    let made = Command::new("python3")
        .args(["-I", "-c", WRITE_DRIVERS])
        .arg(agents())
        .arg(&dir)
        .output()
        .expect("python3 starts");
    assert!(made.status.success(), "agents/grade.py failed:\n{}", String::from_utf8_lossy(&made.stderr));
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir).expect("folder").map(|e| e.expect("entry").path()).filter(|p| p.extension().is_some_and(|e| e == "vet")).collect();
    files.sort();
    assert!(files.len() >= 8, "found only {files:?}");
    for_all(&files, |file| {
        // Each file in a folder of its own, so the checks do not share a cache.
        let name = file.file_stem().expect("a name").to_string_lossy().to_string();
        let own = folder(&format!("driver-{name}"));
        std::fs::copy(file, own.join("main.vet")).expect("copy");
        // The driver has no examples and no contracts of its own. Its inputs are the cases.
        let out = vet(&own, &["check", "--examples-only", "main.vet"]);
        assert!(out.status.success(), "{name} does not compile:\n{}", text(&out.stdout));
    });
}
