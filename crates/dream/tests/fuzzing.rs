#![cfg(target_os = "linux")]

use std::path::{Path, PathBuf};
use std::process::Command;

fn place(name: &str, program: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("fuzzing-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fuzz").join(program), dir.join(program)).unwrap();
    dir
}

fn ran(dir: &Path, args: &[&str]) -> (String, bool) {
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(dir).env_remove("DREAM_DIAGNOSTICS").output().unwrap();
    (String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned(), o.status.success())
}

fn saved(dir: &Path) -> Vec<PathBuf> {
    let mut all = vec![];
    let mut open = vec![dir.join(".dream/fuzz")];
    while let Some(d) = open.pop() {
        for e in std::fs::read_dir(d).into_iter().flatten().flatten() {
            if e.path().is_dir() { open.push(e.path()) } else { all.push(e.path()) }
        }
    }
    all
}

#[test]
fn wrong_programs_are_found_out_and_the_case_is_made_small() {
    let dir = place("found", "found.dream");
    let (said, passed) = ran(&dir, &["test", "--fuzz=20", "found.dream"]);
    assert!(!passed && said.contains("0 passed, 5 failed"), "{said}");
    for wanted in ["@case(b\"DREAMBOX\\xef\\xbe\\xad\\xde\\xcb\\xd5\")", "@case([Op.Push(0), Op.Push(0), Op.Push(0), Op.Push(0), Op.Push(0)])", "@case(\"magic\", 77123)", "@case(1001, 1008)", "integer overflow at found.dream:50:12"] {
        assert!(said.contains(wanted), "{wanted}\n{said}");
    }
    let (again, passed) = ran(&dir, &["test", "found.dream"]);
    assert!(!passed && again.contains("0 passed, 5 failed") && again.contains("@case(\"magic\", 77123)"), "{again}");
    let failing: Vec<_> = saved(&dir).into_iter().filter(|f| f.file_name().unwrap().to_string_lossy().starts_with("failed-")).collect();
    assert!(failing.len() >= 5, "{failing:?}");
    for f in failing {
        let (said, passed) = ran(&dir, &["test", &format!("--replay={}", f.strip_prefix(&dir).unwrap().display()), "found.dream"]);
        assert!(!passed && said.contains("4 passed, 1 failed"), "{said}");
    }
}

#[test]
fn a_right_program_passes_and_keeps_what_reaches_new_code() {
    let dir = place("fine", "fine.dream");
    let (said, passed) = ran(&dir, &["test", "--fuzz=1", "fine.dream"]);
    assert!(passed && said.contains("2 passed, 0 failed"), "{said}");
    assert!(saved(&dir).len() > 10);
    let (said, passed) = ran(&dir, &["test", "fine.dream"]);
    assert!(passed && said.contains("3 passed, 0 failed"), "{said}");
}

#[test]
fn what_was_found_is_told_as_json() {
    let dir = place("json", "found.dream");
    let (said, passed) = ran(&dir, &["test", "--fuzz=20", "--json", "found.dream", "steps"]);
    assert!(!passed && said.lines().count() == 3 && said.lines().all(|l| l.starts_with('{') && l.ends_with('}')), "{said}");
    assert!(said.contains(r#"{"fails":"a list of steps","case":"@case([Op.Push(0), Op.Push(0), Op.Push(0), Op.Push(0), Op.Push(0)])","replay":".dream/fuzz/found/a_list_of_steps/failed-"#), "{said}");
    assert!(said.contains(r#"{"test":"a list of steps","passed":false,"output":""#), "{said}");
}

#[test]
fn mistakes_in_tests_with_parameters_are_explained() {
    let dir = place("mistakes", "fine.dream");
    for (text, wanted) in [
        ("@case(1)\ntest \"a\" {\n    expect true\n}\n", "`@case` gives values to the parameters of a test"),
        ("struct S { x: i32 }\n\ntest \"a\"(s: S) {\n    expect s.x == s.x\n}\n", "`S` does not implement `Sample`"),
        ("test \"a\"(x: i32) {\n    expect y == x\n}\n", "there is no `y` in scope"),
        ("@case(1, 2)\ntest \"a\"(x: i32) {\n    expect x == x\n}\n", "argument"),
        ("test \"a\"(x: u64)\n    requires x == 77\n{\n    expect x == 77\n}\n", "random cases meet the `requires` of the test"),
        ("@case(3)\ntest \"a\"(x: u64) {\n    expect x != 3\n}\n", "this is `@case` number 1 of the test"),
    ] {
        std::fs::write(dir.join("wrong.dream"), text).unwrap();
        let (said, passed) = ran(&dir, &["test", "wrong.dream"]);
        assert!(!passed && said.contains(wanted), "{text}\n{said}");
    }
}

#[test]
fn a_run_of_a_simulated_world_that_a_signal_ends_says_so() {
    let dir = place("ended", "fine.dream");
    for (signal, wanted) in [(14, "seed 0 took longer than 30 seconds"), (9, "seed 0 was ended by signal 9")] {
        let text = format!("@trusted\n\nuse std.sim\nuse std.sys\n\ntest \"a\" {{\n    sim.each_seed(1, |_| {{ sys.linux(62, sys.linux(39, 0, 0, 0, 0, 0, 0) as usize, {signal}, 0, 0, 0, 0) }})\n}}\n");
        std::fs::write(dir.join("ended.dream"), text).unwrap();
        let (said, passed) = ran(&dir, &["test", "ended.dream"]);
        assert!(!passed && said.contains(wanted) && said.contains("seed 0 of 1 fails"), "{said}");
    }
}
