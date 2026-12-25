#![cfg(any(target_os = "linux", target_os = "freebsd", target_os = "macos"))]

use std::io::Read;
use std::process::{Command, Stdio};

const DREAM: &str = env!("CARGO_BIN_EXE_dream");
const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/run/closures_inside_closures.dream");

fn command() -> Command {
    let mut c = Command::new(DREAM);
    c.args(["build", "--emit", "ir", PROGRAM]).stdin(Stdio::null()).stderr(Stdio::piped());
    c
}

#[test]
fn a_reader_that_leaves_early_is_no_error() {
    let mut child = command().stdout(Stdio::piped()).spawn().unwrap();
    let mut first = [0; 1];
    child.stdout.take().unwrap().read_exact(&mut first).unwrap();
    let done = child.wait_with_output().unwrap();
    assert_eq!((done.status.code(), String::from_utf8_lossy(&done.stderr).contains("error")), (Some(0), false));
}

#[test]
#[cfg(not(target_os = "macos"))]
fn an_output_that_is_full_is_said() {
    let full = std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    let done = command().stdout(full).output().unwrap();
    assert_eq!(done.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&done.stderr).contains("error: the output cannot be written: No space left on device"), "{}", String::from_utf8_lossy(&done.stderr));
}

#[test]
fn a_task_runs_only_on_its_own_handler() {
    let program = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/stops/tasks_of_another_handler.dream");
    for mode in ["--debug", "--release"] {
        let done = Command::new(DREAM).args(["run", mode, program]).stdin(Stdio::null()).output().unwrap();
        let said = String::from_utf8_lossy(&done.stderr);
        assert!(said.contains("panic: a scheduler gave a task that belongs to another `Io` handler") && done.stdout.is_empty(), "{mode}: {said}");
    }
}

#[test]
fn lines_of_an_input_that_is_no_text_end_with_a_word_and_not_as_if_that_was_all() {
    let program = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/stops/lines_of_an_input_that_is_no_text.dream");
    let input = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("no-text");
    std::fs::write(&input, b"first\nsecond\xff\nthird\n").unwrap();
    let done = Command::new(DREAM).args(["run", program]).stdin(std::fs::File::open(&input).unwrap()).output().unwrap();
    let said = String::from_utf8_lossy(&done.stderr);
    assert!(said.contains("panic: the input cannot be read as lines: not valid UTF-8 text") && !done.status.success() && done.stdout == b"first\n", "{said}");
}
