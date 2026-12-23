#![cfg(target_os = "linux")]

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
fn an_output_that_is_full_is_said() {
    let full = std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    let done = command().stdout(full).output().unwrap();
    assert_eq!(done.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&done.stderr).contains("error: the output cannot be written: No space left on device"), "{}", String::from_utf8_lossy(&done.stderr));
}
