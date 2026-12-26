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

#[test]
fn a_constant_that_fails_is_told_at_each_use_whichever_thread_needs_it_first() {
    const USES: usize = 8;
    let functions: String = (0..USES).map(|i| format!("fn use_{i}(x: u8) -> u8 {{ TABLE[x as usize % 40] +% {i} }}\n")).collect();
    let calls: String = (0..USES).map(|i| format!("    total +%= use_{i}(total)\n")).collect();
    let table = "fn filled() -> [u8; 40] {\n    var out = [0u8; 40]\n    for i in 0..40usize { out[i] = (i as u8 + 200) * 2 }\n    out\n}\nconst TABLE: [u8; 40] = comptime filled()\n";
    let directory = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("constant-that-fails");
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("main.dream"), format!("{table}{functions}fn main()\n    needs Out\n{{\n    var total = 0u8\n{calls}    Out.println(\"{{total}}\")\n}}\n")).unwrap();
    let lines_of = |how: &[&str]| {
        let done = Command::new(DREAM).args(how).args(["--json", "--no-cache", "main.dream"]).current_dir(&directory).stdin(Stdio::null()).output().unwrap();
        let said = String::from_utf8(done.stderr).unwrap();
        said.lines().filter(|l| l.contains("\"code\":\"E0903\"")).map(|l| l.split("\"line\":").nth(1).unwrap().split(',').next().unwrap().parse::<usize>().unwrap()).collect::<Vec<_>>()
    };
    let place = table.lines().count();
    let uses: Vec<usize> = (place + 1..=place + USES).collect();
    let builds: [&[&str]; 2] = [&["build", "--debug", "-o", "program"], &["build", "--release", "-o", "program"]];
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                for _ in 0..10 {
                    builds.iter().for_each(|how| assert_eq!(lines_of(how), uses, "{how:?}"));
                    assert_eq!(lines_of(&["check"]), [place]);
                }
            });
        }
    });
}
