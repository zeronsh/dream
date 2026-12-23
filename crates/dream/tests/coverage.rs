#![cfg(unix)]

use std::path::Path;
use std::process::Command;

fn coverage(file: &str, more: &[&str]) -> (String, Option<i32>) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["test", "--coverage"]).args(more).arg(file).current_dir(root).env_remove("DREAM_DIAGNOSTICS").output().unwrap();
    (String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned(), o.status.code())
}

fn has_all(said: &str, wanted: &[&str]) {
    let lines: Vec<String> = said.lines().map(|l| l.split_whitespace().collect::<Vec<_>>().join(" ")).collect();
    for w in wanted {
        assert!(lines.iter().any(|l| l == w), "{w}\n{said}");
    }
}

#[test]
fn what_no_test_reaches_is_told() {
    let (said, code) = coverage("tests/coverage/parts.dream", &[]);
    assert_eq!(code, Some(0), "{said}");
    has_all(
        &said,
        &[
            "6 the case `Flat { a, b }` never comes",
            "7 this line never runs",
            "14-17 `old` is never called",
            "20 `near` is never true",
            "20 `at == 3` is never asked",
            "31 `all[i] < 10` is never false",
            "tests/coverage/parts.dream 16/24 66% 12/22 54% 3 5 4 0",
            "55 `n == 7` is never true",
            "3 passed, 0 failed",
        ],
    );
}

#[test]
fn a_failure_is_still_a_failure() {
    let (said, code) = coverage("tests/coverage/memory.dream", &[]);
    assert_eq!(code, Some(1), "{said}");
    has_all(&said, &["10 `third` is never called", "tests/coverage/memory.dream 3/4 75% - 5 1 2 0", "1 passed, 1 failed"]);
}

#[test]
fn coverage_is_told_as_json() {
    let (said, _) = coverage("tests/coverage/parts.dream", &["--json"]);
    let of_file = said.lines().find(|l| l.starts_with("{\"file\":")).unwrap_or_else(|| panic!("{said}"));
    assert!(of_file.contains("\"conditions\":{\"proven\":3,\"tested\":5,\"untested\":4,\"assumed\":0}"), "{said}");
    assert!(of_file.contains("{\"line\":14,\"column\":4,\"end_line\":17,\"kind\":\"function\",\"message\":\"`old` is never called\"}"), "{said}");
    assert!(said.lines().last().unwrap().starts_with("{\"total\":{\"lines\":{\"done\":16,\"all\":24}"), "{said}");
}

#[test]
fn modules_of_std_and_threads_and_conditions_of_memory_are_covered() {
    let (said, code) = coverage("std/cells.dream", &[]);
    assert_eq!(code, Some(0), "{said}");
    assert!(said.contains("only assumed: `mine(") && said.contains("std/cells.dream"), "{said}");
}

#[test]
fn many_can_measure_the_same_file_at_once() {
    let twice = || {
        for _ in 0..2 {
            let (said, code) = coverage("tests/coverage/parts.dream", &[]);
            assert_eq!(code, Some(0), "{said}");
        }
    };
    std::thread::scope(|s| {
        let all: Vec<_> = (0..8).map(|_| s.spawn(twice)).collect();
        all.into_iter().for_each(|t| t.join().unwrap());
    });
}
