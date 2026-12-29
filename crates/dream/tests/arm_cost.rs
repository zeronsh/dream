#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

#[path = "common/emulated.rs"]
mod emulated;
#[path = "common/skipped.rs"]
mod skipped;

use dream_base::par::par_map;
use emulated::instructions;
use std::path::Path;
use std::process::Command;

const BUDGETS: [(&str, &str, u64); 21] = [
    ("../../crates/dream/tests/data/arrays_of_floats", "2000", 104_000),
    ("binary_trees", "10", 4_300_000),
    ("crc32", "200000", 879_000),
    ("dijkstra", "1000", 1_657_000),
    ("fannkuch", "7", 818_000),
    ("hash_map", "3000", 875_000),
    ("json", "100", 3_101_000),
    ("log_analyzer", "2000", 1_428_000),
    ("lru", "5000", 626_000),
    ("mandelbrot", "40", 951_000),
    ("matmul", "40", 118_000),
    ("nbody", "2000", 471_000),
    ("nqueens", "8", 64_000),
    ("regexes", "20000", 1_257_000),
    ("sha256", "100000", 3_290_000),
    ("sieve", "100000", 1_355_000),
    ("sort_ints", "3000", 557_000),
    ("sort_strings", "1000", 350_000),
    ("spectral_norm", "40", 533_000),
    ("string_building", "300", 2_979_000),
    ("word_count", "20000", 2_262_000),
];

fn build(name: &str) -> std::path::PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("arm-cost");
    std::fs::create_dir_all(&dir).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../bench/programs/{name}.dream"));
    let program = dir.join(source.file_stem().unwrap());
    let args = ["build", "--release", "--no-cache", "--target=aarch64-linux", "--cpu=cortex-a76", "-o"];
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).arg(&program).arg(source).output().unwrap();
    assert!(built.status.success(), "{name} does not compile\n{}", String::from_utf8_lossy(&built.stderr));
    program
}

#[test]
fn programs_for_arm_execute_no_more_instructions_than_allowed() {
    if !emulated::is_there(emulated::ARM) {
        return skipped::skipped("the instructions of programs for ARM", "this system runs no programs for ARM (the package qemu-user does)");
    }
    let rows = par_map(BUDGETS.len(), 1, |i| {
        let (name, size, allowed) = BUDGETS[i];
        let executed = instructions(emulated::ARM, "cortex-a76", &build(name), &[size]);
        (format!("{name:<16} {size:>8} {executed:>12} {allowed:>12}"), executed > allowed)
    });
    let table: Vec<&str> = rows.iter().map(|r| r.0.as_str()).collect();
    let table = format!("{:<16} {:>8} {:>12} {:>12}\n{}", "instructions", "size", "executed", "allowed", table.join("\n"));
    println!("{table}");
    let over = "a program for ARM executes more than its budget allows; find the pass that did it, or raise the number in crates/dream/tests/arm_cost.rs if the work is worth it";
    assert!(rows.iter().all(|r| !r.1), "{over}\n{table}");
}
