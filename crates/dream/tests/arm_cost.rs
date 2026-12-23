#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

#[path = "common/skipped.rs"]
mod skipped;

use dream_base::par::par_map;
use std::collections::HashMap;
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::{Command, Stdio};

const EMULATOR: &str = "qemu-aarch64";

const BUDGETS: [(&str, &str, u64); 20] = [
    ("binary_trees", "10", 5_304_000),
    ("crc32", "200000", 888_000),
    ("dijkstra", "1000", 1_776_000),
    ("fannkuch", "7", 855_000),
    ("hash_map", "3000", 1_202_000),
    ("json", "100", 3_285_000),
    ("log_analyzer", "2000", 1_593_000),
    ("lru", "5000", 923_000),
    ("mandelbrot", "40", 960_000),
    ("matmul", "40", 156_000),
    ("nbody", "2000", 498_000),
    ("nqueens", "8", 69_000),
    ("regexes", "20000", 1_323_000),
    ("sha256", "100000", 3_580_000),
    ("sieve", "100000", 1_368_000),
    ("sort_ints", "3000", 609_000),
    ("sort_strings", "1000", 389_000),
    ("spectral_norm", "40", 550_000),
    ("string_building", "300", 3_239_000),
    ("word_count", "20000", 2_557_000),
];

fn number(text: &str) -> Option<u64> {
    u64::from_str_radix(text.trim_start_matches("0x"), 16).ok()
}

fn instructions(program: &Path, size: &str) -> u64 {
    let mut run = Command::new(EMULATOR);
    run.args(["-cpu", "cortex-a76", "-d", "nochain,exec,in_asm"]).arg(program).arg(size).stdout(Stdio::null()).stderr(Stdio::piped());
    let mut child = run.spawn().unwrap();
    let (mut lengths, mut block, mut total) = (HashMap::<u64, u64>::new(), 0, 0);
    for line in BufReader::new(child.stderr.take().unwrap()).split(b'\n') {
        let line = line.unwrap();
        let line = String::from_utf8_lossy(&line);
        if line.starts_with("IN:") {
            block = 0;
        } else if line.starts_with("0x") {
            let (at, shown) = line.split_once(':').unwrap();
            if block == 0 {
                block = number(at).unwrap();
                lengths.insert(block, 0);
            }
            *lengths.get_mut(&block).unwrap() += !shown.trim().is_empty() as u64;
        } else if let Some(code) = line.strip_prefix("OBJD-T: ") {
            *lengths.get_mut(&block).unwrap() += code.trim().len() as u64 / 8;
        } else if line.starts_with("Trace") {
            let at = line.split('/').nth(1).and_then(number).unwrap();
            total += lengths[&at];
        }
    }
    let status = child.wait().unwrap();
    assert!(status.success(), "{} {size}: {status}", program.display());
    total
}

fn build(name: &str) -> std::path::PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("arm-cost");
    std::fs::create_dir_all(&dir).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../bench/programs/{name}.dream"));
    let program = dir.join(name);
    let args = ["build", "--release", "--no-cache", "--target=aarch64-linux", "--cpu=cortex-a76", "-o"];
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).arg(&program).arg(source).output().unwrap();
    assert!(built.status.success(), "{name} does not compile\n{}", String::from_utf8_lossy(&built.stderr));
    program
}

#[test]
fn programs_for_arm_execute_no_more_instructions_than_allowed() {
    if Command::new(EMULATOR).arg("--version").output().is_err() {
        return skipped::skipped("the instructions of programs for ARM", "this system runs no programs for ARM (the package qemu-user does)");
    }
    let rows = par_map(BUDGETS.len(), 1, |i| {
        let (name, size, allowed) = BUDGETS[i];
        let executed = instructions(&build(name), size);
        (format!("{name:<16} {size:>8} {executed:>12} {allowed:>12}"), executed > allowed)
    });
    let table: Vec<&str> = rows.iter().map(|r| r.0.as_str()).collect();
    let table = format!("{:<16} {:>8} {:>12} {:>12}\n{}", "instructions", "size", "executed", "allowed", table.join("\n"));
    println!("{table}");
    let over = "a program for ARM executes more than its budget allows; find the pass that did it, or raise the number in crates/dream/tests/arm_cost.rs if the work is worth it";
    assert!(rows.iter().all(|r| !r.1), "{over}\n{table}");
}
