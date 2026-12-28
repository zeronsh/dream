#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

#[path = "common/emulated.rs"]
mod emulated;
#[path = "common/instructions.rs"]
mod instructions;
#[path = "common/skipped.rs"]
mod skipped;

use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::Command;

const SIZE: &str = "8192";
const NEWEST: [&str; 5] = ["avx512vbmi", "avx512_vbmi2", "avx512ifma", "vaes", "vpclmulqdq"];
const NO_LIMIT: u64 = u64::MAX;

struct Row {
    name: &'static str,
    on_arm: u64,
    with_avx2: u64,
    on_the_newest: u64,
}

const fn row(name: &'static str, on_arm: u64, with_avx2: u64, on_the_newest: u64) -> Row {
    Row { name, on_arm, with_avx2, on_the_newest }
}

const ROWS: [Row; 37] = [
    row("crc32", 3_640, 3_510, 1_110),
    row("crc32_small", 12_100, 14_800, 14_800),
    row("crc32c", 3_650, 3_520, 1_130),
    row("adler32", 6_580, 7_200, 7_200),
    row("sha256", 17_100, 21_400, 21_400),
    row("sha512", 44_700, 279_000, 279_000),
    row("hash", 7_230, 3_800, 3_800),
    row("to_hex", 7_500, 8_130, 8_130),
    row("from_hex", 20_500, 24_900, 24_900),
    row("to_base64", 6_970, 15_700, 15_700),
    row("from_base64", 14_600, 16_900, 16_900),
    row("aes_gcm", 29_900, 23_900, 6_100),
    row("aes_gcm_open", 30_800, 25_400, 6_660),
    row("aes_ctr", 21_000, 15_800, 8_020),
    row("aes_key", 1_360, 1_430, 1_410),
    row("chacha20", 92_100, 67_700, 22_100),
    row("utf8_ascii", 2_510, 1_830, 1_830),
    row("utf8_mixed", 14_200, 8_530, 8_530),
    row("chars", 2_250, 1_730, 1_730),
    row("find_byte", 2_810, 1_810, 1_810),
    row("count_byte", 2_120, 1_280, 1_280),
    row("find_text", 5_300, 2_840, 2_840),
    row("count_text", 57_800, 43_700, 43_700),
    row("lines", 10_400, 8_320, 8_320),
    row("words", 49_200, 51_800, 51_800),
    row("to_upper", 5_510, 3_760, 3_760),
    row("json", 206_000, 202_000, 200_000),
    row("gunzip", 87_600, 99_500, 97_100),
    row("sort_u64", 66_100, 57_600, 57_600),
    row("sum_u32", 667, 396, 396),
    row("max_f64", 4_380, 3_490, 3_490),
    row("matrix", 626_000, 223_000, 223_000),
    row("limbs_32", 11_300, 8_440, 7_800),
    row("rsa_verify", 387_000, 240_000, 86_200),
    row("p256_sign", 257_000, 283_000, 283_000),
    row("x25519", 504_000, 626_000, 626_000),
    row("ed25519_sign", 520_000, 653_000, 653_000),
];

fn build(target: &str, name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("hardware");
    std::fs::create_dir_all(&dir).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../bench/hardware/hardware.dream");
    let program = dir.join(name);
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--release", "--no-cache", "--target", target, "-o"]).arg(&program).arg(source).output().unwrap();
    assert!(built.status.success(), "{target}\n{}", String::from_utf8_lossy(&built.stderr));
    program
}

fn of_one_round(count: impl Fn(&[&str]) -> u64, name: &str) -> u64 {
    (count(&[name, "3", SIZE]) - count(&[name, "1", SIZE])) / 2
}

fn judge(what: &str, threads: bool, limit: impl Fn(&Row) -> u64 + Sync, count: impl Fn(&[&str]) -> u64 + Sync) {
    let rows: Vec<&Row> = ROWS.iter().filter(|r| limit(r) != NO_LIMIT).collect();
    let one = |i: usize| of_one_round(&count, rows[i].name);
    let counts = if threads { par_map(rows.len(), 1, one) } else { (0..rows.len()).map(one).collect() };
    let mut table = format!("{:<16} {:>12} {:>12}\n", "instructions", "executed", "allowed");
    let mut are_over = false;
    for (r, executed) in rows.iter().zip(counts) {
        are_over |= executed > limit(r);
        table += &format!("{:<16} {executed:>12} {:>12}{}\n", r.name, limit(r), if executed > limit(r) { "  OVER" } else { "" });
    }
    println!("{what}\n{table}");
    assert!(!are_over, "{what}: a way of the hardware is not taken, or a loop of std got slower; the numbers are in crates/dream/tests/hardware.rs\n{table}");
}

const HIDDEN: [&str; 7] = ["crc32", "crc32c", "sha256", "sha512", "aes_gcm", "aes_ctr", "aes_key"];

fn without_features(program: &Path) -> PathBuf {
    const STORES_THE_FEATURES: [u8; 4] = 0xf900_436bu32.to_le_bytes();
    const STORES_NONE: [u8; 4] = 0xf900_437fu32.to_le_bytes();
    let mut bytes = std::fs::read(program).unwrap();
    let at = (0..bytes.len() / 4).map(|i| i * 4).find(|at| bytes[*at..][..4] == STORES_THE_FEATURES).expect("the start code keeps the features of the processor");
    bytes[at..at + 4].copy_from_slice(&STORES_NONE);
    let changed = program.with_extension("without");
    std::fs::write(&changed, bytes).unwrap();
    std::fs::set_permissions(&changed, std::fs::metadata(program).unwrap().permissions()).unwrap();
    changed
}

#[test]
fn arm_takes_the_ways_of_its_hardware() {
    if !emulated::is_there(emulated::ARM) {
        return skipped::skipped("the ways of the hardware on ARM", "this system runs no programs for ARM (the package qemu-user does)");
    }
    let program = build("aarch64-linux", "arm");
    let count = |program: &Path, args: &[&str]| emulated::instructions(emulated::ARM, "neoverse-v1", program, args);
    let changed = without_features(&program);
    for name in HIDDEN {
        let limit = ROWS.iter().find(|r| r.name == name).unwrap().on_arm;
        let executed = of_one_round(|args| count(&changed, args), name);
        assert!(executed > limit, "{name}: {executed} instructions without the features of the processor are within {limit}, the limit notices nothing");
    }
    judge("ARM", true, |r| r.on_arm, |args| count(&program, args));
}

#[test]
fn x86_64_with_avx2_takes_the_ways_of_its_hardware() {
    if !emulated::is_there(emulated::X86_64) {
        return skipped::skipped("the ways of the hardware on x86-64 with AVX2", "this system has no emulator for it (the package qemu-user has)");
    }
    let program = build("x86_64-linux", "avx2");
    let count = |cpu: &str, args: &[&str]| emulated::instructions(emulated::X86_64, cpu, &program, args);
    let limit = ROWS.iter().find(|r| r.name == "sha256").unwrap().with_avx2;
    assert!(of_one_round(|args| count("Haswell", args), "sha256") > limit, "a processor without SHA-256 is within the limit of one that has it");
    judge("x86-64 with AVX2", true, |r| r.with_avx2, |args| count("EPYC-Milan", args));
}

#[test]
fn the_newest_x86_64_takes_the_ways_of_its_hardware() {
    let about = std::fs::read_to_string("/proc/cpuinfo").unwrap();
    let has: Vec<&str> = about.lines().find(|l| l.starts_with("flags")).map_or(vec![], |l| l.split_whitespace().collect());
    if !NEWEST.iter().all(|f| has.contains(f)) {
        return skipped::skipped("the ways of the hardware on the newest x86-64", "this processor is older");
    }
    let program = build("x86_64-linux", "newest");
    let count = |args: &[&str]| instructions::counted(|| assert!(Command::new(&program).args(args).stdout(std::process::Stdio::null()).status().unwrap().success())).1;
    if count(&["crc32", "1", SIZE]).is_none() {
        return skipped::skipped("the ways of the hardware on the newest x86-64", "this system lets nobody count instructions");
    }
    judge("the newest x86-64", false, |r| r.on_the_newest, |args| count(args).unwrap());
}

fn said_in_every_way(name: &str, source: &str, runs: usize) -> Vec<(&'static str, Vec<(Option<i32>, String, String)>)> {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&dir).unwrap();
    let data = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/");
    let source = Path::new(data).join(source);
    let has = dream_cpu::Features::of_this_machine();
    let v3 = dream_cpu::Cpu::named("x86-64-v3").unwrap();
    let mut ways: Vec<(&'static str, &[&str], Option<&str>)> = vec![("debug", &["--debug"], None), ("plain", &["-O"], None), ("small", &["-O", "--small"], None), ("native", &["-O", "--cpu=native"], None)];
    if v3.features.minus(has).is_empty() {
        ways.push(("v3", &["-O", "--cpu=x86-64-v3"], None));
    }
    for (way, options, emulator) in [("arm", &["-O", "--target=aarch64-linux"], emulated::ARM), ("riscv", &["-O", "--target=riscv64-linux"], "qemu-riscv64")] {
        match emulated::is_there(emulator) {
            true => ways.push((way, options, Some(emulator))),
            false => skipped::skipped(&format!("{name} on {way}"), &format!("this system has no {emulator} (the package qemu-user has)")),
        }
    }
    par_map(ways.len(), 1, |i| {
        let (name, options, emulator) = ways[i];
        let program = dir.join(name);
        let built = Command::new(env!("CARGO_BIN_EXE_dream")).arg("build").args(options).arg("--no-cache").arg("-o").arg(&program).arg(&source).output().unwrap();
        assert!(built.status.success(), "{name}\n{}", String::from_utf8_lossy(&built.stderr));
        let run = |more: usize| {
            let mut c = emulator.map_or(Command::new(&program), |e| {
                let mut c = Command::new(e);
                c.arg(&program);
                c
            });
            let o = c.args(vec!["x"; more]).output().unwrap();
            (o.status.code(), String::from_utf8_lossy(&o.stdout).into_owned(), String::from_utf8_lossy(&o.stderr).replace(data, ""))
        };
        (name, (0..runs).map(run).collect::<Vec<_>>())
    })
}

#[test]
fn what_may_fail_fails_as_in_a_debug_build_behind_floats_that_become_whole_numbers() {
    let said = said_in_every_way("behind_floats", "may_fail_behind_floats.dream", 39);
    assert_eq!(said[0].1.iter().filter(|s| s.0 == Some(101)).count(), 19, "{:?}", said[0]);
    for (way, found) in &said {
        assert_eq!(found, &said[0].1, "{way}");
    }
}

#[test]
fn chosen_bits_are_taken_and_placed_alike_with_and_without_the_instruction() {
    for (way, found) in said_in_every_way("chosen_bits", "chosen_bits.dream", 1) {
        assert_eq!(found, [(Some(0), "[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]\n".to_owned(), String::new())], "{way}");
    }
}
