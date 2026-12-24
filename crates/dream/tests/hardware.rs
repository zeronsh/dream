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
    row("crc32", 3_660, 3_510, 1_860),
    row("crc32_small", 14_300, 15_600, 15_600),
    row("crc32c", 3_670, 3_510, 1_860),
    row("adler32", 6_580, 7_200, 7_200),
    row("sha256", 17_100, 21_400, 21_400),
    row("sha512", 44_700, 279_000, 279_000),
    row("hash", 6_030, 5_390, 5_390),
    row("to_hex", 14_400, 12_900, 12_900),
    row("from_hex", 21_200, 25_500, 25_500),
    row("to_base64", 11_600, 18_900, 18_900),
    row("from_base64", 18_200, 17_600, 17_600),
    row("aes_gcm", 29_900, 23_900, 6_110),
    row("aes_gcm_open", 30_800, 25_400, 6_660),
    row("aes_ctr", 20_900, 15_800, 8_030),
    row("aes_key", 1_360, 1_490, 1_490),
    row("chacha20", 94_200, 74_800, 22_300),
    row("utf8_ascii", 2_510, 1_830, 1_830),
    row("utf8_mixed", 14_200, 8_530, 8_530),
    row("chars", 5_050, 2_510, 2_520),
    row("find_byte", 2_810, 1_810, 1_810),
    row("count_byte", 3_660, 1_750, 1_750),
    row("find_text", 5_300, 2_840, 2_840),
    row("count_text", 57_800, 43_700, 43_700),
    row("lines", 10_400, 8_320, 8_320),
    row("words", 49_200, 53_100, 53_000),
    row("to_upper", 5_670, 3_760, 3_750),
    row("json", 206_000, 202_000, 200_000),
    row("gunzip", 87_700, 99_500, 97_600),
    row("sort_u64", 71_800, 64_500, 64_500),
    row("sum_u32", 708, 396, 395),
    row("max_f64", 4_400, 3_480, 3_480),
    row("matrix", 624_000, 223_000, 223_000),
    row("limbs_32", 11_400, 8_440, 7_800),
    row("rsa_verify", 388_000, 240_000, 84_300),
    row("p256_sign", 261_000, 288_000, 288_000),
    row("x25519", 558_000, 772_000, 772_000),
    row("ed25519_sign", 564_000, 771_000, 771_000),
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
        return;
    }
    judge("the newest x86-64", false, |r| r.on_the_newest, |args| count(args).unwrap());
}
