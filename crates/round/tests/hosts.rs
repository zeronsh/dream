#[path = "../../dream/tests/common/skipped.rs"]
mod skipped;

use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

const HOSTS: [&str; 5] = ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu", "aarch64-apple-darwin", "x86_64-pc-windows-gnu", "riscv64gc-unknown-linux-gnu"];

const VECTORS_OF_RISCV: &str = "rv64,v=true,vext_spec=v1.0";

const ONLY_THERE: [(&str, &str, &[&str]); 5] = [
    ("link", "", &["start_up_code", "programs_ask_this_cpu", "a_cpu_without_what_the_program_needs"]),
    ("fast", "aarch64", &["assembly_that_changes_a_vector_register_changes_all_of_it"]),
    ("codegen", "aarch64", &["assembly_that_changes_a_vector_register_changes_all_of_it"]),
    ("codegen", "aarch64", &["records_of_all_shapes_arrive_in_a_c_function", "records_come_back_from_a_c_function", "a_function_called_by_c_keeps", "vectors_travel_in_registers", "what_lies_packed_on_the_stack"]),
    ("codegen", "riscv64", &["what_debug_code_calls_may_use_every_register_of_vectors"]),
];

fn is_installed(host: &str) -> bool {
    let told = Command::new("rustc").args(["--print", "target-libdir", "--target", host]).output().unwrap();
    let names = std::fs::read_dir(Path::new(String::from_utf8_lossy(&told.stdout).trim()));
    told.status.success() && names.is_ok_and(|names| names.flatten().any(|n| n.file_name().to_string_lossy().starts_with("libstd-")))
}

fn beside_this_test(name: &str) -> PathBuf {
    std::env::current_exe().unwrap().ancestors().nth(3).unwrap().join(name)
}

fn errors_of(check: &mut Command) -> Option<String> {
    let told = check.env("CARGO_PROFILE_DEV_DEBUG", "0").env("CARGO_INCREMENTAL", "0").env_remove("RUSTFLAGS").output().unwrap();
    let said = String::from_utf8_lossy(&told.stderr);
    let from = said.find("\nerror").unwrap_or(0);
    (!told.status.success()).then(|| said[from..].chars().take(4000).collect())
}

#[test]
fn everything_in_the_repository_compiles() {
    let mut check = Command::new("cargo");
    check.current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."));
    check.args(["check", "--quiet", "--locked", "--keep-going", "--workspace", "--all-targets", "--color", "never", "--target-dir"]).arg(beside_this_test("everything"));
    let errors = errors_of(&mut check);
    assert!(errors.is_none(), "a crate, a test or a tool does not compile:{}", errors.unwrap());
}

#[test]
fn the_compiler_builds_for_every_host() {
    let (here, missing): (Vec<&str>, Vec<&str>) = HOSTS.into_iter().partition(|h| is_installed(h));
    for host in missing {
        skipped::skipped(&format!("the compiler for {host}"), &format!("`rustup target add {host}` brings what it needs"));
    }
    assert!(!here.is_empty(), "rustc has no library of any host");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut check = Command::new("cargo");
    check.current_dir(root).args(["check", "--quiet", "--locked", "--keep-going", "--package", "dream", "--bin", "dream", "--color", "never", "--target-dir"]).arg(beside_this_test("hosts"));
    check.args(here.iter().flat_map(|h| ["--target", h]));
    let errors = errors_of(&mut check);
    assert!(errors.is_none(), "the compiler does not build for one of {here:?}:{}", errors.unwrap());
}

fn runs(host: &str) -> Option<(String, String)> {
    let machine = host.split('-').next()?.trim_end_matches("gc").to_owned();
    let linker = format!("{machine}-linux-gnu-gcc");
    let has = Command::new(&linker).arg("--version").output().is_ok_and(|o| o.status.success()) && Path::new("/proc/sys/fs/binfmt_misc").join(format!("qemu-{machine}")).exists();
    has.then(|| (linker, format!("/usr/{machine}-linux-gnu")))
}

#[test]
fn what_only_other_processors_can_run_is_run_there() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for host in ["aarch64-unknown-linux-gnu", "riscv64gc-unknown-linux-gnu"].into_iter().filter(|h| !h.starts_with(std::env::consts::ARCH)) {
        let Some((linker, files)) = runs(host).filter(|_| is_installed(host)) else {
            skipped::skipped(&format!("tests for {host}"), "this system lacks its C compiler, its emulator (the package qemu-user-binfmt) or its library from rustup");
            continue;
        };
        let its_linker = format!("CARGO_TARGET_{}_LINKER", host.replace('-', "_").to_uppercase());
        let of_host = || ONLY_THERE.iter().filter(|(_, on, _)| host.starts_with(on));
        let mut test = Command::new("cargo");
        test.current_dir(&root).args(["test", "--locked", "--no-fail-fast", "--lib", "--test", "start_*", "--test", "programs", "--test", if host.starts_with("aarch64") { "foreign_arm" } else { "riscv" }, "--color", "never", "--target", host, "--target-dir"]).arg(beside_this_test("hosts"));
        test.args(["base", "link", "fast", "codegen"].iter().filter(|k| of_host().any(|o| o.0 == **k)).map(|k| format!("--package=dream-{k}")));
        test.args(["--", "--test-threads=1"]).args(of_host().flat_map(|o| o.2));
        test.env(its_linker, linker).env("QEMU_LD_PREFIX", files).env("CARGO_PROFILE_DEV_DEBUG", "0").env("CARGO_INCREMENTAL", "0").env_remove("RUSTFLAGS");
        if host.starts_with("riscv64") {
            test.env("QEMU_CPU", VECTORS_OF_RISCV);
        }
        let told = test.output().unwrap();
        let (said, asked) = (String::from_utf8_lossy(&told.stdout), String::from_utf8_lossy(&told.stderr));
        let passed: BTreeSet<&str> = said.lines().filter_map(|l| l.strip_prefix("test ")?.strip_suffix(" ... ok")).collect();
        let lost: Vec<&&str> = of_host().flat_map(|o| o.2).filter(|n| !passed.iter().any(|p| p.contains(**n))).collect();
        assert!(told.status.success() && lost.is_empty(), "{host}: not run {lost:?}\n{said}{asked}");
        for what in asked.lines().filter_map(|l| l.strip_prefix("SKIPPED: ")?.split(" [").next()?.split_once(": ")) {
            skipped::skipped(&format!("{} on {host}", what.0), what.1);
        }
        for (krate, _, names) in of_host() {
            for test in passed.iter().filter(|p| names.iter().any(|n| p.contains(n))) {
                _ = std::io::stderr().write_all(format!("\nRAN FOR ANOTHER SYSTEM: {krate} {test}\n").as_bytes());
            }
        }
    }
}

const CAMPAIGNS_AT_LEAST: usize = 16;
const PROGRAMS_OF_A_PROCESS: u64 = 25;
const PROCESSES: usize = 4;
const SLOW: &str = "tangled";

fn emulator(machine: &str) -> Option<String> {
    let names = [format!("qemu-{machine}"), format!("qemu-{machine}-static")];
    names.into_iter().find(|n| Command::new(n).arg("--version").output().is_ok_and(|o| o.status.success()))
}

fn built_for(host: &str) -> PathBuf {
    let its = |what: &str| format!("CARGO_TARGET_{}_{what}", host.replace('-', "_").to_uppercase());
    let mut build = Command::new("cargo");
    build.current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."));
    build.args(["test", "--quiet", "--locked", "--profile", "fastrel", "--package", "dream-codegen", "--test", "fuzz", "--no-run", "--message-format=json-render-diagnostics", "--color", "never", "--target", host, "--target-dir"]).arg(beside_this_test("hosts"));
    build.env(its("LINKER"), "rust-lld").env(its("RUSTFLAGS"), "-Ctarget-feature=+crt-static -Clink-self-contained=yes").env_remove("RUSTFLAGS");
    build.env("CARGO_PROFILE_FASTREL_DEBUG", "0").env("CARGO_PROFILE_FASTREL_LTO", "off").env("CARGO_PROFILE_FASTREL_INCREMENTAL", "false").env_remove("CARGO_PROFILE_FASTREL_CODEGEN_UNITS");
    let told = build.output().unwrap();
    assert!(told.status.success(), "the random programs of crates/codegen do not build for {host}:\n{}", String::from_utf8_lossy(&told.stderr));
    let said = String::from_utf8_lossy(&told.stdout);
    PathBuf::from(said.lines().filter_map(|l| l.split_once("\"executable\":\"")?.1.split('"').next()).next_back().unwrap())
}

fn random_programs(host: &str, cpus: &[&str], of_each: u64) {
    let machine = host.split('-').next().unwrap().trim_end_matches("gc");
    if machine == std::env::consts::ARCH {
        return;
    }
    let Some(qemu) = emulator(machine).filter(|_| is_installed(host)) else {
        return skipped::skipped(&format!("random programs on {machine}"), &format!("this system lacks qemu-{machine} (the package qemu-user) or what `rustup target add {host}` brings"));
    };
    let program = built_for(host);
    let listed = Command::new(&qemu).arg(&program).arg("--list").output().unwrap();
    let listed = String::from_utf8_lossy(&listed.stdout).into_owned();
    let campaigns: Vec<&str> = listed.lines().filter_map(|l| l.strip_suffix(": test")).filter(|t| !t.starts_with("proofs::")).collect();
    assert!(campaigns.len() >= CAMPAIGNS_AT_LEAST, "only {campaigns:?}");
    let runs: Vec<(u64, &str)> = (0..of_each / PROGRAMS_OF_A_PROCESS).flat_map(|k| campaigns.iter().map(move |t| (k, *t))).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || {
        let (mut wrong, mut right) = (vec![], 0);
        while let Some((k, test)) = runs.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            let (first, cpu) = (k * PROGRAMS_OF_A_PROCESS, cpus[*k as usize % cpus.len()]);
            let count = if test.contains(SLOW) { PROGRAMS_OF_A_PROCESS / 5 } else { PROGRAMS_OF_A_PROCESS };
            let mut run = Command::new(&qemu);
            run.arg(&program).args(["--exact", test]).env("QEMU_CPU", cpu);
            run.env("FUZZ_FIRST", first.to_string()).env("FUZZ_COUNT", count.to_string()).env("FUZZ_THREADS", "1");
            let told = run.output().unwrap();
            let said = String::from_utf8_lossy(&told.stdout);
            if !told.status.success() || !said.contains("1 passed") {
                wrong.push(format!("{test} on {machine} ({cpu}), programs from {first}: {}\n{said}{}", told.status, String::from_utf8_lossy(&told.stderr)));
            } else {
                right += count;
            }
        }
        (wrong, right)
    };
    let done: Vec<(Vec<String>, u64)> = std::thread::scope(|s| {
        let all: Vec<_> = (0..PROCESSES).map(|_| s.spawn(work)).collect();
        all.into_iter().map(|w| w.join().unwrap()).collect()
    });
    let right: u64 = done.iter().map(|d| d.1).sum();
    let wrong: Vec<String> = done.into_iter().flat_map(|d| d.0).collect();
    assert!(wrong.is_empty(), "{} of {} runs went wrong:\n{}", wrong.len(), runs.len(), wrong.join("\n"));
    _ = std::io::stderr().write_all(format!("\nRANDOM PROGRAMS ON {machine}: {right} right\n").as_bytes());
}

const ARM: (&str, &[&str]) = ("aarch64-unknown-linux-musl", &["max", "cortex-a53"]);
const RISCV: (&str, &[&str]) = ("riscv64gc-unknown-linux-musl", &[VECTORS_OF_RISCV, "rv64"]);

#[test]
fn some_random_programs_are_right_on_arm() {
    random_programs(ARM.0, ARM.1, 50);
}

#[test]
fn some_random_programs_are_right_on_riscv() {
    random_programs(RISCV.0, RISCV.1, 50);
}

#[test]
fn thousands_of_random_programs_are_right_on_arm() {
    random_programs(ARM.0, ARM.1, 400);
}

#[test]
fn thousands_of_random_programs_are_right_on_riscv() {
    random_programs(RISCV.0, RISCV.1, 400);
}
