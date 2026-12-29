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
