#[path = "../../dream/tests/common/skipped.rs"]
mod skipped;

use std::path::{Path, PathBuf};
use std::process::Command;

const HOSTS: [&str; 5] = ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu", "aarch64-apple-darwin", "x86_64-pc-windows-gnu", "riscv64gc-unknown-linux-gnu"];

const LEAST_FORMS: usize = 4;

fn is_installed(host: &str) -> bool {
    let told = Command::new("rustc").args(["--print", "target-libdir", "--target", host]).output().unwrap();
    let names = std::fs::read_dir(Path::new(String::from_utf8_lossy(&told.stdout).trim()));
    told.status.success() && names.is_ok_and(|names| names.flatten().any(|n| n.file_name().to_string_lossy().starts_with("libstd-")))
}

fn beside_this_test() -> PathBuf {
    std::env::current_exe().unwrap().ancestors().nth(3).unwrap().join("hosts")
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
    check.current_dir(root).args(["check", "--quiet", "--locked", "--keep-going", "--package", "dream", "--bin", "dream", "--color", "never", "--target-dir"]).arg(beside_this_test());
    check.args(here.iter().flat_map(|h| ["--target", h])).env("CARGO_PROFILE_DEV_DEBUG", "0").env("CARGO_INCREMENTAL", "0").env_remove("RUSTFLAGS");
    let told = check.output().unwrap();
    let said = String::from_utf8_lossy(&told.stderr);
    let from = said.find("\nerror").unwrap_or(0);
    assert!(told.status.success(), "the compiler does not build for one of {here:?}:{}", said[from..].chars().take(4000).collect::<String>());
}

fn runs(host: &str) -> Option<(String, String)> {
    let machine = host.split('-').next()?.trim_end_matches("gc").to_owned();
    let linker = format!("{machine}-linux-gnu-gcc");
    let has = Command::new(&linker).arg("--version").output().is_ok_and(|o| o.status.success()) && Path::new("/proc/sys/fs/binfmt_misc").join(format!("qemu-{machine}")).exists();
    has.then(|| (linker, format!("/usr/{machine}-linux-gnu")))
}

#[test]
fn the_start_up_code_of_other_processors_is_what_its_source_says() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for host in ["aarch64-unknown-linux-gnu", "riscv64gc-unknown-linux-gnu"].into_iter().filter(|h| !h.starts_with(std::env::consts::ARCH)) {
        let Some((linker, files)) = runs(host).filter(|_| is_installed(host)) else {
            skipped::skipped(&format!("the start code of {host}"), "this system lacks its C compiler, its emulator (the package qemu-user-binfmt) or its library from rustup");
            continue;
        };
        let its_linker = format!("CARGO_TARGET_{}_LINKER", host.replace('-', "_").to_uppercase());
        let mut test = Command::new("cargo");
        test.current_dir(&root).args(["test", "--locked", "--no-fail-fast", "--package", "dream-link", "--color", "never", "--target", host, "--target-dir"]).arg(beside_this_test()).arg("start_up_code");
        test.env(its_linker, linker).env("QEMU_LD_PREFIX", files).env("CARGO_PROFILE_DEV_DEBUG", "0").env("CARGO_INCREMENTAL", "0").env_remove("RUSTFLAGS");
        let told = test.output().unwrap();
        let said = String::from_utf8_lossy(&told.stdout);
        let passed = said.lines().filter(|l| l.starts_with("test ") && l.contains("start_up_code") && l.ends_with(" ... ok")).count();
        assert!(told.status.success() && passed >= LEAST_FORMS, "{host}: {passed} right\n{said}{}", String::from_utf8_lossy(&told.stderr));
    }
}
