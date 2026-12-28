#[path = "../../dream/tests/common/skipped.rs"]
mod skipped;

use std::path::{Path, PathBuf};
use std::process::Command;

const HOSTS: [&str; 5] = ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu", "aarch64-apple-darwin", "x86_64-pc-windows-gnu", "riscv64gc-unknown-linux-gnu"];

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
