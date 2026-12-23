mod common;

use common::cases::*;
use dream_base::par::par_map;
use std::path::{Path, PathBuf};

const TARGETS: [&str; 6] = ["x86_64-linux", "aarch64-linux", "riscv64-linux", "aarch64-macos", "wasm32-wasi", "wasm32-web"];

fn size(program: &str, target: &str, how: &str) -> Option<u64> {
    let output = scratch().join(format!("small-{}-{target}{how}", program.replace('/', "-")));
    let built = compiler(&["build", how, "-j1", "--no-cache", &format!("--target={target}"), program, "-o", output.to_str().unwrap()]);
    let size = (built.exit == 0).then(|| std::fs::metadata(&output).unwrap().len());
    _ = std::fs::remove_file(&output);
    size
}

fn compare_sizes(programs: &[PathBuf], targets: impl Fn(usize) -> Vec<&'static str>) {
    let named = |p: &Path| p.strip_prefix(repository()).unwrap().to_str().unwrap().to_owned();
    let all: Vec<(String, &str)> = programs.iter().enumerate().flat_map(|(i, p)| targets(i).into_iter().map(move |t| (named(p), t))).collect();
    let sizes = par_map(all.len(), 1, |i| {
        let (program, target) = &all[i];
        let fast = size(program, target, "-O")?;
        let small = size(program, target, "--small").unwrap_or_else(|| panic!("{program} compiles for {target} with -O and not with --small"));
        Some((fast, small))
    });
    let larger: Vec<String> = all.iter().zip(&sizes).filter_map(|((program, target), s)| s.filter(|(fast, small)| small > fast).map(|(fast, small)| format!("{program} on {target}: {small} bytes with --small, {fast} with -O"))).collect();
    assert!(larger.is_empty(), "{}", larger.join("\n"));
    let built: Vec<_> = sizes.into_iter().flatten().collect();
    let (fast, small) = built.iter().fold((0, 0), |sum, s| (sum.0 + s.0, sum.1 + s.1));
    println!("{} programs, {small} bytes with --small, {fast} with -O", built.len());
    assert!(built.len() * 2 > all.len() && small * 100 < fast * 85);
}

#[test]
fn no_example_is_larger_with_small() {
    compare_sizes(&cases("examples", "dream", true), |i| vec![TARGETS[i % TARGETS.len()], TARGETS[(i + TARGETS.len() / 2) % TARGETS.len()]]);
}

#[test]
#[ignore = "every example for every target and every program of the tests, for a machine with time"]
fn no_program_is_larger_with_small() {
    compare_sizes(&cases("examples", "dream", true), |_| TARGETS.to_vec());
    let programs: Vec<PathBuf> = ["tests/run", "tests/programs", "tests/guide"].into_iter().flat_map(|d| cases(d, "dream", true)).collect();
    compare_sizes(&programs, |i| vec![TARGETS[i % TARGETS.len()]]);
}
