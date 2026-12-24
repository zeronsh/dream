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

#[test]
fn a_released_program_does_not_say_where_it_was_made() {
    let home = scratch().join("the-folder-of-a-person");
    std::fs::create_dir_all(home.join("parts")).unwrap();
    std::fs::write(home.join("shown.dream"), "use parts.third.third\n\nfn main(args: [str])\n    needs Out\n{\n    Out.println(third(args))\n}\n\ntest \"of three\" {\n    assert third([\"a\", \"b\", \"c\"]) == \"d\"\n}\n").unwrap();
    std::fs::write(home.join("parts/third.dream"), "pub fn third(of: [str]) -> str {\n    of[2]\n}\n").unwrap();
    let source = home.join("shown.dream");
    let source = source.to_str().unwrap();
    for target in TARGETS.into_iter().chain(["x86_64-windows", "x86_64-freebsd", "x86_64-android"]) {
        for how in ["-O", "--small"] {
            let output = scratch().join(format!("shown-{target}{how}"));
            let built = compiler(&["build", how, "--no-cache", &format!("--target={target}"), source, "-o", output.to_str().unwrap()]);
            assert_eq!(built.exit, 0, "{target}: {}", built.stderr);
            let bytes = std::fs::read(&output).unwrap();
            _ = std::fs::remove_file(&output);
            let has = |text: &str| bytes.windows(text.len()).any(|w| w == text.as_bytes());
            assert_eq!((has("the-folder-of-a-person"), has("parts/third.dream")), (false, true), "{target} {how}");
        }
    }
    let tested = compiler(&["test", "-O", "--no-cache", source]);
    let said = tested.stdout + &tested.stderr;
    assert!(tested.exit != 0 && said.contains("shown.dream:10") && !said.contains("the-folder-of-a-person"), "{said}");
}
