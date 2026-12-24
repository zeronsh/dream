mod common;

use common::cases::*;
use dream_base::par::par_map;
use std::path::{Path, PathBuf};

const TARGETS: [&str; 6] = ["x86_64-linux", "aarch64-linux", "riscv64-linux", "aarch64-macos", "wasm32-wasi", "wasm32-web"];

fn size(program: &str, target: &str, how: &str) -> Option<u64> {
    let output = scratch().join(format!("small-{}-{target}{how}", program.replace('/', "-")));
    let built = compiler(&["build", how, "--strip", "-j1", "--no-cache", &format!("--target={target}"), program, "-o", output.to_str().unwrap()]);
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

fn code_and_padding(program: &[u8]) -> (u64, u64) {
    let word = |at: u64, n: usize| program[at as usize..][..n].iter().rev().fold(0, |v, b| v << 8 | *b as u64);
    let sections: Vec<[u64; 4]> = (0..word(60, 2)).map(|i| word(40, 8) + 64 * i).map(|s| [word(s + 4, 4), word(s + 8, 8), word(s + 24, 8), word(s + 32, 8)]).collect();
    let code = sections.iter().filter(|s| s[0] == 1 && s[1] & 4 != 0).map(|s| s[3]).sum();
    let symbols = sections.iter().find(|s| s[0] == 2).expect("the program has names");
    let functions: std::collections::BTreeSet<(u64, u64)> = (0..symbols[3] / 24).map(|i| symbols[2] + 24 * i).filter(|s| word(s + 4, 1) & 15 == 2).map(|s| (word(s + 8, 8), word(s + 16, 8))).collect();
    (code, code - functions.iter().map(|f| f.1).sum::<u64>())
}

#[test]
fn nothing_lies_between_the_functions_of_a_program_made_for_size() {
    for target in ["x86_64-linux", "aarch64-linux"] {
        let built = |how: &str| {
            let output = scratch().join(format!("padding-{target}{how}"));
            let built = compiler(&["build", how, "--no-cache", &format!("--target={target}"), "examples/threaded_vm.dream", "-o", output.to_str().unwrap()]);
            assert_eq!(built.exit, 0, "{}", built.stderr);
            let measured = code_and_padding(&std::fs::read(&output).unwrap());
            _ = std::fs::remove_file(&output);
            measured
        };
        let ((fast, _), (small, padding)) = (built("-O"), built("--small"));
        assert!(small < fast && padding * 200 < small, "{target}: {padding} of {small} bytes are padding");
    }
}

#[test]
fn what_a_person_wants_laid_in_is_laid_in_with_small() {
    let dir = scratch().join("laid-in");
    std::fs::create_dir_all(&dir).unwrap();
    let text = "struct S { a: [i64; 8] }\n\nMARK\nfn mix(mut s: S, i: usize, k: i64) -> i64 {\n    var h = s.a[i & 7] +% k\n    h = (h ^ (h >> 31)) *% 0x7fb5d329728ea185\n    h = (h ^ (h >> 27)) *% 0x1db54a32d192ed03\n    s.a[(i +% 1) & 7] = h ^ (h >> 33)\n    h\n}\n\nfn main(args: [str])\n    needs Out\n{\n    var s = S { a: [1; 8] }\n    var t = 0i64\n    for i in 0..args.len * 1000 {\n        t = t +% mix(mut s, i, 1)\n        if t & 1 == 0 { t = t +% mix(mut s, i * 3, 7) }\n        if t & 6 == 0 { t = t ^ mix(mut s, i * 5, 9) }\n    }\n    Out.println(\"{t}\")\n}\n";
    let calls = |mark: &str| {
        let source = dir.join("mix.dream");
        std::fs::write(&source, text.replace("MARK\n", mark)).unwrap();
        let built = compiler(&["build", "--small", "--no-cache", "--emit=ir", source.to_str().unwrap(), "-o", dir.join("mix").to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{}", built.stderr);
        built.stdout.matches("call @mix.mix(").count()
    };
    assert_eq!((calls(""), calls("@inline\n")), (3, 0));
}
