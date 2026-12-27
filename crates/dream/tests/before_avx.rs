#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
mod common;

use common::cases::*;
use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::Command;

const EMULATOR: &str = "qemu-x86_64";
const PROCESSOR: &str = "Nehalem";
const NEWER: [&str; 18] = ["lzcnt", "tzcnt", "movbe", "andn", "bextr", "blsi", "blsr", "blsmsk", "bzhi", "mulx", "pdep", "pext", "rorx", "sarx", "shlx", "shrx", "xsave", "xrstor"];
const RUN_WITHOUT_THE_EMULATOR: [&str; 4] = ["tests/run/children_that_do_not_start.dream", "std/process.dream", "tests/std/net_of_systems.dream", "std/unicode.dream"];

fn there_is(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok()
}

fn newer_instructions(program: &Path) -> Vec<String> {
    let listed = Command::new("objdump").args(["-d", "-M", "intel", "--no-show-raw-insn"]).arg(program).output().unwrap().stdout;
    let listed = String::from_utf8(listed).unwrap();
    let of_a_mask = |name: &str| name.starts_with('k') && name.ends_with(['b', 'w', 'd', 'q']);
    let is_newer = |name: &str| name.starts_with('v') && !matches!(name, "verr" | "verw") || of_a_mask(name) || NEWER.contains(&name);
    let mut found: Vec<String> = listed.lines().filter_map(|l| l.split_once('\t')?.1.split_whitespace().next()).filter(|name| is_newer(name)).map(str::to_owned).collect();
    found.sort();
    found.dedup();
    found
}

fn run_before_avx(what: &str, jobs: Vec<PathBuf>, mode: &str) {
    let (is_emulated, is_read) = (there_is(EMULATOR), there_is("objdump"));
    if !is_emulated && !is_read {
        return skipped(what, "neither the emulator (the package qemu-user has it) nor objdump is there");
    }
    summarize(what, &jobs, |path| {
        let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
        let expected = std::fs::read_to_string(path.with_extension("expect")).map(|text| Expectation::parse(&text)).ok();
        let output = scratch().join(format!("{}{mode}-before-avx", relative.replace('/', "-")));
        let _ = std::fs::remove_file(&output);
        let command: &[&str] = if expected.is_some() { &["build", "--no-cache"] } else { &["test", "--no-run"] };
        let built = compiler(&[command, &[mode, "--cpu=x86-64-v2", "--locked", relative, "-o", output.to_str().unwrap()]].concat());
        if built.exit != 0 {
            return Verdict::Failed(format!("{relative} {mode}: exit status {}\n{}", built.exit, built.stderr));
        }
        if !output.exists() {
            return Verdict::Passed;
        }
        let newer = if is_read { newer_instructions(&output) } else { vec![] };
        let e = expected.unwrap_or_else(|| Expectation { args: tests_that_can_run(path), ..Default::default() });
        let ran = lacks(&output).is_none().then(|| {
            let args = e.args.iter().map(String::as_str);
            if is_emulated && !RUN_WITHOUT_THE_EMULATOR.iter().any(|name| path.ends_with(name)) {
                let args: Vec<&str> = ["-cpu", PROCESSOR, output.to_str().unwrap()].into_iter().chain(args).collect();
                execute_with(Path::new(EMULATOR), &args, &e.stdin, |_| ())
            } else {
                execute_with(&output, &args.collect::<Vec<_>>(), &e.stdin, |_| ())
            }
        });
        let _ = std::fs::remove_file(&output);
        if !newer.is_empty() {
            return Verdict::Failed(format!("{relative} {mode} has instructions that x86-64-v2 lacks: {}", newer.join(" ")));
        }
        match ran.map(|ran| compare(&format!("{relative} {mode} before AVX"), &ran, &e)) {
            Some(Err(why)) => Verdict::Failed(why),
            _ => Verdict::Passed,
        }
    });
}

fn programs() -> Vec<PathBuf> {
    ["tests/run", "tests/programs", "tests/guide", "examples"].into_iter().flat_map(|d| cases(d, "dream", true)).collect()
}

#[test]
fn programs_run_before_avx() {
    run_before_avx("programs before AVX", programs(), "--release");
}

#[test]
fn small_programs_run_before_avx() {
    run_before_avx("small programs before AVX", programs().into_iter().step_by(4).collect(), "--small");
}

#[test]
fn programs_to_debug_run_before_avx() {
    run_before_avx("programs to debug before AVX", programs().into_iter().skip(1).step_by(4).collect(), "--debug");
}

#[test]
fn std_runs_before_avx() {
    let modules = ["std", "tests/std", "tests/heaps", "packages", "tests/packages"].into_iter().flat_map(|d| cases(d, "dream", false)).collect();
    run_before_avx("std before AVX", once_per_circle(modules, 1), "--release");
}

#[test]
fn the_start_names_what_a_processor_lacks() {
    if !there_is(EMULATOR) {
        return skipped("what the start names", "the emulator is not there: the package qemu-user has it");
    }
    let source = scratch().join("says-hi.dream");
    std::fs::write(&source, "fn main()\n    needs Out\n{\n    Out.println(\"hi\")\n}\n").unwrap();
    for mode in ["--release", "--debug"] {
        let program = scratch().join(format!("says-hi{mode}-before-avx"));
        let built = compiler(&["build", "--no-cache", "--cpu=x86-64-v2", mode, source.to_str().unwrap(), "-o", program.to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{}", built.stderr);
        let on = |processor: &str| Command::new(EMULATOR).args(["-cpu", processor]).arg(&program).output().unwrap();
        let runs = on(PROCESSOR);
        assert!(runs.status.success() && runs.stdout == b"hi\n", "{mode}: {}", String::from_utf8_lossy(&runs.stderr));
        let lacking = [
            ("core2duo", "SSE4.1, SSE4.2, POPCNT"),
            ("qemu64", "SSSE3, SSE4.1, SSE4.2, POPCNT"),
            ("Nehalem,-cx16", "CMPXCHG16B"),
            ("Nehalem,-lahf-lm", "LAHF"),
            ("Nehalem,-popcnt", "POPCNT"),
        ];
        for (processor, names) in lacking {
            let ran = on(processor);
            let said = String::from_utf8_lossy(&ran.stderr);
            assert!(!ran.status.success() && ran.stdout.is_empty() && said.contains(&format!("was compiled for x86-64-v2 and needs {names}, which this CPU does not have")), "{mode} on {processor}: {said}");
        }
    }
}

#[test]
fn a_host_that_never_calls_its_library_ends_on_every_processor() {
    if !there_is(EMULATOR) || !there_is("cc") {
        return skipped("hosts of libraries", "the emulator (the package qemu-user has it) or cc is not there");
    }
    const LIBRARY: &str = "pub foreign fn seven() -> i32 { 7 }\n\npub foreign fn told(x: i32) -> i32\n    needs Out\n{\n    Out.println(\"{x}\")\n    x\n}\n";
    const NEVER_CALLS: &str = "int main(void) { return 0; }\n";
    const CALLS: &str = "int seven(void);\nint told(int x);\nint main(void) { return seven() - 7 + told(5) - 5; }\n";
    let modes = ["-O", "--debug", "--small"];
    let made: Vec<(&str, &str)> = modes.iter().flat_map(|mode| ["x86-64-v2", "x86-64-v3"].map(|cpu| (*mode, cpu))).collect();
    par_map(made.len(), 1, |i| {
        let (mode, cpu) = made[i];
        let dir = scratch().join(format!("hosts-before-avx{mode}-{cpu}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let at = |name: &str| dir.join(name).to_str().unwrap().to_owned();
        for (name, text) in [("lib.dream", LIBRARY), ("never.c", NEVER_CALLS), ("calls.c", CALLS)] {
            std::fs::write(at(name), text).unwrap();
        }
        for library in ["liba.a", "libs.so"] {
            let built = compiler(&["build", "--no-cache", mode, &format!("--cpu={cpu}"), &at("lib.dream"), "-o", &at(library)]);
            assert_eq!(built.exit, 0, "{mode} {cpu}: {}", built.stderr);
        }
        let (archive, shared, here) = (at("liba.a"), at("libs.so"), format!("-Wl,-rpath,{}", dir.display()));
        let ways: [(&str, &[&str]); 2] = [("archive", &["-Wl,--whole-archive", &archive, "-Wl,--no-whole-archive"]), ("shared", &["-Wl,--no-as-needed", &shared, &here])];
        for (way, linked) in ways {
            for (host, calls) in [("never", false), ("calls", true)] {
                let program = at(&format!("{host}-{way}"));
                let done = Command::new("cc").arg(at(&format!("{host}.c"))).args(linked).args(["-o", &program]).output().unwrap();
                assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
                let processors: &[&str] = match (calls, cpu) {
                    (false, _) => &["core2duo", PROCESSOR, "Haswell"],
                    (true, "x86-64-v2") => &[PROCESSOR, "Haswell"],
                    (true, _) => &["Haswell"],
                };
                for processor in processors {
                    let ran = Command::new(EMULATOR).args(["-cpu", processor, &program]).output().unwrap();
                    let said: String = String::from_utf8_lossy(&ran.stderr).lines().filter(|l| !l.contains("warning: TCG doesn't support")).collect();
                    let expected: &[u8] = if calls { b"5\n" } else { b"" };
                    assert!(ran.status.success() && ran.stdout == expected && said.is_empty(), "{host} {way} {mode} {cpu} on {processor}: {} {said}", ran.status);
                }
            }
        }
        std::fs::remove_dir_all(&dir).unwrap();
    });
}
