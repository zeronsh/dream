mod common;

use common::cases::*;
use dream_base::par::par_map;
use std::path::{Path, PathBuf};

const NODE: &str = include_str!("../src/engine/node.mjs");
const WAYS: [(&str, &str); 4] = [("web", "--release"), ("wasi", "--debug"), ("web", "--debug"), ("wasi", "--release")];

fn ways(at: usize) -> Vec<(&'static str, &'static str)> {
    if std::env::var_os("DREAM_WASM_ALL").is_some() { WAYS.to_vec() } else { vec![WAYS[at % WAYS.len()]] }
}

fn named(path: &Path) -> &str {
    path.strip_prefix(repository()).unwrap().to_str().unwrap()
}

fn lacking(said: &str) -> Option<String> {
    let mut all: Vec<&str> = said.lines().filter_map(|l| l.split_once("`main` cannot need `")?.1.split('`').next()).collect();
    all.dedup();
    if said.contains("is from the C library of a system") {
        return Some("functions of C".into());
    }
    if said.contains("tasks cannot move between the cores of wasm32") {
        return Some("tasks that move between cores".into());
    }
    if said.contains("the program is made for another processor") {
        return Some("instructions of another processor".into());
    }
    if said.contains("error[E0911]") {
        return Some("a graphics card".into());
    }
    (!all.is_empty() && said.lines().all(|l| !l.starts_with("error[") || l.starts_with("error[E0261]"))).then(|| all.join(", "))
}

fn runs(path: &Path, (system, mode): (&str, &str)) -> Result<Option<String>, String> {
    let relative = named(path);
    let what = format!("{relative} on {system} {mode}");
    let here = path.with_extension("wasm.expect");
    let e = Expectation::parse(&std::fs::read_to_string(if here.exists() { here } else { path.with_extension("expect") }).unwrap());
    let output = scratch().join(format!("{}-{system}{mode}.wasm", relative.replace('/', "-")));
    let proven = proven(relative);
    let (cache, program) = proven.as_ref().map_or(("--no-cache", relative), |p| (&p.cache, &p.program));
    let built = compiler(&["build", program, mode, &format!("--target=wasm32-{system}"), cache, "--locked", "-o", output.to_str().unwrap()]);
    drop(proven);
    if built.exit != 0 {
        return lacking(&built.stderr).map(Some).ok_or(format!("{what}: does not compile\n{}{}", built.stdout, built.stderr));
    }
    let mut args = vec!["--stack-size=3900", "--no-warnings", "--input-type=module", "-e", NODE, "--", output.to_str().unwrap()];
    args.extend(e.args.iter().map(String::as_str));
    let ran = execute(Path::new("node"), &args, &e.stdin);
    std::fs::remove_file(&output).unwrap();
    if ran.exit == 101 && ran.stderr.contains("panic: a program for WebAssembly has one thread") {
        return Ok(Some("threads".into()));
    }
    if ran.exit == 1 && ran.stderr.lines().any(|l| l.starts_with("error: ") && l.ends_with("not supported here")) {
        return Ok(Some("what a page cannot do".into()));
    }
    compare(&what, &ran, &e).map(|()| None)
}

fn tests_run(path: &Path, (system, mode): (&str, &str)) -> Result<Option<String>, String> {
    let relative = named(path);
    let output = scratch().join(format!("{}-{system}{mode}-tests.wasm", relative.replace('/', "-")));
    let ran = compiler(&["test", relative, mode, "--locked", &format!("--target=wasm32-{system}"), "-o", output.to_str().unwrap()]);
    let _ = std::fs::remove_file(&output);
    if ran.exit != 0 && ran.stderr.contains("tasks cannot move between the cores of wasm32") {
        return Ok(Some("tasks that move between cores".into()));
    }
    if ran.exit != 0 && ran.stderr.contains("error[E0911]") {
        return Ok(Some("a graphics card".into()));
    }
    if ran.exit != 0 {
        return Err(format!("{relative} on {system} {mode}: exit status {}\n{}{}", ran.exit, ran.stdout, ran.stderr));
    }
    let mut reasons: Vec<&str> = ran.stderr.lines().filter_map(|l| l.strip_prefix("  refused: ")).collect();
    reasons.sort();
    reasons.dedup();
    let is_refused = ran.stderr.lines().any(|l| l.starts_with("REFUSED "));
    Ok(is_refused.then(|| reasons.join("; ")))
}

fn agree_on_what_is_refused(list: &str, what: &str, cases: &[PathBuf], run: impl Fn(&Path, (&str, &str)) -> Result<Option<String>, String> + Sync) {
    let blesses = std::env::var_os("DREAM_BLESS").is_some();
    let all: Vec<(&PathBuf, (&str, &str))> = cases.iter().enumerate().flat_map(|(i, c)| ways(i).into_iter().map(move |w| (c, w))).filter(|(c, _)| is_wanted(c.to_str().unwrap())).collect();
    let mut ended = par_map(all.len(), 1, |i| run(all[i].0, all[i].1));
    let is_asked = |path: &PathBuf, system: &str| all.iter().any(|(p, (s, _))| *p == path && *s == system);
    let others: Vec<(&PathBuf, (&str, &str))> = all.iter().zip(&ended).filter(|(_, end)| matches!(end, Ok(Some(_)))).map(|((path, (system, mode)), _)| (*path, (if *system == "web" { "wasi" } else { "web" }, *mode))).filter(|(path, (system, _))| !is_asked(path, system)).collect();
    ended.extend(par_map(others.len(), 1, |i| run(others[i].0, others[i].1)));
    let all: Vec<(&PathBuf, (&str, &str))> = all.iter().copied().chain(others).collect();
    let file = repository().join(list);
    let listed = std::fs::read_to_string(&file).unwrap_or_default();
    let mut lines: std::collections::BTreeSet<String> = listed.lines().map(str::to_owned).collect();
    let (mut wrong, mut refused) = (vec![], 0);
    for ((path, (system, _)), end) in all.iter().zip(ended) {
        let head = format!("{system} {}: ", named(path));
        let known = lines.iter().find(|l| l.starts_with(&head)).cloned();
        let found = match end {
            Ok(why) => why.map(|w| head + &w),
            Err(message) => {
                wrong.push(message);
                continue;
            }
        };
        refused += found.is_some() as usize;
        if found == known {
            continue;
        }
        if blesses {
            known.iter().for_each(|l| _ = lines.remove(l));
            lines.extend(found);
        } else {
            wrong.push(format!("{list} says {known:?}, found {found:?} (`DREAM_BLESS=1 DREAM_WASM_ALL=1` accepts it)"));
        }
    }
    if blesses {
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, lines.into_iter().map(|l| l + "\n").collect::<String>()).unwrap();
    }
    println!("{what} on WebAssembly: {} passed, {refused} refused, {} failed", all.len() - refused - wrong.len(), wrong.len());
    assert!(wrong.is_empty(), "{} of {} {what} failed\n\n{}", wrong.len(), all.len(), wrong.join("\n\n"));
}

#[test]
fn programs_run_on_wasm() {
    let programs = ["tests/run", "tests/programs", "tests/guide", "examples"].into_iter().flat_map(|d| cases(d, "dream", true)).collect::<Vec<_>>();
    agree_on_what_is_refused("tests/wasm/programs.expect", "programs", &programs, runs);
}

#[test]
fn modules_with_tests_pass_on_wasm() {
    let has_tests = |path: &PathBuf| std::fs::read_to_string(path).unwrap().lines().any(|l| l.starts_with("test \""));
    let modules = ["std", "tests/std", "packages", "tests/packages", "examples"].into_iter().flat_map(|d| cases(d, "dream", false)).filter(has_tests).filter(|p| !belongs_to_a_program(p)).collect::<Vec<_>>();
    agree_on_what_is_refused("tests/wasm/tests.expect", "modules with tests", &once_per_circle(modules, if ways(0).len() > 1 { 1 } else { WAYS.len() }), tests_run);
}

#[test]
fn a_made_up_case_that_fails_is_shown() {
    let folder = scratch().join("made-up-cases");
    std::fs::create_dir_all(&folder).unwrap();
    let source = folder.join("cases.dream");
    std::fs::write(&source, "test \"holds\" (a: u32, b: u32) { expect a +% b == b +% a }\ntest \"is short\" (a: u32, xs: [u8]) { expect xs.len < 5 || a % 7 != 0 }\ntest \"stays inside\" (a: u32) {\n    let x = [1, 2]\n    if a % 50 == 3 { expect x[a as usize] == 1 }\n}\ntest \"comes after\" { expect 1 == 1 }\n\nfn main() {}\n").unwrap();
    for (system, mode) in WAYS {
        let ran = compiler(&["test", source.to_str().unwrap(), mode, &format!("--target=wasm32-{system}")]);
        let said: Vec<&str> = ran.stderr.lines().collect();
        assert_eq!(said.last(), Some(&"2 passed, 2 failed"), "{system} {mode}: {}", ran.stderr);
        let count = |part: &str| said.iter().filter(|l| l.contains(part)).count();
        assert_eq!((count("a case fails, found after"), count("    @case("), count("expected xs.len < 5"), count("panic: index out of bounds")), (2, 2, 1, 1), "{system} {mode}: {}", ran.stderr);
    }
}

#[test]
fn every_test_that_dies_is_counted() {
    let folder = scratch().join("tests-that-die");
    std::fs::create_dir_all(&folder).unwrap();
    let source = folder.join("dying.dream");
    std::fs::write(&source, "test \"first\" { assert 1 + 1 == 3 }\ntest \"second\" { assert 1 + 1 == 2 }\ntest \"third\" { assert 1 + 1 == 3 }\ntest \"fourth\" { assert 1 + 1 == 2 }\n\nfn main() {}\n").unwrap();
    for system in ["web", "wasi"] {
        for mode in ["--debug", "--release", "--small"] {
            let ran = compiler(&["test", source.to_str().unwrap(), mode, &format!("--target=wasm32-{system}")]);
            let dead: Vec<&str> = ran.stderr.lines().filter_map(|l| l.strip_prefix("FAILED ")).collect();
            assert!(ran.exit == 1 && dead == ["first", "third"] && ran.stderr.ends_with("2 passed, 2 failed\n"), "{system} {mode}: {} {}", ran.exit, ran.stderr);
        }
    }
}

#[test]
fn many_pauses_with_many_values_stay_small() {
    let (values, pauses) = (60, 120);
    let mut text = String::from("use std.task.{Cancelled, TaskIo}\nuse std.time.millis\n\nfn main(args: [str])\n    needs Out, Io\n    fails Cancelled\n{\n    provide Io = TaskIo.with_fake_time()\n");
    (0..values).for_each(|i| text += &format!("    var v{i} = args.len + {i}\n"));
    text += "    for round in 0..2usize {\n";
    for i in 0..pauses {
        let (to, from) = (i * 7 % values, i * 11 % values);
        text += &format!("        if v{from} % 3 != round {{ Io.sleep(millis(1))?; v{to} = v{to} *% 31 ^ v{from} }}\n");
    }
    text += "    }\n    var all = 0usize\n";
    (0..values).for_each(|i| text += &format!("    all = all *% 31 +% v{i}\n"));
    text += "    Out.println(\"{all as u32}\")\n}\n";
    let source = scratch().join("many-pauses.dream");
    std::fs::write(&source, text).unwrap();
    let native = compiler(&["run", source.to_str().unwrap()]);
    assert_eq!((native.exit, native.stderr.as_str()), (0, ""));
    for mode in ["--debug", "--release"] {
        let output = scratch().join(format!("many-pauses{mode}.wasm"));
        let built = compiler(&["build", source.to_str().unwrap(), mode, "--target=wasm32-wasi", "-o", output.to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{}", built.stderr);
        let size = std::fs::metadata(&output).unwrap().len();
        println!("{mode}: {size} bytes");
        assert!(size < 500_000, "{mode}: {size} bytes");
        let ran = execute(Path::new("node"), &["--stack-size=3900", "--no-warnings", "--input-type=module", "-e", NODE, "--", output.to_str().unwrap()], "");
        assert_eq!((ran.exit, &ran.stdout), (0, &native.stdout), "{}", ran.stderr);
    }
}

#[test]
fn a_program_runs_in_the_upper_half_of_the_memory() {
    const FILLS: &str = "    var below: Vec<Vec<u8>> = []\n    for _ in 0..3 { below.push(Vec.with_capacity(1_000_000_000)) }\n";
    let sleeps = format!("use std.task.Cancelled\nuse std.time.millis\n\nfn main()\n    needs Alloc, Io, Out\n    fails Cancelled\n{{\n{FILLS}    let (a, b) = Io.both(|| {{ Io.sleep(millis(1))?; \"a\".repeat(3) }}, || {{ Io.sleep(millis(2))?; \"b\".repeat(300000) }})?\n    Out.println(\"{{a}} {{b.len}} {{below.len}}\")\n    Out.println(b)\n}}\n");
    let kept = scratch().join("upper-half.txt");
    let writes = format!("use std.os.{{Fs, IoError}}\n\nfn main()\n    needs Alloc, Fs, Out\n    fails IoError\n{{\n{FILLS}    Fs.write_text({:?}, \"words\".repeat(50000))?\n    let found = Fs.read_text({0:?})?\n    Out.println(\"{{found.len}} {{found.count(\"sw\")}} {{below.len}}\")\n}}\n", kept.to_str().unwrap());
    let cases = [("sleeps", sleeps, format!("aaa 300000 3\n{}\n", "b".repeat(300000)), &WAYS[..]), ("writes", writes, "250000 49999 3\n".into(), &[("wasi", "--debug"), ("wasi", "--release")])];
    for (name, text, wanted, ways) in cases {
        let source = scratch().join(format!("upper-half-{name}.dream"));
        std::fs::write(&source, text).unwrap();
        for (system, mode) in ways {
            let output = scratch().join(format!("upper-half-{name}-{system}{mode}.wasm"));
            let built = compiler(&["build", source.to_str().unwrap(), mode, &format!("--target=wasm32-{system}"), "-o", output.to_str().unwrap()]);
            assert_eq!(built.exit, 0, "{}", built.stderr);
            let ran = execute(Path::new("node"), &["--stack-size=3900", "--no-warnings", "--input-type=module", "-e", NODE, "--", output.to_str().unwrap()], "");
            assert!((ran.exit, ran.stderr.as_str()) == (0, "") && ran.stdout == wanted, "{name} on {system} {mode}: {} {}", ran.exit, ran.stderr);
        }
    }
}

#[test]
fn a_proven_layout_engine_runs() {
    let output = scratch().join("spineless.wasm");
    let proven = proven("examples/spineless").unwrap();
    let built = compiler(&["build", &proven.program, "--release", "--locked", &proven.cache, "--target=wasm32-web", "-o", output.to_str().unwrap()]);
    drop(proven);
    assert_eq!(built.exit, 0, "{}", built.stderr);
    let ran = execute(Path::new("node"), &["--stack-size=3900", "--no-warnings", "--input-type=module", "-e", NODE, "--", output.to_str().unwrap()], "");
    let wanted = std::fs::read_to_string(repository().join("examples/spineless/main.expect")).unwrap();
    assert_eq!((ran.exit, ran.stdout), (0, wanted), "{}", ran.stderr);
}

#[test]
fn levels_of_processors_change_no_result() {
    for (level, name, lacks) in [("wasm-relaxed", "tests/wasm/relaxed.dream", "relaxed SIMD"), ("wasm-relaxed", "tests/run/vectors.dream", "relaxed SIMD"), ("wasm-wide", "tests/wasm/relaxed.dream", "wide arithmetic")] {
        let native = compiler(&["run", name]);
        assert_eq!((native.exit, native.stderr.as_str()), (0, ""));
        for system in ["web", "wasi"] {
            let output = scratch().join(format!("{level}-{}-{system}.wasm", Path::new(name).file_stem().unwrap().to_str().unwrap()));
            let built = compiler(&["build", name, "--release", &format!("--target=wasm32-{system}"), &format!("--cpu={level}"), "-o", output.to_str().unwrap()]);
            assert_eq!(built.exit, 0, "{}", built.stderr);
            let run = |more: &[&str]| execute(Path::new("node"), &[more, &["--stack-size=3900", "--no-warnings", "--input-type=module", "-e", NODE, "--", output.to_str().unwrap()]].concat(), "");
            let ran = run(&[]);
            if ran.exit == 0 {
                assert_eq!((&ran.stdout, ran.stderr.as_str()), (&native.stdout, ""), "{name} on {system} with {level}");
            } else {
                assert!(ran.stderr.contains(lacks) && !ran.stderr.contains("panic"), "{}", ran.stderr);
            }
            if level == "wasm-relaxed" && name.starts_with("tests/wasm") && cfg!(target_arch = "x86_64") {
                let ran = run(&["--no-enable-fma3"]);
                assert!(ran.exit == 101 && ran.stderr.contains("this processor has no fused multiply-add, which the program was compiled for"), "{}: {}", ran.exit, ran.stderr);
            }
        }
    }
}

#[test]
fn the_streams_of_a_program_are_opened_by_their_names() {
    for way in WAYS.iter().filter(|w| w.0 == "wasi") {
        assert_eq!(runs(&repository().join("tests/run/design/everyday_syntax.dream"), *way), Ok(None));
    }
}

#[cfg(unix)]
#[test]
fn a_program_that_was_started_leaves_nothing_behind() {
    let own = scratch().join("leaves-nothing");
    let (source, passing) = (own.join("main.dream"), own.join("passing"));
    _ = std::fs::remove_dir_all(&own);
    std::fs::create_dir_all(&passing).unwrap();
    std::fs::write(&source, "fn main()\n    needs Out\n{\n    Out.println(\"ran\")\n}\n\ntest \"one\" {\n    expect 1 + 1 == 2\n}\n").unwrap();
    let ways = [["run", "wasi"], ["test", "wasi"], ["test", "web"]];
    for ([command, system], mode) in ways.iter().flat_map(|way| ["--debug", "--release"].map(|mode| (*way, mode))) {
        let mut started = std::process::Command::new(env!("CARGO_BIN_EXE_dream"));
        started.args([command, mode, "--no-cache", &format!("--target=wasm32-{system}")]).arg(&source).env("TMPDIR", &passing);
        let ran = started.output().unwrap();
        let (told, wanted) = if command == "run" { (&ran.stdout, "ran\n") } else { (&ran.stderr, "1 passed, 0 failed\n") };
        assert!(ran.status.success() && String::from_utf8_lossy(told).contains(wanted), "{command} {system} {mode}: {ran:?}");
        let left: Vec<_> = std::fs::read_dir(&passing).unwrap().map(|e| e.unwrap().file_name()).collect();
        assert!(left.is_empty(), "{command} {system} {mode} leaves {left:?}");
    }
}
