mod common;

use common::modes;
use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const UNFINISHED: &str = "not part of this compiler yet";

#[derive(Default, Debug)]
struct Expectation {
    exit: i32,
    args: Vec<String>,
    stdin: String,
    stdout: Option<String>,
    stderr: Vec<String>,
    errors: Vec<(String, usize)>,
    needs_unix: bool,
}

impl Expectation {
    fn parse(text: &str) -> Expectation {
        let mut e = Expectation::default();
        if !text.starts_with("== ") {
            e.stdout = Some(text.into());
            return e;
        }
        for section in text.strip_prefix("== ").unwrap().split("\n== ") {
            let (head, body) = section.split_once('\n').unwrap_or((section, ""));
            let (key, value) = head.split_once(' ').unwrap_or((head, ""));
            match key {
                "unix" => e.needs_unix = true,
                "exit" => e.exit = value.trim().parse().expect("exit needs a number"),
                "args" => e.args = value.split_whitespace().map(str::to_owned).collect(),
                "stdin" => e.stdin = body.into(),
                "stdout" => e.stdout = Some(body.into()),
                "stderr" => e.stderr.push(value.into()),
                "error" => {
                    let (code, line) = value.trim().split_once(' ').expect("error needs a code and a line");
                    e.errors.push((code.into(), line.parse().expect("error needs a line number")));
                }
                _ => panic!("unknown section `{key}`"),
            }
        }
        e
    }
}

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn cases(directory: &str, extension: &str, with_expectation: bool) -> Vec<PathBuf> {
    let mut found = vec![];
    let mut pending = vec![repository().join(directory)];
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == extension) && (!with_expectation || path.with_extension("expect").exists()) {
                found.push(path);
            }
        }
    }
    found.sort();
    found
}

struct Ran {
    exit: i32,
    stdout: String,
    stderr: String,
}

fn execute(program: &Path, args: &[&str], stdin: &str) -> Ran {
    use std::io::{Seek, Write};
    let mut input = tempfile();
    input.write_all(stdin.as_bytes()).unwrap();
    input.rewind().unwrap();
    let mut command = Command::new(program);
    command.args(args).current_dir(repository()).stdin(Stdio::from(input)).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text");
    let output = loop {
        match command.output() {
            Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => std::thread::yield_now(),
            r => break r.unwrap(),
        }
    };
    #[cfg(unix)]
    let signal = std::os::unix::process::ExitStatusExt::signal(&output.status);
    #[cfg(windows)]
    let signal = None::<i32>;
    Ran {
        exit: output.status.code().unwrap_or_else(|| 128 + signal.unwrap()),
        stdout: String::from_utf8_lossy(&output.stdout).into(),
        stderr: String::from_utf8_lossy(&output.stderr).into(),
    }
}

fn tempfile() -> std::fs::File {
    use std::sync::atomic::{AtomicU32, Ordering};
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let path = scratch().join(format!("stdin-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    let file = std::fs::File::options().read(true).write(true).create(true).truncate(true).open(&path).unwrap();
    std::fs::remove_file(path).unwrap();
    file
}

fn scratch() -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("programs");
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn compiler(args: &[&str]) -> Ran {
    execute(Path::new(env!("CARGO_BIN_EXE_dream")), args, "")
}

enum Verdict {
    Passed,
    Pending,
    Failed(String),
}

fn compare(what: &str, ran: &Ran, e: &Expectation) -> Result<(), String> {
    let mut wrong = vec![];
    if ran.exit != e.exit {
        wrong.push(format!("exit status {} instead of {}", ran.exit, e.exit));
    }
    if let Some(expected) = &e.stdout
        && *expected != ran.stdout
    {
        wrong.push(format!("stdout differs\n--- expected\n{expected}\n--- got\n{}", ran.stdout));
    }
    wrong.extend(e.stderr.iter().filter(|s| !ran.stderr.contains(*s)).map(|s| format!("stderr lacks `{s}`")));
    if wrong.is_empty() { Ok(()) } else { Err(format!("{what}: {}\n--- stderr\n{}", wrong.join("\n"), ran.stderr)) }
}

fn runs_in_every_mode(path: &Path, command: &[&str], wanted: &[&str]) -> Verdict {
    let e = Expectation::parse(&std::fs::read_to_string(path.with_extension("expect")).unwrap());
    let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
    let tag = command.join("-") + "-" + &relative.replace('/', "-");
    if cfg!(windows) && e.needs_unix {
        return Verdict::Passed;
    }
    let mut pending = false;
    for mode in &modes(wanted) {
        let output = scratch().join(format!("{tag}{mode}"));
        let options: Vec<&str> = mode.split(' ').collect();
        let built = compiler(&[command, &options, &[relative, "--no-cache", "-o", output.to_str().unwrap()]].concat());
        if built.stderr.contains(UNFINISHED) {
            pending = true;
            continue;
        }
        if built.exit != 0 {
            return Verdict::Failed(format!("{relative} {mode}: does not compile\n{}{}", built.stdout, built.stderr));
        }
        let args: Vec<&str> = e.args.iter().map(String::as_str).collect();
        let ran = execute(&output, &args, &e.stdin);
        std::fs::remove_file(&output).unwrap();
        if let Err(message) = compare(&format!("{relative} {mode}"), &ran, &e) {
            return Verdict::Failed(message);
        }
    }
    if pending { Verdict::Pending } else { Verdict::Passed }
}

fn is_rejected(path: &Path) -> Verdict {
    let expectation = path.with_extension("expect");
    let expected = std::fs::read_to_string(&expectation).unwrap_or_default();
    let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
    let mut ran = compiler(&["check", relative, "--no-cache"]);
    if ran.exit == 0 && expected.starts_with("== error") {
        let output = scratch().join(relative.replace('/', "-"));
        ran = compiler(&["build", relative, "--no-cache", "-o", output.to_str().unwrap()]);
    }
    if ran.stderr.contains(UNFINISHED) {
        return Verdict::Pending;
    }
    if !expected.starts_with("== ") {
        let status = ran.stderr.lines().any(|l| l.starts_with("error[")) as i32;
        let exact = Expectation { exit: status, stdout: Some(String::new()), ..Default::default() };
        if let Err(message) = compare(relative, &ran, &exact) {
            return Verdict::Failed(message);
        }
        if ran.stderr == expected {
            return Verdict::Passed;
        }
        if std::env::var_os("DREAM_BLESS").is_some() {
            std::fs::write(expectation, &ran.stderr).unwrap();
            return Verdict::Passed;
        }
        return Verdict::Failed(format!("{relative}: the messages differ (`DREAM_BLESS=1` accepts them)\n--- expected\n{expected}\n--- got\n{}", ran.stderr));
    }
    let e = Expectation::parse(&expected);
    let mut lines = ran.stderr.lines();
    let mut got = vec![];
    while let Some(line) = lines.next() {
        if let Some(code) = line.strip_prefix("error[").and_then(|l| l.split(']').next()) {
            let position = lines.next().unwrap_or("").rsplit(':').nth(1).and_then(|l| l.parse().ok()).unwrap_or(0);
            got.push((code.to_owned(), position));
        }
    }
    if ran.exit == 1 && !e.errors.is_empty() && got == e.errors {
        Verdict::Passed
    } else {
        Verdict::Failed(format!("{relative}: expected errors {:?}, got {got:?} and exit status {}\n{}", e.errors, ran.exit, ran.stderr))
    }
}

fn summarize(what: &str, cases: &[PathBuf], check: impl Fn(&Path) -> Verdict + Sync) {
    let filter = std::env::var("DREAM_TEST").unwrap_or_default();
    let cases: Vec<_> = cases.iter().filter(|c| c.to_str().unwrap().contains(&filter)).collect();
    let verdicts = par_map(cases.len(), 1, |i| check(cases[i]));
    let pending = verdicts.iter().filter(|v| matches!(v, Verdict::Pending)).count();
    let failures: Vec<&str> = verdicts.iter().filter_map(|v| if let Verdict::Failed(m) = v { Some(m.as_str()) } else { None }).collect();
    println!("{what}: {} passed, {} failed, {pending} waiting for unfinished phases", cases.len() - pending - failures.len(), failures.len());
    assert!(failures.is_empty(), "{} of {} {what} failed\n\n{}", failures.len(), cases.len(), failures.join("\n\n"));
}

#[test]
fn ir_programs() {
    summarize("IR programs", &cases("tests/ir", "ir", true), |path| {
        let e = Expectation::parse(&std::fs::read_to_string(path.with_extension("expect")).unwrap());
        if e.stdin.is_empty() && e.args.is_empty() {
            let interpreted = compiler(&["ir", path.to_str().unwrap(), "--interp"]);
            if let Err(message) = compare(&format!("{} --interp", path.display()), &interpreted, &e) {
                return Verdict::Failed(message);
            }
        }
        if cfg!(not(all(target_arch = "x86_64", target_os = "linux"))) {
            return Verdict::Passed;
        }
        runs_in_every_mode(path, &["ir"], &["--fast", "--opt", "--opt --cpu=native"])
    });
}

#[test]
fn programs() {
    let all = [cases("tests/run", "dream", true), cases("tests/programs", "dream", true), cases("tests/guide", "dream", true), cases("examples", "dream", true)].concat();
    summarize("programs", &all, |path| runs_in_every_mode(path, &["build"], &["--debug", "--release", "--release --cpu=native"]));
}

#[test]
fn programs_hold_what_was_proven_and_never_see_what_died() {
    let promises = |path: &PathBuf| ["requires ", "ensures ", "invariant ", "\nlaw ", "Alloc"].iter().any(|w| std::fs::read_to_string(path).unwrap().contains(w));
    let all = [cases("tests/run", "dream", true), cases("tests/programs", "dream", true), cases("examples", "dream", true)].concat();
    let all: Vec<PathBuf> = all.into_iter().filter(promises).collect();
    summarize("programs with checked facts", &all, |path| runs_in_every_mode(path, &["build"], &["--release --check-facts"]));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
const BEYOND_THE_EMULATOR: [(&str, &str); 5] = [
    ("std/objc.dream", "it is linked with the C library, which is not there for ARM"),
    ("tests/run/atomic_orders.dream", "it lets a load pass an earlier store of another place, whatever the instructions ask"),
    ("tests/run/children_that_do_not_start.dream", "its children do not share the memory of the parent"),
    ("std/process.dream", "its children do not share the memory of the parent"),
    ("tests/std/net_of_systems.dream", "its children do not share the memory of the parent"),
];

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn programs_and_std_run_on_arm_linux() {
    if !Path::new("/proc/sys/fs/binfmt_misc/qemu-aarch64").exists() {
        return println!("skipped: this system runs no programs for ARM (the package qemu-user-binfmt does)");
    }
    let is_known = |path: &PathBuf| !BEYOND_THE_EMULATOR.iter().any(|(name, _)| path.ends_with(name));
    let programs = ["tests/run", "tests/programs", "examples"].into_iter().flat_map(|d| cases(d, "dream", true)).filter(is_known);
    let modules = ["std", "tests/std"].into_iter().flat_map(|d| cases(d, "dream", false)).filter(is_known);
    let all: Vec<PathBuf> = modules.chain(programs).collect();
    summarize("programs for ARM Linux", &all, |path| {
        if path.with_extension("expect").exists() {
            return runs_in_every_mode(path, &["build", "--target=aarch64-linux"], &["--debug", "--release"]);
        }
        let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
        let output = scratch().join(format!("{}-arm-tests", relative.replace('/', "-")));
        let _ = std::fs::remove_file(&output);
        let built = compiler(&["test", "--no-run", "--target=aarch64-linux", "--release", relative, "-o", output.to_str().unwrap()]);
        if built.exit != 0 {
            return Verdict::Failed(format!("{relative}: exit status {}\n{}", built.exit, built.stderr));
        }
        if !output.exists() {
            return Verdict::Passed;
        }
        let ran = execute(&output, &[], "");
        let _ = std::fs::remove_file(&output);
        if ran.exit == 0 { Verdict::Passed } else { Verdict::Failed(format!("{relative}: exit status {}\n{}{}", ran.exit, ran.stdout, ran.stderr)) }
    });
}

fn belongs_to_a_program(path: &Path) -> bool {
    path.file_name().unwrap() != "main.dream" && path.ancestors().skip(1).any(|d| d.join("main.dream").exists())
}

fn is_beside_a_link_kept_as_text(path: &Path) -> bool {
    let is_link = |p: &Path| p.extension().is_some_and(|e| e == "dream") && std::fs::read_to_string(p).is_ok_and(|t| t.starts_with("../") && t.lines().count() == 1);
    path.parent().unwrap().read_dir().unwrap().any(|e| is_link(&e.unwrap().path()))
}

#[test]
fn every_proof_holds_before_an_independent_checker() {
    let all = ["tests", "examples", "bench"].into_iter().flat_map(|d| cases(d, "dream", false));
    let all: Vec<PathBuf> = all.filter(|p| ["tests/prove", "tests/fail"].iter().all(|d| !p.starts_with(repository().join(d))) && !belongs_to_a_program(p) && !(cfg!(windows) && is_beside_a_link_kept_as_text(p))).collect();
    summarize("programs with checked proofs", &all, |path| {
        let checked = |flags: &[&str]| compiler(&[&["check", "--release", "--no-cache", path.to_str().unwrap()], flags].concat());
        let (plain, proven) = (checked(&[]), checked(&["--check-proofs"]));
        if plain.exit == proven.exit && plain.stderr == proven.stderr {
            return Verdict::Passed;
        }
        Verdict::Failed(format!("{} with --check-proofs:\n{}instead of:\n{}", path.display(), proven.stderr, plain.stderr))
    });
}

fn tests_pass(path: &Path) -> Verdict {
    let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
    for mode in &modes(&["--debug", "--release"]) {
        let output = scratch().join(format!("{}{mode}-tests", relative.replace('/', "-")));
        let ran = compiler(&["test", relative, mode, "-o", output.to_str().unwrap()]);
        let _ = std::fs::remove_file(&output);
        if ran.stderr.contains(UNFINISHED) {
            return Verdict::Pending;
        }
        if ran.exit != 0 {
            return Verdict::Failed(format!("{relative} {mode}: exit status {}\n{}{}", ran.exit, ran.stdout, ran.stderr));
        }
    }
    Verdict::Passed
}

#[test]
fn std_modules() {
    let ledger = repository().join("std/dream.assume");
    let recorded = std::fs::read_to_string(&ledger).unwrap();
    let modules = [cases("std", "dream", false), cases("tests/std", "dream", false)].concat();
    summarize("modules of std", &modules, tests_pass);
    assert_eq!(recorded, std::fs::read_to_string(&ledger).unwrap(), "running the tests of std changed its ledger");
}

#[test]
fn example_tests() {
    let has_tests = |path: &PathBuf| std::fs::read_to_string(path).unwrap().lines().any(|l| l.starts_with("test \""));
    let modules: Vec<PathBuf> = cases("examples", "dream", false).into_iter().filter(has_tests).filter(|p| !belongs_to_a_program(p)).collect();
    summarize("examples with tests", &modules, tests_pass);
}

#[test]
fn rejected_programs() {
    summarize("rejected programs", &cases("tests/fail", "dream", false), is_rejected);
}

#[test]
fn expansions() {
    summarize("expansions", &cases("tests/expand", "dream", true), |path| {
        let e = Expectation::parse(&std::fs::read_to_string(path.with_extension("expect")).unwrap());
        let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
        compare(relative, &compiler(&["expand", relative]), &e).map_or_else(Verdict::Failed, |()| Verdict::Passed)
    });
}

fn function_of<'t>(listing: &'t str, kind: &str, name: &str) -> Option<&'t str> {
    let (starts, end) = match kind {
        "ir" => (vec![format!("\nfunc @{name}("), format!("\nfunc @\"{name}\"(")], "\n}"),
        _ => (vec![format!("<{name}>:\n")], "\n\n"),
    };
    let from = starts.iter().find_map(|s| listing.find(s.as_str()).map(|at| at + s.len()))?;
    let rest = &listing[from..];
    Some(&rest[..rest.find(end).unwrap_or(rest.len())])
}

fn warm_loops(ir: &str) -> String {
    let blocks: Vec<&str> = ir.split("\nb").skip(1).collect();
    let number = |t: &str| t.split(|c: char| !c.is_ascii_digit()).next().and_then(|n| n.parse::<usize>().ok());
    let mut inside = vec![false; blocks.len()];
    for (at, block) in blocks.iter().enumerate() {
        let last = block.trim_end().lines().last().unwrap();
        for target in last.split(" b").skip(1).filter_map(number).filter(|t| *t <= at) {
            inside[target..=at].fill(true);
        }
    }
    let warm = |b: &str| !b.lines().next().unwrap().ends_with("cold:");
    blocks.iter().zip(inside).filter(|(b, inside)| *inside && warm(b)).map(|(b, _)| *b).collect()
}

fn section_names(program: &[u8]) -> String {
    let word = |at: usize, n: usize| program[at..at + n].iter().rev().fold(0usize, |v, b| v << 8 | *b as usize);
    let (table, size, count, names) = (word(40, 8), word(58, 2), word(60, 2), word(62, 2));
    let names = word(table + names * size + 24, 8);
    let name = |k: usize| {
        let from = names + word(table + k * size, 4);
        String::from_utf8_lossy(program[from..].split(|b| *b == 0).next().unwrap()).into_owned()
    };
    (0..count).map(|k| name(k) + "\n").collect()
}

fn as_gnu_writes_it(line: &str) -> String {
    let Some((before, place)) = line.split_once('[') else { return line.into() };
    let Some((place, after)) = place.split_once(']') else { return line.into() };
    let terms = place.replace(" + ", "+").replace(" - ", "-");
    let scaled = |term: &str| match term.split_once('*') {
        Some((scale, index)) if scale.starts_with(|c: char| c.is_ascii_digit()) => format!("{index}*{scale}"),
        _ => term.into(),
    };
    format!("{before}[{}]{after}", terms.split('+').map(scaled).collect::<Vec<_>>().join("+"))
}

fn listed(asm: &str) -> String {
    let lines = asm.lines().map(|l| as_gnu_writes_it(&l.split_whitespace().collect::<Vec<_>>().join(" ").to_lowercase()));
    lines.collect::<Vec<_>>().join("\n")
}

fn emits(path: &Path) -> Verdict {
    let expected = std::fs::read_to_string(path.with_extension("expect")).unwrap();
    let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
    let mut wrong = vec![];
    let mut built: Option<(&str, String, String)> = None;
    for section in expected.strip_prefix("== ").expect("a header").split("\n== ") {
        let (head, body) = section.split_once('\n').unwrap_or((section, ""));
        let mut words = head.split(' ');
        let (mode, kind, name) = (words.next().unwrap(), words.next().unwrap(), words.next().unwrap_or(""));
        if built.as_ref().is_none_or(|b| b.0 != mode) {
            let output = scratch().join(format!("{}-{mode}", relative.replace('/', "-")));
            let ran = compiler(&["build", relative, &format!("--{mode}"), "--target=x86_64-linux", "--no-cache", "--emit=ir,asm", "-o", output.to_str().unwrap()]);
            if ran.exit != 0 {
                return Verdict::Failed(format!("{relative} {mode}: does not compile\n{}", ran.stderr));
            }
            let sections = section_names(&std::fs::read(&output).unwrap());
            std::fs::remove_file(&output).unwrap();
            built = Some((mode, ran.stdout, sections));
        }
        let (_, listing, sections) = built.as_ref().unwrap();
        let warm;
        let plain;
        let text = match kind {
            "asm" => {
                plain = listed(function_of(listing, kind, name).unwrap_or("")).replace(", ", ",");
                plain.as_str()
            }
            "sections" => sections.as_str(),
            "loops" => {
                warm = warm_loops(function_of(listing, "ir", name).unwrap_or(""));
                warm.as_str()
            }
            _ => function_of(listing, kind, name).unwrap_or(""),
        };
        if text.is_empty() {
            wrong.push(format!("{head}: nothing found"));
        }
        for line in body.lines() {
            let (verb, what) = line.split_once(' ').expect("a verb and its text");
            let holds = match verb {
                "has" => text.contains(what),
                "lacks" => !text.contains(what),
                "same" => function_of(listing, kind, what) == Some(text),
                "count" => {
                    let (n, what) = what.split_once(' ').expect("a number and its text");
                    text.matches(what).count() == n.parse::<usize>().unwrap()
                }
                _ => panic!("unknown check `{verb}`"),
            };
            if !holds {
                wrong.push(format!("{head}: `{line}` does not hold\n{text}"));
            }
        }
    }
    if wrong.is_empty() { Verdict::Passed } else { Verdict::Failed(format!("{relative}\n{}", wrong.join("\n"))) }
}

#[test]
#[cfg_attr(windows, ignore)]
fn emitted_code() {
    summarize("checks of emitted code", &cases("tests/emit", "dream", true), emits);
}

#[test]
fn programs_for_macos_have_no_system_calls_by_number() {
    let source = scratch().join("walks.dream");
    std::fs::write(&source, "use std.walk.Walk\n\nfn main() needs Fs, Out {\n    var states = [0usize; 2]\n    Walk { roots: [\".\"] }.run(mut states, |mut n, f| {}) |mut n, entry| {\n        n += 1\n        Continue\n    }\n    Out.println(\"{states[0]}\")\n}\n").unwrap();
    for (target, calls) in [("aarch64-linux", true), ("aarch64-macos", false)] {
        let ran = compiler(&["build", source.to_str().unwrap(), "--debug", &format!("--target={target}"), "--no-cache", "--emit=ir", "-o", scratch().join("walks").to_str().unwrap()]);
        assert_eq!(ran.exit, 0, "{}", ran.stderr);
        assert_eq!(ran.stdout.contains("= syscall("), calls, "{target}");
    }
}

#[test]
fn every_word_of_the_block_of_a_thread_has_one_use() {
    let mut names: std::collections::BTreeMap<usize, std::collections::BTreeSet<String>> = Default::default();
    for file in cases("std", "dream", false) {
        for line in std::fs::read_to_string(file).unwrap().lines() {
            let Some((name, number)) = line.split_once("const ").and_then(|l| l.1.split_once("_WORD: usize = ")) else { continue };
            if let Ok(number) = number.parse() {
                names.entry(number).or_default().insert(name.into());
            }
        }
    }
    assert!(names.len() > 20, "the words of the block were not found");
    let shared: Vec<_> = names.iter().filter(|(number, uses)| uses.len() > 1 && **number < dream_ir::THREAD_BLOCK_WORDS).collect();
    assert!(shared.is_empty(), "two uses of one word of the block of a thread\n{shared:?}");
}

#[test]
fn what_std_asks_of_linux_has_a_side_for_macos() {
    let only_on_linux = ["linux", "answer_broken_pipes", "change_blocked", "watch_folder", "unwatch_folder", "end_by_signal_after", "stop_waiting_for_end", "set_up_streams", "set_up_files", "join_group", "run_first", "prepare_child", "be_child", "part", "launch_on_linux", "connect_within", "hear_of_interfaces"];
    let text = std::fs::read_to_string(repository().join("std/sys.dream")).unwrap();
    let starts = |l: &str| l.starts_with("fn ") || l.starts_with("pub fn ");
    let mut functions: Vec<(&str, String)> = vec![];
    for line in text.lines() {
        if starts(line) {
            functions.push((line.split("fn ").nth(1).unwrap().split(['(', '<']).next().unwrap(), String::new()));
        }
        if let Some((_, body)) = functions.last_mut() {
            *body += line;
        }
    }
    let calls_linux = |body: &str| ["linux(", "syscall("].iter().any(|call| body.contains(call));
    let one_sided: Vec<&str> = functions.iter().filter(|(_, body)| calls_linux(body) && !body.contains("on_macos()")).map(|(name, _)| *name).collect();
    assert_eq!(one_sided, only_on_linux, "a function of std/sys.dream that calls Linux by number answers \"no such call\" on macOS: give it a side for macOS, or name it here when only the Linux side of others calls it");
}

#[test]
fn expansions_of_one_line() {
    let all = [cases("tests/expand", "dream", true), cases("tests/run/design", "dream", true)].concat();
    let expands = |l: &str| l.starts_with("@derive(") || !l.starts_with("macro ") && l.contains("! {");
    let using: Vec<PathBuf> = all.into_iter().filter(|p| std::fs::read_to_string(p).unwrap().lines().any(expands)).collect();
    assert!(using.len() >= 4);
    summarize("expansions of one line", &using, |path| {
        let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
        let whole = compiler(&["expand", relative]);
        for (at, _) in std::fs::read_to_string(path).unwrap().lines().enumerate().filter(|(_, l)| expands(l)) {
            let one = compiler(&["expand", &format!("{relative}:{}", at + 1)]);
            if one.exit != 0 || one.stdout.is_empty() || !whole.stdout.contains(&one.stdout) {
                return Verdict::Failed(format!("{relative}:{}: not a part of the whole expansion\n{}{}", at + 1, one.stdout, one.stderr));
            }
        }
        Verdict::Passed
    });
}
