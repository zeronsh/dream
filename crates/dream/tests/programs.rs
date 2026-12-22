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
    found_by_build: bool,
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
                "exit" => e.exit = value.trim().parse().expect("exit needs a number"),
                "args" => e.args = value.split_whitespace().map(str::to_owned).collect(),
                "stdin" => e.stdin = body.into(),
                "stdout" => e.stdout = Some(body.into()),
                "stderr" => e.stderr.push(value.into()),
                "error" => {
                    let (code, line) = value.trim().split_once(' ').expect("error needs a code and a line");
                    e.errors.push((code.into(), line.parse().expect("error needs a line number")));
                }
                "build" => e.found_by_build = true,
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
    use std::os::unix::process::ExitStatusExt;
    let mut input = tempfile();
    input.write_all(stdin.as_bytes()).unwrap();
    input.rewind().unwrap();
    let mut command = Command::new(program);
    command.args(args).current_dir(repository()).stdin(Stdio::from(input)).env("NO_COLOR", "1");
    let output = loop {
        match command.output() {
            Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => std::thread::yield_now(),
            r => break r.unwrap(),
        }
    };
    Ran {
        exit: output.status.code().unwrap_or_else(|| 128 + output.status.signal().unwrap()),
        stdout: String::from_utf8_lossy(&output.stdout).into(),
        stderr: String::from_utf8_lossy(&output.stderr).into(),
    }
}

fn tempfile() -> std::fs::File {
    use std::sync::atomic::{AtomicU32, Ordering};
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let path = scratch().join(format!("stdin-{}", NEXT.fetch_add(1, Ordering::Relaxed)));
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

fn runs_in_every_mode(path: &Path, command: &[&str], modes: &[&str]) -> Verdict {
    let e = Expectation::parse(&std::fs::read_to_string(path.with_extension("expect")).unwrap());
    let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
    let tag = relative.replace('/', "-");
    let mut pending = false;
    for mode in modes {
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
    let checked = ran.exit == 0;
    let ran = if e.found_by_build && checked { compiler(&["build", relative, "--no-cache", "-o", scratch().join("rejected").to_str().unwrap()]) } else { ran };
    let mut lines = ran.stderr.lines();
    let mut got = vec![];
    while let Some(line) = lines.next() {
        if let Some(code) = line.strip_prefix("error[").and_then(|l| l.split(']').next()) {
            let position = lines.next().unwrap_or("").rsplit(':').nth(1).and_then(|l| l.parse().ok()).unwrap_or(0);
            got.push((code.to_owned(), position));
        }
    }
    if ran.exit == 1 && !e.errors.is_empty() && got == e.errors && checked == e.found_by_build {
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
        runs_in_every_mode(path, &["ir"], &["--fast", "--opt", "--opt --cpu=native"])
    });
}

#[test]
fn programs() {
    let all = [cases("tests/run", "dream", true), cases("tests/programs", "dream", true), cases("examples", "dream", true)].concat();
    summarize("programs", &all, |path| runs_in_every_mode(path, &["build"], &["--debug", "--release", "--release --cpu=native"]));
}

fn tests_pass(path: &Path) -> Verdict {
    let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
    for mode in ["--debug", "--release"] {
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
    summarize("modules of std", &cases("std", "dream", false), tests_pass);
    assert_eq!(recorded, std::fs::read_to_string(&ledger).unwrap(), "running the tests of std changed its ledger");
}

#[test]
fn example_tests() {
    let has_tests = |path: &PathBuf| std::fs::read_to_string(path).unwrap().lines().any(|l| l.starts_with("test \""));
    let modules: Vec<PathBuf> = cases("examples", "dream", false).into_iter().filter(has_tests).collect();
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
