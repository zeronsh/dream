#![allow(dead_code)]
use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

#[derive(Default, Debug)]
pub struct Expectation {
    pub exit: i32,
    pub args: Vec<String>,
    pub stdin: String,
    pub stdout: Option<String>,
    pub stderr: Vec<String>,
    pub errors: Vec<(String, usize)>,
    pub needs_unix: bool,
}

impl Expectation {
    pub fn parse(text: &str) -> Expectation {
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

pub fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

pub fn cases(directory: &str, extension: &str, with_expectation: bool) -> Vec<PathBuf> {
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

pub struct Ran {
    pub exit: i32,
    pub stdout: String,
    pub stderr: String,
}

pub fn execute(program: &Path, args: &[&str], stdin: &str) -> Ran {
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

pub fn tempfile() -> std::fs::File {
    use std::sync::atomic::{AtomicU32, Ordering};
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let path = scratch().join(format!("stdin-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    let file = std::fs::File::options().read(true).write(true).create(true).truncate(true).open(&path).unwrap();
    std::fs::remove_file(path).unwrap();
    file
}

pub fn scratch() -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("programs");
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

pub fn compiler(args: &[&str]) -> Ran {
    execute(Path::new(env!("CARGO_BIN_EXE_dream")), args, "")
}

pub enum Verdict {
    Passed,
    Pending,
    Failed(String),
}

pub fn compare(what: &str, ran: &Ran, e: &Expectation) -> Result<(), String> {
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

pub fn summarize(what: &str, cases: &[PathBuf], check: impl Fn(&Path) -> Verdict + Sync) {
    let filter = std::env::var("DREAM_TEST").unwrap_or_default();
    let cases: Vec<_> = cases.iter().filter(|c| c.to_str().unwrap().contains(&filter)).collect();
    let verdicts = par_map(cases.len(), 1, |i| check(cases[i]));
    let pending = verdicts.iter().filter(|v| matches!(v, Verdict::Pending)).count();
    let failures: Vec<&str> = verdicts.iter().filter_map(|v| if let Verdict::Failed(m) = v { Some(m.as_str()) } else { None }).collect();
    println!("{what}: {} passed, {} failed, {pending} waiting for unfinished phases", cases.len() - pending - failures.len(), failures.len());
    assert!(failures.is_empty(), "{} of {} {what} failed\n\n{}", failures.len(), cases.len(), failures.join("\n\n"));
}

pub fn belongs_to_a_program(path: &Path) -> bool {
    path.file_name().unwrap() != "main.dream" && path.ancestors().skip(1).any(|d| d.join("main.dream").exists())
}
