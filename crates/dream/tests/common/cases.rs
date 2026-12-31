#![allow(dead_code)]
#[path = "skipped.rs"]
mod told;
#[path = "patient.rs"]
pub mod patient;
pub use told::skipped;

use dream_base::par::par_map_large;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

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

fn answer_of_a_closed_port() -> Option<i32> {
    use std::net::{TcpListener, TcpStream};
    const TIMED_OUT: i32 = 110;
    static ANSWER: std::sync::OnceLock<Option<i32>> = std::sync::OnceLock::new();
    *ANSWER.get_or_init(|| {
        if !cfg!(target_os = "linux") {
            return None;
        }
        let at = TcpListener::bind("127.0.0.1:0").ok()?.local_addr().ok()?;
        let e = TcpStream::connect_timeout(&at, std::time::Duration::from_secs(10)).err()?;
        if e.kind() == std::io::ErrorKind::ConnectionRefused {
            return None;
        }
        println!("a closed port of this machine does not refuse, so tests of the net expect what it says: {e}");
        Some(e.raw_os_error().unwrap_or(TIMED_OUT))
    })
}

const READ_AFTER_THE_OTHER_END_IS_CLOSED: [(&str, &str); 2] = [("tests/packages/cores_http.dream", "secured sockets that are read on one core and written on another"), ("tests/packages/serving.dream", "a file as the body of an answer")];

fn closed_sockets_are_cut_off() -> bool {
    use std::io::{ErrorKind, Write};
    static ANSWER: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let look = || {
        let listener = std::net::TcpListener::bind("127.0.0.1:0")?;
        let mut reader = std::net::TcpStream::connect(listener.local_addr()?)?;
        let mut writer = listener.accept()?.0;
        writer.set_nonblocking(true)?;
        while writer.write(&[0; 1 << 16]).is_ok() {}
        drop(writer);
        reader.set_read_timeout(Some(std::time::Duration::from_secs(10)))?;
        std::io::copy(&mut reader, &mut std::io::sink())
    };
    *ANSWER.get_or_init(|| look().is_err_and(|e: std::io::Error| matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut)))
}

pub fn tests_that_can_run(module: &Path) -> Vec<String> {
    let Some((name, left_out)) = READ_AFTER_THE_OTHER_END_IS_CLOSED.iter().find(|(name, _)| module == repository().join(name)) else { return vec![] };
    let text = std::fs::read_to_string(module).unwrap();
    let named = |l: &str| Some(l.strip_prefix("test \"")?.rsplit_once('"')?.0.to_owned());
    let (left, others): (Vec<String>, Vec<String>) = text.lines().filter_map(named).partition(|t| t == left_out);
    assert!(left.len() == 1 && others.iter().all(|t| !left_out.contains(&**t)), "{name} has no test \"{left_out}\", or others whose names are in it");
    if !closed_sockets_are_cut_off() {
        return vec![];
    }
    skipped(&format!("{name}: \"{left_out}\""), "this machine drops what a closed socket still has to send (a rule of its packet filter does), so who reads waits for ever");
    others
}

fn wait_for_room() {
    while std::env::var_os("DREAM_ROOM").is_some_and(|room| Path::new(&room).join("wait").exists()) {
        std::thread::sleep(std::time::Duration::from_millis(100));
    }
}

fn had_no_memory_for_it(e: &std::io::Error) -> bool {
    const NOT_ENOUGH_MEMORY: i32 = 8;
    const NO_MORE_CAN_BE_COMMITTED: i32 = 1455;
    cfg!(windows) && std::env::var_os("DREAM_ROOM").is_some() && matches!(e.raw_os_error(), Some(NOT_ENOUGH_MEMORY | NO_MORE_CAN_BE_COMMITTED))
}

fn was_short_of_memory_since(start: std::time::SystemTime) -> bool {
    let Some(room) = std::env::var_os("DREAM_ROOM") else { return false };
    std::fs::metadata(Path::new(&room).join("short")).and_then(|m| m.modified()).is_ok_and(|last| last >= start)
}

fn run_again(command: &Command, stood: &str) {
    let test = std::thread::current().name().filter(|n| *n != "main").map_or(String::new(), |n| format!(" [{n}]"));
    let words: Vec<_> = std::iter::once(command.get_program()).chain(command.get_args()).map(|w| w.to_string_lossy()).collect();
    let first: String = stood.lines().map(|l| format!("    {l}\n")).collect();
    let text = format!("\nRUN AGAIN: {}: the emulator stood still on a lock of its own in a child between fork and exec{test}\n  the first run:\n{first}", words.join(" ").replace('\n', " "));
    _ = std::io::Write::write_all(&mut std::io::stderr(), text.as_bytes());
}

fn output_unless_ended(command: &mut Command) -> std::io::Result<Option<Result<std::process::Output, patient::Stood>>> {
    let child = command.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    let what = format!("{command:?}");
    let Some(room) = std::env::var_os("DREAM_ROOM").map(PathBuf::from) else { return Ok(Some(patient::output_or_where_it_stood(child, &what, patient::LONGEST_REST))) };
    let [taken, ended] = ["taken", "ended"].map(|what| room.join(format!("{what}-{}", child.id())));
    std::fs::write(&taken, "")?;
    let output = patient::output_or_where_it_stood(child, &what, patient::LONGEST_REST);
    let _ = std::fs::remove_file(taken);
    Ok(std::fs::remove_file(ended).is_err().then_some(output))
}

pub fn execute(program: &Path, args: &[&str], stdin: &str) -> Ran {
    execute_with(program, args, stdin, |_| ())
}

pub fn with_a_folder_of_its_own<T>(args: &[&str], run: impl FnOnce(&[&str]) -> T) -> T {
    const FOLDER: &str = "{folder}";
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    if !args.iter().any(|a| a.starts_with(FOLDER)) {
        return run(args);
    }
    let folder = scratch().join(format!("folder-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    let named: Vec<String> = args.iter().map(|a| a.strip_prefix(FOLDER).map_or_else(|| a.to_string(), |rest| format!("{}{rest}", folder.to_str().unwrap()))).collect();
    let result = run(&named.iter().map(String::as_str).collect::<Vec<_>>());
    std::fs::remove_dir_all(&folder).unwrap();
    result
}

pub fn execute_with(program: &Path, args: &[&str], stdin: &str, prepare: impl FnOnce(&mut Command)) -> Ran {
    with_a_folder_of_its_own(args, |args| execute_there(program, args, stdin, prepare))
}

fn execute_there(program: &Path, args: &[&str], stdin: &str, prepare: impl FnOnce(&mut Command)) -> Ran {
    use std::io::{Seek, Write};
    let mut input = tempfile();
    input.write_all(stdin.as_bytes()).unwrap();
    let mut command = Command::new(program);
    if let Loader::At(place) = loader_of(program) {
        command.env("QEMU_LD_PREFIX", place);
    }
    command.args(args).current_dir(repository()).stdin(Stdio::from(input.try_clone().unwrap())).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text");
    command.envs(answer_of_a_closed_port().map(|code| ("DREAM_CLOSED_PORT", code.to_string())));
    prepare(&mut command);
    const LONGEST_WITHOUT_MEMORY: std::time::Duration = std::time::Duration::from_secs(600);
    let start = std::time::Instant::now();
    let mut has_stood = false;
    let output = loop {
        wait_for_room();
        input.rewind().unwrap();
        let began = std::time::SystemTime::now();
        match output_unless_ended(&mut command) {
            Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => std::thread::yield_now(),
            Err(e) if had_no_memory_for_it(&e) && start.elapsed() < LONGEST_WITHOUT_MEMORY => std::thread::sleep(std::time::Duration::from_millis(500)),
            r => {
                let output = match r.unwrap() {
                    Some(Err(stood)) if stood.is_of_the_emulator && !has_stood => {
                        has_stood = true;
                        run_again(&command, &stood.said);
                        continue;
                    }
                    Some(Err(stood)) => panic!("{}{}", if has_stood { "the second run after one that the emulator had stopped: " } else { "" }, stood.said),
                    Some(Ok(output)) => Some(output),
                    None => None,
                };
                if let Some(output) = output
                    && (output.status.success() || start.elapsed() > LONGEST_WITHOUT_MEMORY || !was_short_of_memory_since(began))
                {
                    break output;
                }
            }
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

enum Loader {
    Own,
    At(&'static str),
    Missing,
}

fn loader_of(program: &Path) -> Loader {
    const LOADERS: [(&str, &str); 2] = [("lib/ld-linux-aarch64.so.1", "/usr/aarch64-linux-gnu"), ("lib/ld-linux-riscv64-lp64d.so.1", "/usr/riscv64-linux-gnu")];
    if !cfg!(all(target_arch = "x86_64", target_os = "linux")) || program == Path::new(env!("CARGO_BIN_EXE_dream")) {
        return Loader::Own;
    }
    let bytes = std::fs::read(program).unwrap_or_default();
    let needs = |name: &str| bytes.starts_with(b"\x7fELF") && bytes[..bytes.len().min(4096)].windows(name.len()).any(|w| w == name.as_bytes());
    match LOADERS.into_iter().find(|(name, _)| needs(name)) {
        Some((name, _)) if Path::new("/").join(name).exists() => Loader::Own,
        Some((name, of_the_cross_compiler)) if Path::new(of_the_cross_compiler).join(name).exists() => Loader::At(of_the_cross_compiler),
        Some(_) => Loader::Missing,
        None => Loader::Own,
    }
}

pub fn lacks(program: &Path) -> Option<String> {
    matches!(loader_of(program), Loader::Missing).then(|| "this system has no C library for its machine (the packages libc6-arm64-cross and libc6-riscv64-cross do)".into())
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

pub struct Proven {
    pub cache: String,
    pub program: String,
    _alone: std::fs::File,
}

fn copy_folder(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in from.read_dir().unwrap().map(|e| e.unwrap()) {
        let to = to.join(entry.file_name());
        if entry.path().is_dir() { copy_folder(&entry.path(), &to) } else { _ = std::fs::copy(entry.path(), to).unwrap() }
    }
}

pub fn proven(program: &str) -> Option<Proven> {
    let within = |folder: &&Path| repository().join(folder).join("dream.proofs").exists();
    let folder = Path::new(program).ancestors().take(2).find(within).filter(|_| program.starts_with("examples/"))?;
    let place = Path::new(env!("CARGO_TARGET_TMPDIR")).join("proven");
    std::fs::create_dir_all(&place).unwrap();
    let alone = std::fs::File::create(place.join("alone")).unwrap();
    alone.lock().unwrap();
    let again = |folder: &Path| {
        let _ = std::fs::remove_dir_all(place.join(folder));
        copy_folder(&repository().join(folder), &place.join(folder));
    };
    static PACKAGES: std::sync::Once = std::sync::Once::new();
    PACKAGES.call_once(|| {
        std::fs::write(place.join("dream.toml"), "[workspace]\nmembers = [\"packages\", \"examples\"]\n").unwrap();
        again(Path::new("packages"));
    });
    again(folder);
    let program = place.join(program).to_str().unwrap().to_owned();
    Some(Proven { cache: format!("--cache={}", place.join("store").to_str().unwrap()), program, _alone: alone })
}

pub enum Verdict {
    Passed,
    Pending,
    Skipped(String),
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
    if e.stdout.is_none() {
        for (left_out, why) in ran.stdout.lines().filter_map(|l| l.strip_prefix("SKIPPED: ")?.split_once(": ")) {
            skipped(&format!("{what}: {left_out}"), why);
        }
    }
    wrong.extend(e.stderr.iter().filter(|s| !ran.stderr.contains(*s)).map(|s| format!("stderr lacks `{s}`")));
    if wrong.is_empty() { Ok(()) } else { Err(format!("{what}: {}\n--- stderr\n{}", wrong.join("\n"), ran.stderr)) }
}

pub fn is_wanted(name: &str) -> bool {
    static WANTED: OnceLock<String> = OnceLock::new();
    WANTED.get_or_init(|| std::env::var("DREAM_TEST").unwrap_or_default()).split(',').any(|part| name.contains(part))
}

pub fn few_at_once<T: Send>(most: usize, n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let turns = || std::iter::repeat_with(|| next.fetch_add(1, Ordering::Relaxed)).take_while(|i| *i < n);
    let mut all: Vec<(usize, T)> = par_map_large(most.min(n), |_| turns().map(|i| (i, f(i))).collect::<Vec<_>>()).into_iter().flatten().collect();
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

pub fn summarize(what: &str, cases: &[PathBuf], check: impl Fn(&Path) -> Verdict + Sync) {
    summarize_few_at_once(usize::MAX, what, cases, check);
}

pub fn summarize_few_at_once(most: usize, what: &str, cases: &[PathBuf], check: impl Fn(&Path) -> Verdict + Sync) {
    let cases: Vec<_> = cases.iter().filter(|c| is_wanted(c.to_str().unwrap())).collect();
    let verdicts = few_at_once(most, cases.len(), |i| check(cases[i]));
    let pending = verdicts.iter().filter(|v| matches!(v, Verdict::Pending)).count();
    let failures: Vec<&str> = verdicts.iter().filter_map(|v| if let Verdict::Failed(m) = v { Some(m.as_str()) } else { None }).collect();
    let mut left_out: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (case, verdict) in cases.iter().zip(&verdicts) {
        if let Verdict::Skipped(why) = verdict {
            left_out.entry(why).or_default().push(case.strip_prefix(repository()).unwrap().to_str().unwrap());
        }
    }
    for (why, names) in &left_out {
        skipped(&format!("{} of {} {what}", names.len(), cases.len()), &format!("{why}: {}", names.join(" ")));
    }
    let missing: usize = left_out.values().map(Vec::len).sum();
    println!("{what}: {} passed, {} failed, {missing} skipped, {pending} waiting for unfinished phases", cases.len() - pending - missing - failures.len(), failures.len());
    assert!(failures.is_empty(), "{} of {} {what} failed\n\n{}", failures.len(), cases.len(), failures.join("\n\n"));
}

fn used_by(module: &Path) -> Vec<PathBuf> {
    let text = std::fs::read_to_string(module).unwrap();
    let names = text.lines().filter_map(|l| l.strip_prefix("use ")).filter(|n| !n.starts_with("std."));
    let found = names.filter_map(|name| {
        let name = name.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '.').next()?.trim_end_matches('.');
        let ends = name.match_indices('.').map(|m| m.0).chain([name.len()]).collect::<Vec<_>>();
        module.ancestors().skip(1).take_while(|d| *d != repository()).find_map(|d| ends.iter().rev().map(|end| d.join(name[..*end].replace('.', "/") + ".dream")).find(|p| p.is_file()))
    });
    found.collect()
}

pub fn once_per_circle(modules: Vec<PathBuf>, most: usize) -> Vec<PathBuf> {
    if std::env::var_os("DREAM_TEST").is_some() {
        return modules;
    }
    let mut uses: BTreeMap<PathBuf, Vec<PathBuf>> = BTreeMap::new();
    let mut reached: BTreeMap<&PathBuf, Vec<PathBuf>> = BTreeMap::new();
    let std = repository().join("std");
    for module in modules.iter().filter(|m| !m.starts_with(&std)) {
        let mut all = vec![module.clone()];
        let mut at = 0;
        while at < all.len() {
            let next = uses.entry(all[at].clone()).or_insert_with_key(|m| used_by(m)).clone();
            next.into_iter().for_each(|n| if !all.contains(&n) { all.push(n) });
            at += 1;
        }
        reached.insert(module, all);
    }
    let are_in_a_circle = |a: &PathBuf, b: &PathBuf| a == b || reached.get(a).is_some_and(|r| r.contains(b)) && reached.get(b).is_some_and(|r| r.contains(a));
    let mut once: Vec<(&PathBuf, usize)> = vec![];
    for module in &modules {
        match once.iter_mut().find(|(first, _)| are_in_a_circle(first, module)) {
            Some((_, times)) => *times += 1,
            None => once.push((module, 1)),
        }
    }
    once.into_iter().flat_map(|(m, times)| std::iter::repeat_n(m.clone(), times.min(most))).collect()
}

pub fn belongs_to_a_program(path: &Path) -> bool {
    path.file_name().unwrap() != "main.dream" && path.ancestors().skip(1).any(|d| d.join("main.dream").exists())
}
