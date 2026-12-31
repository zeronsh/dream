#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

mod common;
#[path = "common/wine.rs"]
mod wine;

use common::cases::*;
use std::io::{Seek, Write};
use std::path::{Path, PathBuf};
use std::process::{Output, Stdio};
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::Duration;

const FAILED: &str = "FAILED ";
const SAID_BY_WINE: &str = "wine client error:";
const BEYOND_WINE: [(&str, &str); 21] = [
    ("std/os.dream: a recent time is close to now and never after it", "its clocks do not agree"),
    ("std/os.dream: a walk is in the order of the paths, and a listing in the order of the names", "it does not walk through folders so deep"),
    ("std/os.dream: links, modes and times", "it does not tell where a link leads"),
    ("std/process.dream: a child with a screen", "its program for commands ends with another status on a screen"),
    ("std/process.dream: children on Windows", "it has no sort.exe"),
    ("std/process.dream: what is given to a batch file is not run", "its program for commands does not keep a percent sign"),
    ("tests/run/a_file_never_takes_the_place_of_a_closed_stream.dream", "it does not copy a file as Windows does"),
    ("tests/run/a_limit_of_an_answer_longer_than_the_system_counts.dream", "it refuses the longest time for an answer"),
    ("tests/run/interrupts_while_reading.dream", "it has no screen for a child"),
    ("tests/std/kept_by_threads.dream: a program that rests gives back what its threads keep, or uses it again where memory never shrinks", "it counts what a process holds another way"),
    ("tests/std/kept_by_threads.dream: threads that had their peaks in turn keep one of them together", "it counts what a process holds another way"),
    ("tests/std/net_of_systems.dream: a local socket carries bytes, knows its peer and takes its name away", "it has no local sockets"),
    ("tests/std/net_of_systems.dream: a group of listeners hears one message", "it joins no group by the number of a network"),
    ("tests/std/net_of_systems.dream: settings of sockets", "it lacks some of the settings"),
    ("tests/std/net_of_systems.dream: the name of a server that is gone is taken over, that of a file is not", "it has no local sockets"),
    ("tests/std/system_files.dream: a temporary file has no name", "it tells nothing of a file without a name"),
    ("tests/std/system_files.dream: copies are whole, keep the mode and never empty their source", "it does not copy a file as Windows does"),
    ("tests/std/system_files.dream: holes take no space and are skipped", "it makes no holes in files"),
    ("tests/std/system_files.dream: the copy of a file with holes holds the same and takes no more room", "it does not copy a file as Windows does"),
    ("tests/std/threads_and_locks.dream: cores", "it sends no thread to a core that the test was not given"),
    ("tests/std/threads_and_locks.dream: threads have names", "it shows the folder /proc of Linux"),
];

fn without_wine(line: &str) -> &str {
    line.strip_prefix(SAID_BY_WINE).and_then(|l| l.split_once(": ")).map_or(line, |(_, rest)| without_wine(rest))
}

fn why_not(name: &str, said: &str) -> Option<String> {
    let lacked = said.split_once(" to unimplemented function ").and_then(|(_, rest)| rest.split_once(", aborting")).map(|(function, _)| format!("it lacks {function}"));
    lacked.or_else(|| BEYOND_WINE.iter().find(|b| b.0 == name).map(|b| b.1.to_owned()))
}

fn run(program: &Path, args: &[&str], stdin: &str) -> Ran {
    let mut input = tempfile();
    input.write_all(stdin.as_bytes()).unwrap();
    input.rewind().unwrap();
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let folder = scratch().join(format!("wine-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    std::fs::create_dir_all(&folder).unwrap();
    let on_windows = format!("Z:{}", folder.to_str().unwrap().replace('/', "\\"));
    let Output { status, stdout, stderr } = wine::ran(wine::on_windows(program).args(args).env(wine::OWN_TEMPORARY_FOLDER, on_windows).current_dir(repository()).stdin(Stdio::from(input)).env("NO_COLOR", "1"));
    let _ = std::fs::remove_dir_all(&folder);
    let text = |bytes: Vec<u8>| String::from_utf8_lossy(&bytes).into_owned();
    Ran { exit: status.code().unwrap_or(-1), stdout: text(stdout), stderr: text(stderr) }
}

fn of_a_program(relative: &str, what: &str, ran: &Ran, mut e: Expectation) -> Verdict {
    const WHAT_UNIX_SEES_OF_A_STATUS: i32 = 255;
    e.exit &= WHAT_UNIX_SEES_OF_A_STATUS;
    match compare(what, ran, &e) {
        Ok(()) => Verdict::Passed,
        Err(wrong) => why_not(relative, &ran.stderr).map_or(Verdict::Failed(wrong), |why| Verdict::Skipped(format!("wine is no Windows there, {why}"))),
    }
}

fn of_tests(relative: &str, what: &str, program: &Path) -> Verdict {
    let all = run(program, &[], "");
    if all.exit == 0 {
        return Verdict::Passed;
    }
    let count = all.stderr.lines().rev().find_map(|l| l.split(", ").find_map(|part| part.strip_suffix(" failed")?.parse::<usize>().ok()));
    let failed: Vec<&str> = all.stderr.lines().filter_map(|l| without_wine(l).strip_prefix(FAILED)).collect();
    if failed.is_empty() || count != Some(failed.len()) {
        return Verdict::Failed(format!("{what}: exit status {}\n{}{}", all.exit, all.stdout, all.stderr));
    }
    let mut wrong = vec![];
    for name in failed {
        let alone = run(program, &[name], "");
        if alone.exit == 0 {
            skipped(&format!("{what}: {name}"), "it fails beside others and passes alone, wine is slow at what it waits for");
        } else if let Some(why) = why_not(&format!("{relative}: {name}"), &alone.stderr) {
            skipped(&format!("{what}: {name}"), &format!("wine is no Windows there, {why}"));
        } else {
            wrong.push(format!("{what}: {name}: exit status {}\n{}{}", alone.exit, alone.stdout, alone.stderr));
        }
    }
    if wrong.is_empty() { Verdict::Passed } else { Verdict::Failed(wrong.join("\n")) }
}

fn programs_and_std_run_under_wine(mode: &str) {
    if !wine::runs_windows() {
        return skipped("programs and tests of std on Windows", "this system has no wine");
    }
    let jobs: Vec<PathBuf> = cases("tests/run", "dream", true).into_iter().chain(["std", "tests/std"].into_iter().flat_map(|d| cases(d, "dream", false))).collect();
    summarize(&format!("programs under wine {mode}"), &jobs, |path| {
        let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
        let expected = std::fs::read_to_string(path.with_extension("expect")).ok().map(|text| Expectation::parse(&text));
        if expected.as_ref().is_some_and(|e| e.needs_unix) {
            return Verdict::Skipped("only a Unix has what it uses".into());
        }
        let output = scratch().join(format!("{}{mode}.exe", relative.replace('/', "-")));
        let _ = std::fs::remove_file(&output);
        let command: &[&str] = if expected.is_some() { &["build", "--no-cache"] } else { &["test", "--no-run", "--no-cache"] };
        let built = compiler(&[command, &["--locked", "--target=x86_64-windows", mode, relative, "-o", output.to_str().unwrap()]].concat());
        if built.exit != 0 {
            return Verdict::Failed(format!("{relative} {mode}: does not compile for Windows\n{}", built.stderr));
        }
        if !output.exists() {
            return Verdict::Passed;
        }
        let what = format!("{relative} {mode} under wine");
        let verdict = match expected {
            Some(e) => of_a_program(relative, &what, &with_a_folder_of_its_own(&e.args.iter().map(String::as_str).collect::<Vec<_>>(), |args| run(&output, args, &e.stdin)), e),
            None => of_tests(relative, &what, &output),
        };
        let _ = std::fs::remove_file(&output);
        verdict
    });
}

#[test]
fn programs_and_std_to_debug_run_under_wine() {
    programs_and_std_run_under_wine("--debug");
}

#[test]
fn fast_programs_and_std_run_under_wine() {
    programs_and_std_run_under_wine("--release");
}

#[test]
fn a_program_without_an_end_is_ended_by_its_work_or_its_rest() {
    if !wine::runs_windows() {
        return skipped("programs without an end on Windows", "this system has no wine");
    }
    let (work, rest) = (Duration::from_secs(2), Duration::from_secs(2));
    let turns = "    let on = Atomic.new(1u32)\n    while on.load() == 1 {}\n";
    let sleeps = "    Io.sleep(seconds(1000))?\n";
    let ends = "    Io.sleep(seconds(1))?\n    Out.println(\"done\")\n";
    for (name, body, exit, says) in [("turns", turns, 124, "after 2s of work"), ("sleeps", sleeps, 124, "nothing of it worked for 2s"), ("ends", ends, 0, "")] {
        let source = scratch().join(format!("without_an_end_{name}.dream"));
        let program = source.with_extension("exe");
        std::fs::write(&source, format!("use std.sync.Atomic\nuse std.time.seconds\n\nfn main()\n    needs Io, Alloc, Out\n    fails Cancelled\n{{\n{body}}}\n")).unwrap();
        let built = compiler(&["build", "--no-cache", "--target=x86_64-windows", source.to_str().unwrap(), "-o", program.to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{name}: {}", built.stderr);
        let Output { status, stdout, stderr } = wine::ran_within(&mut wine::on_windows(&program), work, rest);
        let stderr = String::from_utf8_lossy(&stderr);
        assert!(status.code() == Some(exit) && stderr.contains(says) && (exit != 0) == stdout.is_empty(), "{name}: {status:?} {stderr}");
        assert_eq!(name == "sleeps", stderr.contains(&format!(" in without_an_end_{name} (+0x")), "{name}: {stderr}");
        let called = program.file_name().unwrap().to_str().unwrap().as_bytes();
        let left = std::fs::read_dir("/proc").unwrap().flatten().filter_map(|e| std::fs::read(e.path().join("cmdline")).ok());
        assert!(!left.into_iter().any(|c| c.windows(called.len()).any(|w| w == called) && c.contains(&b'\\')), "{name} still runs");
    }
}

#[test]
fn what_is_beyond_wine_is_there() {
    for (name, _) in BEYOND_WINE {
        let (file, test) = name.split_once(": ").map_or((name, None), |(file, test)| (file, Some(test)));
        let text = std::fs::read_to_string(repository().join(file)).unwrap_or_else(|e| panic!("{file}: {e}"));
        assert!(test.is_none_or(|t| text.contains(&format!("\ntest \"{t}\""))), "{file} has no test {test:?}");
    }
}

#[test]
fn what_wine_says_before_a_test_that_failed_hides_it_not() {
    let names = ["FAILED children on Windows", "wine client error:9f0: FAILED children on Windows", "wine client error:dd4: wine client error:70c: FAILED children on Windows"].map(|l| without_wine(l).strip_prefix(FAILED));
    assert_eq!(names, [Some("children on Windows"); 3]);
    assert_eq!(without_wine("wine client error:9f0: partial wakeup read 0"), "partial wakeup read 0");
}
