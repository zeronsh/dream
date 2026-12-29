#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[path = "common/ended.rs"]
mod ended;
#[path = "common/skipped.rs"]
mod told;
#[path = "common/patient.rs"]
mod patient;

use dream_base::par::par_map;
use ended::Started;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{CStr, CString};
use std::io::BufReader;
use std::os::fd::{FromRawFd, OwnedFd};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use told::skipped;

const TRACE_ME: i64 = 0;
const PEEK_TEXT: i64 = 1;
const PEEK_USER: i64 = 3;
const POKE_TEXT: i64 = 4;
const POKE_USER: i64 = 6;
const CONTINUE: i64 = 7;
const SINGLE_STEP: i64 = 9;
const NEXT_CALL: i64 = 24;
const RESULT: usize = 10 * 8;
const NUMBER: usize = 15 * 8;
const LENGTH: usize = 12 * 8;
const FIRST: usize = 14 * 8;
const SECOND: usize = 13 * 8;
const INSTRUCTION_POINTER: usize = 16 * 8;
const STACK_POINTER: usize = 19 * 8;
const BREAKPOINT: usize = 0xcc;
const TRAP: i32 = 5;
const READING_THE_CLOCK: usize = 54;
const SYSCALL: [u8; 2] = [0x0f, 0x05];
const ENTERS: i64 = -38;
const REPEATS: usize = 8;
const STEPPED: usize = 100_000;
const ATTEMPTS: usize = 7;
const CLOSE: i64 = 3;

unsafe extern "C" {
    fn ptrace(request: i64, pid: i32, address: usize, data: usize) -> i64;
    fn alarm(seconds: u32) -> u32;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn setxattr(path: *const i8, name: *const i8, value: *const u8, size: usize, flags: i32) -> i32;
    fn getxattr(path: *const i8, name: *const i8, value: *mut u8, size: usize) -> isize;
    fn syscall(number: i64, ...) -> i64;
    fn signal(number: i32, how: usize) -> usize;
}

const RING_SETUP: i64 = 425;
const ASKED_FOR_A_RING: usize = 40;

fn ring_of_std() -> std::io::Result<OwnedFd> {
    let source = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/ring.dream")).unwrap();
    let number = |name: &str| {
        let text = source.lines().find_map(|l| l.strip_prefix(&format!("const {name}: u32 = "))).unwrap();
        text.strip_prefix("0x").map_or_else(|| text.parse(), |digits| u32::from_str_radix(digits, 16)).unwrap()
    };
    let mut parameters = [0u32; 30];
    (parameters[1], parameters[2]) = (number("COMPLETIONS"), number("SETUP_FLAGS"));
    let ring = unsafe { syscall(RING_SETUP, number("ENTRIES") as usize, parameters.as_mut_ptr()) };
    if ring < 0 { Err(std::io::Error::last_os_error()) } else { Ok(unsafe { OwnedFd::from_raw_fd(ring as i32) }) }
}

fn waits_for_a_ring() -> std::io::Result<()> {
    for _ in 0..ASKED_FOR_A_RING {
        if ring_of_std().is_ok() {
            return Ok(());
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    ring_of_std().map(drop)
}

const KEPT: [&CStr; 2] = [c"user.origin", c"system.posix_acl_access"];

fn mark(path: &Path) {
    let path = CString::new(path.to_str().unwrap()).unwrap();
    let rights: Vec<u8> = [(1u16, 6u16, u32::MAX), (2, 4, 1234), (4, 4, u32::MAX), (16, 6, u32::MAX), (32, 0, u32::MAX)].iter().flat_map(|(tag, may, who)| [&tag.to_le_bytes()[..], &may.to_le_bytes(), &who.to_le_bytes()].concat()).collect();
    for (name, value) in KEPT.iter().zip([b"elsewhere".to_vec(), [&2u32.to_le_bytes()[..], &rights].concat()]) {
        unsafe { setxattr(path.as_ptr(), name.as_ptr(), value.as_ptr(), value.len(), 0) };
    }
}

fn marks(path: &Path) -> Vec<Vec<u8>> {
    let path = CString::new(path.to_str().unwrap()).unwrap();
    let read = |name: &&CStr| {
        let mut value = vec![0; 256];
        let size = unsafe { getxattr(path.as_ptr(), name.as_ptr(), value.as_mut_ptr(), value.len()) };
        value.truncate(size.max(0) as usize);
        value
    };
    KEPT.iter().map(read).collect()
}

#[derive(Default)]
struct Ran {
    instructions: usize,
    calls: BTreeMap<i64, usize>,
}

fn part_of_the_kernel(pid: i32) -> std::ops::Range<usize> {
    let maps = std::fs::read_to_string(format!("/proc/{pid}/maps")).unwrap();
    let place = maps.lines().find(|l| l.ends_with("[vdso]")).and_then(|l| l.split(' ').next()?.split_once('-'));
    place.map_or(0..0, |(from, to)| usize::from_str_radix(from, 16).unwrap()..usize::from_str_radix(to, 16).unwrap())
}

fn let_the_kernel_answer(pid: i32) {
    let ask = |request, at, value| unsafe { ptrace(request, pid, at, value) };
    let back = ask(PEEK_TEXT, ask(PEEK_USER, STACK_POINTER, 0) as usize, 0) as usize;
    let code = ask(PEEK_TEXT, back, 0) as usize;
    assert_eq!(ask(POKE_TEXT, back, code & !0xff | BREAKPOINT), 0);
    let mut signal = 0;
    loop {
        assert_eq!(ask(CONTINUE, 0, signal), 0);
        let mut raw = 0;
        assert_eq!(unsafe { waitpid(pid, &mut raw, 0) }, pid);
        match std::process::ExitStatus::from_raw(raw).stopped_signal() {
            Some(TRAP) => break,
            Some(other) => signal = other as usize,
            None => panic!("a program ended while it read the clock"),
        }
    }
    assert_eq!(ask(PEEK_USER, INSTRUCTION_POINTER, 0) as usize, back + 1);
    assert_eq!(ask(POKE_TEXT, back, code), 0);
    assert_eq!(ask(POKE_USER, INSTRUCTION_POINTER, back), 0);
}

fn run(program: &Path, args: &[&str], folder: &Path, stepping: bool) -> Ran {
    let mut command = Command::new(program);
    command.args(args).current_dir(folder).env_clear().env("PATH", "/usr/bin:/bin").stdin(Stdio::null()).stdout(Stdio::null());
    unsafe {
        command.pre_exec(|| if ptrace(TRACE_ME, 0, 0, 0) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
    }
    let pid = command.spawn().unwrap().id() as i32;
    let mut ran = Ran::default();
    let mut signal = 0;
    let mut started = false;
    let mut kernel = 0..0;
    loop {
        let mut raw = 0;
        assert_eq!(unsafe { waitpid(pid, &mut raw, 0) }, pid);
        let status = std::process::ExitStatus::from_raw(raw);
        let Some(stopped) = status.stopped_signal() else {
            let there = args.last().map(|f| std::fs::read_dir(folder.join(f)).map(|d| d.count()));
            assert!(status.success(), "{} {args:?}: {status}, stepping {stepping}, files there: {there:?}", program.display());
            return ran;
        };
        let word = |at| unsafe { ptrace(PEEK_USER, pid, at, 0) };
        if stopped != TRAP {
            signal = stopped as usize;
        } else if stepping {
            if !started {
                kernel = part_of_the_kernel(pid);
            }
            if kernel.contains(&(word(INSTRUCTION_POINTER) as usize)) {
                let_the_kernel_answer(pid);
                ran.instructions += READING_THE_CLOCK;
            }
            let code = unsafe { ptrace(PEEK_TEXT, pid, word(INSTRUCTION_POINTER) as usize, 0) }.to_le_bytes();
            ran.instructions += 1;
            if code[..2] == SYSCALL {
                *ran.calls.entry(word(RESULT)).or_default() += 1;
            }
        } else if started && word(RESULT) == ENTERS {
            *ran.calls.entry(word(NUMBER)).or_default() += 1;
        }
        started = true;
        assert_eq!(unsafe { ptrace(if stepping { SINGLE_STEP } else { NEXT_CALL }, pid, 0, signal) }, 0);
        signal = 0;
    }
}

const NAMES: &[(i64, &str)] = &[
    (0, "read"),
    (1, "write"),
    (3, "close"),
    (5, "fstat"),
    (8, "lseek"),
    (7, "poll"),
    (9, "mmap"),
    (10, "mprotect"),
    (11, "munmap"),
    (13, "sigaction"),
    (14, "sigprocmask"),
    (17, "pread"),
    (18, "pwrite"),
    (20, "writev"),
    (28, "madvise"),
    (33, "dup2"),
    (41, "socket"),
    (42, "connect"),
    (44, "sendto"),
    (45, "recvfrom"),
    (54, "setsockopt"),
    (56, "clone"),
    (57, "fork"),
    (61, "wait4"),
    (72, "fcntl"),
    (82, "rename"),
    (83, "mkdir"),
    (84, "rmdir"),
    (77, "ftruncate"),
    (87, "unlink"),
    (97, "getrlimit"),
    (131, "sigaltstack"),
    (158, "arch_prctl"),
    (217, "getdents"),
    (228, "clock_gettime"),
    (231, "exit_group"),
    (257, "openat"),
    (262, "newfstatat"),
    (263, "unlinkat"),
    (288, "accept4"),
    (293, "pipe2"),
    (318, "getrandom"),
    (326, "copy_file_range"),
    (328, "pwritev2"),
    (332, "statx"),
    (437, "openat2"),
    (439, "faccessat2"),
    (425, "ring_setup"),
    (426, "ring_enter"),
];

fn named(calls: &BTreeMap<i64, usize>) -> String {
    let name = |n: &i64| NAMES.iter().find(|x| x.0 == *n).map_or(format!("call-{n}"), |x| x.1.into());
    let mut parts: Vec<String> = calls.iter().filter(|c| *c.1 > 0).map(|(n, times)| if *times == 1 { name(n) } else { format!("{}*{times}", name(n)) }).collect();
    parts.sort();
    parts.join(" ")
}

fn build(folder: &Path, source: &Path) -> PathBuf {
    let output = folder.join(source.file_stem().unwrap());
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--release", "--no-cache", "-o"]).arg(&output).arg(source).output().unwrap();
    assert!(built.status.success(), "{} does not compile\n{}", source.display(), String::from_utf8_lossy(&built.stderr));
    output
}

fn prepare(folder: &Path) {
    let _ = std::fs::remove_dir_all(folder);
    std::fs::create_dir_all(folder.join("many")).unwrap();
    std::fs::write(folder.join("small"), [b'x'; 100]).unwrap();
    std::fs::write(folder.join("large"), vec![b'x'; 1 << 20]).unwrap();
    (0..50).for_each(|i| std::fs::write(folder.join(format!("many/file{i}")), "").unwrap());
    let tree = folder.join("tree");
    std::fs::create_dir(&tree).unwrap();
    let make_folder = |place: &Path| std::fs::create_dir(place).unwrap();
    for name in fill_in_order(&tree, 3, make_folder, |place| std::fs::remove_dir(place).unwrap()) {
        fill_in_order(&tree.join(name), 4, |place| std::fs::write(place, "").unwrap(), |place| std::fs::remove_file(place).unwrap());
    }
}

fn listed(folder: &Path) -> Vec<String> {
    std::fs::read_dir(folder).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect()
}

fn fill_in_order(folder: &Path, count: usize, make: impl Fn(&Path), remove: impl Fn(&Path)) -> Vec<String> {
    let all = || ('a'..='z').map(String::from);
    for upwards in [true, false] {
        let make_all = |names: &[String]| {
            let place = |i: usize| folder.join(&names[if upwards { i } else { names.len() - 1 - i }]);
            (0..names.len()).for_each(|i| make(&place(i)));
        };
        make_all(&all().collect::<Vec<_>>());
        let seen = listed(folder);
        all().for_each(|name| remove(&folder.join(name)));
        let mut rising: Vec<Vec<String>> = vec![];
        for name in seen {
            let before = rising.iter().filter(|r| r[r.len() - 1] < name).max_by_key(|r| r.len()).cloned().unwrap_or_default();
            rising.push([before, vec![name]].concat());
        }
        let Some(names) = rising.into_iter().find(|r| r.len() == count) else { continue };
        make_all(&names);
        if listed(folder) == names {
            return names;
        }
        names.iter().for_each(|name| remove(&folder.join(name)));
    }
    panic!("no {count} names are listed in the order of their letters in {}", folder.display());
}

#[test]
fn what_reaches_the_system_stays_within_its_budget() {
    let own = Path::new(env!("CARGO_MANIFEST_DIR"));
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("system");
    prepare(&folder);
    let operations = build(&folder, &own.join("../../bench/system/system.dream"));
    let hello = build(&folder, &own.join("tests/system/hello.dream"));
    let budgets = std::fs::read_to_string(own.join("tests/system/budgets")).unwrap();
    let lines: Vec<&str> = budgets.lines().collect();
    let names: BTreeSet<&str> = lines.iter().filter_map(|l| l.split(' ').next()).collect();
    assert_eq!(names.len(), lines.len(), "an operation has two budgets");
    let filter = std::env::var("DREAM_TEST").unwrap_or_default();
    let rows = par_map(lines.len(), 1, |i| {
        let mut words = lines[i].split(' ');
        let (name, most) = (words.next().unwrap(), words.next().unwrap().parse::<usize>().unwrap());
        if !name.contains(&filter) {
            return (String::new(), false);
        }
        let wanted = words.collect::<Vec<_>>().join(" ");
        let place = format!("home/someone/projects/program/target/{name}");
        let at_first = (STEPPED / most).clamp(2, 64);
        let mut row = (String::new(), true);
        for attempt in 0..ATTEMPTS {
            let stepped = (at_first >> attempt).max(1);
            let (instructions, calls) = if name == "hello" {
                let ran = run(&hello, &[], &folder, true);
                (ran.instructions, ran.calls)
            } else {
                prepare(&folder.join(&place));
                let run = |n: usize, stepping| run(&operations, &[name, &n.to_string(), &place], &folder, stepping);
                let [few, many] = [1, REPEATS + 1].map(|n| run(n, false));
                let calls = many.calls.iter().map(|(n, times)| (*n, (times - few.calls.get(n).unwrap_or(&0).min(times)) / REPEATS)).collect();
                let [least, most] = [1, stepped + 1].map(|n| run(n, true).instructions);
                (most.saturating_sub(least) / stepped, calls)
            };
            let calls = named(&calls);
            let verdict = if calls != wanted { "OTHER CALLS" } else if instructions > most { "SLOWER" } else { "" };
            row = (format!("{name} {instructions} {calls} {verdict}"), !verdict.is_empty());
            if !row.1 {
                break;
            }
            if wanted.contains("ring_")
                && let Err(why) = waits_for_a_ring()
            {
                skipped(&format!("the budget of `{name}`"), &format!("NOT MEASURED, the system gives no io_uring: {why}"));
                row = (format!("{name} NOT MEASURED"), false);
                break;
            }
        }
        row
    });
    let _ = std::fs::remove_dir_all(&folder);
    let table: Vec<&str> = rows.iter().map(|r| r.0.as_str()).collect();
    println!("{}", table.join("\n"));
    assert!(rows.iter().all(|r| !r.1), "more reaches the system than tests/system/budgets allows, or something else\n{}", table.join("\n"));
}

fn failing_once(program: &Path, folder: &Path, refused: Option<(usize, i64)>, may_fail: fn(i64) -> bool) -> (String, usize) {
    let _ = std::fs::remove_dir_all(folder);
    std::fs::create_dir_all(folder).unwrap();
    std::fs::write(folder.join("input"), "first\nsecond line\nlast").unwrap();
    let place = |name| std::fs::File::options().write(true).create(true).truncate(true).open(folder.join(name)).unwrap();
    let mut command = Command::new(program);
    command.current_dir(folder).env_clear().stdin(std::fs::File::open(folder.join("input")).unwrap()).stdout(place("said")).stderr(place("errors"));
    unsafe {
        command.pre_exec(|| if ptrace(TRACE_ME, 0, 0, 0) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
    }
    let pid = command.spawn().unwrap().id() as i32;
    let (mut started, mut count, mut is_refused) = (false, 0, false);
    loop {
        let mut raw = 0;
        assert_eq!(unsafe { waitpid(pid, &mut raw, 0) }, pid);
        let status = std::process::ExitStatus::from_raw(raw);
        if status.stopped_signal().is_none() {
            let read = |name| std::fs::read_to_string(folder.join(name)).unwrap();
            return (format!("{}{}{status}", read("said"), read("errors")), count);
        }
        let word = |at| unsafe { ptrace(PEEK_USER, pid, at, 0) };
        let set = |at, to: i64| assert_eq!(unsafe { ptrace(POKE_USER, pid, at, to as usize) }, 0);
        if started && is_refused {
            set(RESULT, refused.unwrap().1);
            is_refused = false;
        } else if started && word(RESULT) == ENTERS && may_fail(word(NUMBER)) {
            if refused.is_some_and(|r| r.0 == count) {
                set(NUMBER, -1);
                is_refused = true;
            }
            count += 1;
        }
        started = true;
        assert_eq!(unsafe { ptrace(NEXT_CALL, pid, 0, 0) }, 0);
    }
}

#[test]
fn a_call_that_was_interrupted_or_not_ready_is_made_again_and_nothing_is_done_twice() {
    const INTERRUPTED: i64 = -4;
    const NOT_READY: i64 = -11;
    let own = Path::new(env!("CARGO_MANIFEST_DIR"));
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("interrupted");
    prepare(&folder);
    let program = build(&folder, &own.join("tests/system/interrupted.dream"));
    for (error, may_fail) in [
        (INTERRUPTED, (|n| [0, 1, 17, 18, 20, 73, 77, 257, 285, 296, 326, 328].contains(&n)) as fn(i64) -> bool),
        (NOT_READY, |n| [0, 1].contains(&n)),
    ] {
        let (expected, calls) = failing_once(&program, &folder.join("whole"), None, may_fail);
        assert!(expected.starts_with("false true 30 one two three ") && calls > 5, "{calls} calls, {expected}");
        let wrong: Vec<String> = par_map(calls, 1, |k| {
            let said = failing_once(&program, &folder.join(format!("{error}.{k}")), Some((k, error)), may_fail).0;
            if said == expected { String::new() } else { format!("call {k} with {error}: {said}") }
        });
        assert!(wrong.iter().all(String::is_empty), "{expected}\n{}", wrong.join("\n"));
    }
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn an_output_without_room_is_said() {
    let own = Path::new(env!("CARGO_MANIFEST_DIR"));
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("no-room");
    prepare(&folder);
    let hello = build(&folder, &own.join("tests/system/hello.dream"));
    let done = Command::new(&hello).stdout(std::fs::File::options().write(true).open("/dev/full").unwrap()).output().unwrap();
    assert_eq!((done.status.code(), String::from_utf8_lossy(&done.stderr).as_ref()), (Some(1), "error: the output is cut off: no space left on device\n"));
    let _ = std::fs::remove_dir_all(&folder);
}

#[derive(Clone, Copy)]
enum Counts {
    InFolder(fn(i64) -> bool),
    BetweenMarks(fn(i64) -> bool),
}

#[derive(Clone, Copy, Debug)]
enum Refusal {
    Error(i64),
    Short,
}

struct Refused {
    said: String,
    calls: Vec<(i64, String)>,
    lacked_a_ring: bool,
}

fn with_a_ring(run: impl Fn() -> Refused) -> Refused {
    static GIVES_NONE: AtomicBool = AtomicBool::new(false);
    for _ in 0..100 {
        let ran = run();
        if !ran.lacked_a_ring || GIVES_NONE.load(Ordering::Relaxed) {
            return ran;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    if !GIVES_NONE.swap(true, Ordering::Relaxed) {
        println!("NOT CHECKED: calls beside a ring: this system gives none");
    }
    run()
}

fn refusing_once(program: &Path, args: &[&str], folder: &Path, refused: Option<(usize, Refusal)>, counts: Counts) -> Refused {
    const SET_UP_A_RING: i64 = 425;
    const WITH_THREADS: usize = 1 << 3 | 1 << 20;
    const SET_OPTIONS: i64 = 0x4200;
    const EVERY_CHILD_OF_THIS_THREAD: i32 = 0x6000_0000;
    const STOP: i32 = 19;
    let said = folder.join("said");
    let mut command = Command::new(program);
    command.args(args).current_dir(folder).env_clear().stdin(Stdio::null()).stdout(std::fs::File::create(&said).unwrap()).stderr(Stdio::null());
    unsafe {
        command.pre_exec(|| {
            alarm(60);
            if ptrace(TRACE_ME, 0, 0, 0) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) }
        });
    }
    let first = command.spawn().unwrap().id() as i32;
    let (mut inside, mut calls, mut answered): (BTreeMap<i32, Option<i64>>, Vec<(i64, String)>, _) = (BTreeMap::new(), vec![], false);
    let mut turned: Option<(i32, usize, i64)> = None;
    let (mut between, mut lacked_a_ring) = (false, false);
    loop {
        let mut raw = 0;
        let pid = if inside.is_empty() { first } else { -1 };
        let pid = unsafe { waitpid(pid, &mut raw, EVERY_CHILD_OF_THIS_THREAD) };
        assert!(pid > 0, "{args:?} {refused:?}: nobody left to wait for");
        let status = std::process::ExitStatus::from_raw(raw);
        let Some(stopped) = status.stopped_signal() else {
            if pid == first {
                let text = std::fs::read_to_string(&said).unwrap();
                std::fs::remove_file(&said).unwrap();
                return Refused { said: if status.success() { text } else { format!("{text} {status}") }, calls, lacked_a_ring };
            }
            continue;
        };
        if inside.is_empty() {
            assert_eq!(unsafe { ptrace(SET_OPTIONS, pid, 0, WITH_THREADS) }, 0);
        }
        let known = inside.contains_key(&pid);
        let state = inside.entry(pid).or_insert(None);
        let word = |at| unsafe { ptrace(PEEK_USER, pid, at, 0) };
        let set = |at, to: i64| assert_eq!(unsafe { ptrace(POKE_USER, pid, at, to as usize) }, 0);
        let is_event = raw >> 16 != 0;
        let mut signal = 0;
        if stopped != TRAP && !(stopped == STOP && !known) {
            signal = stopped as usize;
        } else if stopped == TRAP && known && !is_event {
            if let Some(number) = state.take() {
                lacked_a_ring |= number == SET_UP_A_RING && word(RESULT) < 0;
                if let Some((_, register, value)) = turned.filter(|t| t.0 == pid) {
                    set(register, value);
                    turned = None;
                }
            } else if word(RESULT) == ENTERS {
                let number = word(NUMBER);
                *state = Some(number);
                let names_a_path = [82, 257, 262, 263, 264, 316].contains(&number);
                let file = std::fs::read_link(format!("/proc/{pid}/fd/{}", word(FIRST))).unwrap_or_default();
                let is_counted = match counts {
                    Counts::InFolder(counts) => counts(number) && (names_a_path || file.starts_with(folder) && file != said),
                    Counts::BetweenMarks(counts) => {
                        let mark = |text: &[u8; 8]| [262, 269, 332, 439].contains(&number) && word(SECOND) != 0 && unsafe { ptrace(PEEK_TEXT, pid, word(SECOND) as usize, 0) }.to_le_bytes().starts_with(&text[..text.iter().position(|b| *b == 0).unwrap()]);
                        let (begins, ends) = (mark(b"begins\0\0"), mark(b"ends\0\0\0\0"));
                        between = begins || between && !ends;
                        between && !begins && counts(number) && !file.as_os_str().to_string_lossy().starts_with("anon_inode:")
                    }
                };
                if is_counted {
                    if let Some((_, how)) = refused.filter(|r| r.0 == calls.len() && !answered) {
                        answered = true;
                        match how {
                            Refusal::Error(error) => {
                                if number != CLOSE {
                                    set(NUMBER, -1);
                                }
                                turned = Some((pid, RESULT, error));
                            }
                            Refusal::Short => {
                                turned = Some((pid, LENGTH, word(LENGTH)));
                                set(LENGTH, (word(LENGTH) / 3).max(1));
                            }
                        }
                    }
                    calls.push((number, if names_a_path { String::new() } else { file.file_name().unwrap_or_default().to_string_lossy().into_owned() }));
                }
            }
        }
        unsafe { ptrace(NEXT_CALL, pid, 0, signal) };
    }
}

#[test]
fn a_refusal_in_the_middle_of_writing_is_told_or_the_file_is_whole() {
    const WRITES: [i64; 2] = [1, 18];
    const ERRORS: [(&str, i64); 7] = [("no such way", -22), ("no space", -28), ("quota", -122), ("file size limit", -27), ("device", -5), ("signal", -4), ("not ready", -11)];
    let counts = Counts::InFolder(|n: i64| [0, 1, 3, 5, 17, 18, 19, 20, 40, 72, 74, 75, 77, 82, 91, 93, 188, 191, 194, 197, 257, 258, 262, 263, 264, 265, 285, 296, 316, 326, 327, 328].contains(&n));
    let own = Path::new(env!("CARGO_MANIFEST_DIR"));
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).canonicalize().unwrap().join("refused");
    prepare(&folder);
    let program = build(&folder, &own.join("tests/system/refused.dream"));
    let bytes: Vec<u8> = (0..150_000usize).map(|i| (i % 251) as u8).collect();
    std::fs::write(folder.join("marked"), "").unwrap();
    mark(&folder.join("marked"));
    assert!(marks(&folder.join("marked")).iter().all(|m| !m.is_empty()), "this disk keeps no attributes");
    let set_up = |place: &Path| {
        let _ = std::fs::remove_dir_all(place);
        std::fs::create_dir_all(place).unwrap();
        std::fs::write(place.join("input"), &bytes).unwrap();
        std::fs::write(place.join("old"), "the old text").unwrap();
        mark(&place.join("old"));
        std::fs::create_dir(place.join("folder")).unwrap();
        std::fs::write(place.join("folder/inner"), "within").unwrap();
        std::fs::write(place.join("log"), "first line\n").unwrap();
    };
    let judge = |place: &Path, what: &str, said: &str| -> Result<(), String> {
        let read = |name: &str| std::fs::read(place.join(name)).ok();
        let is_renamed = what.starts_with("rename");
        let (path, wanted) = match what {
            "rename" => ("moved/inner", b"within".to_vec()),
            "rename_file" => ("moved", b"within".to_vec()),
            "append" => ("log", b"first line\none more line\n".to_vec()),
            "replace" | "copy_over" => ("old", bytes.clone()),
            _ => ("file", bytes.clone()),
        };
        let there = read(path);
        let is_whole = there.as_ref() == Some(&wanted);
        let length = there.as_ref().map(Vec::len);
        let known = ["input", "old", "log", "file", "folder", "moved"];
        let left: Vec<String> = std::fs::read_dir(place).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).filter(|n| !known.contains(&n.as_str())).collect();
        if !left.is_empty() {
            return Err(format!("left behind: {left:?}"));
        }
        if read("input").as_ref() != Some(&bytes) || path != "log" && read("log").unwrap() != b"first line\n" || path != "old" && read("old").unwrap() != b"the old text" {
            return Err("another file was changed".into());
        }
        if marks(&place.join("old")) != marks(&folder.join("marked")) {
            return Err("an attribute or the rights of others are gone".into());
        }
        if is_renamed && read("folder/inner").is_some() == place.join("moved").exists() {
            return Err("it has two names or none".into());
        }
        match said {
            "done" if is_whole => Ok(()),
            "done" => Err(format!("{length:?} bytes of {} there", wanted.len())),
            _ if !said.starts_with("told ") => Err("neither done nor told".into()),
            _ if is_renamed && (place.join("moved").exists() || read("folder/inner").as_deref() != Some(b"within")) => Err("it is not where it was".into()),
            _ if what == "replace" && !is_whole && there.as_deref() != Some(b"the old text") => Err(format!("neither old nor new, {length:?} bytes")),
            _ if what == "copy" && there.is_some() && !is_whole => Err(format!("a part of {length:?} bytes stays")),
            _ => Ok(()),
        }
    };
    let works = ["save", "append", "copy", "copy_over", "replace", "replace_new", "rename", "rename_file", "parts", "synced", "writer", "places", "end"];
    let ways = ["alone", "ring", "epoll"];
    let mut cases = vec![];
    for what in works {
        for way in ways {
            let place = folder.join("whole");
            let Refused { said, calls, .. } = with_a_ring(|| {
                set_up(&place);
                refusing_once(&program, &[what, way], &place, None, counts)
            });
            assert!(said == "done" && !calls.is_empty(), "{what} {way}: {said} {calls:?}");
            judge(&place, what, &said).unwrap();
            for (k, (number, file)) in calls.into_iter().enumerate() {
                cases.extend(ERRORS.iter().map(|e| (what, way, k, number, file.clone(), e.0, Refusal::Error(e.1))));
                if WRITES.contains(&number) {
                    cases.push((what, way, k, number, file, "a part", Refusal::Short));
                }
            }
        }
    }
    let wrong: Vec<String> = par_map(cases.len(), 1, |i| {
        let (what, way, k, number, ref file, name, how) = cases[i];
        let place = folder.join(i.to_string());
        let Refused { said, calls, .. } = with_a_ring(|| {
            set_up(&place);
            refusing_once(&program, &[what, way], &place, Some((k, how)), counts)
        });
        let Some(&(number, ref file)) = calls.get(k) else {
            return format!("{what} {way}, call {k} ({} of {file:?}) with {name}: only {} calls were made", named(&BTreeMap::from([(number, 1)])), calls.len());
        };
        let is_written = ["file", "log"].contains(&file.as_str()) || file.contains('.') || what == "copy_over" && file == "old";
        let is_the_last_word = [74, 75].contains(&number) || number == 3 && is_written;
        let is_done_again = name == "signal" && ![3, 74, 75].contains(&number);
        let found = if said == "done" && is_the_last_word && !is_done_again { Err("the last word of the system was not told".into()) } else { judge(&place, what, &said) };
        let _ = std::fs::remove_dir_all(&place);
        found.map_or_else(|e| format!("{what} {way}, call {k} ({} of {file:?}) with {name}: said {said:?}, {e}", named(&BTreeMap::from([(number, 1)]))), |()| String::new())
    });
    let wrong: Vec<&str> = wrong.iter().map(String::as_str).filter(|w| !w.is_empty()).collect();
    assert!(cases.len() > 1000 && wrong.is_empty(), "{} of {} went wrong\n{}", wrong.len(), cases.len(), wrong.join("\n"));
    let _ = std::fs::remove_dir_all(&folder);
}

fn modules_of_std_and_packages() -> Vec<std::path::PathBuf> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let (mut pending, mut found) = (vec![root.join("std"), root.join("packages")], vec![]);
    while let Some(folder) = pending.pop() {
        for path in std::fs::read_dir(&folder).unwrap().map(|f| f.unwrap().path()) {
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|x| x == "dream") {
                found.push(path);
            }
        }
    }
    found
}

#[test]
fn a_refusal_in_the_middle_of_reading_of_folders_and_of_programs_is_told_and_nothing_stays_open() {
    const ERRORS: [(&str, i64); 8] = [("no such way", -22), ("not made", -38), ("no more files", -24), ("no room", -28), ("no right", -13), ("device", -5), ("signal", -4), ("not ready", -11)];
    const NEVER_REFUSED: [i64; 17] = [9, 10, 11, 12, 13, 14, 15, 24, 25, 28, 39, 60, 131, 202, 231, 318, 426];
    let counts = Counts::BetweenMarks(|n| !NEVER_REFUSED.contains(&n));
    let own = Path::new(env!("CARGO_MANIFEST_DIR"));
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).canonicalize().unwrap().join("refused-reading");
    prepare(&folder);
    let program = build(&folder, &own.join("tests/system/refused_reading.dream"));
    let text: String = (0..9000).map(|i| format!("line {i} is here\n")).collect();
    let set_up = |place: &Path| {
        let _ = std::fs::remove_dir_all(place);
        std::fs::create_dir_all(place.join("folder/in/er")).unwrap();
        for (name, held) in [("input", &*text), ("old", "the old text"), ("folder/a", ""), ("folder/in/b", ""), ("folder/in/er/c", "")] {
            std::fs::write(place.join(name), held).unwrap();
        }
        std::os::unix::fs::symlink("old", place.join("link")).unwrap();
    };
    let works = ["load", "lines", "mapped", "poured", "locked", "list", "walk", "info", "real_path", "create_dirs", "remove_all", "attributes", "temporary", "run", "missing"];
    let mut cases = vec![];
    for what in works {
        for way in ["alone", "ring", "epoll"] {
            let place = folder.join("whole");
            let Refused { said, calls, .. } = with_a_ring(|| {
                set_up(&place);
                refusing_once(&program, &[what, way], &place, None, counts)
            });
            let expected = if what == "missing" { "told " } else { "done " };
            assert!(said.starts_with(expected) && !said.contains("were open") && !calls.is_empty(), "{what} {way}: {said} {calls:?}");
            for (k, (number, _)) in calls.into_iter().enumerate() {
                cases.extend(ERRORS.map(|e| (what, way, k, number, e, said.clone())));
            }
        }
    }
    let wrong: Vec<String> = par_map(cases.len(), 1, |i| {
        let (what, way, k, number, (name, error), ref whole) = cases[i];
        let place = folder.join(i.to_string());
        let Refused { said, .. } = with_a_ring(|| {
            set_up(&place);
            refusing_once(&program, &[what, way], &place, Some((k, Refusal::Error(error))), counts)
        });
        let _ = std::fs::remove_dir_all(&place);
        let is_told = said.starts_with("told ") && !said.contains("exit status") && !said.contains("signal:");
        if (said == *whole || is_told) && !said.contains("were open") { String::new() } else { format!("{what} {way}, call {k} ({}) with {name}: {said:?}", named(&BTreeMap::from([(number, 1)]))) }
    });
    let wrong: Vec<&str> = wrong.iter().map(String::as_str).filter(|w| !w.is_empty()).collect();
    assert!(cases.len() > 1000 && wrong.is_empty(), "{} of {} went wrong\n{}", wrong.len(), cases.len(), wrong.join("\n"));
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a_file_that_is_cut_while_it_is_mapped_is_named() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("files that are cut");
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    let source = folder.join("cut.dream");
    std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/files_that_are_cut.dream"), &source).unwrap();
    let programs = ["--debug", "--release", "--small"].map(|mode| {
        let program = folder.join(mode);
        let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", mode, "--no-cache", "--accept-assume"]).arg(&source).arg("-o").arg(&program).output().unwrap();
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        program
    });
    let recorded = std::fs::read_to_string(folder.join("dream.assume")).unwrap();
    assert_eq!(recorded.trim(), "cut.look: nobody_changes(map)");
    for program in programs {
        for kind in ["look", "read", "change", "beside"] {
            let file = folder.join(format!("a {kind}.bin"));
            let ran = Command::new(&program).arg(kind).arg(&file).output().unwrap();
            let told = String::from_utf8_lossy(&ran.stderr);
            let expected = format!("fatal: `{}` was cut while the program had it mapped, or could not be read any more\n", file.display());
            assert!(told.starts_with(&expected) && ran.stdout.is_empty() && ran.status.code() == Some(128 + 7), "{} {kind}: {} {told}", program.display(), ran.status);
        }
    }
}

#[test]
fn every_call_of_linux_by_number_has_a_number_on_other_machines() {
    let std = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let table = std::fs::read_to_string(std.join("sys.dream")).unwrap();
    let table = table.split("fn common_number(").nth(1).unwrap().split("\n}\n").next().unwrap();
    let known: Vec<usize> = table.lines().filter_map(|l| l.split_once("=>")).flat_map(|l| l.0.split('|')).filter_map(|n| n.trim().parse().ok()).collect();
    let is_common = |n: usize| n >= 424;
    let (mut found, mut missing) = (0, vec![]);
    for file in modules_of_std_and_packages() {
        let text = std::fs::read_to_string(&file).unwrap();
        for call in text.split(|c: char| !(c.is_alphanumeric() || "_(,".contains(c))).filter_map(|w| w.strip_prefix("linux(")) {
            let Some(number) = call.split(',').next().and_then(|n| n.parse().ok()) else { continue };
            found += 1;
            if !known.contains(&number) && !is_common(number) {
                missing.push(format!("{}: {number}", file.display()));
            }
        }
    }
    let of_one_machine = |function: &str| {
        let direct = function.split(" syscall(").skip(1).filter_map(|c| c.split(',').next()?.trim().parse().ok());
        !function.contains("on_x64()") && direct.into_iter().any(|n: usize| !is_common(n))
    };
    for file in modules_of_std_and_packages() {
        let text = std::fs::read_to_string(&file).unwrap();
        missing.extend(text.split("\n}\n").filter(|f| of_one_machine(f)).map(|f| format!("{}: a number of x86-64 in {f}", file.display())));
    }
    assert!(found > 100 && known.len() > 100, "{found} calls, {} numbers", known.len());
    assert!(missing.is_empty(), "{missing:#?}");
}

#[test]
fn every_word_of_a_thread_has_one_name() {
    let mut names: BTreeMap<usize, String> = BTreeMap::new();
    for file in modules_of_std_and_packages() {
        for line in std::fs::read_to_string(&file).unwrap().lines() {
            let Some((name, at)) = line.trim_start_matches("pub ").strip_prefix("const ").and_then(|l| l.split_once("_WORD: usize = ")) else { continue };
            let known = names.entry(at.parse().unwrap()).or_insert_with(|| name.to_owned());
            assert_eq!(known, name, "word {at} of the block of a thread is used for two things");
        }
    }
    assert!(names.len() > 30);
}

#[test]
fn nothing_is_read_beside_a_text() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/system/beside_forbidden_pages.dream");
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("beside");
    let wrong = par_map(3, 1, |i| {
        let mode = ["--debug", "--release", "--small"][i];
        let folder = folder.join(&mode[2..]);
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::copy(&source, folder.join("main.dream")).unwrap();
        let program = folder.join("program");
        let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--accept-assume", mode, "-o", "program", "main.dream"]).current_dir(&folder).output().unwrap();
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        let ran = Command::new(&program).output().unwrap();
        let behind = Command::new(&program).arg("behind").output().unwrap();
        assert!(!behind.status.success() && behind.stdout.is_empty(), "the page behind can be read");
        (!ran.status.success() || ran.stdout != b"14472 checked\n").then(|| format!("{mode}: {}{}", String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr)))
    });
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_program_that_was_started_with_ignored_signals_ends_when_it_is_told_to() {
    const INTERRUPT: i32 = 2;
    const IGNORED: usize = 1;
    let own = Path::new(env!("CARGO_MANIFEST_DIR"));
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("ignored");
    std::fs::create_dir_all(&folder).unwrap();
    let started = |source: &str| {
        let mut command = Command::new(build(&folder, &own.join(source)));
        unsafe {
            command.pre_exec(|| {
                signal(INTERRUPT, IGNORED);
                Ok(())
            });
        }
        command.stdout(Stdio::piped()).spawn().unwrap()
    };
    let twice = patient::output(started("../../tests/run/told_to_stop.dream"));
    assert_eq!(String::from_utf8(twice.stdout).unwrap(), std::fs::read_to_string(own.join("../../tests/run/told_to_stop.expect")).unwrap());
    let mut child = started("tests/system/ignored.dream");
    let said = BufReader::new(child.stdout.take().unwrap());
    let (ready, said) = patient::line(&mut child, said);
    assert_eq!(ready, "ready\n");
    assert!(Started::by_us(&child).tell(INTERRUPT));
    let (last, said) = patient::line(&mut child, said);
    assert_eq!((&last[..], &patient::line(&mut child, said).0[..]), ("tidies up\n", ""));
    assert_eq!(patient::status(&mut child).signal(), Some(INTERRUPT));
    std::fs::remove_dir_all(&folder).unwrap();
}
