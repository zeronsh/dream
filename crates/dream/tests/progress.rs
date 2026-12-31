#![cfg(unix)]
#[path = "common/ended.rs"]
mod ended;
#[path = "common/patient.rs"]
mod patient;
#[path = "common/skipped.rs"]
mod skipped;

use ended::{KILL, Started};
use patient::Rest;
use std::ffi::CStr;
use std::fmt::Write as _;
use std::fs::File;
use std::io::{Read as _, Write as _};
use std::os::fd::{AsRawFd as _, FromRawFd as _};
use std::os::unix::fs::OpenOptionsExt as _;
use std::os::unix::process::{CommandExt as _, ExitStatusExt as _};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::mpsc::{RecvTimeoutError, channel};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

const NO_CONTROL: i32 = if cfg!(target_os = "linux") { 0o400 } else { 0x20000 };
const NOT_INHERITED: i32 = if cfg!(target_os = "linux") { 0o2000000 } else { 0 };
const SET_SIZE: std::ffi::c_ulong = if cfg!(target_os = "linux") { 0x5414 } else { 0x8008_7467 };
const TAKE_CONTROL: std::ffi::c_ulong = if cfg!(target_os = "linux") { 0x540e } else { 0x2000_7461 };
const GET_SIZE: std::ffi::c_ulong = if cfg!(target_os = "linux") { 0x5413 } else { 0x4008_7468 };
const INTERRUPT: &[u8] = b"\x03";

unsafe extern "C" {
    safe fn posix_openpt(flags: i32) -> i32;
    safe fn grantpt(file: i32) -> i32;
    safe fn unlockpt(file: i32) -> i32;
    fn ptsname(file: i32) -> *const std::ffi::c_char;
    fn ioctl(file: i32, request: std::ffi::c_ulong, ...) -> i32;
    safe fn setsid() -> i32;
    safe fn signal(signal: i32, handler: usize) -> usize;
}

struct Asked {
    child: Child,
    terminal: String,
}

struct Seen {
    pieces: Vec<(Duration, String)>,
    out: String,
    status: ExitStatus,
    took: Duration,
}

#[derive(Default)]
struct Terminal {
    columns: Option<usize>,
    lines: Vec<Vec<char>>,
    at: usize,
}
impl Terminal {
    fn take(&mut self, text: &str) {
        let mut rest = text.chars().peekable();
        while let Some(c) = rest.next() {
            if self.lines.is_empty() {
                self.lines.push(vec![]);
            }
            let line = self.lines.last_mut().unwrap();
            match c {
                '\r' => self.at = 0,
                '\n' => {
                    self.lines.push(vec![]);
                    self.at = 0;
                }
                '\x1b' => {
                    let code: String = std::iter::from_fn(|| rest.next_if(|c| !c.is_ascii_alphabetic())).collect();
                    match rest.next() {
                        Some('K') if code == "[" => line.truncate(self.at),
                        Some('m') => {}
                        other => panic!("the terminal is told {code:?} {other:?}"),
                    }
                }
                c => {
                    if self.columns == Some(self.at) {
                        self.lines.push(vec![]);
                        self.at = 0;
                    }
                    let line = self.lines.last_mut().unwrap();
                    line.resize(line.len().max(self.at), ' ');
                    if self.at < line.len() { line[self.at] = c } else { line.push(c) }
                    self.at += 1;
                }
            }
        }
    }
    fn shown(&self) -> String {
        self.lines.iter().map(|l| l.iter().collect::<String>()).collect::<Vec<_>>().join("\n")
    }
}

impl Seen {
    fn all(&self) -> String {
        self.pieces.iter().map(|p| &p.1[..]).collect()
    }
    fn left(&self) -> String {
        self.left_within(None)
    }
    fn left_within(&self, columns: Option<usize>) -> String {
        let mut terminal = Terminal { columns, ..Terminal::default() };
        terminal.take(&self.all());
        terminal.shown()
    }
    fn drawn(&self) -> Vec<String> {
        let all = self.all();
        let lines = all.split('\r').skip(1).filter_map(|l| l.split_once("\x1b[K")).map(|l| l.0);
        let plain = |l: &str| {
            let mut one = Terminal::default();
            one.take(l);
            one.shown()
        };
        lines.map(plain).filter(|l| !l.is_empty()).collect()
    }
}

fn own_side_of_a_terminal() -> i32 {
    const OPEN_AGAIN: i32 = -6;
    loop {
        let master = posix_openpt(2 | NO_CONTROL | NOT_INHERITED);
        if master >= 0 || std::io::Error::last_os_error().raw_os_error() != Some(OPEN_AGAIN) {
            return master;
        }
    }
}

fn terminal() -> (File, File, String) {
    static NAMES_LIE_IN_ONE_PLACE: Mutex<()> = Mutex::new(());
    let master = own_side_of_a_terminal();
    assert!(master >= 0 && grantpt(master) == 0 && unlockpt(master) == 0, "a terminal");
    let name = {
        let _alone = NAMES_LIE_IN_ONE_PLACE.lock().unwrap();
        unsafe { CStr::from_ptr(ptsname(master)) }.to_str().unwrap().to_owned()
    };
    let slave = File::options().read(true).write(true).custom_flags(NO_CONTROL).open(&name).unwrap();
    (unsafe { File::from_raw_fd(master) }, slave, name)
}

fn on_a_terminal(command: &mut Command, columns: u16, all_of_it: bool, mut answer: impl FnMut(&Asked, &str) -> Option<&'static [u8]>) -> Seen {
    const LOOKS_EVERY: Duration = Duration::from_millis(100);
    const LONGEST_REST_AFTER_ITS_END: Duration = Duration::from_secs(5);
    const LONGEST_SILENCE: Duration = Duration::from_secs(60);
    let (mut master, slave, terminal) = terminal();
    let size = [30u16, columns, 0, 0];
    assert_eq!(unsafe { ioctl(slave.as_raw_fd(), SET_SIZE, size.as_ptr()) }, 0);
    if !command.get_envs().any(|e| e.0 == "TERM") {
        command.env("TERM", "xterm");
    }
    command.env_remove("NO_COLOR").stdin(slave.try_clone().unwrap()).stderr(slave.try_clone().unwrap());
    command.stdout(if all_of_it { slave.try_clone().unwrap().into() } else { Stdio::piped() });
    drop(slave);
    unsafe {
        command.pre_exec(|| {
            setsid();
            signal(2, 0);
            ioctl(0, TAKE_CONTROL, 0);
            Ok(())
        });
    }
    let start = Instant::now();
    let mut asked = Asked { child: command.spawn().unwrap(), terminal };
    let mut silence = Rest::of(&asked.child, LONGEST_SILENCE);
    command.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
    let out = asked.child.stdout.take().map(|mut out| {
        let (tell, told) = channel();
        std::thread::spawn(move || {
            let mut text = String::new();
            let _ = tell.send(out.read_to_string(&mut text).map(|_| text));
        });
        told
    });
    let (tell, told) = channel();
    let mut reader = master.try_clone().unwrap();
    std::thread::spawn(move || {
        let mut buffer = [0; 4096];
        while let Ok(n) = reader.read(&mut buffer)
            && n > 0
            && tell.send((start.elapsed(), String::from_utf8_lossy(&buffer[..n]).into_owned())).is_ok()
        {}
    });
    let (mut pieces, mut all, mut rested) = (vec![], String::new(), Duration::ZERO);
    loop {
        let (at, piece) = match told.recv_timeout(LOOKS_EVERY) {
            Ok(piece) => piece,
            Err(RecvTimeoutError::Disconnected) => break,
            Err(RecvTimeoutError::Timeout) => {
                if asked.child.try_wait().unwrap().is_some() {
                    rested += LOOKS_EVERY;
                    if rested > LONGEST_REST_AFTER_ITS_END {
                        break;
                    }
                } else if let Some(why) = silence.is_too_long() {
                    Started::group_of(&asked.child).tell(KILL);
                    asked.child.wait().unwrap();
                    panic!("{command:?} was ended: {why}; the terminal has {all:?}");
                }
                continue;
            }
        };
        rested = Duration::ZERO;
        silence.moves();
        all += &piece;
        pieces.push((at, piece));
        if let Some(keys) = answer(&asked, &all) {
            master.write_all(keys).unwrap();
        }
    }
    let status = patient::status_within(&mut asked.child, &format!("{command:?}, whose terminal has {all:?},"), LONGEST_SILENCE);
    let took = start.elapsed();
    let out = out.map_or(String::new(), |out| out.recv_timeout(LONGEST_SILENCE).unwrap_or_else(|_| panic!("what {command:?} prints does not end; the terminal has {all:?}")).unwrap());
    Seen { pieces, out, status, took }
}

fn dream(folder: &Path, args: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_dream"));
    command.current_dir(folder).args(args).env_remove("DREAM_DIAGNOSTICS");
    command
}

const OLD_ENOUGH_TO_TRUST_ITS_TIME: Duration = Duration::from_millis(30);

fn project(name: &str, text: &str) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("progress").join(name);
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("main.dream"), text).unwrap();
    folder
}

const SMALL: &str = "fn main()\n    needs Out\n{\n    Out.println(\"hello\")\n}\n";

fn large(functions: usize, last: &str) -> String {
    let mut text = String::new();
    for k in 0..functions {
        writeln!(text, "@noinline\nfn work{k}(n: u32) -> u32 {{\n    var x = n\n    for i in 0..n % 100 {{\n        x = x *% {} ^ (i +% {k})\n        if x % 7 == 3 {{ x = x +% n }}\n    }}\n    x\n}}", 2 * k + 3).unwrap();
    }
    let calls: String = (0..functions).fold(String::new(), |all, k| all + &format!("    x = work{k}(x)\n"));
    text + &format!("fn main()\n    needs Out\n{{\n    var x = 5u32\n{calls}    Out.println(\"the end {{x % 1}}\")\n{last}}}\n")
}

fn many() -> usize {
    static MANY: OnceLock<usize> = OnceLock::new();
    const LEAST: usize = 6000;
    *MANY.get_or_init(|| {
        let folder = project("many", &large(LEAST, ""));
        let build = || {
            let start = Instant::now();
            assert!(dream(&folder, &["build", "--release", "--no-cache", "main.dream", "-o", "app"]).status().unwrap().success());
            start.elapsed()
        };
        let took = (0..3).map(|_| build()).min().unwrap();
        std::fs::remove_dir_all(folder).unwrap();
        LEAST * (Duration::from_secs(1).as_millis() / took.as_millis().max(1)).clamp(1, 20) as usize
    })
}

fn after_a_word<'a>(line: &'a str, word: &str) -> Option<(usize, usize, &'a str)> {
    let (counts, rest) = line.strip_prefix(word)?.trim_start().split_once(' ')?;
    let (done, all) = counts.split_once('/')?;
    Some((done.parse().ok()?, all.parse().ok()?, rest))
}

#[test]
fn terminals_that_are_made_at_once_are_not_mixed_up() {
    let wrong: usize = std::thread::scope(|threads| {
        let all: Vec<_> = (0..64u16).map(|k| threads.spawn(move || (0..40u16).filter(|i| !leads_to_its_own(1 + k * 40 + i)).count())).collect();
        all.into_iter().map(|t| t.join().unwrap()).sum()
    });
    assert_eq!(wrong, 0, "terminals that lead to another one");
}

fn leads_to_its_own(columns: u16) -> bool {
    let (master, slave, _) = terminal();
    let (size, mut seen) = ([30u16, columns, 0, 0], [0u16; 4]);
    assert_eq!(unsafe { (ioctl(master.as_raw_fd(), SET_SIZE, size.as_ptr()), ioctl(slave.as_raw_fd(), GET_SIZE, seen.as_mut_ptr())) }, (0, 0));
    seen == size
}

#[test]
fn a_terminal_that_stays_open_after_its_program_is_not_waited_for() {
    let mut held = None;
    let mut shell = Command::new("sh");
    shell.args(["-c", "echo ready; read line; echo end"]);
    let seen = on_a_terminal(&mut shell, 80, true, |asked, all| {
        (held.is_none() && all.contains("ready")).then(|| {
            held = Some(File::options().read(true).write(true).custom_flags(NO_CONTROL).open(&asked.terminal).unwrap());
            &b"on\n"[..]
        })
    });
    assert!(held.is_some() && seen.status.success() && seen.all().ends_with("end\r\n"), "{:?}", seen.all());
    assert!(seen.took < Duration::from_secs(60), "{:?}", seen.took);
}

#[test]
fn who_says_nothing_and_does_nothing_on_a_terminal_is_ended() {
    let start = Instant::now();
    let mut shell = Command::new("sh");
    shell.args(["-c", "echo ready; read line; echo end"]);
    let why = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| on_a_terminal(&mut shell, 80, true, |_, _| None))).err().unwrap();
    let why = why.downcast::<String>().unwrap();
    assert!(why.contains("nothing came from it for") && why.contains("\"ready\\r\\n\"") && start.elapsed() < Duration::from_secs(500), "{why}");
}

#[test]
fn a_child_is_given_up_when_it_waits_for_ever_and_never_while_it_speaks() {
    const LONGEST: Duration = Duration::from_secs(3);
    let begun = |does: &str| Command::new("sh").args(["-c", does]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let mut waits = begun("echo asked; echo why >&2; read line");
    let silent = waits.stdin.take();
    let why = std::panic::catch_unwind(|| patient::output_within(waits, "a child", LONGEST)).err().unwrap().downcast::<String>().unwrap();
    drop(silent);
    assert!(why.starts_with("a child was ended: nothing came from it for") && why.ends_with("it said\nasked\n\nwhy\n"), "{why}");
    assert!(!cfg!(target_os = "linux") || why.contains("system call") && why.contains("read line"), "{why}");
    let speaks = patient::output_within(begun("for i in 1 2 3 4 5; do sleep 1; echo $i; done"), "a child", LONGEST);
    assert_eq!((speaks.status.code(), &speaks.stdout[..]), (Some(0), &b"1\n2\n3\n4\n5\n"[..]));
}

#[test]
fn a_child_that_waits_for_a_lock_of_the_emulator_is_told_apart_from_one_that_waits_for_its_program() {
    const MAPS: &str = "00400000-00440000 r--p 00000000 08:01 11 /tmp/program\n\
        5842f0000000-5842f0500000 r-xp 00000000 08:01 12 /usr/bin/qemu-aarch64\n\
        5842f0500000-5842f0600000 rw-p 00500000 08:01 12 /usr/bin/qemu-aarch64\n\
        5842f0600000-5842f0900000 rw-p 00000000 00:00 0 \n\
        5842f1000000-5842f1100000 rw-p 00000000 00:00 0 [heap]\n\
        7f0000000000-7f0000100000 rw-p 00000000 00:00 0 \n";
    let futex = if cfg!(target_arch = "x86_64") { 202 } else { 98 };
    let waits = |call: i32, at: u64| patient::waits_for_the_emulator(MAPS, &format!("{call} {at:#x} 0x80 0x2 0x0 0x0 0x0 0x7f00 0x5842"));
    assert!(waits(futex, 0x5842_f083_8820) && waits(futex, 0x5842_f050_0010));
    assert!(!waits(futex, 0x40_0010) && !waits(futex, 0x5842_f100_0010) && !waits(futex, 0x7f00_0000_0010) && !waits(futex, 0x5842_f090_0000) && !waits(0, 0x5842_f083_8820));
    assert!(!patient::waits_for_the_emulator(MAPS, "running"));
}

#[cfg(target_os = "linux")]
#[test]
fn a_child_that_waits_for_a_lock_of_its_program_is_never_taken_for_one_that_the_emulator_stopped() {
    const PROGRAM: &str = "#include <pthread.h>\n#include <signal.h>\n#include <sys/prctl.h>\n#include <sys/syscall.h>\n#include <sys/wait.h>\n#include <unistd.h>\nstatic pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;\nint main(void) {\n    pthread_mutex_lock(&lock);\n    long child = syscall(SYS_clone, SIGCHLD, 0, 0, 0, 0);\n    if (child == 0) { prctl(PR_SET_PDEATHSIG, SIGKILL); pthread_mutex_lock(&lock); _exit(1); }\n    write(1, \"begun\\n\", 6);\n    waitpid(child, 0, 0);\n    return 0;\n}\n";
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lock-of-its-own");
    std::fs::create_dir_all(&folder).unwrap();
    let (source, program) = (folder.join("own.c"), folder.join("own"));
    std::fs::write(&source, PROGRAM).unwrap();
    let emulator = format!("qemu-{}", std::env::consts::ARCH);
    let is_there = |name: &str| Command::new(name).arg("--version").output().is_ok();
    if !is_there("cc") || !Command::new("cc").args(["-static", "-pthread", "-o"]).arg(&program).arg(&source).status().unwrap().success() {
        return skipped::skipped("a program that waits for a lock of its own", "cc, which builds it, or its library for programs that stand alone is not there");
    }
    let mut ways = vec![Command::new(&program)];
    if is_there(&emulator) {
        ways.push(Command::new(&emulator));
        ways[1].arg(&program);
    } else {
        skipped::skipped("a program that waits for a lock of its own in the emulator", &format!("{emulator} is not there (the package qemu-user has it)"));
    }
    for mut way in ways {
        let begun = way.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        let stood = patient::output_or_where_it_stood(begun, "it", Duration::from_secs(3)).err().unwrap();
        assert!(!stood.is_of_the_emulator && stood.said.contains("it said\nbegun\n") && !stood.said.contains("a fault of qemu"), "{way:?}: {}", stood.said);
    }
}

#[test]
fn a_quick_build_says_only_what_it_made() {
    let folder = project("quick", SMALL);
    let saved = std::fs::metadata(folder.join("main.dream")).unwrap().modified().unwrap();
    while saved.elapsed().is_ok_and(|age| age < OLD_ENOUGH_TO_TRUST_ITS_TIME) {
        std::thread::sleep(Duration::from_millis(1));
    }
    assert!(dream(&folder, &["check", "main.dream"]).output().unwrap().status.success());
    let built = on_a_terminal(&mut dream(&folder, &["build", "main.dream", "-o", "app"]), 80, false, |_, _| None);
    let left = built.left();
    assert!(built.status.success() && left.contains(" (debug) in ") && left.ends_with(" -> app\n") && left.lines().count() == 1, "{left:?}");
    assert!(built.out.is_empty() && built.took.as_millis() > 150 || !built.all().contains('\x1b'), "{:?}", built.all());
    let again = on_a_terminal(&mut dream(&folder, &["build", "main.dream", "-o", "app"]), 80, false, |_, _| None);
    assert!(again.left().contains(", all from the cache, "), "{:?}", again.left());
    let run = on_a_terminal(&mut dream(&folder, &["run", "main.dream"]), 80, false, |_, _| None);
    assert!(run.out == "hello\n" && (run.left().is_empty() || run.took.as_millis() > 500), "{:?}", run.left());
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn a_slow_build_shows_how_far_it_is() {
    let folder = project("slow", &large(many(), ""));
    let built = on_a_terminal(&mut dream(&folder, &["build", "--release", "--no-cache", "main.dream", "-o", "app"]), 200, false, |_, _| None);
    let drawn = built.drawn();
    assert!(built.status.success() && built.out.is_empty() && built.took > Duration::from_millis(300), "{:?}", built.took);
    assert!(built.pieces[0].0 >= Duration::from_millis(150), "{:?}", built.pieces[0]);
    assert!(drawn.len() >= 2 && drawn.len() <= built.took.as_millis() as usize / 100 + 1, "{} lines in {:?}", drawn.len(), built.took);
    let optimizing: Vec<(usize, usize, &str)> = drawn.iter().filter_map(|l| after_a_word(l, "Optimizing")).collect();
    assert!(!optimizing.is_empty(), "{drawn:?}");
    assert!(optimizing.is_sorted_by_key(|c| c.0) && optimizing.iter().all(|c| c.0 <= c.1 && c.1 >= many() && c.2.starts_with("functions")), "{optimizing:?}");
    let left = built.left();
    assert!(left.lines().count() == 1 && left.starts_with("Built ") && left.contains(" (release) in ") && left.contains("B -> app\n"), "{left:?}");
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn an_error_takes_the_place_of_the_line() {
    let folder = project("error", &large(many(), "    let wrong: u32 = \"\"\n"));
    let args = ["check", "--no-cache", "main.dream"];
    let refused = on_a_terminal(&mut dream(&folder, &args), 100, false, |_, _| None);
    let left = refused.left();
    assert!(refused.status.code() == Some(1) && refused.out.is_empty(), "{left}");
    let last = left.lines().last().unwrap();
    assert!(left.starts_with("error[E0200]") && last.starts_with("1 error in ") && last.contains("s; `dream explain E0200`"), "{left}");
    let piped = dream(&folder, &args).arg("--diagnostics=text").output().unwrap();
    let text = String::from_utf8(piped.stderr).unwrap();
    let (time, _) = last.strip_prefix("1 error").unwrap().split_once(';').unwrap();
    assert_eq!(left.replacen(&format!("1 error{time};"), "1 error;", 1), text);
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn the_line_is_gone_when_the_program_speaks() {
    let folder = project("run", &large(many(), ""));
    let run = on_a_terminal(&mut dream(&folder, &["run", "--release", "--no-cache", "main.dream"]), 100, true, |_, _| None);
    let left = run.left();
    let lines: Vec<&str> = left.lines().collect();
    let drawn = run.drawn().len();
    assert!(run.status.success() && drawn > 0, "{left}");
    let may_be_silent = 150 + 100 * (drawn - 1) <= 500;
    assert!(matches!(lines[..], [built, "the end 0"] if built.starts_with("Built in ")) || may_be_silent && lines == ["the end 0"], "{left:?} after {drawn} lines, {:?}", run.took);
    std::fs::remove_dir_all(folder).unwrap();
}

fn end_at(shown: &'static str, signal: Option<i32>) -> impl FnMut(&Asked, &str) -> Option<&'static [u8]> {
    let mut is_sent = false;
    move |asked: &Asked, all: &str| {
        let is_time = all.contains(shown) && !std::mem::replace(&mut is_sent, true);
        match signal {
            Some(signal) if is_time => {
                assert!(Started::by_us(&asked.child).tell(signal));
                None
            }
            None if is_time => Some(INTERRUPT),
            _ => None,
        }
    }
}

fn ended_by(name: &str, signal: Option<i32>) -> Seen {
    let folder = project(name, &large(4 * many(), ""));
    let mut command = dream(&folder, &["build", "--release", "--no-cache", "main.dream", "-o", "app"]);
    let ended = on_a_terminal(&mut command, 100, false, end_at("\x1b[K", signal));
    assert!(!ended.drawn().is_empty() && !folder.join("app").exists(), "{:?}", ended.all());
    std::fs::remove_dir_all(folder).unwrap();
    ended
}

#[test]
fn who_interrupts_finds_an_empty_line() {
    let ended = ended_by("interrupt", None);
    assert_eq!((ended.status.signal(), &ended.left()[..]), (Some(2), ""), "{:?}", ended.all());
}

#[test]
fn a_crash_leaves_an_empty_line() {
    for (name, signal) in [("fault", 11), ("abort", 6), ("term", 15)] {
        let ended = ended_by(name, Some(signal));
        assert_eq!((ended.status.signal(), &ended.left()[..]), (Some(signal), ""), "{:?}", ended.all());
    }
}

#[test]
fn a_narrow_window_cuts_the_line() {
    let folder = project("narrow", "");
    std::fs::remove_file(folder.join("main.dream")).unwrap();
    std::fs::write(folder.join("dream.toml"), "[workspace]\nmembers = [\"apps\"]\n").unwrap();
    for member in ["\u{6f22}\u{5b57}\u{6f22}\u{5b57}", "\u{5b57}\u{6f22}\u{5b57}\u{6f22}"] {
        let source = folder.join("apps").join(member).join("src");
        std::fs::create_dir_all(&source).unwrap();
        std::fs::write(source.join("main.dream"), large(many() / 2, "")).unwrap();
    }
    for columns in [20, 35, 36, 37, 38] {
        let built = on_a_terminal(&mut dream(&folder, &["build", "--release", "--no-cache"]), columns, false, |_, _| None);
        let drawn = built.drawn();
        let width = |l: &String| l.chars().map(|c| if c.is_ascii() { 1 } else { 2 }).sum::<usize>();
        assert!(!drawn.is_empty() && drawn.iter().all(|l| width(l) + 2 < columns as usize), "{drawn:?}");
        assert!(columns == 20 || drawn.iter().any(|l| l.contains('\u{6f22}')), "{drawn:?}");
        assert!(built.left().starts_with("Built "), "{:?}", built.left());
    }
    std::fs::remove_dir_all(folder).unwrap();
}

const TESTS: &str = "use std.time.millis\n\ntest \"one\" { assert 1 == 1 }\ntest \"two\" { assert 1 + 1 == WANTED }\ntest \"\u{6f22}\u{5b57} three\" {\n    Io.sleep(millis(WAIT)) else {}\n}\n";
fn tests(name: &str, wanted: u32, wait: u32) -> PathBuf {
    project(name, &TESTS.replace("WANTED", &wanted.to_string()).replace("WAIT", &wait.to_string()))
}

#[test]
fn tests_are_counted_while_they_run() {
    for more in [&["--release"][..], &[]] {
        let folder = tests("tests", 3, 2500);
        let args = [&["test", "main.dream"][..], more].concat();
        let run = on_a_terminal(&mut dream(&folder, &args), 100, false, |_, _| None);
        let drawn: Vec<String> = run.drawn().into_iter().filter(|l| l.starts_with("Testing")).collect();
        assert!(drawn.len() <= run.took.as_millis() as usize / 100 + 1, "{} lines in {:?}", drawn.len(), run.took);
        let without_a_time = ["0/3  0 passed  one", "0/3  0 passed  two", "0/3  0 passed  {3}", "1/3  1 passed  two", "1/3  1 passed  {3}", "1/3  0 passed, 1 failed  one", "1/3  0 passed, 1 failed  {3}", "2/3  1 passed, 1 failed  {3}"];
        let just_begun = without_a_time.map(|l| format!("Testing {}", l.replace("{3}", "\u{6f22}\u{5b57} three")));
        assert!(drawn.iter().any(|l| just_begun.contains(l)), "{drawn:?}");
        assert!(drawn.iter().any(|l| l == "Testing 2/3  1 passed, 1 failed  \u{6f22}\u{5b57} three (2 s)"), "{drawn:?}");
        let piped = dream(&folder, &args).output().unwrap();
        let (left, text) = (run.left(), String::from_utf8(piped.stderr).unwrap());
        let left = if left.starts_with("Built in ") { left.split_once('\n').unwrap().1 } else { &left };
        assert_eq!((run.status.code(), &run.out[..], left), (Some(1), std::str::from_utf8(&piped.stdout).unwrap(), &text[..]));
        std::fs::remove_dir_all(folder).unwrap();
    }
}

#[test]
fn quick_tests_draw_nothing() {
    let folder = tests("quick-tests", 2, 0);
    assert!(dream(&folder, &["test", "main.dream"]).output().unwrap().status.success());
    let run = on_a_terminal(&mut dream(&folder, &["test", "main.dream"]), 100, false, |_, _| None);
    assert!(run.status.success() && (run.drawn().is_empty() || run.took.as_millis() > 150), "{:?}", run.all());
    let plain = dream(&folder, &["test", "main.dream", "--progress=plain"]).output().unwrap();
    assert!(String::from_utf8(plain.stderr).unwrap().contains("Testing 3 tests\n"));
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn a_narrow_window_cuts_the_name_of_a_test() {
    let folder = tests("narrow-tests", 2, 400);
    for (columns, shown) in [(4, "T"), (27, "Testing 2/3  2 passed  "), (28, "Testing 2/3  2 passed  \u{6f22}"), (29, "Testing 2/3  2 passed  \u{6f22}"), (30, "Testing 2/3  2 passed  \u{6f22}\u{5b57}")] {
        let run = on_a_terminal(&mut dream(&folder, &["test", "main.dream", "--color=never"]), columns, false, |_, _| None);
        assert!(run.status.success() && run.drawn().iter().any(|l| l == shown), "{columns}: {:?}", run.drawn());
    }
    let slow = tests("narrow-slow-tests", 2, 1500);
    for (columns, shown) in [(30, "Testing 2/3  2 passed  \u{6f22}\u{5b57}"), (32, "Testing 2/3  2 passed   (1 s)"), (34, "Testing 2/3  2 passed  \u{6f22} (1 s)"), (40, "Testing 2/3  2 passed  \u{6f22}\u{5b57} thr (1 s)")] {
        let run = on_a_terminal(&mut dream(&slow, &["test", "main.dream", "--color=never"]), columns, false, |_, _| None);
        assert!(run.status.success() && run.drawn().iter().any(|l| l == shown), "{columns}: {:?}", run.drawn());
    }
    std::fs::remove_dir_all(folder).unwrap();
    std::fs::remove_dir_all(slow).unwrap();
}

#[test]
fn who_interrupts_tests_finds_an_empty_line() {
    for (name, signal, more) in [("tests-interrupt", None, &["--release"][..]), ("tests-interrupt-debug", None, &[]), ("tests-term", Some(15), &["--release"]), ("tests-term-debug", Some(15), &[])] {
        let folder = tests(name, 2, 600_000);
        let args = [&["test", "main.dream"][..], more].concat();
        let run = on_a_terminal(&mut dream(&folder, &args), 100, false, end_at("three", signal));
        assert_eq!((run.status.signal(), run.left().split('\n').next_back().unwrap()), (Some(signal.unwrap_or(2)), ""), "{name}: {:?}", run.all());
        assert!(run.took < Duration::from_secs(500), "{:?}", run.took);
        std::fs::remove_dir_all(folder).unwrap();
    }
}

#[test]
fn a_signal_that_ends_the_tests_is_always_the_end_of_dream_too() {
    let folder = tests("tests-ended-often", 2, 600_000);
    let ended = || on_a_terminal(&mut dream(&folder, &["test", "main.dream"]), 100, false, end_at("three", Some(15))).status;
    assert_eq!(ended().signal(), Some(15));
    let others: Vec<_> = std::thread::scope(|threads| {
        let all: Vec<_> = (0..8).map(|_| threads.spawn(|| (0..8).map(|_| ended()).filter(|s| s.signal() != Some(15)).collect::<Vec<_>>())).collect();
        all.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    assert!(others.is_empty(), "{} of 64: {others:?}", others.len());
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn a_key_that_is_echoed_does_not_break_a_full_line() {
    let folder = project("full", &format!("use std.time.millis\n\ntest \"{}\" {{\n    Io.sleep(millis(20_000)) else {{}}\n}}\n", "a long name ".repeat(9)));
    for args in [&["test", "main.dream"][..], &["test", "main.dream", "--release"]] {
        let run = on_a_terminal(&mut dream(&folder, args), 40, false, end_at("a long", None));
        let left = run.left_within(Some(40));
        assert_eq!((run.status.signal(), left.split('\n').next_back(), left.contains("Testing")), (Some(2), Some(""), false), "{left:?} {:?}", run.all());
    }
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn a_workspace_for_several_machines_says_which_part_it_builds() {
    let folder = project("parts", "");
    std::fs::remove_file(folder.join("main.dream")).unwrap();
    std::fs::write(folder.join("dream.toml"), "[workspace]\nmembers = [\"apps\"]\n").unwrap();
    for (member, target) in [("one", ""), ("two", "target = \"wasm32-wasi\"\n")] {
        let app = folder.join("apps").join(member);
        std::fs::create_dir_all(app.join("src")).unwrap();
        std::fs::write(app.join("dream.toml"), format!("[program]\n{target}")).unwrap();
        std::fs::write(app.join("src/main.dream"), large(many(), "")).unwrap();
    }
    let built = on_a_terminal(&mut dream(&folder, &["build", "--release"]), 100, false, |_, _| None);
    let drawn = built.drawn();
    let of = |part: &str| drawn.iter().rposition(|l| l.starts_with(part) && l[part.len()..].starts_with(char::is_uppercase));
    assert!(built.status.success() && matches!((of("[1/2] "), of("[2/2] ")), (Some(one), Some(two)) if one < two), "{drawn:?}\n{}", built.left());
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn several_programs_are_counted() {
    let folder = project("several", "");
    std::fs::remove_file(folder.join("main.dream")).unwrap();
    std::fs::write(folder.join("dream.toml"), "[workspace]\nmembers = [\"apps\"]\n").unwrap();
    for (member, last) in [("one", ""), ("two", ""), ("three", "    let wrong: u32 = \"\"\n")] {
        let source = folder.join("apps").join(member).join("src");
        std::fs::create_dir_all(&source).unwrap();
        std::fs::write(source.join("main.dream"), large(many() / 2, last)).unwrap();
    }
    let build = || on_a_terminal(&mut dream(&folder, &["build", "--release"]), 200, false, |_, _| None);
    let refused = build();
    assert!(refused.status.code() == Some(1) && refused.left().starts_with("error[E0200]"), "{}", refused.left());
    std::fs::write(folder.join("apps/three/src/main.dream"), large(many() / 2, "")).unwrap();
    let built = build();
    let counted: Vec<(usize, usize, String)> = built.drawn().iter().filter_map(|l| after_a_word(l, "Building").map(|c| (c.0, c.1, c.2.to_owned()))).collect();
    let names_one = |c: &(usize, usize, String)| ["one", "two", "three"].iter().any(|m| c.2.starts_with(&format!("programs  apps/{m}")));
    let is_between_two = |c: &(usize, usize, String)| c.2 == "programs";
    assert!(counted.iter().any(names_one) && counted.iter().all(|c| c.1 == 3 && (names_one(c) || is_between_two(c))), "{:?}", built.drawn());
    assert!(built.status.success() && built.left().starts_with("Built 3 programs (release) in ") && built.left().lines().count() == 1, "{:?}", built.left());
    assert!(built.out.starts_with("3 programs in "), "{:?}", built.out);
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn who_does_not_look_is_told_nothing_new() {
    let folder = project("piped", &large(many(), ""));
    let build = |more: &[&str]| dream(&folder, &[&["build", "--release", "--no-cache", "main.dream", "-o", "app"], more].concat()).output().unwrap();
    let piped = build(&[]);
    assert!(piped.status.success() && piped.stdout.is_empty() && piped.stderr.is_empty(), "{piped:?}");
    let plain = String::from_utf8(build(&["--progress=plain"]).stderr).unwrap();
    let words: Vec<&str> = plain.lines().map(|l| l.split(' ').next().unwrap()).collect();
    assert_eq!(words, ["Reading", "Checking", "Checking", "Proving", "Translating", "Optimizing", "Generating", "Linking", "Built"], "{plain}");
    assert!(!plain.contains(['\r', '\x1b']), "{plain:?}");
    let always = String::from_utf8(build(&["--progress=always"]).stderr).unwrap();
    assert!(always.contains("\x1b[K") && always.contains("Built "), "{always:?}");
    for how in [&["--json"][..], &["--diagnostics=json"], &["--progress=never"], &["--json", "--progress=always"]] {
        let quiet = on_a_terminal(dream(&folder, &["check", "--no-cache", "main.dream"]).args(how), 100, false, |_, _| None);
        assert!(quiet.status.success() && quiet.all().is_empty() && quiet.out.is_empty(), "{how:?}: {:?}", quiet.all());
    }
    let mut dumb = dream(&folder, &["check", "--no-cache", "main.dream"]);
    let told = on_a_terminal(dumb.env("TERM", "dumb"), 100, false, |_, _| None).all();
    assert!(told.starts_with("Checked ") && told.lines().count() == 1 && !told.contains('\x1b'), "{told:?}");
    std::fs::remove_dir_all(folder).unwrap();
}
