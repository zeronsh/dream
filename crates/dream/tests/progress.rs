#![cfg(unix)]

use std::ffi::CStr;
use std::fmt::Write as _;
use std::fs::File;
use std::io::{Read as _, Write as _};
use std::os::fd::{AsRawFd as _, FromRawFd as _};
use std::os::unix::process::{CommandExt as _, ExitStatusExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

const NO_CONTROL: i32 = if cfg!(target_os = "linux") { 0o400 } else { 0x20000 };
const NOT_INHERITED: i32 = if cfg!(target_os = "linux") { 0o2000000 } else { 0 };
const SET_SIZE: std::ffi::c_ulong = if cfg!(target_os = "linux") { 0x5414 } else { 0x8008_7467 };
const TAKE_CONTROL: std::ffi::c_ulong = if cfg!(target_os = "linux") { 0x540e } else { 0x2000_7461 };
const INTERRUPT: &[u8] = b"\x03";

unsafe extern "C" {
    safe fn posix_openpt(flags: i32) -> i32;
    safe fn grantpt(file: i32) -> i32;
    safe fn unlockpt(file: i32) -> i32;
    fn ptsname(file: i32) -> *const std::ffi::c_char;
    fn ioctl(file: i32, request: std::ffi::c_ulong, ...) -> i32;
    safe fn setsid() -> i32;
}

struct Seen {
    pieces: Vec<(Duration, String)>,
    out: String,
    status: ExitStatus,
    took: Duration,
}

#[derive(Default)]
struct Terminal {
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
        let mut terminal = Terminal::default();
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

fn on_a_terminal(command: &mut Command, columns: u16, all_of_it: bool, mut answer: impl FnMut(&str) -> Option<&'static [u8]>) -> Seen {
    let master = posix_openpt(2 | NO_CONTROL | NOT_INHERITED);
    assert!(master >= 0 && grantpt(master) == 0 && unlockpt(master) == 0, "a terminal");
    let name = unsafe { CStr::from_ptr(ptsname(master)) }.to_str().unwrap().to_owned();
    let mut master = unsafe { File::from_raw_fd(master) };
    let slave = File::options().read(true).write(true).open(name).unwrap();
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
            ioctl(0, TAKE_CONTROL, 0);
            Ok(())
        });
    }
    let start = Instant::now();
    let mut child = command.spawn().unwrap();
    command.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
    let out = child.stdout.take().map(|mut out| {
        std::thread::spawn(move || {
            let mut text = String::new();
            out.read_to_string(&mut text).unwrap();
            text
        })
    });
    let (mut pieces, mut all, mut buffer) = (vec![], String::new(), [0; 4096]);
    while let Ok(n) = master.read(&mut buffer)
        && n > 0
    {
        let piece = String::from_utf8_lossy(&buffer[..n]).into_owned();
        all += &piece;
        pieces.push((start.elapsed(), piece));
        if let Some(keys) = answer(&all) {
            master.write_all(keys).unwrap();
        }
    }
    let status = child.wait().unwrap();
    Seen { pieces, out: out.map_or(String::new(), |t| t.join().unwrap()), status, took: start.elapsed() }
}

fn dream(folder: &Path, args: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_dream"));
    command.current_dir(folder).args(args).env_remove("DREAM_DIAGNOSTICS");
    command
}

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
const MANY: usize = 6000;

fn after_a_word<'a>(line: &'a str, word: &str) -> Option<(usize, usize, &'a str)> {
    let (counts, rest) = line.strip_prefix(word)?.trim_start().split_once(' ')?;
    let (done, all) = counts.split_once('/')?;
    Some((done.parse().ok()?, all.parse().ok()?, rest))
}

#[test]
fn a_quick_build_says_only_what_it_made() {
    let folder = project("quick", SMALL);
    assert!(dream(&folder, &["check", "main.dream"]).output().unwrap().status.success());
    let built = on_a_terminal(&mut dream(&folder, &["build", "main.dream", "-o", "app"]), 80, false, |_| None);
    let left = built.left();
    assert!(built.status.success() && left.contains(" (debug) in ") && left.ends_with(" -> app\n") && left.lines().count() == 1, "{left:?}");
    assert!(built.out.is_empty() && built.took.as_millis() > 150 || !built.all().contains('\x1b'), "{:?}", built.all());
    let again = on_a_terminal(&mut dream(&folder, &["build", "main.dream", "-o", "app"]), 80, false, |_| None);
    assert!(again.left().contains(", all from the cache, "), "{:?}", again.left());
    let run = on_a_terminal(&mut dream(&folder, &["run", "main.dream"]), 80, false, |_| None);
    assert!(run.out == "hello\n" && (run.left().is_empty() || run.took.as_millis() > 500), "{:?}", run.left());
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn a_slow_build_shows_how_far_it_is() {
    let folder = project("slow", &large(MANY, ""));
    let built = on_a_terminal(&mut dream(&folder, &["build", "--release", "--no-cache", "main.dream", "-o", "app"]), 200, false, |_| None);
    let drawn = built.drawn();
    assert!(built.status.success() && built.out.is_empty() && built.took > Duration::from_millis(300), "{:?}", built.took);
    assert!(built.pieces[0].0 >= Duration::from_millis(150), "{:?}", built.pieces[0]);
    assert!(drawn.len() >= 2 && drawn.len() <= built.took.as_millis() as usize / 100 + 1, "{} lines in {:?}", drawn.len(), built.took);
    let optimizing: Vec<(usize, usize, &str)> = drawn.iter().filter_map(|l| after_a_word(l, "Optimizing")).collect();
    assert!(!optimizing.is_empty(), "{drawn:?}");
    assert!(optimizing.is_sorted_by_key(|c| c.0) && optimizing.iter().all(|c| c.0 <= c.1 && c.1 >= MANY && c.2.starts_with("functions")), "{optimizing:?}");
    let left = built.left();
    assert!(left.lines().count() == 1 && left.starts_with("Built ") && left.contains(" (release) in ") && left.contains("B -> app\n"), "{left:?}");
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn an_error_takes_the_place_of_the_line() {
    let folder = project("error", &large(MANY, "    let wrong: u32 = \"\"\n"));
    let args = ["check", "--no-cache", "main.dream"];
    let refused = on_a_terminal(&mut dream(&folder, &args), 100, false, |_| None);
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
    let folder = project("run", &large(MANY, ""));
    let run = on_a_terminal(&mut dream(&folder, &["run", "--release", "--no-cache", "main.dream"]), 100, true, |_| None);
    let left = run.left();
    let lines: Vec<&str> = left.lines().collect();
    assert!(run.status.success() && !run.drawn().is_empty(), "{left}");
    assert!(matches!(lines[..], [built, "the end 0"] if built.starts_with("Built in ")) || run.took < Duration::from_millis(600) && lines == ["the end 0"], "{left:?}");
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn who_interrupts_finds_an_empty_line() {
    let folder = project("interrupt", &large(4 * MANY, ""));
    let mut is_sent = false;
    let ended = on_a_terminal(&mut dream(&folder, &["build", "--release", "--no-cache", "main.dream", "-o", "app"]), 100, false, |all| (all.contains("\x1b[K") && !std::mem::replace(&mut is_sent, true)).then_some(INTERRUPT));
    assert_eq!(ended.status.signal(), Some(2), "{:?}", ended.left());
    assert_eq!(ended.left(), "", "{:?}", ended.all());
    assert!(!ended.drawn().is_empty() && !folder.join("app").exists());
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn a_narrow_window_cuts_the_line() {
    let folder = project("narrow", &large(MANY, ""));
    let built = on_a_terminal(&mut dream(&folder, &["build", "--release", "--no-cache", "main.dream", "-o", "app"]), 20, false, |_| None);
    let drawn = built.drawn();
    assert!(!drawn.is_empty() && drawn.iter().all(|l| l.chars().count() <= 19), "{drawn:?}");
    assert!(built.left().starts_with("Built "), "{:?}", built.left());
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
        std::fs::write(source.join("main.dream"), large(MANY / 2, last)).unwrap();
    }
    let build = || on_a_terminal(&mut dream(&folder, &["build", "--release"]), 200, false, |_| None);
    let refused = build();
    assert!(refused.status.code() == Some(1) && refused.left().starts_with("error[E0200]"), "{}", refused.left());
    std::fs::write(folder.join("apps/three/src/main.dream"), large(MANY / 2, "")).unwrap();
    let built = build();
    let counted: Vec<(usize, usize, String)> = built.drawn().iter().filter_map(|l| after_a_word(l, "Building").map(|c| (c.0, c.1, c.2.to_owned()))).collect();
    assert!(!counted.is_empty() && counted.iter().all(|c| c.1 == 3 && ["one", "two", "three"].iter().any(|m| c.2.starts_with(&format!("programs  apps/{m}")))), "{:?}", built.drawn());
    assert!(built.status.success() && built.left().starts_with("Built 3 programs (release) in ") && built.left().lines().count() == 1, "{:?}", built.left());
    assert!(built.out.starts_with("3 programs in "), "{:?}", built.out);
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn who_does_not_look_is_told_nothing_new() {
    let folder = project("piped", &large(MANY, ""));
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
        let quiet = on_a_terminal(dream(&folder, &["check", "--no-cache", "main.dream"]).args(how), 100, false, |_| None);
        assert!(quiet.status.success() && quiet.all().is_empty() && quiet.out.is_empty(), "{how:?}: {:?}", quiet.all());
    }
    let mut dumb = dream(&folder, &["check", "--no-cache", "main.dream"]);
    let told = on_a_terminal(dumb.env("TERM", "dumb"), 100, false, |_| None).all();
    assert!(told.starts_with("Checked ") && told.lines().count() == 1 && !told.contains('\x1b'), "{told:?}");
    std::fs::remove_dir_all(folder).unwrap();
}
