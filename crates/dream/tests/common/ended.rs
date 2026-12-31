#![allow(dead_code)]
use std::path::{Path, PathBuf};
use std::process::{Child, Command};

pub const KILL: i32 = 9;

unsafe extern "C" {
    fn kill(process: i32, signal: i32) -> i32;
    safe fn getpgid(process: i32) -> i32;
}

pub struct Started(i32);

impl Started {
    fn known(number: u32) -> Started {
        let number = i32::try_from(number).unwrap();
        assert!(number > 1 && number != std::process::id() as i32, "{number} is no process of this test");
        Started(number)
    }
    pub fn by_us(child: &Child) -> Started {
        Started::known(child.id())
    }
    pub fn group_of(child: &Child) -> Started {
        let Started(number) = Started::by_us(child);
        assert!(getpgid(number) == number, "{number} has no group of its own");
        Started(-number)
    }
    pub fn all_of(program: &Path, asked: &str) -> Vec<Started> {
        let program = program.canonicalize().unwrap_or(program.to_owned());
        let ours = [std::env::temp_dir(), PathBuf::from(env!("CARGO_TARGET_TMPDIR"))].map(|d| d.canonicalize().unwrap_or(d));
        assert!(ours.iter().any(|d| program.starts_with(d) && program != *d), "{} was not made by a test", program.display());
        running(&program, asked).into_iter().map(Started::known).collect()
    }
    #[cfg(target_os = "linux")]
    pub fn all_marked(mark: (&str, &str), called: &str) -> Vec<Started> {
        let (name, value) = mark;
        assert!(value.starts_with(&format!("{}-", std::process::id())) && !called.is_empty(), "{name}={value} is no mark of this test");
        let mark = format!("{name}={value}");
        let is_marked = |process: &u32| std::fs::read(format!("/proc/{process}/environ")).is_ok_and(|all| all.split(|b| *b == 0).any(|e| e == mark.as_bytes()));
        let is_called = |process: &u32| std::fs::read(format!("/proc/{process}/cmdline")).is_ok_and(|all| String::from_utf8_lossy(&all).split('\0').next().unwrap().contains(called));
        let all = std::fs::read_dir("/proc").unwrap().flatten().filter_map(|e| e.file_name().to_str()?.parse().ok());
        all.filter(is_called).filter(is_marked).map(Started::known).collect()
    }
    #[cfg(target_os = "linux")]
    pub fn worked(&self) -> std::time::Duration {
        let status = std::fs::read_to_string(format!("/proc/{}/stat", self.number())).unwrap_or_default();
        let numbers = status.rsplit(')').next().unwrap();
        std::time::Duration::from_millis(numbers.split_whitespace().skip(11).take(2).filter_map(|n| n.parse::<u64>().ok()).sum::<u64>() * 10)
    }
    #[cfg(not(target_os = "linux"))]
    pub fn stands_still_after(&self, _: &str) -> bool {
        false
    }
    #[cfg(target_os = "linux")]
    pub fn stands_still_after(&self, text: &str) -> bool {
        let read = |what: &str| std::fs::read_to_string(format!("/proc/{}/{what}", self.number())).unwrap_or_default();
        let has_a_log = || std::fs::read_link(format!("/proc/{}/fd/2", self.number())).is_ok_and(|to| to.to_string_lossy().starts_with("/memfd:"));
        read("stat").rsplit(')').next().unwrap().trim_start().starts_with('t') && has_a_log() && read("fd/2").contains(text)
    }
    pub fn number(&self) -> i32 {
        self.0.abs()
    }
    pub fn tell(&self, signal: i32) -> bool {
        unsafe { kill(self.0, signal) == 0 }
    }
}

#[cfg(target_os = "linux")]
fn running(program: &Path, asked: &str) -> Vec<u32> {
    let all = std::fs::read_dir("/proc").unwrap().flatten().filter_map(|e| e.file_name().to_str()?.parse().ok());
    let is_asked = |process: &u32| asked.is_empty() || std::fs::read(format!("/proc/{process}/cmdline")).is_ok_and(|all| all.split(|b| *b == 0).any(|a| a == asked.as_bytes()));
    all.filter(|p| std::fs::read_link(format!("/proc/{p}/exe")).is_ok_and(|exe| exe == program)).filter(is_asked).collect()
}

#[cfg(not(target_os = "linux"))]
fn running(program: &Path, asked: &str) -> Vec<u32> {
    let called = format!("^{}{}{asked}", program.display(), if asked.is_empty() { "" } else { " " });
    let found = Command::new("pgrep").args(["-f", &called]).output().unwrap();
    String::from_utf8_lossy(&found.stdout).lines().filter_map(|l| l.parse().ok()).collect()
}

#[test]
fn only_what_a_test_has_started_is_ended() {
    use std::os::unix::process::CommandExt;
    let mut alone = Command::new("sleep").arg("100").process_group(0).spawn().unwrap();
    let mut beside = Command::new("sleep").arg("100").spawn().unwrap();
    let refuses = |ask: &dyn Fn()| std::panic::catch_unwind(std::panic::AssertUnwindSafe(ask)).is_err();
    assert!(refuses(&|| _ = Started::group_of(&beside)));
    assert!([0, 1, u32::MAX, std::process::id()].iter().all(|n| refuses(&|| _ = Started::known(*n))));
    assert!(["/bin/sh", "/", ""].iter().all(|p| refuses(&|| _ = Started::all_of(Path::new(p), ""))));
    assert!(Started::group_of(&alone).tell(KILL) && Started::by_us(&beside).tell(KILL));
    assert!(!alone.wait().unwrap().success() && !beside.wait().unwrap().success());
}
