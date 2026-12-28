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
