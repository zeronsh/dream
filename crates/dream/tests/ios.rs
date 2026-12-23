#![cfg(any(all(target_os = "linux", target_arch = "x86_64"), all(target_os = "macos", target_arch = "aarch64")))]

#[path = "common/foreign.rs"]
mod shared;

use shared::*;
use std::path::PathBuf;

const TARGETS: [(&str, u32); 2] = [("--target=aarch64-ios", 2), ("--target=aarch64-ios-sim", 7)];
const MODES: [&[&str]; 2] = [&[], &["-O"]];
const COMMANDS: usize = 32;
const BUILT_FOR: u32 = 0x32;
const OLDEST: u32 = 17 << 16 | 4 << 8;

fn place(name: &str, text: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("ios").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), text).unwrap();
    dir
}

fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

fn command(bytes: &[u8], wanted: u32) -> usize {
    let mut at = COMMANDS;
    for _ in 0..word(bytes, 16) {
        if word(bytes, at) == wanted {
            return at;
        }
        at += word(bytes, at + 4) as usize;
    }
    panic!("the program has no command {wanted:#x}");
}

#[test]
fn a_program_says_for_which_system_it_is() {
    let dir = place("hello", "fn main()\n    needs Out\n{\n    Out.println(\"hello\")\n}\n");
    for (target, platform) in TARGETS {
        for mode in MODES {
            good(dream(&dir, &[&["build", target, "a.dream", "-o", "a"], mode].concat()), "the program");
            let bytes = std::fs::read(dir.join("a")).unwrap();
            let at = command(&bytes, BUILT_FOR);
            assert_eq!([word(&bytes, at + 8), word(&bytes, at + 12)], [platform, OLDEST]);
            if cfg!(target_os = "macos") {
                good(run("codesign", &["-v", "--strict", "a"], &dir), "codesign");
            }
        }
    }
    let o = dream(&dir, &["run", TARGETS[1].0, "a.dream"]);
    assert!(!o.status.success() && String::from_utf8_lossy(&o.stderr).contains("do not run on this machine"));
}

const CHILD: &str = "fn date() -> String\n    needs Proc, Alloc\n    fails IoError\n{\n    Proc.run([\"date\"])?.out\n}\n\nfn main()\n    needs Proc, Alloc, Out\n    fails IoError\n{\n    Out.println(date()?)\n}\n";
const FORK: &str = "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn fork() -> i32\n    fn mmap(at: ptr<u8>?, len: usize, how: i32, kind: i32, file: i32, from: i64) -> ptr<u8>?\n}\n\nfn main()\n    needs Foreign\n{\n    CALL\n}\n";

#[test]
fn what_an_app_must_not_do_is_an_error_that_names_it() {
    const NO_PROCESS: &str = "an app on iOS cannot start another process";
    const NO_CODE: &str = "no memory that can be executed";
    let forked = FORK.replace("CALL", "fork()");
    let mapped = FORK.replace("CALL", "mmap(None, 16384, 1 | 4, 0x1002, -1, 0)");
    let cases = [("child", CHILD, 5, NO_PROCESS, "Proc.run"), ("fork", &forked, 13, NO_PROCESS, "`fork`"), ("code", &mapped, 13, NO_CODE, "`mmap`")];
    for (name, text, line, what, how) in cases {
        let dir = place(name, text);
        for (target, _) in TARGETS {
            for args in [&["check"][..], &["build", "-o", "a"], &["build", "-O", "-o", "a"]] {
                let o = dream(&dir, &[args, &[target, "--accept-assume", "a.dream"]].concat());
                let said = String::from_utf8_lossy(&[o.stderr, o.stdout].concat()).into_owned();
                assert!(!o.status.success(), "{name} {args:?}");
                assert!([&format!("a.dream:{line}:"), "E0907", what, how].iter().all(|w| said.contains(*w)), "{name} {args:?}: {said}");
            }
        }
    }
    let harmless = FORK.replace("CALL", "mmap(None, 16384, 1 | 2, 0x1002, -1, 0)");
    good(dream(&place("data", &harmless), &["build", TARGETS[0].0, "--accept-assume", "a.dream", "-o", "a"]), "memory for data");
}

#[test]
fn what_is_only_for_other_systems_may_stand_behind_a_question() {
    let asked = CHILD.replace("    Proc.run", "    if on_ios() { return \"no date\".to_string() }\n    Proc.run");
    let dir = place("asked", &format!("use std.intrinsics.on_ios\n\n{asked}"));
    good(dream(&dir, &["build", TARGETS[0].0, "a.dream", "-o", "a"]), "a program with a question");
    good(dream(&dir, &["build", "a.dream", "-o", "b"]), "the same for this machine");
}
