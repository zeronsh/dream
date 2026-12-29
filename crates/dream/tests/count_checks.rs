#![cfg(unix)]

use std::path::Path;
use std::process::Command;

fn counted(file: &str, way: &str, optimized: bool) -> (String, Option<i32>) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let how: &[&str] = if optimized { &["-O"] } else { &[] };
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["run", "--no-cache", "--accept-assume", "--count-checks"]).args(how).args([file, way]).current_dir(root).env_remove("DREAM_DIAGNOSTICS").output().unwrap();
    (String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned(), o.status.code())
}

fn picked(said: &str) -> u64 {
    said.lines().filter(|l| l.contains("bounds: all[at]")).map(|l| l.split_whitespace().next().unwrap().parse::<u64>().unwrap()).sum()
}

fn total(said: &str) -> (u64, String) {
    let all: Vec<&str> = said.lines().filter(|l| l.contains(" checks executed")).collect();
    assert_eq!(all.len(), 1, "{said}");
    let (n, more) = all[0].trim().split_once(" checks executed").unwrap();
    (n.parse().unwrap(), more.into())
}

#[test]
fn checks_are_counted_however_a_program_with_c_ends() {
    for optimized in [false, true] {
        for (way, wanted, status) in [("return", 3, Some(0)), ("after", 5, Some(0)), ("threads", 12003, Some(0)), ("exit", 3, Some(3)), ("_exit", 3, Some(4)), ("proc", 3, Some(5)), ("panic", 3, Some(101)), ("check", 7, Some(101))] {
            let (said, code) = counted("tests/counted/ends.dream", way, optimized);
            let (all, more) = total(&said);
            assert_eq!((picked(&said), code, &*more), (wanted, status, ""), "{way} {optimized}\n{said}");
            assert!(all >= wanted, "{said}");
        }
    }
}

#[test]
fn a_program_that_is_killed_says_so_beside_its_counts() {
    for optimized in [false, true] {
        let (said, code) = counted("tests/counted/ends.dream", "killed", optimized);
        assert_ne!(code, Some(0), "{said}");
        assert!(picked(&said) == 3 && total(&said).1.starts_with(" until the program was ended (signal: 9"), "{said}");
    }
}

#[test]
fn a_program_that_never_began_to_count_is_an_error() {
    const PROGRAM: &str = "@trusted\n\nuse std.c.Foreign\n\nforeign \"one\" {\n    fn one() -> i32\n}\n\nfn main()\n    needs Foreign, Out\n{\n    Out.println(\"{one()}\")\n}\n";
    const IN_DREAM: &str = "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn _exit(code: i32) -> never\n}\n\n@at_load\nforeign fn quits() needs Foreign { _exit(0) }\n\npub foreign fn one() -> i32 { 1 }\n";
    const IN_C: &str = "#include <unistd.h>\n__attribute__((constructor)) static void quits(void) { _exit(0); }\nint one(void) { return 1; }\n";
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("never-begins");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), PROGRAM).unwrap();
    std::fs::write(dir.join("one.dream"), IN_DREAM).unwrap();
    std::fs::write(dir.join("one.c"), IN_C).unwrap();
    let dream = |args: &[&str]| Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(&dir).env_remove("DREAM_DIAGNOSTICS").output().unwrap();
    let cc = |args: &[&str]| Command::new("cc").args(args).arg("one.c").current_dir(&dir).output().unwrap();
    let made = if cfg!(target_os = "linux") {
        dream(&["build", "--accept-assume", "one.dream", "-o", "libone.so"])
    } else if cfg!(target_os = "macos") {
        cc(&["-dynamiclib", "-install_name", "@rpath/libone.dylib", "-o", "libone.dylib"])
    } else {
        cc(&["-shared", "-fPIC", "-o", "libone.so"])
    };
    assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
    let ran = dream(&["run", "--accept-assume", "--count-checks", "--library-path=.", "a.dream"]);
    let said = String::from_utf8_lossy(&ran.stderr);
    assert!(!ran.status.success() && said.contains("cannot count checks: the program ended before it began to count") && !said.contains("checks executed"), "{said}");
}

#[test]
fn a_program_without_c_is_counted() {
    for optimized in [false, true] {
        let (said, code) = counted("tests/counted/without_c.dream", "", optimized);
        assert_eq!((picked(&said), total(&said).1, code), (3, String::new(), Some(0)), "{said}");
    }
}
