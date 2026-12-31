#![cfg(any(target_os = "linux", target_os = "freebsd", target_os = "macos", windows))]

#[path = "common/skipped.rs"]
mod told;

use std::path::{Path, PathBuf};
use std::process::Command;

fn place(name: &str, program: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("fuzzing-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fuzz").join(program), dir.join(program)).unwrap();
    dir
}

fn ran(dir: &Path, args: &[&str]) -> (String, bool) {
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(dir).env_remove("DREAM_DIAGNOSTICS").env("DREAM_SHRINKING", "0").output().unwrap();
    (String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned(), o.status.success())
}

fn saved(dir: &Path) -> Vec<PathBuf> {
    let mut all = vec![];
    let mut open = vec![dir.join(".dream/fuzz")];
    while let Some(d) = open.pop() {
        for e in std::fs::read_dir(d).into_iter().flatten().flatten() {
            if e.path().is_dir() { open.push(e.path()) } else { all.push(e.path()) }
        }
    }
    all
}

#[test]
fn wrong_programs_are_found_out_and_the_case_is_made_small() {
    let dir = place("found", "found.dream");
    let (said, passed) = ran(&dir, &["test", "--fuzz=300", "found.dream"]);
    assert!(!passed && said.contains("0 passed, 5 failed"), "{said}");
    for wanted in ["@case(b\"DREAMBOX\\xef\\xbe\\xad\\xde\\xcb\\xd5\")", "@case([Op.Push(0), Op.Push(0), Op.Push(0), Op.Push(0), Op.Push(0)])", "@case(\"magic\", 77123)", "@case(1001, 1008)", "integer overflow at found.dream:50:12"] {
        assert!(said.contains(wanted), "{wanted}\n{said}");
    }
    let (again, passed) = ran(&dir, &["test", "found.dream"]);
    assert!(!passed && again.contains("0 passed, 5 failed") && again.contains("@case(\"magic\", 77123)"), "{again}");
    let failing: Vec<_> = saved(&dir).into_iter().filter(|f| f.file_name().unwrap().to_string_lossy().starts_with("failed-")).collect();
    assert!(failing.len() >= 5, "{failing:?}");
    for f in failing {
        let (said, passed) = ran(&dir, &["test", &format!("--replay={}", f.strip_prefix(&dir).unwrap().display()), "found.dream"]);
        assert!(!passed && said.contains("4 passed, 1 failed"), "{said}");
    }
}

#[test]
fn a_right_program_passes_and_keeps_what_reaches_new_code() {
    let dir = place("fine", "fine.dream");
    let (said, passed) = ran(&dir, &["test", "--fuzz=1", "fine.dream"]);
    assert!(passed && said.contains("2 passed, 0 failed"), "{said}");
    assert!(saved(&dir).len() > 10);
    let (said, passed) = ran(&dir, &["test", "fine.dream"]);
    assert!(passed && said.contains("3 passed, 0 failed"), "{said}");
}

#[test]
fn a_kept_case_counts_as_one_that_meets_the_requires() {
    let dir = place("counts", "fine.dream");
    let slow = |turns: u64, least: u64| format!("fn slow(n: u64) -> u64 {{\n    var x = n\n    for i in 0..{turns}u64 {{ x = x *% 31 +% i ^ (x >> 7) }}\n    x\n}}\n\ntest \"a slow one\"(n: u64)\n    requires n >= {least}\n{{\n    expect n == 1000 || slow(n) != 1\n}}\n");
    let file = dir.join("slow.dream");
    std::fs::write(&file, slow(300, 5)).unwrap();
    let (said, passed) = ran(&dir, &["test", "-O", "--fuzz=2", "slow.dream"]);
    assert!(passed, "{said}");
    let kept = saved(&dir);
    let (folder, one) = (kept[0].parent().unwrap().to_owned(), std::fs::read(&kept[0]).unwrap());
    kept.iter().for_each(|f| std::fs::remove_file(f).unwrap());
    for (n, least) in [(1000u64, 5), (3, 5), (1000, 1 << 63)] {
        let case = [&one[..one.len() - 8], &n.to_le_bytes()].concat();
        (0..120).for_each(|k| std::fs::write(folder.join(format!("copy{k:03}")), &case).unwrap());
        std::fs::write(&file, slow(300_000_000, least)).unwrap();
        let (said, passed) = ran(&dir, &["test", "-O", "--again", "slow.dream"]);
        assert!(passed && said.contains("1 passed, 0 failed"), "{n} {least}\n{said}");
    }
}

#[test]
fn what_was_found_is_told_as_json() {
    let dir = place("json", "found.dream");
    let (said, passed) = ran(&dir, &["test", "--fuzz=300", "--json", "found.dream", "steps"]);
    assert!(!passed && said.lines().count() == 3 && said.lines().all(|l| l.starts_with('{') && l.ends_with('}')), "{said}");
    assert!(said.contains(r#"{"fails":"a list of steps","case":"@case([Op.Push(0), Op.Push(0), Op.Push(0), Op.Push(0), Op.Push(0)])","replay":".dream/fuzz/found/a_list_of_steps/failed-"#), "{said}");
    assert!(said.contains(r#"{"test":"a list of steps","passed":false,"output":""#), "{said}");
}

#[test]
fn mistakes_in_tests_with_parameters_are_explained() {
    let dir = place("mistakes", "fine.dream");
    for (text, wanted) in [
        ("@case(1)\ntest \"a\" {\n    expect true\n}\n", "`@case` gives values to the parameters of a test"),
        ("struct S { x: i32 }\n\ntest \"a\"(s: S) {\n    expect s.x == s.x\n}\n", "`S` does not implement `Sample`"),
        ("test \"a\"(x: i32) {\n    expect y == x\n}\n", "there is no `y` in scope"),
        ("@case(1, 2)\ntest \"a\"(x: i32) {\n    expect x == x\n}\n", "argument"),
        ("test \"a\"(x: u64)\n    requires x == 77\n{\n    expect x == 77\n}\n", "random cases meet the `requires` of the test"),
        ("@case(3)\ntest \"a\"(x: u64) {\n    expect x != 3\n}\n", "this is `@case` number 1 of the test"),
    ] {
        std::fs::write(dir.join("wrong.dream"), text).unwrap();
        let (said, passed) = ran(&dir, &["test", "wrong.dream"]);
        assert!(!passed && said.contains(wanted), "{text}\n{said}");
    }
}

const ENDINGS: &str = "fn deep(n: u64) -> u64 { if n == 0 { 0 } else { deep(n - 1) + n % 7 } }

test \"never ends\"(x: u8) {
    var y = x
    while y == 77 { y = y / 1 }
}

test \"ends the program\"(x: u8) {
    if x == 79 { Proc.exit(0) }
}

test \"ends the program badly\"(x: u8) {
    if x == 78 { Proc.exit(1) }
}

test \"ends the program like a part of the search\"(x: u8) {
    if x == 76 { Proc.exit(8) }
}

test \"goes too deep\"(x: u16) {
    if x > 60000 { expect deep(1 << 40) == 1 }
}

test \"fine\"(x: u8) {
    expect x as u32 < 256
}
";

#[test]
fn a_case_that_ends_the_program_or_never_ends_is_told() {
    let dir = place("endings", "fine.dream");
    std::fs::write(dir.join("endings.dream"), ENDINGS).unwrap();
    let (said, passed) = ran(&dir, &["test", "--fuzz=2", "endings.dream"]);
    assert!(!passed && said.contains("1 passed, 5 failed"), "{said}");
    for wanted in ["@case(76)\n  it ends the program, with status 8", "@case(77)\n  it takes longer than 5 seconds", "@case(79)\n  it ends the program, with status 0", "@case(78)\n  it ends the program, with status 1", "@case(60001)\npanic: stack overflow"] {
        assert!(said.contains(wanted), "{wanted}\n{said}");
    }
}

#[test]
fn a_case_at_the_edge_of_the_stack_overflows_it_each_time() {
    let text = "fn deep(n: u64) -> u64 { if n == 0 { 0 } else { deep(n - 1) + n % 7 } }\n\ntest \"deep\"(n: u16) { expect deep(n as u64 * 16) != 1 }\n";
    for args in [&["test", "--fuzz=2", "edge.dream"][..], &["test", "edge.dream"]] {
        let dir = place("edge", "fine.dream");
        std::fs::write(dir.join("edge.dream"), text).unwrap();
        let (said, passed) = ran(&dir, args);
        assert!(!passed && said.contains(")\npanic: stack overflow") && said.contains("--replay="), "{said}");
        let kept = saved(&dir).into_iter().find(|p| p.file_name().unwrap().to_string_lossy().starts_with("failed-")).unwrap();
        for _ in 0..3 {
            let (said, passed) = ran(&dir, &["test", &format!("--replay={}", kept.display()), "edge.dream"]);
            assert!(!passed && said.contains(")\npanic: stack overflow"), "{said}");
        }
    }
}

#[test]
fn a_test_that_ends_the_program_is_told_with_its_status() {
    let dir = place("status", "fine.dream");
    let text = "test \"none\" { Proc.exit(0) }\n\ntest \"three\" {\n    Out.println(\"said\")\n    Proc.exit(3)\n}\n\ntest \"case\"(n: u8) {\n    if n == 7 { Proc.exit(8) }\n    expect n < 8\n}\n\ntest \"panics\" { panic(\"oh\") }\n\ntest \"fine\" { expect 1 + 1 == 2 }\n";
    std::fs::write(dir.join("status.dream"), text.replace("test \"case\"", "@case(7)\n@case(5)\ntest \"case\"")).unwrap();
    let (said, passed) = ran(&dir, &["test", "status.dream"]);
    assert!(!passed && said.contains("1 passed, 4 failed"), "{said}");
    for wanted in ["FAILED none\n  it ends the program, with status 0\n", "FAILED three\n  it ends the program, with status 3\n", "FAILED case\n  it ends the program, with status 8\n", "FAILED panics\npanic: oh at "] {
        assert!(said.contains(wanted), "{wanted}\n{said}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_test_that_a_signal_ends_says_so() {
    let dir = place("signal", "fine.dream");
    let text = "@trusted\n\nuse std.sys\n\ntest \"a\" { sys.linux(62, sys.linux(39, 0, 0, 0, 0, 0, 0) as usize, 9, 0, 0, 0, 0) }\n\ntest \"b\" { panic(\"oh\") }\n";
    std::fs::write(dir.join("signal.dream"), text).unwrap();
    let (said, passed) = ran(&dir, &["test", "signal.dream"]);
    assert!(!passed && said.contains("FAILED a\n  signal 9 ends it\nFAILED b\npanic: oh"), "{said}");
}

#[test]
fn a_run_of_a_simulated_world_that_ends_the_program_says_so() {
    let dir = place("left", "fine.dream");
    for status in [0, 7, 9] {
        let text = format!("use std.sim\n\ntest \"a\" {{\n    sim.each_seed(1, |_| {{ Proc.exit({status}) }})\n}}\n");
        std::fs::write(dir.join("left.dream"), text).unwrap();
        let (said, passed) = ran(&dir, &["test", "left.dream"]);
        let wanted = format!("seed 0 ended the program, with status {status}");
        assert!(!passed && said.contains(&wanted) && said.contains("seed 0 of 1 fails"), "{said}");
    }
}

#[test]
fn a_run_of_a_simulated_world_that_fails_only_once_says_with_what() {
    let dir = place("only_once", "fine.dream");
    let text = "use std.sim\n\ntest \"a\" {\n    sim.each_seed(50, |w| {\n        if w.seed == 20 && !Fs.exists(\"been\") {\n            Fs.write_text(\"been\", \"here\") catch { _ => {} }\n            panic(\"no room for one more\")\n        }\n    })\n}\n";
    std::fs::write(dir.join("once.dream"), text).unwrap();
    std::fs::remove_file(dir.join("been")).ok();
    let (said, passed) = ran(&dir, &["test", "once.dream"]);
    assert!(!passed && said.contains("it does not fail when it runs alone") && said.contains("it failed with:\npanic: no room for one more"), "{said}");
}

#[cfg(target_os = "linux")]
#[test]
fn a_program_for_windows_starts_itself_again_for_its_cases() {
    let dir = place("windows", "found.dream");
    let wine = || {
        let mut c = Command::new("wine");
        c.current_dir(&dir).env("WINEPREFIX", dir.join("prefix")).env("WINEDEBUG", "-all").env_remove("DREAM_DIAGNOSTICS").env_remove("DISPLAY");
        c
    };
    if wine().args(["cmd", "/c", "exit"]).output().is_err() {
        return told::skipped("cases of a program for Windows", "this system has no wine");
    }
    let world = "use std.sim\n\ntest \"worlds\" {\n    sim.each_seed(200, |w| { expect w.roll(50) != 7 })\n}\n";
    std::fs::write(dir.join("worlds.dream"), world).unwrap();
    std::fs::write(dir.join("endings.dream"), ENDINGS.replace("deep(1 << 40)", "deep(1)")).unwrap();
    for (program, seconds, wanted) in [
        ("found", "10", &["0 passed, 2 failed", "@case(b\"DREAMBOX\\xef\\xbe\\xad\\xde\\xcb\\xd5\")", "@case(\"magic\", 77123)"][..]),
        ("endings", "2", &["2 passed, 4 failed", "@case(76)\n  it ends the program, with status 8", "@case(77)\n  it takes longer than 5 seconds", "@case(79)\n  it ends the program, with status 0", "@case(78)\n  it ends the program, with status 1"][..]),
        ("worlds", "", &["0 passed, 1 failed", "seed 35 of 200 fails; `dream test --seed 35:1 ..` runs it again, with chance only in its first 1 decisions"][..]),
    ] {
        let file = format!("{program}.exe");
        let (said, built) = ran(&dir, &["test", "--fuzz", "--target=x86_64-windows", "--no-run", "-o", &file, &format!("{program}.dream")]);
        assert!(built, "{said}");
        let mut run = wine();
        if !seconds.is_empty() {
            run.env("DREAM_FUZZ", seconds);
        }
        let o = run.arg(&file).args((program == "found").then_some("number")).output().unwrap();
        let said = String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).replace("\r\n", "\n");
        for wanted in wanted {
            assert!(!o.status.success() && said.contains(wanted), "{wanted}\n{said}");
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_run_of_a_simulated_world_that_a_signal_ends_says_so() {
    let dir = place("ended", "fine.dream");
    for (signal, wanted) in [(14, "seed 0 took longer than 30 seconds"), (27, "seed 0 took longer than 30 seconds"), (9, "seed 0 was ended by signal 9")] {
        let text = format!("@trusted\n\nuse std.sim\nuse std.sys\n\ntest \"a\" {{\n    sim.each_seed(1, |_| {{ sys.linux(62, sys.linux(39, 0, 0, 0, 0, 0, 0) as usize, {signal}, 0, 0, 0, 0) }})\n}}\n");
        std::fs::write(dir.join("ended.dream"), text).unwrap();
        let (said, passed) = ran(&dir, &["test", "ended.dream"]);
        assert!(!passed && said.contains(wanted) && said.contains("seed 0 of 1 fails"), "{said}");
    }
}

#[test]
fn what_a_program_has_not_yet_written_is_written_once_when_a_seed_panics() {
    let dir = place("held", "fine.dream");
    let text = "use std.io.OsOut\nuse std.sim.each_seed\n\ntest \"a\" {\n    provide Out = OsOut {}\n    Out.print(\"said|\")\n    each_seed(3) |_| { panic(\"in a child\") }\n}\n";
    std::fs::write(dir.join("held.dream"), text).unwrap();
    let (said, passed) = ran(&dir, &["test", "held.dream"]);
    assert!(!passed && said.contains("panic: in a child") && said.matches("said|").count() == 1, "{said}");
}

#[test]
fn a_question_mark_stops_a_test_with_parameters_where_it_stands() {
    let dir = place("stopped", "stopped.dream");
    let (said, passed) = ran(&dir, &["test", "stopped.dream"]);
    assert!(!passed && said.contains("1 passed, 4 failed"), "{said}");
    for wanted in ["stopped.dream:25: expected say(n)?", "stopped.dream:30: expected v.at(n)?", "stopped.dream:35: expected take_key(n)?", "stopped.dream:42: expected twice(n)?", "@case(10)"] {
        assert!(said.contains(wanted), "{wanted}\n{said}");
    }
}

#[test]
fn no_more_tests_and_cases_run_at_once_than_asked_for() {
    let dir = place("alone", "alone.dream");
    for args in [&["test", "--again", "-j", "1", "alone.dream"][..], &["test", "-j", "1", "--fuzz=1", "alone.dream"]] {
        let (said, passed) = ran(&dir, args);
        assert!(passed && said.contains("passed, 0 failed"), "{args:?}: {said}");
    }
    if std::thread::available_parallelism().is_ok_and(|n| n.get() == 1) {
        return told::skipped("two cases at once", "there is one core");
    }
    let (said, passed) = ran(&dir, &["test", "-j", "2", "--fuzz=5", "alone.dream"]);
    assert!(!passed && said.contains("a number"), "two at once are not seen: {said}");
}

#[cfg(target_os = "linux")]
fn most_kilobytes_of_a_child() -> i64 {
    unsafe extern "C" {
        fn getrusage(who: i32, usage: *mut i64) -> i32;
    }
    const CHILDREN: i32 = -1;
    let mut usage = [0i64; 18];
    assert_eq!(unsafe { getrusage(CHILDREN, usage.as_mut_ptr()) }, 0);
    usage[4]
}

#[test]
#[cfg(target_os = "linux")]
fn interpreted_tests_go_on_after_made_up_values_and_give_their_memory_back() {
    let dir = place("interpreted", "some_end_it.dream");
    let compiled = ran(&dir, &["test", "--debug", "some_end_it.dream"]);
    let interpreted = ran(&dir, &["test", "--interp", "some_end_it.dream"]);
    for ((said, passed), case) in [(compiled, "@case(1)"), (interpreted, "a case fails, found after 1 cases:\n    @case(")] {
        assert!(!passed && said.contains("6 passed, 2 failed"), "{said}");
        for wanted in ["FAILED an index is out of bounds", "FAILED a case is wrong", case] {
            assert!(said.contains(wanted), "{wanted}\n{said}");
        }
    }
    let most = most_kilobytes_of_a_child();
    assert!(most < 1 << 20, "{most} KB");
}

#[test]
#[cfg(target_os = "macos")]
fn cases_go_on_when_their_program_cannot_be_started_again_or_does_not_come_as_far_again() {
    const NOTE: &str = "note: the tests run in copies of this process, because the program cannot be started again: ";
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fuzzing-not-again");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let program = |first: &str| format!("use std.os.IoError\nuse std.sim.each_seed\n\nfn first()\n    needs Fs, Alloc\n    fails IoError\n{{\n    {first}\n}}\n\ntest \"first\" {{ expect try first() is Ok(_) }}\n\n@case(7)\ntest \"cases\"(n: u32) {{ expect n != 7 }}\n\ntest \"seeds\" {{\n    expect try Fs.create_dir(\"made\") is Ok(_)\n    each_seed(20, |w| {{ expect w.seed != 9 }})\n}}\n");
    for (name, first, told) in [("stays", "Fs.save(\"other\", [])?", 0), ("removed", "Fs.remove(\"removed\")?", 1)] {
        let _ = std::fs::remove_dir(dir.join("made"));
        std::fs::write(dir.join(format!("{name}.dream")), program(first)).unwrap();
        let (said, passed) = ran(&dir, &["test", "-j", "1", &format!("{name}.dream"), "-o", name]);
        assert!(!passed && said.contains("1 passed, 2 failed") && said.contains("expected n != 7") && said.contains("seed 9 of 20 fails"), "{name}: {said}");
        assert_eq!(said.matches(NOTE).count(), told, "{name}: {said}");
    }
}
