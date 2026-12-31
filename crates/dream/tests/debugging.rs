mod common;
#[cfg(unix)]
#[path = "common/ended.rs"]
mod ended;

use common::OPTIMIZES;
use common::cases::patient;
#[cfg(unix)]
use ended::{KILL, Started};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

fn cases() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/debug")
}

fn ran(dir: &Path, line: &str) -> String {
    let mut command = if cfg!(target_os = "freebsd") { Command::new("sh") } else { Command::new(env!("CARGO_BIN_EXE_dream")) };
    if cfg!(target_os = "freebsd") {
        command.args(["-c", "ulimit -s 8192; exec \"$0\" \"$@\"", env!("CARGO_BIN_EXE_dream")]);
    }
    let is_set = |word: &&str| word.split_once('=').is_some_and(|(name, _)| name.starts_with("DREAM_"));
    let set = line.split_whitespace().take_while(is_set).filter_map(|word| word.split_once('='));
    let o = command.envs(set).args(line.split_whitespace().skip_while(is_set)).current_dir(dir).env_remove("DREAM_DIAGNOSTICS").output().unwrap();
    let (out, err) = (String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    let out = if out.is_empty() { String::new() } else { format!("--- output\n{out}") };
    format!("$ {line}\n{err}{out}--- exit status {}\n", o.status.code().map_or("none".into(), |c| c.to_string()))
}

const GIVES_UP_AFTER: Duration = Duration::from_secs(600);
const KNOWN_ON_ARM: &str = "  2 * 9223372036854775807 does not fit `i64`\n";

#[test]
fn interpreted_programs_use_the_files_of_this_system() {
    let (more, count) = if cfg!(windows) { ("", 14) } else { (" links, database", 15) };
    let said = ran(&cases().join("../.."), &format!("test --interp std/os.dream files folders failures clocks environment{more}"));
    assert!(said.ends_with(&format!("{count} passed, 0 failed\n--- exit status 0\n")), "{said}");
}

#[test]
#[cfg(target_os = "macos")]
fn interpreted_programs_lock_files_make_holes_and_keep_attributes() {
    let said = ran(&cases().join("../.."), "test --interp tests/std/system_files.dream holes attributes owners others");
    assert!(said.ends_with("7 passed, 0 failed\n--- exit status 0\n"), "{said}");
}

#[test]
fn interpreted_programs_start_tasks() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("interpreted-tasks");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), "use std.sync.Atomic\n\nfn main()\n    needs Out, Io, Alloc\n{\n    let sum = Atomic(0usize)\n    Io.scope |mut tasks| {\n        for i in 0..100usize { tasks.spawn(|| { Io.yield() else {}; _ = sum.add(i) }) }\n    }\n    Out.println(\"{sum.load()}\")\n}\n").unwrap();
    let said = ran(&dir, "run --interp a.dream");
    assert!(said.ends_with("--- output\n4950\n--- exit status 0\n"), "{said}");
}

#[test]
fn interpreted_programs_may_make_long_texts() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("long-texts");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), "fn main()\n    needs Out, Alloc\n{\n    let big = \"0123456789\".repeat(100_000)\n    let twice = \"{big}{big}\".len\n    Out.println(\"{twice}\")\n}\n").unwrap();
    let said = ran(&dir, "run --interp a.dream");
    assert!(said.ends_with("--- output\n2000000\n--- exit status 0\n"), "{said}");
}

#[test]
fn interpreted_programs_make_large_values_in_packed_fields() {
    let program = "tests/run/large_values_made_in_packed_fields";
    let root = cases().join("../..");
    let expected = std::fs::read_to_string(root.join(format!("{program}.expect"))).unwrap();
    let said = ran(&root, &format!("run --interp {program}.dream"));
    assert!(said.ends_with(&format!("--- output\n{expected}--- exit status 0\n")), "{said}");
}

#[test]
#[cfg(any(target_os = "linux", target_os = "freebsd", windows, all(target_os = "macos", target_arch = "aarch64")))]
fn reports_and_traces_are_as_written() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("debugging");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let mut wrong = String::new();
    let mut names: Vec<String> = std::fs::read_dir(cases()).unwrap().filter_map(|f| f.unwrap().file_name().to_str()?.strip_suffix(".expect").map(str::to_owned)).collect();
    names.sort();
    assert!(names.len() >= 20, "{names:?}");
    for name in names {
        let program = format!("{name}.dream");
        std::fs::copy(cases().join(&program), dir.join(&program)).unwrap();
        let file = cases().join(format!("{name}.expect"));
        let expected = std::fs::read_to_string(&file).unwrap();
        let runs = expected.split("$ ").skip(1).filter(|r| OPTIMIZES || !r.lines().next().unwrap().contains(" -O"));
        let expected: String = runs.map(|r| format!("$ {r}")).collect();
        let lines: Vec<&str> = expected.lines().filter_map(|l| l.strip_prefix("$ ")).collect();
        let mut got: String = lines.iter().map(|l| ran(&dir, l)).collect();
        if cfg!(windows) {
            got = got.replace(".dream\\\\run\\\\", ".dream/run/").replace(".exe\"", "\"");
        }
        if cfg!(target_arch = "aarch64") {
            got = got.replace(KNOWN_ON_ARM, "");
        }
        if got != expected && OPTIMIZES && std::env::var_os("DREAM_BLESS").is_some() {
            std::fs::write(&file, &got).unwrap();
        } else if got != expected {
            wrong += &format!("{name}: `DREAM_BLESS=1` accepts this\n{got}\n");
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

#[test]
#[cfg(any(target_os = "linux", target_os = "freebsd", windows, all(target_os = "macos", target_arch = "aarch64")))]
fn a_test_that_fails_shows_its_variables_also_while_others_begin() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("shown-beside-others");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::copy(cases().join("tests.dream"), dir.join("tests.dream")).unwrap();
    let shown = |said: &str| said.lines().filter(|l| l.starts_with("    ") && l.contains(" = ")).count();
    let alone = shown(&ran(&dir, "test tests.dream"));
    assert!(alone > 3, "{alone}");
    dream_base::par::par_for(48, 1, |_| {
        let said = ran(&dir, "test tests.dream");
        assert_eq!(shown(&said), alone, "{said}");
    });
}

#[test]
#[cfg(any(target_os = "linux", target_os = "freebsd", windows, all(target_os = "macos", target_arch = "aarch64")))]
fn a_report_after_an_edit_is_that_of_a_whole_build() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("shown-after-an-edit");
    let _ = std::fs::remove_dir_all(&dir);
    dream_base::par::par_for(4, 1, |i| {
        let (name, how) = [("tests", "test tests.dream"), ("panics", "run panics.dream index"), ("generated", "run generated.dream"), ("values", "run values.dream moved")][i];
        let dir = dir.join(name);
        std::fs::create_dir_all(&dir).unwrap();
        let text = std::fs::read_to_string(cases().join(format!("{name}.dream"))).unwrap();
        for above in ["", "fn above(x: u32) -> u32 { x }\n\n", "fn above(x: u32) -> u32 {\n    x +% 1\n}\n\n", "fn above(x: u64) -> u64 { x }\n\n"] {
            std::fs::write(dir.join(format!("{name}.dream")), format!("{above}{text}")).unwrap();
            let [edited, again, whole] = ["", "", " --no-cache"].map(|cache| ran(&dir, &how.replacen(' ', &format!("{cache} "), 1)).lines().skip(1).filter(|l| !l.starts_with("in main(args = [")).collect::<Vec<_>>().join("\n"));
            assert!(whole.contains(" = "), "{whole}");
            assert!(edited == whole && again == whole, "above: {above}\nafter the edit: {edited}\nagain: {again}\nwhole: {whole}");
        }
    });
}

#[test]
fn a_trace_misses_no_turn_of_a_long_loop() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("long-loop");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), "fn main()\n    needs Out\n{\n    var sum = 0\n    for i in 0..3000 {\n        sum += i\n    }\n    Out.println(\"{sum}\")\n}\n").unwrap();
    let said = ran(&dir, "run --trace=a.dream:6 --limit 5000 a.dream");
    assert_eq!(said.lines().filter(|l| l.contains("i = ")).count(), 3000, "{said}");
}

fn copied_std(name: &str) -> std::path::PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for file in std::fs::read_dir(cases().join("../../std")).unwrap().map(|f| f.unwrap().path()).filter(|f| f.is_file()) {
        std::fs::copy(&file, dir.join(file.file_name().unwrap())).unwrap();
    }
    dir
}

#[test]
fn a_module_of_std_is_checked_when_it_is_named() {
    let dir = copied_std("checked_std");
    let text = std::fs::read_to_string(dir.join("math.dream")).unwrap();
    std::fs::write(dir.join("math.dream"), text + "\npub fn nobody_calls_this(a: i64) -> i64 { a.nothing() }\n").unwrap();
    let said = ran(&dir, "check math.dream");
    assert!(said.contains("E0112") && !said.contains("built with") && said.ends_with("exit status 1\n"), "{said}");
    assert!(ran(&dir, "check char.dream").ends_with("exit status 0\n"));
}

#[test]
fn a_library_that_is_not_the_one_of_the_compiler_is_named() {
    let dir = copied_std("other_std");
    let program = dir.join("../reads_a_number.dream");
    std::fs::write(&program, "fn main() needs Out { Out.println(\"{\"12\".to_i64():?}\") }\n").unwrap();
    let check = || {
        let o = std::process::Command::new(env!("CARGO_BIN_EXE_dream")).arg("check").arg(&program).env("DREAM_STD", &dir).output().unwrap();
        String::from_utf8(o.stderr).unwrap() + &String::from_utf8(o.stdout).unwrap()
    };
    assert_eq!(check(), "");
    let text = std::fs::read_to_string(dir.join("str.dream")).unwrap();
    std::fs::write(dir.join("str.dream"), text.replacen("parse_int<i64>(self.bytes())", "nothing<i64>(self.bytes())", 1)).unwrap();
    let said = check();
    assert!(said.contains("E0111") && said.contains("is not the one this compiler was built with"), "{said}");
}

const WEIGHED: &str = "
pub fn weighed(xs: [u32], weigh: fn(u32) -> u32) -> u32 {
    var (sum, most, least) = (0u32, 0u32, u32.MAX)
    for x in xs {
        let w = weigh(x)
        if w > most { most = w }
        if w < least { least = w }
        sum += w
    }
    var kept = 0usize
    for x in xs {
        if weigh(x) >= most / 2 { kept += 1 }
        if weigh(x) == least { kept -%= 1 }
    }
    if kept == xs.len { sum } else { sum - least }
}

pub fn joined_up<T: Add<T, Output = T> + Copy>(xs: [T], start: T, weigh: fn(T) -> T) -> T {
    var (sum, last, count) = (start, start, 0usize)
    for x in xs {
        last = weigh(x)
        if count % 2 == 0 { count += 2 } else { count += 1 }
        sum = sum + last
    }
    for x in xs {
        last = weigh(x)
        if count % 3 == 0 { count += 3 } else { count += 1 }
    }
    if count == 0 { last } else { sum }
}
";

#[test]
fn a_panic_in_a_function_of_std_that_takes_another_names_the_line_of_the_program() {
    let dir = copied_std("weighing_std");
    let text = std::fs::read_to_string(dir.join("math.dream")).unwrap();
    std::fs::write(dir.join("math.dream"), text + WEIGHED).unwrap();
    let work = Path::new(env!("CARGO_TARGET_TMPDIR")).join("weighing");
    std::fs::create_dir_all(&work).unwrap();
    let modes: &[&str] = if OPTIMIZES { &["", "--release", "--small"] } else { &[""] };
    std::thread::scope(|s| {
        for name in ["weighed(list,", "joined_up(list, 0u32,"] {
            for mode in modes {
                let (dir, work) = (&dir, &work);
                s.spawn(move || {
                    let file = work.join(format!("{}{mode}.dream", &name[..6]));
                    let function = &name[..name.find('(').unwrap()];
                    let calls = ["[1u32, 2]", "[1u32, 4_000_000_000, 4_000_000_000]"].map(|xs| name.replacen("list", xs, 1));
                    let text = format!("use std.math.{function}\n\nfn same(x: u32) -> u32 {{ x }}\n\nfn main()\n    needs Out\n{{\n    let first = {} same)\n    let again = {} same)\n    Out.println(\"{{first}} {{again}}\")\n}}\n", calls[0], calls[1]);
                    std::fs::write(&file, text).unwrap();
                    let o = std::process::Command::new(env!("CARGO_BIN_EXE_dream")).arg("run").args(Some(*mode).filter(|m| !m.is_empty())).arg(&file).env("DREAM_STD", dir).output().unwrap();
                    let said = String::from_utf8(o.stderr).unwrap();
                    let panic = said.lines().find(|l| l.starts_with("panic: ")).unwrap_or(&said);
                    assert!(panic.contains("integer overflow at ") && panic.ends_with(".dream:9:17"), "{name} {mode}: {said}");
                });
            }
        }
    });
}

const GIVEN_BACK: &str = "
@noinline
pub fn given_back(size: usize, times: usize, between: usize) -> usize
    needs Alloc
{
    let p = Alloc.alloc(size, 8)
    p.store(1)
    let sum = size + p.load() as usize
    for i in 0..times {
        Alloc.free(p, size, 8)
        if i != 0 { continue }
        for _ in 0..between {
            let q = Alloc.alloc(size, 8)
            q.store(2)
            Alloc.free(q, size, 8)
        }
    }
    sum
}
";

#[test]
fn a_block_that_a_program_gives_back_twice_is_told_in_every_way_of_running_that_checks() {
    let dir = copied_std("giving_std");
    let text = std::fs::read_to_string(dir.join("alloc.dream")).unwrap();
    std::fs::write(dir.join("alloc.dream"), text + GIVEN_BACK).unwrap();
    let work = Path::new(env!("CARGO_TARGET_TMPDIR")).join("giving");
    std::fs::create_dir_all(&work).unwrap();
    let dream = |args: &[&str], file: &Path| {
        let o = std::process::Command::new(env!("CARGO_BIN_EXE_dream")).args(args).arg(file).env("DREAM_STD", &dir).output().unwrap();
        String::from_utf8(o.stdout).unwrap() + &String::from_utf8(o.stderr).unwrap()
    };
    std::thread::scope(|s| {
        for alloc in ["Heap", "SharedHeap", "Arena"] {
            for mode in ["--interp", "--debug"] {
                let (dream, work) = (&dream, &work);
                s.spawn(move || {
                    let file = |name: &str, main: &str| {
                        let file = work.join(format!("{alloc}{mode}{name}.dream"));
                        std::fs::write(&file, format!("use std.alloc.{{SharedHeap, given_back}}\n\nfn main()\n    needs Out\n{{\n    {main}\n}}\n")).unwrap();
                        file
                    };
                    let once = file("once", &format!("for i in 0..12usize {{ provide Alloc = {alloc} {{}}; Out.println(\"{{given_back([16usize, 600, 100_000, 3_000_000][i / 3], 1, 5)}}\") }}"));
                    let all: String = [16, 600, 100_000, 3_000_000].iter().map(|n| format!("{}\n", n + 1).repeat(3)).collect();
                    assert_eq!(dream(&["run", mode], &once), all, "{alloc} {mode}");
                    for (size, between) in [(16, 2), (600, 0), (3_000_000, 2)] {
                        let twice = file(&size.to_string(), &format!("provide Alloc = {alloc} {{}}; Out.println(\"{{given_back({size}, 2, {between})}}\")"));
                        let told = dream(&["run", mode], &twice);
                        assert!(told.starts_with(if mode == "--interp" { "panic: memory was given back twice: the block of " } else { "panic: memory was given back twice" }), "{alloc} {mode} {size} {between}: {told}");
                    }
                });
            }
        }
    });
}

#[test]
fn a_test_of_std_that_fails_is_reported_like_any_other() {
    let dir = copied_std("copied_std");
    let text = std::fs::read_to_string(dir.join("alloc.dream")).unwrap();
    let test = "\ntest \"wrong\" {\n    provide Alloc = Arena(1.kib)\n    let sum = 1 + 1\n    expect \"{sum}\".to_string().len == 2\n}\n";
    std::fs::write(dir.join("alloc.dream"), text + test).unwrap();
    let said = ran(&dir, "test alloc.dream wrong");
    assert!(said.contains("FAILED wrong") && said.ends_with("0 passed, 1 failed\n--- exit status 1\n"), "{said}");
}

#[test]
fn tests_go_on_after_more_crashes_than_there_are_workers() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("crashes");
    std::fs::create_dir_all(&dir).unwrap();
    let tests: String = (0..150).map(|i| format!("test \"{i}\" {{ {} }}\n", if i % 10 == 9 { "expect true" } else { "panic(\"no\")" })).collect();
    std::fs::write(dir.join("crashes.dream"), tests + "fn main() {}\n").unwrap();
    for how in ["test crashes.dream", "test -O crashes.dream", "test -O --check-facts crashes.dream"] {
        let said = ran(&dir, how);
        assert!(said.ends_with("15 passed, 135 failed\n--- exit status 1\n"), "{said}");
    }
}

#[test]
#[cfg(target_os = "macos")]
fn tests_go_on_when_their_program_cannot_be_started_again() {
    const NOTE: &str = "note: the tests run in copies of this process, because the program cannot be started again: ";
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("not-again");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = dir.canonicalize().unwrap();
    let rest: String = (0..20).map(|i| format!("test \"{i}\" {{ {} }}\n", if i % 4 == 3 { "panic(\"no\")" } else { "looks_around()" })).collect();
    let around = "use std.os.IoError\n\nfn main() {}\n\nfn looks_around()\n    needs Env, Fs, Alloc\n{\n    expect Env.get(\"DREAM_WORKER\") is None && Env.get(\"DREAM_JOBS\") is Some(_)\n    expect try Fs.load(\"here.txt\") is Ok(_)\n}\n\n";
    std::fs::write(dir.join("here.txt"), "here").unwrap();
    std::fs::write(dir.join("other.dream"), "fn main()\n    needs Out\n{\n    Out.println(\"another program\")\n}\n").unwrap();
    std::fs::write(dir.join("more.dream"), "fn main() {}\ntest \"another test\" { expect true }\n").unwrap();
    let told = |line: &str| ran(&dir, line);
    for (name, first, why) in [
        ("stays", "expect true", None),
        ("removed", "Fs.remove(\"removed\")?", Some("its file is no longer the one that was started")),
        ("replaced", "Fs.rename(\"other\", \"replaced\")?", Some("its file is no longer the one that was started")),
        ("exchanged", "Fs.rename(\"more\", \"exchanged\")?", Some("its file is no longer the one that was started")),
    ] {
        assert!(told("build other.dream -o other").ends_with("exit status 0\n") && told("test --no-run more.dream -o more").ends_with("exit status 0\n"));
        std::fs::write(dir.join(format!("{name}.dream")), format!("{around}fn begins()\n    needs Fs, Alloc\n    fails IoError\n{{\n    {first}\n}}\n\ntest \"first\" {{ expect try begins() is Ok(_) }}\n\n{rest}")).unwrap();
        let said = told(&format!("test -j1 {name}.dream -o {name}"));
        assert!(said.ends_with("16 passed, 5 failed\n--- exit status 1\n") && !said.contains("another"), "{name}: {said}");
        assert_eq!(said.matches(NOTE).count(), why.is_some() as usize, "{name}: {said}");
        assert!(why.is_none_or(|w| said.contains(&format!("{NOTE}{w}. "))), "{name}: {said}");
    }
    let program = dir.join("stays").display().to_string();
    let not_again = format!("(deny process-exec* (require-all (literal \"{program}\") (process-path \"{program}\")))");
    for (rule, why) in [(not_again.as_str(), Some("the system does not allow it")), ("(deny file-write* (subpath \"/private/tmp\"))", Some("there is no place for a temporary file")), ("(deny process-fork)", None)] {
        let o = Command::new("/usr/bin/sandbox-exec").args(["-p", &format!("(version 1)(allow default){rule}"), "./stays", "0", "1"]).env("DREAM_JOBS", "1").current_dir(&dir).output().unwrap();
        let said = String::from_utf8_lossy(&o.stderr);
        assert_eq!(said.matches(NOTE).count(), why.is_some() as usize, "{rule}: {said}");
        assert!(why.is_none_or(|w| said.contains(&format!("{NOTE}{w}. "))), "{rule}: {said}");
    }
}

#[test]
#[cfg(any(target_os = "linux", target_os = "freebsd", windows, all(target_os = "macos", target_arch = "aarch64")))]
fn a_panic_behind_a_change_of_stacks_names_every_call() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("behind-a-change");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), include_str!("data/fails_behind_a_change_of_stacks.dream")).unwrap();
    let inside = ["in picked(xs = [7, 8, 9], at = 3) at a.dream:7:42", "in walked(xs = [7, 8, 9], from = ", " at a.dream:15:16", "  sum = 41, i = 2, n = 3", "in a callback in main() at a.dream:32:17", "mine = [7, 8, 9], n = 3"];
    let outside = ["in picked(xs = [1, 2, 3, 4, 5], at = 72) at a.dream:7:42", "in walked(xs = [1, 2, 3, 4, 5], from = ", " at a.dream:15:16", "  sum = 9, i = 2, n = 72", "in main(", "xs = [1, 2, 3, 4, 5]"];
    for (more, parts) in [("", inside), (" 2", outside)] {
        let said = ran(&dir, &format!("run --accept-assume a.dream{more}"));
        let mut rest = &said[..];
        for part in parts {
            rest = rest.split_once(part).unwrap_or_else(|| panic!("{part} is missing in {said}")).1;
        }
    }
}

#[test]
#[cfg(any(target_os = "linux", target_os = "freebsd", windows, all(target_os = "macos", target_arch = "aarch64")))]
fn endless_recursion_is_shortened() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("recursion");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::copy(cases().join("panics.dream"), dir.join("panics.dream")).unwrap();
    let text = ran(&dir, "run panics.dream deep");
    assert!(text.contains("panic: stack overflow\nin depth(") && text.contains(" more calls like these\nin depth(n = 1) at") && text.contains("in depth(n = 0) at") && text.lines().count() < 16, "{text}");
}

#[test]
#[cfg(target_os = "linux")]
fn a_program_beside_c_and_one_on_all_cores_tell_where_they_stop() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("beside-c");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let program = "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn abs(x: i32) -> i32\n    fn qsort(mut base: [i32], count: usize, size: usize, compare: foreign fn(ptr<i32>, ptr<i32>) -> i32)\n}\n\nforeign fn order(a: ptr<i32>, b: ptr<i32>) -> i32 {\n    let first = a.load()\n    100 / (first - 3) - b.load()\n}\n\nfn main(args: [str])\n    needs Foreign\n{\n    var list = [3, 5]\n    if args.len > 1 { qsort(mut list, 2, 4, order) }\n    list[0] = 1 / (abs(-2) - 2)\n}\n";
    std::fs::write(dir.join("a.dream"), program).unwrap();
    let said = ran(&dir, "run --accept-assume a.dream");
    assert!(said.contains("\nin main(args = [\".dream/run/a\"]) at a.dream:20:15\n") && said.contains("\n  list = [3, 5]\n"), "{said}");
    let said = ran(&dir, "run --accept-assume a.dream sorted");
    assert!(said.contains("\nin order(a = 0x") && said.contains(" at a.dream:12:5\n") && said.contains("\n  first = 3\n"), "{said}");
    let program = "use std.cores.Cores\n\nfn part(n: i64) -> i64 {\n    let left = n - 3\n    12 / left\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{part(3)}\")\n}\n";
    std::fs::write(dir.join("b.dream"), program).unwrap();
    let said = ran(&dir, "run b.dream");
    assert!(said.contains("\nin part(n = 3) at b.dream:5:5\n") && said.contains("\n  left = 0\nin main() at b.dream:11:"), "{said}");
}

const TOO_LARGE: &str = "fn shown(kind: usize, n: usize) -> usize
    needs Alloc
{
    match kind {
        0 => (n as i32).pow(40) as usize,
        1 => n.pow(n as u32 + 70),
        2 => \"ab\".repeat(usize.MAX - n).len,
        3 => (n as i8 - 100 - 40).abs() as usize,
        4 => [usize.MAX, n].iter().sum(),
        5 => [usize.MAX, n].iter().product(),
        6 => [usize.MAX, n].iter().fold(0usize, |a, b| a + b),
        _ => 0
    }
}

fn main(args: [str])
    needs Out, Alloc
{
    let kind = args[1].to_usize() else { 9 }
    Out.println(\"{shown(kind, args.len + 1)} {(-3).pow(3)} {2.pow(30)} {(-2i8).pow(7)} {0.pow(0)} {\"ab\".repeat(2)} {\"\".repeat(usize.MAX)}\")
}
";

#[test]
fn an_overflow_in_a_function_of_std_names_the_line_of_the_program() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("too_large");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), TOO_LARGE).unwrap();
    let modes: &[&str] = if OPTIMIZES { &["", "--release", "--small"] } else { &[""] };
    std::thread::scope(|s| {
        for (at, mode) in modes.iter().enumerate() {
            let dir = &dir;
            s.spawn(move || {
                let made = Command::new(env!("CARGO_BIN_EXE_dream")).arg("build").args(Some(*mode).filter(|m| !m.is_empty())).args(["a.dream", "-o", &format!("a{at}")]).current_dir(dir).output().unwrap();
                assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
                let run = |kind: usize| Command::new(dir.join(format!("a{at}"))).arg(kind.to_string()).output().unwrap();
                for kind in 0..7 {
                    let o = run(kind);
                    let said = String::from_utf8(o.stderr).unwrap();
                    let panic = said.lines().find(|l| l.starts_with("panic: ")).unwrap_or(&said);
                    assert!(panic.starts_with(&format!("panic: integer overflow at a.dream:{}:", kind + 5)), "{kind} {mode}: {said}");
                }
                assert_eq!(String::from_utf8(run(7).stdout).unwrap(), "0 -27 1073741824 -128 1 abab \n", "{mode}");
            });
        }
    });
}

#[test]
fn a_panic_ends_with_its_status_when_nobody_reads_the_report() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("unread-report");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), "fn main(args: [str]) {\n    let n = args.len\n    panic(\"{n} is wrong\")\n}\n").unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_dream")).args(["run", "a.dream"]).current_dir(&dir).stderr(Stdio::piped()).spawn().unwrap();
    let report = std::io::BufReader::with_capacity(1, child.stderr.take().unwrap());
    let first = patient::line(&mut child, report).0;
    assert_eq!((patient::status(&mut child).code(), &first[..]), (Some(101), "panic: 1 is wrong at a.dream:3:5\n"));
}

#[test]
fn a_program_is_shrunk_while_it_fails_the_same_way() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("reducing");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let text = std::fs::read_to_string(cases().join("panics.dream")).unwrap().replace("withdraw(mut acc, 11)", "withdrawn(mut acc, 11)");
    std::fs::write(dir.join("big.dream"), &text).unwrap();
    std::fs::copy(cases().join("tests.dream"), dir.join("tests.dream")).unwrap();
    let unknown = ran(&dir, "reduce big.dream -o small.dream -- dream check big.dream");
    let small = std::fs::read_to_string(dir.join("small.dream")).unwrap();
    assert!(small.lines().count() == 3 && small.contains("withdrawn") && unknown.contains("97 lines became 3 in "), "{small}{unknown}");
    assert_eq!(std::fs::read_to_string(dir.join("big.dream")).unwrap(), text);
    let said = ran(&dir, "reduce tests.dream --says 1:21 -- dream check tests.dream");
    assert!(said.contains("does not contain the text"), "{said}");
}

#[test]
fn a_type_too_large_that_only_std_handles_is_an_error_not_a_crash() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("too_large");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("large.dream"), "fn main()\n    needs Alloc, Out\n{\n    let a: Vec<[isize; 2147483648]> = []\n    let b = a.clone()\n    Out.println(\"{b.len}\")\n}\n").unwrap();
    let said = ran(&dir, "build large.dream");
    assert!(said.contains("error E0900: `[isize; 2147483648]`, a type of 2 GiB or more") && !said.contains("internal"), "{said}");
}

#[test]
fn a_program_that_ran_without_a_cache_leaves_nothing_behind() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("passing");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("tmp")).unwrap();
    std::fs::write(dir.join("seven.dream"), "fn main()\n    needs Proc\n{\n    Proc.exit(7)\n}\n\ntest \"seven\" { expect 3 + 4 == 7 }\n").unwrap();
    for (how, status) in [("run", 7), ("run --release", 7), ("test", 0), ("test -O", 0)] {
        let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(how.split(' ')).args(["--no-cache", "seven.dream"]).current_dir(&dir).env(if cfg!(windows) { "TMP" } else { "TMPDIR" }, dir.join("tmp")).output().unwrap();
        assert_eq!(o.status.code(), Some(status), "{how}: {}", String::from_utf8_lossy(&o.stderr));
        assert_eq!(std::fs::read_dir(dir.join("tmp")).unwrap().count(), 0, "{how}");
    }
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn a_thread_that_ends_a_traced_program_while_another_is_stepped_ends_it() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("ends-while-stepped");
    std::fs::create_dir_all(&dir).unwrap();
    let begun = "use std.thread.threads\n\n@noinline\nfn half(n: u64) -> u64 { n / 2 }\n\nfn main() {\n    threads(|t| {\n";
    let ends = "        t.start(|| {\n            var x = 1u64\n            for i in 0..1_000_000u64 { x = x *% 6364136223846793005 +% i }\n            if x != 0 { panic(\"over\") }\n        })\n";
    let steps = "        var sum = 0u64\n        loop { sum += half(sum) + 1 }\n    })\n}\n";
    std::fs::write(dir.join("ends.dream"), format!("{begun}{ends}{steps}")).unwrap();
    for _ in 0..40 {
        let mut command = Command::new(env!("CARGO_BIN_EXE_dream"));
        command.args(["run", "ends.dream", "--trace", "half"]).current_dir(&dir).stdout(Stdio::null()).stderr(Stdio::null());
        let (mut child, start) = (command.spawn().unwrap(), Instant::now());
        while child.try_wait().unwrap().is_none() {
            if start.elapsed() > GIVES_UP_AFTER {
                child.kill().unwrap();
                panic!("the program has ended and `dream` still waits");
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(child.wait().unwrap().code(), Some(101));
    }
}

#[test]
#[cfg(any(all(target_os = "linux", target_arch = "x86_64"), all(target_os = "macos", target_arch = "aarch64")))]
fn a_program_that_calls_libraries_is_traced_and_reported_like_others() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("traced-libraries");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), include_str!("data/calls_libraries.dream")).unwrap();
    assert!(ran(&dir, "build --accept-assume a.dream -o a").ends_with("--- exit status 0\n"));
    let report = ["the index is 2, the length is 2", "in at(list = [1, 2], i = 2) at a.dream:", "list = [1, 2], sum = 24, i = 2", "--- exit status 101"];
    let tests = ["FAILED halves", "left:  4", "1 passed, 1 failed", "--- exit status 1"];
    let cases: [(&str, &[&str], &[&str]); 9] = [
        ("run a.dream", &[], &report),
        ("run --no-cache a.dream", &[], &report),
        ("run --trace=half a.dream", &["half(x = -8)", "half returns 4"], &report),
        ("run --trace=whole a.dream", &["whole(x = 2.5)", "whole returns 2.0"], &report),
        ("run --trace=compare a.dream", &["compare("], &report),
        ("run --trace=sorted,main a.dream", &["sorted(first = 5)", "sorted returns 3", "main() at"], &report),
        ("run --trace=a.dream:26 a.dream", &["a.dream:26: x = -8"], &report),
        ("test a.dream", &[], &tests),
        ("test --trace=half,sorted a.dream", &["half returns 4", "sorted returns 3"], &tests),
    ];
    dream_base::par::par_for(cases.len(), 1, |i| {
        let (line, traced, told) = cases[i];
        let said = ran(&dir, line);
        let missing: Vec<_> = traced.iter().chain(told).filter(|t| !said.contains(**t)).collect();
        assert!(missing.is_empty(), "{line}: {missing:?} in\n{said}");
    });
}

#[test]
#[cfg(target_os = "linux")]
fn a_trace_misses_no_call_of_other_threads() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("traced-threads");
    std::fs::create_dir_all(&dir).unwrap();
    let begun = "use std.thread.threads\n\n@noinline\nfn half(n: u64) -> u64 { n / 2 }\n\nfn main() {\n    threads(|t| {\n";
    let calls = "        t.start(|| { for i in 0..500u64 { if half(i * 2) != i { panic(\"wrong\") } } })\n";
    std::fs::write(dir.join("many.dream"), format!("{begun}{}    }})\n}}\n", calls.repeat(4))).unwrap();
    let said = ran(&dir, "run many.dream --trace half --limit 100000");
    assert_eq!(said.matches("half returns").count(), 2000);
    assert!(said.ends_with("--- exit status 0\n"));
}

#[test]
#[cfg(unix)]
fn a_program_built_before_std_was_laid_aside_is_explained_after() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("before-std");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    assert!(Command::new("cp").arg(env!("CARGO_BIN_EXE_dream")).arg(dir.join("dream")).status().unwrap().success());
    std::fs::write(dir.join("a.dream"), "fn last(xs: Vec<i64>, i: usize) -> i64 { xs[i] }\nfn main() needs Out, In {\n    provide Alloc = Arena(1.kib)\n    var xs = Vec<i64>()\n    for i in 0..9i64 { xs.push(i) }\n    for line in In.lines() { xs.push(1) }\n    let long = \"long \".repeat(50)\n    var known: Map<str, i64> = Map.new()\n    known.insert(long, 1)\n    xs.remove(3)\n    Out.println(\"{last(xs, 11)}\")\n}\n").unwrap();
    let mut run = Command::new(dir.join("dream")).args(["run", "a.dream"]).current_dir(&dir).env("XDG_CACHE_HOME", dir.join("cache")).stdin(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let input = run.stdin.take();
    let begin = Instant::now();
    while std::fs::metadata(dir.join("dream.std")).map_or(0, |m| m.len()) == 0 {
        assert!(begin.elapsed() < GIVES_UP_AFTER, "std is not laid aside");
        std::thread::sleep(Duration::from_millis(50));
    }
    drop(input);
    let said = String::from_utf8(patient::output(run).stderr).unwrap();
    assert!(said.contains("in last(") && said.contains("i = 11"), "{said}");
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn a_test_that_fails_in_a_large_program() -> (PathBuf, Command) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("outlives-the-compiler");
    std::fs::create_dir_all(&dir).unwrap();
    let dir = dir.canonicalize().unwrap();
    let functions: String = (0..4000).map(|n| format!("pub fn f{n}(x: u32, k: u32) -> u32 {{\n    var all = x\n    for i in 0..k {{ if i % 3 == {n} % 3 {{ all = all *% {n} +% i }} }}\n    {}\n}}\n\n", if n == 0 { "all".into() } else { format!("f{}(all, k)", n - 1) })).collect();
    let tests = "test \"it fails\" {\n    let x = f3999(1, 3)\n    let is_right = x == x +% 1\n    expect is_right\n}\n\ntest \"it passes\" { expect f3(1, 3) == f3(1, 3) }\n";
    std::fs::write(dir.join("many.dream"), functions + tests).unwrap();
    let program = dir.join("many");
    let mut command = Command::new(env!("CARGO_BIN_EXE_dream"));
    command.args(["test", "many.dream", "-o"]).arg(&program).current_dir(&dir).stdout(Stdio::null()).stderr(Stdio::piped());
    patient::output(command.spawn().unwrap());
    (program, command)
}

#[test]
#[cfg(target_os = "macos")]
fn the_message_of_a_test_outlives_the_compiler() {
    let (_, mut command) = a_test_that_fails_in_a_large_program();
    let start = Instant::now();
    patient::output(command.spawn().unwrap());
    let (whole, mut told) = (start.elapsed(), 0);
    for i in 0..120 {
        let mut child = command.spawn().unwrap();
        std::thread::sleep(whole * (10 + i % 40) / 50 + whole * (i / 40) / 150);
        let is_ended = child.try_wait().unwrap().is_none() && Started::by_us(&child).tell(KILL);
        let said = String::from_utf8(patient::output(child).stderr).unwrap();
        assert!(!said.contains("FAILED it fails") || said.contains(": expected is_right\n"), "ended: {is_ended}: {said}");
        told += (is_ended && said.contains("1 passed, 1 failed\n")) as usize;
    }
    assert!(told > 0, "no compiler was ended while a test that had failed was looked at");
}

#[test]
#[cfg(target_os = "linux")]
fn the_message_of_a_test_outlives_the_compiler() {
    let (program, mut command) = a_test_that_fails_in_a_large_program();
    for _ in 0..3 {
        let mut child = command.spawn().unwrap();
        let start = Instant::now();
        let mut before = None;
        loop {
            if start.elapsed() >= GIVES_UP_AFTER || child.try_wait().unwrap().is_some() {
                panic!("no test stands still for its report: {}", String::from_utf8_lossy(&patient::output(child).stderr));
            }
            let is_held = Started::all_of(&program, "").iter().any(|p| p.stands_still_after("expected is_right"));
            let worked = Started::by_us(&child).worked();
            before = is_held.then(|| before.unwrap_or(worked));
            if before.is_some_and(|b| worked - b >= Duration::from_millis(30)) {
                break;
            }
            std::thread::sleep(Duration::from_millis(if is_held { 20 } else { 2 }));
        }
        assert!(Started::by_us(&child).tell(KILL));
        let said = String::from_utf8(patient::output(child).stderr).unwrap();
        assert!(said.contains("FAILED it fails\n  ") && said.contains(": expected is_right\n1 passed, 1 failed\n"), "{said}");
    }
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn tests_that_are_stopped_from_outside_leave_no_program_behind() {
    use std::os::unix::process::CommandExt;
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("stopped-from-outside");
    std::fs::create_dir_all(&dir).unwrap();
    let dir = dir.canonicalize().unwrap();
    let body = "    var x = 1u64\n    loop {\n        x = x *% 6364136223846793005 +% 1\n        assert x != 0\n    }\n";
    let tests: String = (0..4).map(|n| format!("test \"never done {n}\" {{\n{body}}}\n\n")).collect();
    std::fs::write(dir.join("never.dream"), tests).unwrap();
    for round in 0..20 {
        let program = dir.join(format!("never-{round}"));
        let mut command = Command::new(env!("CARGO_BIN_EXE_dream"));
        command.args(["test", "never.dream", "-o"]).arg(&program).current_dir(&dir).process_group(0);
        let mut child = command.stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap();
        let start = Instant::now();
        while Started::all_of(&program, "").len() < 2 {
            assert!(start.elapsed() < GIVES_UP_AFTER, "the tests do not start");
            std::thread::sleep(Duration::from_millis(5));
        }
        std::thread::sleep(Duration::from_millis(round * 3));
        for signal in [15, if cfg!(target_os = "macos") { 19 } else { 18 }] {
            Started::group_of(&child).tell(signal);
        }
        let start = Instant::now();
        while child.try_wait().unwrap().is_none() || !Started::all_of(&program, "").is_empty() {
            if start.elapsed() > GIVES_UP_AFTER {
                let left = Started::all_of(&program, "");
                left.iter().for_each(|p| _ = p.tell(KILL));
                let _ = child.kill();
                panic!("round {round}: {} programs still run", left.len());
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    }
}

#[test]
#[cfg(target_os = "linux")]
fn a_run_ends_when_only_the_first_thread_of_a_child_has_ended() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("first-thread-of-a-child");
    std::fs::create_dir_all(&dir).unwrap();
    let program = r#"
@trusted

use std.intrinsics.fn_addr
use std.intrinsics.slice_ptr
use std.sys
use std.sys.fork
use std.thread.start_thread

fn nap(milli: usize) {
    let time = [0, milli * 1_000_000]
    sys.sleep(slice_ptr(time).address(), 0)
}

fn rest(_: usize) -> usize {
    nap(900)
    sys.linux(231, 0, 0, 0, 0, 0, 0)
    0
}

fn main() needs Out {
    if fork() == 0 {
        start_thread(fn_addr(rest), 0)
        nap(50)
        sys.linux(60, 0, 0, 0, 0, 0, 0)
    }
    nap(400)
    Out.println("ends")
}
"#;
    std::fs::write(dir.join("a.dream"), program).unwrap();
    let mut run = Command::new(env!("CARGO_BIN_EXE_dream")).args(["run", "a.dream"]).current_dir(&dir).stdout(Stdio::piped()).spawn().unwrap();
    let begun = Instant::now();
    while run.try_wait().unwrap().is_none() {
        if begun.elapsed() > GIVES_UP_AFTER {
            run.kill().unwrap();
            panic!("the run stands still after its program has ended");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    let o = patient::output(run);
    assert_eq!((String::from_utf8_lossy(&o.stdout).as_ref(), o.status.code()), ("ends\n", Some(0)));
}

#[test]
#[cfg(target_os = "linux")]
fn a_test_program_that_is_killed_while_its_child_waits_for_a_vfork_ends_dream_test() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("killed-beside-vfork");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = dir.canonicalize().unwrap();
    let text = "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn vfork() -> i32\n    fn pause() -> i32\n}\n\ntest \"waits\" {\n    vfork()\n    pause()\n}\n";
    std::fs::write(dir.join("waits.dream"), text).unwrap();
    let program = dir.join("waits");
    let mut command = Command::new(env!("CARGO_BIN_EXE_dream"));
    command.args(["test", "--accept-assume", "waits.dream", "-o"]).arg(&program).current_dir(&dir);
    let mut child = command.stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap();
    let status = |pid: i32, name: &str| {
        let all = std::fs::read_to_string(format!("/proc/{pid}/status")).unwrap_or_default();
        all.lines().find_map(|l| Some(l.strip_prefix(name)?.trim().to_string())).unwrap_or_default()
    };
    let start = Instant::now();
    while !Started::all_of(&program, "").iter().any(|p| status(p.number(), "State:").starts_with('D')) {
        assert!(start.elapsed() < GIVES_UP_AFTER, "no child waits for a vfork");
        std::thread::sleep(Duration::from_millis(5));
    }
    let all = Started::all_of(&program, "");
    let first = all.iter().find(|p| status(p.number(), "PPid:") == child.id().to_string()).unwrap();
    first.tell(KILL);
    let start = Instant::now();
    let mut ended = None;
    while ended.is_none() && start.elapsed() < GIVES_UP_AFTER {
        std::thread::sleep(Duration::from_millis(5));
        ended = child.try_wait().unwrap();
    }
    let _ = child.kill();
    all.iter().filter(|p| p.number() != first.number()).for_each(|p| _ = p.tell(KILL));
    assert!(!ended.expect("dream test waits for ever").success());
}
