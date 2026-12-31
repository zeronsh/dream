#![cfg(any(target_os = "linux", target_os = "freebsd", all(target_os = "macos", target_arch = "aarch64")))]

#[path = "common/foreign.rs"]
mod shared;
#[path = "common/generator.rs"]
mod generator;
#[path = "common/workers.rs"]
mod workers;

use dream_base::par::par_map;
use shared::*;
use std::path::{Path, PathBuf};
use std::process::Command;

fn has(program: &str) -> bool {
    Command::new(program).arg("--version").output().is_ok_and(|o| o.status.success())
}
#[cfg(any(target_os = "linux", target_os = "freebsd"))]
fn has_library(name: &str) -> bool {
    const PLACES: [&str; 6] = if cfg!(target_arch = "aarch64") {
        ["/lib/aarch64-linux-gnu", "/usr/lib/aarch64-linux-gnu", "/lib64", "/usr/lib64", "/usr/lib", "/usr/local/lib"]
    } else {
        ["/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu", if cfg!(target_os = "freebsd") { "/lib" } else { "/lib64" }, "/usr/lib64", "/usr/lib", "/usr/local/lib"]
    };
    let (exact, versioned) = (format!("lib{name}.so"), format!("lib{name}.so."));
    PLACES.iter().filter_map(|p| std::fs::read_dir(p).ok()).flatten().flatten().any(|e| e.file_name().to_str().is_some_and(|f| f == exact || f.starts_with(&versioned)))
}
#[cfg(target_os = "macos")]
fn has_library(name: &str) -> bool {
    unsafe extern "C" {
        fn dlopen(name: *const std::ffi::c_char, how: i32) -> *const u8;
    }
    if name == "objc selector" {
        return true;
    }
    let file = if name.ends_with(".framework") { format!("/System/Library/Frameworks/{name}/{}", name.trim_end_matches(".framework")) } else { format!("/usr/lib/lib{name}.dylib") };
    let file = std::ffi::CString::new(file).unwrap();
    !unsafe { dlopen(file.as_ptr(), 1) }.is_null()
}
fn libraries_of(source: &str) -> impl Iterator<Item = &str> {
    source.lines().filter_map(|l| l.strip_prefix("foreign \"").and_then(|l| l.split_once('"'))).map(|x| x.0)
}
fn is_here(source: &str) -> bool {
    libraries_of(source).all(|n| n == "c" || has_library(n))
}

const MODES: [&[&str]; 2] = [&[], &["-O"]];
const ALL_MODES: [&[&str]; 3] = [&[], &["-O"], &["--small"]];
const IS_MACOS: bool = cfg!(target_os = "macos");
const SHARED: &str = if IS_MACOS { "dylib" } else { "so" };
const BESIDE_IT: &str = if IS_MACOS { "-Wl,-rpath,@loader_path" } else { "-Wl,-rpath,$ORIGIN" };

const SAID_ON_FREEBSD: [(&str, &str); 2] = [
    ("Shared object \"libnothing.so.9\" not found, required by \"program\"", "libnothing.so.9: cannot open shared object file: No such file or directory"),
    ("1 3\n1 5\n3 5\n", "3 5\n1 5\n1 3\n"),
];

#[test]
fn programs_use_libraries_of_c() {
    let root = repository();
    let mut all: Vec<(String, PathBuf, String, PathBuf)> = vec![];
    let places: &[&str] = if IS_MACOS { &["tests/foreign/macos", "tests/foreign", "tests/foreign/packages"] } else { &["tests/foreign", "tests/foreign/packages"] };
    for from in places.iter().map(|p| root.join(p)) {
        for e in std::fs::read_dir(&from).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream")) {
            let name = e.file_stem().unwrap().to_str().unwrap().to_owned();
            if all.iter().all(|a| a.0 != name) {
                all.push((name.clone(), from.clone(), format!("{name}.dream"), from.join(format!("{name}.expect"))));
            }
        }
    }
    let example = root.join("examples/sqlite");
    all.push(("sqlite".into(), example.clone(), "main.dream".into(), example.join("main.output")));
    let ran = par_map(all.len() * 3, 1, |i| {
        let (name, from, file, expected) = &all[i / 3];
        let wrapper = if name == "sqlite" { "sqlite.dream" } else { file };
        if !is_here(&std::fs::read_to_string(from.join(wrapper)).unwrap()) {
            return false;
        }
        let dir = folder(&format!("{name}-{}", i % 3), from);
        let mut args = vec!["build"];
        if name != "sqlite" {
            args.push("--accept-assume");
        }
        args.extend(ALL_MODES[i % 3]);
        args.extend([file.as_str(), "-o", "program"]);
        good(dream(&dir, &args), file);
        let said = good(run("./program", &[], &dir), name);
        if is_skipped(name, &said) {
            return false;
        }
        let known: &[(&str, &str)] = if cfg!(target_os = "freebsd") { &SAID_ON_FREEBSD } else { &[] };
        let said = known.iter().fold(said, |said, (here, elsewhere)| said.replace(here, elsewhere));
        assert_eq!(said, std::fs::read_to_string(expected).unwrap(), "{name} {:?}", ALL_MODES[i % 3]);
        true
    });
    assert!(ran.iter().filter(|r| **r).count() >= if IS_MACOS { 16 } else { 10 });
}

#[test]
fn tests_of_a_program_beside_a_library_run_and_fail_one_by_one() {
    let text = "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn abs(x: i32) -> i32\n}\n\nfn main() {}\n\ntest \"right\" { expect abs(-4) == 4 }\n\ntest \"wrong\" { expect abs(-4) == 5 }\n\ntest \"stops\" {\n    if abs(-4) == 4 { panic(\"it stopped\") }\n}\n\ntest \"right again\" { expect abs(7) == 7 }\n";
    par_map(MODES.len(), 1, |i| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(format!("tested-{i}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("a.dream"), text).unwrap();
        let o = dream(&dir, &[&["test", "--accept-assume"], MODES[i], &["a.dream"]].concat());
        let said = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        assert!(o.status.code() == Some(1) && ["FAILED wrong", "FAILED stops", "it stopped", "2 passed, 2 failed"].iter().all(|w| said.contains(w)), "{:?} {said}", MODES[i]);
    });
}

#[test]
fn an_expect_that_fails_on_a_thread_of_c_fails_its_test() {
    par_map(ALL_MODES.len(), 1, |i| {
        let dir = folder(&format!("expects-{i}"), &repository().join("tests/expects"));
        let o = Command::new(env!("CARGO_BIN_EXE_dream")).args([&["test", "--accept-assume"], ALL_MODES[i], &["threads_of_c.dream"]].concat()).env("DREAM_JOBS", "1").current_dir(&dir).output().unwrap();
        let said = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        let failed = ["a thread of C", "a call back beside tasks", "a thread of C again", "outlives"];
        let each = failed.iter().all(|name| said.split_once(&format!("FAILED {name}\n")).is_some_and(|(_, r)| r.split("FAILED ").next().unwrap().contains(": expected x == 5\n    left:  ")));
        assert!(o.status.code() == Some(1) && each && said.contains("2 passed, 4 failed") && said.contains("on a thread that went on after its test, while \"good meanwhile\" ran"), "{:?} {said}", ALL_MODES[i]);
    });
}

#[test]
fn functions_of_another_system_are_looked_up_in_no_mode_of_dream_test() {
    const ONLY_USES_C: &str = "use std.c.Foreign\nuse std.orders.every_order\n\ntest \"one\" { every_order(|| { expect 1 + 1 == 2 }) }\n\ntest \"two\" (x: i32) { expect x % 9 < 9 }\n";
    const CALLS_C: &str = "@trusted\n\nuse std.c.Foreign\nuse std.orders.every_order\n\nforeign \"c\" {\n    fn abs(x: i32) -> i32\n}\n\nfn main()\n    needs Out, Foreign\n{\n    Out.println(\"{abs(-4)}\")\n}\n\ntest \"one\" { every_order(|| { expect abs(-4) == 4 }) }\n\ntest \"two\" (x: i32) { expect abs(x % 9) < 9 }\n";
    const WAYS: [(&[&str], &str); 11] = [
        (&["--debug"], "2 passed, 0 failed"),
        (&["--release"], "2 passed, 0 failed"),
        (&["-O"], "2 passed, 0 failed"),
        (&["--small"], "2 passed, 0 failed"),
        (&["--no-debug"], "2 passed, 0 failed"),
        (&["--check-facts"], "2 passed, 0 failed"),
        (&["--seeds=3"], "2 passed, 0 failed"),
        (&["--coverage"], ""),
        (&["--trace=one"], "2 passed, 0 failed"),
        (&["--fuzz=1"], "1 passed, 0 failed"),
        (&["--interp"], "2 passed, 0 failed"),
    ];
    const WAYS_OF_ORDERS: [(&[&str], &str); 5] = [
        (&["--orders"], "all 1 orders are right"),
        (&["--orders", "--release"], "all 1 orders are right"),
        (&["--orders", "-O"], "all 1 orders are right"),
        (&["--orders", "--small"], "all 1 orders are right"),
        (&["--orders", "--check-facts"], "all 1 orders are right"),
    ];
    let ways: Vec<_> = WAYS.iter().chain(WAYS_OF_ORDERS.iter().filter(|_| !IS_MACOS)).collect();
    par_map(2 * ways.len(), 1, |i| {
        let ((mode, wanted), calls_c) = (ways[i / 2], i % 2 == 1);
        if calls_c && mode.contains(&"--interp") {
            return;
        }
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(format!("ways-{i}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("a.dream"), if calls_c { CALLS_C } else { ONLY_USES_C }).unwrap();
        let o = dream(&dir, &[&["test", "--accept-assume"], *mode, &["a.dream"]].concat());
        let said = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        assert!(o.status.success() && said.contains(wanted), "{mode:?}, calls C: {calls_c}\n{said}");
    });
}

#[test]
fn a_jump_into_memory_without_code_ends_a_program_and_says_so() {
    par_map(ALL_MODES.len(), 1, |i| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(format!("jumped-{i}"));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("a.dream"), JUMPS_INTO_MEMORY).unwrap();
        good(dream(&dir, &[&["build", "--accept-assume"], ALL_MODES[i], &["a.dream", "-o", "program"]].concat()), "a.dream");
        for args in WHERE_IT_JUMPS {
            let o = run("./program", args, &dir);
            let said = String::from_utf8_lossy(&o.stderr);
            let is_told = ["signal 11", "signal 10"].iter().any(|fault| is_told_as_a_jump(&said, fault));
            assert!(!o.status.success() && is_told && o.stdout == b"before\n", "{:?} {args:?} {:?}\n{said}", ALL_MODES[i], o.stdout);
        }
    });
}

#[test]
fn a_crash_in_a_library_names_the_library() {
    let text = "@trusted\n\nuse std.c.Foreign\nuse std.intrinsics.slice_ptr\n\nforeign \"c\" {\n    fn strlen(at: usize) -> usize\n    fn dlsym(from: usize, name: usize) -> usize\n    fn pthread_create(thread: usize, how: usize, start: usize, with: usize) -> i32\n    fn sleep(seconds: u32) -> u32\n}\n\nfn main(args: [str])\n    needs Out, Foreign\n{\n    if args.len == 1 { Out.println(\"{strlen(64)}\") }\n    let start = dlsym(NEXT_OR_ALL, slice_ptr(\"strlen\\0\".bytes()).address())\n    let thread = [0usize]\n    pthread_create(slice_ptr(thread).address(), 0, start, 64)\n    sleep(10)\n}\n";
    let text = text.replace("NEXT_OR_ALL", if cfg!(target_os = "linux") { "0" } else { "0xffff_ffff_ffff_fffe" });
    par_map(ALL_MODES.len(), 1, |i| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(format!("crashed-{i}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("a.dream"), &text).unwrap();
        good(dream(&dir, &[&["build", "--accept-assume"], ALL_MODES[i], &["a.dream", "-o", "program"]].concat()), "a.dream");
        for args in [&[][..], &["thread"]] {
            let o = run("./program", args, &dir);
            let said = String::from_utf8_lossy(&o.stderr).into_owned();
            let rest = said.strip_prefix("fatal: signal 11 at pc 0x").and_then(|r| r.strip_suffix(", address 0x0000000000000040\n"));
            let place = rest.and_then(|r| r.get(16..)).unwrap_or_else(|| panic!("{args:?} {said}"));
            let is_named = place.strip_prefix(" (").and_then(|p| p.strip_suffix(")")).and_then(|p| p.split_once(" + 0x"));
            let is_right = is_named.is_some_and(|(name, at)| (name.starts_with("lib") || name.starts_with("ld-")) && !name.contains('/') && usize::from_str_radix(at, 16).is_ok_and(|n| n != 0));
            assert!(is_right != cfg!(target_os = "freebsd"), "{args:?} {said}");
        }
    });
}

fn takes_part(tool: &str) -> bool {
    let is_here = has(tool);
    if !is_here {
        skipped(&format!("a library of Dream in what {tool} makes or runs"), &format!("this system has no {tool}"));
    }
    is_here
}

#[test]
fn c_and_rust_use_a_library_of_dream() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    let from = repository().join("tests/foreign/library");
    let rust = takes_part("rustc");
    par_map(4, 1, |i| {
        let dir = folder(&format!("library-{i}"), &from);
        let library = format!("libshapes.{}", [SHARED, "a"][i / 2]);
        let library = library.as_str();
        let mut args = vec!["build", "--accept-assume"];
        args.extend(MODES[i % 2]);
        args.extend(["shapes.dream", "-o", library]);
        good(dream(&dir, &args), library);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "-pthread", "use.c", library, BESIDE_IT, "-o", "in_c"], &dir), "cc");
        assert_eq!(good(run("./in_c", &[], &dir), "the program in C"), "ok\n");
        if rust {
            good(run("rustc", &["--edition=2024", "use.rs", "-L", ".", "-C", &format!("link-arg={BESIDE_IT}"), "-o", "in_rust"], &dir), "rustc");
            assert_eq!(good(run("./in_rust", &[], &dir), "the program in Rust"), "rust ok\n");
        }
    });
}

#[test]
fn a_library_shows_c_the_bits_that_it_takes() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    par_map(4, 1, |i| {
        let dir = folder(&format!("marked-{i}"), &repository().join("tests/foreign/library"));
        let library = format!("libmarked.{}", [SHARED, "a"][i / 2]);
        let library = library.as_str();
        let mut args = vec!["build", "--accept-assume", "marked.dream", "-o", library];
        args.extend(MODES[i % 2]);
        good(dream(&dir, &args), library);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "-pthread", "marked.c", library, BESIDE_IT, "-o", "in_c"], &dir), "cc");
        assert_eq!(good(run("./in_c", &[], &dir), "the program in C"), "ok\n");
    });
}

#[test]
fn a_library_finds_what_its_host_holds_in_one_register_alone() {
    if !has("cc") || cfg!(target_arch = "riscv64") {
        return skipped("a search through the registers of a program in C", "this system has no cc, or its registers are not named in the program");
    }
    par_map(ALL_MODES.len(), 1, |i| {
        let dir = folder(&format!("searched-{i}"), &repository().join("tests/foreign/library"));
        let library = format!("libsearched.{SHARED}");
        good(dream(&dir, &[&["build", "--accept-assume", "searched.dream", "-o", &library], ALL_MODES[i]].concat()), &library);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "-pthread", "searched.c", &library, BESIDE_IT, "-o", "in_c"], &dir), "cc");
        assert_eq!(good(run("./in_c", &[], &dir), "the program in C"), "ok\n", "{:?}", ALL_MODES[i]);
    });
}

#[test]
fn a_type_of_a_library_lives_between_the_calls_of_others() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    let from = repository().join("tests/foreign/library");
    let (rust, python) = (takes_part("rustc"), takes_part("python3"));
    par_map(4, 1, |i| {
        let dir = folder(&format!("tally-{i}"), &from);
        let library = format!("libtally.{}", [SHARED, "a"][i / 2]);
        let library = library.as_str();
        let mut args = vec!["build", "--accept-assume"];
        args.extend(MODES[i % 2]);
        args.extend(["tally.dream", "-o", library]);
        good(dream(&dir, &args), library);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "-pthread", "tally.c", library, BESIDE_IT, "-o", "in_c"], &dir), "cc");
        assert_eq!(good(run("./in_c", &[], &dir), "the program in C"), "ok\n");
        for (at, wanted) in REFUSED_BY_TALLY.iter().enumerate() {
            for workers in [1, 2, 8] {
                let mut program = Command::new("./in_c");
                if !workers::with_workers(program.arg((at + 1).to_string()).current_dir(&dir), workers) {
                    continue;
                }
                let o = program.output().unwrap();
                let said = String::from_utf8_lossy(&o.stderr);
                let goes_on = *wanted == IN_PARALLEL_WORK;
                assert!(o.status.success() == goes_on && said.contains(&format!("panic: {wanted}")), "{at} with {workers}: {said}");
            }
        }
        if rust {
            good(run("rustc", &["--edition=2024", "tally.rs", "-L", ".", "-C", &format!("link-arg={BESIDE_IT}"), "-o", "in_rust"], &dir), "rustc");
            assert_eq!(good(run("./in_rust", &[], &dir), "the program in Rust"), "ok\n");
        }
        if python && i < 2 {
            assert_eq!(good(run("python3", &["tally.py", &format!("./{library}")], &dir), "the program in Python"), "ok\n");
        }
    });
}

#[test]
fn a_panic_in_parallel_work_of_a_library_reaches_the_call_that_waits() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    let (from, python) = (repository().join("tests/foreign/library"), takes_part("python3"));
    par_map(4, 1, |i| {
        let dir = folder(&format!("carried-{i}"), &from);
        let library = format!("libcarried.{}", [SHARED, "a"][i / 2]);
        let library = library.as_str();
        let mut args = vec!["build", "--accept-assume"];
        args.extend(MODES[i % 2]);
        args.extend(["carried.dream", "-o", library]);
        good(dream(&dir, &args), library);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "-pthread", "carried.c", library, BESIDE_IT, "-o", "in_c"], &dir), "cc");
        for count in [1, 2, 8] {
            let on = |words: &[&str]| {
                let mut program = Command::new("./in_c");
                workers::with_workers(program.args(words).current_dir(&dir), count).then(|| program.output().unwrap())
            };
            let Some(o) = on(&[&count.to_string()]) else { continue };
            assert_eq!(good(o, "the host"), "ok\n", "{count} workers");
            if python && i < 2 {
                let mut program = Command::new("python3");
                workers::with_workers(program.args(["carried.py", &format!("./{library}")]).current_dir(&dir), count);
                assert_eq!(good(program.output().unwrap(), "the program in Python"), "ok\n", "{count} workers");
            }
            for (words, wanted) in REFUSED_BY_CARRIED {
                let o = on(words).unwrap();
                let said = String::from_utf8_lossy(&o.stderr);
                assert!(!o.status.success() && o.stdout.is_empty() && said.contains(&format!("panic: {wanted} at ")), "{words:?} with {count}: {said}");
            }
        }
    });
}

#[test]
fn a_library_takes_its_memory_from_its_host_and_gives_it_what_it_prints() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    let from = repository().join("tests/foreign/library");
    par_map(4, 1, |i| {
        let dir = folder(&format!("given-{i}"), &from);
        let library = format!("libgiven.{}", [SHARED, "a"][i / 2]);
        let library = library.as_str();
        let mut args = vec!["build", "--accept-assume"];
        args.extend(MODES[i % 2]);
        args.extend(["given.dream", "-o", library]);
        good(dream(&dir, &args), library);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "-pthread", "given.c", library, BESIDE_IT, "-o", "in_c"], &dir), "cc");
        assert_eq!(good(run("./in_c", &[], &dir), "the program in C"), "0: ok\n0: ok\n");
        good(run("./in_c", &["near"], &dir), "memory in one piece");
        let late = run("./in_c", &["late"], &dir);
        assert!(!late.status.success() && String::from_utf8_lossy(&late.stderr).contains("panic: the host gives its memory after the library has taken some of the system"));
    });
}

#[test]
fn a_panic_reaches_whoever_hears_the_output_in_one_piece() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    const LIBRARY: &str = "@trusted\n\nuse std.host.on_output\n\npub foreign fn output_to(tell: foreign fn(i32, [u8], usize)?) { on_output(tell) }\n\npub foreign fn at(xs: [i32], i: usize) -> i32 { xs[i] }\n\npub foreign fn own(n: i32) -> i32 { if n > 3 { panic(\"own {n}\") } else { n } }\n";
    const PROGRAM: &str = "#include <stdio.h>\n#include \"a.h\"\nstatic void tell(int32_t to, const uint8_t *text, size_t len) { printf(\"[%d %.*s]\", to, (int)len, text); fflush(stdout); }\nint main(int count, char **args) {\n    int32_t x[2] = {1, 2};\n    (void)args;\n    output_to(tell);\n    return count > 1 ? at(x, 2, 5) : own(6);\n}\n";
    par_map(MODES.len(), 1, |i| {
        let dir = folder(&format!("one-piece-{i}"), &repository().join("tests/foreign/library"));
        std::fs::write(dir.join("a.dream"), LIBRARY).unwrap();
        std::fs::write(dir.join("p.c"), PROGRAM).unwrap();
        good(dream(&dir, &[&["build", "--accept-assume", "a.dream", "-o", "liba.a"], MODES[i]].concat()), "liba.a");
        good(run("cc", &["-Wall", "-pthread", "p.c", "liba.a", "-o", "p"], &dir), "cc");
        for (args, said) in [(&[][..], "[2 panic: own 6 at a.dream:9:48\n]"), (&["far"], "[2 panic: index out of bounds at a.dream:7:49\n]")] {
            let ended = run("./p", args, &dir);
            let told = String::from_utf8_lossy(&ended.stdout);
            assert!(!ended.status.success() && told.starts_with(&said[..said.len() - 2]) && ended.stderr.is_empty(), "{told} {}", String::from_utf8_lossy(&ended.stderr));
        }
    });
}

#[test]
fn a_library_leaves_the_signals_of_its_host_alone() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    let from = repository().join("tests/foreign/library");
    par_map(4, 1, |i| {
        let dir = folder(&format!("signals-{i}"), &from);
        let library = format!("libsignals.{}", [SHARED, "a"][i / 2]);
        let library = library.as_str();
        let mut args = vec!["build", "--accept-assume"];
        args.extend(MODES[i % 2]);
        args.extend(["signals.dream", "-o", library]);
        good(dream(&dir, &args), library);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "-pthread", "signals.c", library, BESIDE_IT, "-o", "in_c"], &dir), "cc");
        for (how, said) in [("", "ok 0\n"), ("far", "ok 1\n"), ("deep", "ok 1\n")] {
            assert_eq!(good(run("./in_c", &[how], &dir), "the program in C"), said, "{how}");
        }
        assert_eq!(run("./in_c", &["none"], &dir).status.code(), None, "a fault without a handler ends the program");
    });
}

#[test]
fn a_sum_that_does_not_fit_leaves_the_memory_of_the_host_as_it_was() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    let from = repository().join("tests/foreign/library");
    par_map(ALL_MODES.len(), 1, |i| {
        let dir = folder(&format!("sums-{i}"), &from);
        let library = format!("libsums.{SHARED}");
        let library = library.as_str();
        let mut args = vec!["build", "--accept-assume"];
        args.extend(ALL_MODES[i]);
        args.extend(["sums.dream", "-o", library]);
        good(dream(&dir, &args), library);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "sums.c", library, BESIDE_IT, "-o", "in_c"], &dir), "cc");
        assert_eq!(good(run("./in_c", &[], &dir), "the program in C"), "ok\n");
    });
}

#[test]
fn a_host_that_goes_on_after_a_panic_sees_every_write_before_it() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    let from = repository().join("tests/foreign/library");
    par_map(2 * ALL_MODES.len(), 1, |i| {
        let dir = folder(&format!("seen-{i}"), &from);
        let (mode, is_shared) = (ALL_MODES[i / 2], i % 2 == 0);
        let library = format!("libseen.{}", if is_shared { SHARED } else { "a" });
        let library = library.as_str();
        good(dream(&dir, &[&["build", "--accept-assume"], mode, &["seen.dream", "-o", library]].concat()), library);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "-pthread", "seen.c", library, BESIDE_IT, "-o", "in_c"], &dir), "cc");
        assert_eq!(good(run("./in_c", &[], &dir), "the program in C"), "ok\n", "{mode:?}");
        if is_shared && takes_part("python3") {
            assert_eq!(good(run("python3", &["seen.py", &format!("./{library}")], &dir), "the program in Python"), "ok\n", "{mode:?}");
        }
    });
}

#[test]
fn programs_in_other_languages_run_the_scripts_of_quill() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    let from = repository().join("examples/quill");
    let nodes = [Path::new("/usr/include/node"), Path::new("/usr/local/include/node")].into_iter().find(|p| p.join("node_api.h").exists()).filter(|_| has("node"));
    if nodes.is_none() && !IS_MACOS {
        skipped("quill in Node", "this system has no node with its node_api.h");
    }
    par_map(MODES.len(), 1, |i| {
        let dir = folder(&format!("quill-{i}"), &from);
        for f in std::fs::read_dir(from.join("hosts")).unwrap().map(|f| f.unwrap().path()) {
            std::fs::copy(&f, dir.join(f.file_name().unwrap())).unwrap();
        }
        let library = format!("libquill.{SHARED}");
        let library = library.as_str();
        let build = |last: &[&str]| good(dream(&dir, &[&["build"], MODES[i], &["quill.dream"], last].concat()), "quill");
        build(&["-o", library]);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "host.c", library, BESIDE_IT, "-lm", "-o", "in_c"], &dir), "cc");
        assert_eq!(good(run("./in_c", &["script.quill"], &dir), "quill in C"), "ok\n");
        if takes_part("python3") {
            assert_eq!(good(run("python3", &["host.py", &format!("./{library}"), "script.quill"], &dir), "quill in Python"), "ok\n");
        }
        if takes_part("rustc") {
            good(run("rustc", &["-O", "host.rs", "-L", ".", "-C", &format!("link-arg={BESIDE_IT}"), "-o", "in_rust"], &dir), "rustc");
            assert_eq!(good(run("./in_rust", &["script.quill"], &dir), "quill in Rust"), "ok\n");
        }
        if takes_part("node") {
            build(&["--target=wasm32-web", "-o", "quill.wasm"]);
            assert_eq!(good(run("node", &["page.mjs", ".", "script.quill"], &dir), "quill in WebAssembly"), "ok\n");
        }
        if let Some(headers) = nodes.filter(|_| !IS_MACOS) {
            good(run("cc", &["-shared", "-fPIC", "-I", headers.to_str().unwrap(), "addon.c", library, BESIDE_IT, "-o", "quill.node"], &dir), "cc");
            assert_eq!(good(run("node", &["host.mjs", "./quill.node", "script.quill"], &dir), "quill in Node"), "ok\n");
        }
    });
}

#[cfg(target_os = "linux")]
#[test]
fn a_program_in_c_defines_what_is_weak_and_finds_the_sections() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    const LIBRARY: &str = "@trusted\n\n@weak\npub foreign let level: i32 = 3\n\n@section(\"registry\")\npub foreign let one: str = \"one\"\n\n@section(\"registry\")\npub foreign let two: str = \"two\"\n\npub foreign fn level_here() -> i32 { level().load() }\n\n@weak\npub foreign fn hook() -> i32 { 1 }\n";
    const PROGRAM: &str = "#include <stdint.h>\n#include <stdio.h>\nint32_t level_here(void);\nextern int32_t level;\nint32_t hook(void);\nstruct entry { const char *text; size_t len; };\nextern struct entry __start_registry[], __stop_registry[];\n#ifdef OWN\nint32_t level = 77;\nint32_t hook(void) { return 99; }\n#endif\nint main() {\n    printf(\"%d %d %d\", level, level_here(), hook());\n    for (struct entry *e = __start_registry; e < __stop_registry; e++) printf(\" %.*s\", (int)e->len, e->text);\n}\n";
    par_map(2, 1, |i| {
        let dir = folder(&format!("weak-{i}"), &repository().join("tests/foreign/library"));
        std::fs::write(dir.join("w.dream"), LIBRARY).unwrap();
        std::fs::write(dir.join("p.c"), PROGRAM).unwrap();
        let mut args = vec!["build", "--accept-assume", "w.dream", "-o", "libw.a"];
        args.extend(MODES[i]);
        good(dream(&dir, &args), "libw.a");
        for (own, said) in [("-DNONE", "3 3 1 one two"), ("-DOWN", "77 77 99 one two")] {
            good(run("cc", &["-Wall", own, "p.c", "libw.a", "-o", "p"], &dir), "cc");
            assert_eq!(good(run("./p", &[], &dir), "the program"), said);
        }
        let shared = dream(&dir, &["build", "--accept-assume", "w.dream", "-o", "libw.so"]);
        assert!(!shared.status.success() && String::from_utf8_lossy(&shared.stderr).contains("only a static library"));
    });
}

#[cfg(target_os = "linux")]
#[test]
fn functions_run_when_a_library_is_loaded_and_unloaded() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    const LIBRARY: &str = "@trusted\n\nforeign let state: i32 = 1\n\n@at_load\nforeign fn begin() { state().store(state().load() + 10) }\n\n@at_load\nforeign fn begin_too() { state().store(state().load() * 2) }\n\n@at_unload\nforeign fn finish()\n    needs Out\n{\n    Out.println(\"goes with {state().load()}\")\n}\n\npub foreign fn seen() -> i32 { state().load() }\n";
    const PROGRAM: &str = "#include <stdio.h>\nint seen(void);\nint main() {\n    printf(\"%d\\n\", seen());\n    fflush(stdout);\n}\n";
    par_map(4, 1, |i| {
        let dir = folder(&format!("load-{i}"), &repository().join("tests/foreign/library"));
        std::fs::write(dir.join("w.dream"), LIBRARY).unwrap();
        std::fs::write(dir.join("p.c"), PROGRAM).unwrap();
        let library = ["libw.so", "libw.a"][i / 2];
        let mut args = vec!["build", "--accept-assume", "w.dream", "-o", library];
        args.extend(MODES[i % 2]);
        good(dream(&dir, &args), library);
        good(run("cc", &["-Wall", "p.c", library, BESIDE_IT, "-o", "p"], &dir), "cc");
        assert_eq!(good(run("./p", &[], &dir), "the program"), "22\ngoes with 22\n");
    });
}

#[cfg(target_os = "linux")]
#[test]
fn a_library_is_made_from_the_text_of_std() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign/from-text");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), "@trusted\n\npub foreign fn twice(n: i32) -> i32 { n + n }\n").unwrap();
    for file in ["liba.a".to_owned(), format!("liba.{SHARED}")] {
        let made = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--no-cache", "a.dream", "-o", &file]).current_dir(&dir).env("DREAM_STD", repository().join("std")).output().unwrap();
        good(made, &file);
    }
}

#[cfg(target_os = "linux")]
#[test]
fn the_tests_of_std_call_the_system_without_the_library_of_c() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign/tests-of-std");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let modules = ["std/os.dream", "std/vec.dream", "std/thread.dream", "std/net.dream"];
    let wrong = par_map(modules.len() * 2, 1, |i| {
        let (module, machine) = (modules[i / 2], ["x86_64", "aarch64"][i % 2]);
        let program = dir.join(format!("{machine}-{}", module.replace('/', "-")));
        let made = Command::new(env!("CARGO_BIN_EXE_dream")).args(["test", "--no-run", "--locked", &format!("--target={machine}-linux"), module, "-o"]).arg(&program).current_dir(repository()).output().unwrap();
        good(made, module);
        let made = std::fs::read(&program).unwrap();
        std::fs::remove_file(&program).unwrap();
        made.windows(9).any(|w| w == b"/ld-linux").then(|| format!("{module} for {machine}"))
    });
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "these programs need the library of C, so what std does without it is not tested: {}", wrong.join(", "));
}

#[cfg(target_os = "linux")]
#[test]
fn a_symbol_that_one_system_asks_for_is_exported_there_only() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign/one-system");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), "@trusted\n\npub foreign fn heard_by_all() -> i32 { 1 }\n\n@symbol(\"heard_by_one\", \"android\")\npub foreign fn begins() -> i32 { 2 }\n").unwrap();
    for (target, file, is_there) in [("--target=x86_64-android", "liba.so", true), ("--target=x86_64-linux", "liba.so", false)] {
        good(dream(&dir, &["build", "-O", "--strip", "--accept-assume", target, "a.dream", "-o", file]), target);
        let bytes = std::fs::read(dir.join(file)).unwrap();
        let holds = |name: &str| bytes.windows(name.len()).any(|w| w == name.as_bytes());
        assert_eq!((holds("heard_by_all"), holds("heard_by_one")), (true, is_there), "{target}");
    }
}

#[cfg(not(target_os = "macos"))]
#[test]
fn a_library_leaves_nothing_behind_when_it_is_unloaded() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    const LIBRARY: &str = "@trusted\n\nforeign let state: i32 = 1\n\n@at_unload\nforeign fn finish()\n    needs Out\n{\n    Out.println(\"goes with {state().load()}\")\n}\n\n@thread\nforeign let calls: i32 = 6\n\npub foreign fn call() -> i32 {\n    state().store(2)\n    calls().store(calls().load() + 1)\n    calls().load()\n}\n";
    const PROGRAM: &str = "#include <dlfcn.h>\n#include <pthread.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <unistd.h>\nstatic long pages(void) { long n = 0; char asked[64]; sprintf(asked, \"ps -o vsz= -p %d\", (int)getpid()); FILE *f = popen(asked, \"r\"); if (!f || fscanf(f, \"%ld\", &n) != 1) abort(); pclose(f); return n / 4; }\nstatic void *run(void *f) { if (((int (*)(void))f)() != 7 || ((int (*)(void))f)() != 8) abort(); return 0; }\nstatic void *go(void *calls) {\n    void *l = dlopen(\"./libu.so\", RTLD_NOW);\n    if (!l) { puts(dlerror()); abort(); }\n    for (int i = 0; calls && i < 3; i++) {\n        pthread_t t[6];\n        for (int k = 0; k < 6; k++) pthread_create(&t[k], 0, run, dlsym(l, \"call\"));\n        for (int k = 0; k < 6; k++) pthread_join(t[k], 0);\n    }\n    dlclose(l);\n    if (dlopen(\"./libu.so\", RTLD_NOW | RTLD_NOLOAD)) abort();\n    fflush(stdout);\n    return 0;\n}\nint main() {\n    pthread_t t;\n    pthread_create(&t, 0, go, 0);\n    pthread_join(t, 0);\n    go(0);\n    go(\"\");\n    long before = pages();\n    for (int i = 0; i < 5; i++) go(\"\");\n    if (pages() - before > 100000) abort();\n}\n";
    par_map(2, 1, |i| {
        let dir = folder(&format!("unload-{i}"), &repository().join("tests/foreign/library"));
        std::fs::write(dir.join("u.dream"), LIBRARY).unwrap();
        std::fs::write(dir.join("p.c"), PROGRAM).unwrap();
        let mut args = vec!["build", "--accept-assume", "u.dream", "-o", "libu.so"];
        args.extend(MODES[i % 2]);
        good(dream(&dir, &args), "libu.so");
        good(run("cc", &["-Wall", "-pthread", "p.c", "-ldl", "-o", "p"], &dir), "cc");
        assert_eq!(good(run("./p", &[], &dir), "the program"), "goes with 1\n".repeat(2) + &"goes with 2\n".repeat(6));
    });
}

#[cfg(not(target_os = "macos"))]
#[test]
fn the_threads_of_a_library_that_is_unloaded_give_back_what_they_kept() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    const LIBRARY: &str = "@trusted\n\nuse std.cores.Cores\nuse std.lock.Lock\n\nfn peak() -> usize {\n    provide Alloc = Heap {}\n    var blocks: Vec<Vec<u8>> = []\n    for _ in 0..240 { blocks.push([7; 100000]) }\n    blocks.len\n}\n\npub foreign fn call() -> i32 {\n    provide Alloc = Heap {}\n    WORK\n}\n";
    const ON_THREADS: &str = "let numbers = (0..32usize).iter().collect()\n    var sum = 0usize\n    for n in numbers.par_map(|_| peak()) { sum += n }\n    sum as i32";
    const ON_CORES: &str = "provide Io = Cores.new(4)\n    let sum = Lock.new(0usize)\n    let _ = try Io.each((0..32usize).iter(), 16) |_| {\n        let n = peak()\n        sum.change(|mut s| { s += n })\n    }\n    sum.read(|s| s) as i32";
    const PROGRAM: &str = "#include <dlfcn.h>\n#include <pthread.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <unistd.h>\nstatic long megabytes(void) { long n = 0; char asked[64]; sprintf(asked, \"ps -o rss= -p %d\", (int)getpid()); FILE *f = popen(asked, \"r\"); if (!f || fscanf(f, \"%ld\", &n) != 1) abort(); pclose(f); return n / 1024; }\nstatic void *run(void *f) { if (((int (*)(void))f)() != 7680) abort(); return 0; }\nstatic void go(void) {\n    void *l = dlopen(\"./libu.so\", RTLD_NOW);\n    if (!l) { puts(dlerror()); abort(); }\n    pthread_t t[4];\n    for (int k = 0; k < 4; k++) pthread_create(&t[k], 0, run, dlsym(l, \"call\"));\n    for (int k = 0; k < 4; k++) pthread_join(t[k], 0);\n    dlclose(l);\n    if (dlopen(\"./libu.so\", RTLD_NOW | RTLD_NOLOAD)) abort();\n}\nint main() {\n    go();\n    long before = megabytes();\n    for (int i = 0; i < 4; i++) go();\n    printf(\"%ld\", megabytes() - before);\n}\n";
    par_map(2, 1, |i| {
        let dir = folder(&format!("unloaded-threads-{i}"), &repository().join("tests/foreign/library"));
        std::fs::write(dir.join("u.dream"), LIBRARY.replace("WORK", [ON_THREADS, ON_CORES][i])).unwrap();
        std::fs::write(dir.join("p.c"), PROGRAM).unwrap();
        good(dream(&dir, &["build", "--accept-assume", "-O", "u.dream", "-o", "libu.so"]), "libu.so");
        good(run("cc", &["-Wall", "-pthread", "p.c", "-ldl", "-o", "p"], &dir), "cc");
        let grown: i64 = good(run("./p", &[], &dir), "the program").parse().unwrap();
        assert!(grown < 60, "{grown} MB stay after four rounds");
    });
}

#[test]
fn what_ends_in_a_library_keeps_no_memory() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    par_map(2, 1, |i| {
        let dir = folder(&format!("ends-{i}"), &repository().join("tests/foreign/library"));
        let library = &*format!("libends.{}", ["a", SHARED][i]);
        good(dream(&dir, &[&["build", "--accept-assume", "ends.dream", "-o", library], MODES[i]].concat()), library);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "-pthread", "ends.c", library, BESIDE_IT, "-o", "ends"], &dir), "cc");
        assert_eq!(good(run("./ends", &[], &dir), "the program"), "ok\n");
    });
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn valgrind_runs() -> bool {
    static RUNS: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *RUNS.get_or_init(|| {
        let dir = folder("valgrind-runs", &repository().join("tests/foreign/library"));
        std::fs::write(dir.join("p.c"), "int main() { return 0; }\n").unwrap();
        has("cc") && has("valgrind") && run("cc", &["p.c", "-o", "p"], &dir).status.success() && ["--tool=helgrind", "--tool=drd"].iter().all(|tool| run("valgrind", &[tool, "-q", "./p"], &dir).status.success())
    })
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn two_threads_of_c_that_are_alive_at_the_same_time_race_for_nothing() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    const LIBRARY: &str = "pub foreign fn own_twice(x: u64) -> u64 { x * 2 }\n\npub foreign fn own_text(x: u64) -> usize {\n    provide Alloc = Heap {}\n    var all: Vec<String> = []\n    for i in 0..x { all.push(\"number {i}\") }\n    all.join(\", \").len\n}\n\nfn main() {}\n";
    const PROGRAM: &str = "#include <pthread.h>\n#include <stdint.h>\n#include <stdio.h>\nuint64_t own_twice(uint64_t x);\nsize_t own_text(uint64_t x);\nstatic pthread_barrier_t all;\nstatic void *run(void *n) {\n    pthread_barrier_wait(&all);\n    void *r = (void *)(uintptr_t)own_twice(own_text((uintptr_t)n));\n    pthread_barrier_wait(&all);\n    return r;\n}\nint main() {\n    pthread_t t[2];\n    void *r[2];\n    pthread_barrier_init(&all, 0, 2);\n    for (uintptr_t i = 0; i < 2; i++) pthread_create(&t[i], 0, run, (void *)(i + 20));\n    for (int i = 0; i < 2; i++) pthread_join(t[i], &r[i]);\n    printf(\"%d\", (int)((uintptr_t)r[0] + (uintptr_t)r[1]));\n}\n";
    let watched = valgrind_runs();
    if !watched {
        skipped("what helgrind says of a library that two threads of C call", "this system has no valgrind that runs a program of C");
    }
    par_map(ALL_MODES.len(), 1, |i| {
        let dir = folder(&format!("begins-{i}"), &repository().join("tests/foreign/library"));
        std::fs::write(dir.join("r.dream"), LIBRARY).unwrap();
        std::fs::write(dir.join("p.c"), PROGRAM).unwrap();
        good(dream(&dir, &[&["build", "r.dream", "-o", "libr.a"], ALL_MODES[i]].concat()), "libr.a");
        good(run("cc", &["-Wall", "-pthread", "p.c", "libr.a", "-o", "p"], &dir), "cc");
        assert_eq!(good(run("./p", &[], &dir), "the program"), "854");
        for tool in ["--tool=helgrind", "--tool=drd"].into_iter().filter(|_| watched) {
            assert_eq!(good(run("valgrind", &[tool, "-q", "--error-exitcode=9", "./p"], &dir), tool), "854");
        }
    });
}

#[cfg(target_os = "linux")]
#[test]
fn a_library_begins_under_every_limit_of_addresses_that_leaves_it_some() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    let made = |mode: &[&str], target: &[&str], cc: &str| {
        let dir = folder(&format!("limited-{}{}", cc, mode.concat()), &repository().join("tests/foreign/library"));
        good(dream(&dir, &[&["build", "limited.dream", "-o", "liblimited.a"], mode, target].concat()), "liblimited.a");
        good(run(cc, &["-Wall", "-Wextra", "-Werror", "-pthread", "limited.c", "liblimited.a", "-o", "p"], &dir), cc);
        dir
    };
    par_map(ALL_MODES.len(), 1, |i| {
        let o = run("./p", &[], &made(ALL_MODES[i], &[], "cc"));
        assert_eq!(String::from_utf8_lossy(&o.stdout), "0 1", "{:?}: {}", ALL_MODES[i], String::from_utf8_lossy(&o.stderr));
    });
    let files = format!("{}/aarch64-linux-gnu", std::env::var("DREAM_CROSS").unwrap_or("/usr".into()));
    let cc = "aarch64-linux-gnu-gcc";
    if !cfg!(target_arch = "x86_64") || !has(cc) || !Path::new(&files).join("lib").exists() || !has("qemu-aarch64") {
        return skipped("limits of addresses on ARM64", "this system has no C compiler for aarch64 or runs no programs for it (the packages gcc-aarch64-linux-gnu and qemu-user do)");
    }
    let dir = made(&[], &["--target=aarch64-linux"], cc);
    par_map(40, 1, |i| {
        let limit = [1000000, 1192960, 4000000, 4194304, 5000000].get(i).copied().unwrap_or(600000 + i * i * 34567);
        let o = Command::new("sh").args(["-c", &format!("ulimit -v {limit}; exec qemu-aarch64 ./p once")]).current_dir(&dir).env("QEMU_LD_PREFIX", &files).output().unwrap();
        assert!(o.status.success(), "{limit} KB: {}", String::from_utf8_lossy(&o.stderr));
    });
}

#[cfg(target_os = "linux")]
#[test]
fn a_host_asks_a_library_whether_a_thread_can_call_it() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    let kinds = ["libready.so", "libready.a"];
    par_map(ALL_MODES.len() * kinds.len(), 1, |i| {
        let (mode, kind) = (ALL_MODES[i / 2], kinds[i % 2]);
        let dir = folder(&format!("ready-{i}"), &repository().join("tests/foreign/library"));
        good(dream(&dir, &[&["build", "ready.dream", "-o", kind], mode].concat()), kind);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "-O1", "-pthread", "ready.c", &format!("./{kind}"), "-Wl,-rpath,$ORIGIN", "-o", "p"], &dir), "cc");
        let o = run("./p", &[], &dir);
        assert_eq!(String::from_utf8_lossy(&o.stdout), "0 1 1 0", "{mode:?} {kind}: {}", String::from_utf8_lossy(&o.stderr));
    });
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn a_thread_of_c_that_takes_over_what_an_ended_one_left_is_named_inside_the_library_only() {
    if !has("cc") || !valgrind_runs() {
        return skipped("what helgrind says of a thread that begins after another has ended", "this system has no cc or no valgrind that runs a program of C");
    }
    const LIBRARY: &str = "pub foreign fn after_text(x: u64) -> usize {\n    provide Alloc = Heap {}\n    var all: Vec<String> = []\n    for i in 0..x { all.push(\"number {i}\") }\n    all.join(\", \").len\n}\n\nfn main() {}\n";
    const PROGRAM: &str = "#include <dirent.h>\n#include <pthread.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <unistd.h>\nsize_t after_text(uint64_t x);\nstatic int threads(void) {\n    int n = 0;\n    DIR *d = opendir(\"/proc/self/task\");\n    for (struct dirent *e; (e = readdir(d));) n += e->d_name[0] != '.';\n    closedir(d);\n    return n;\n}\nstatic void *run(void *n) { return (void *)(uintptr_t)after_text((uintptr_t)n); }\nint main() {\n    pthread_t t[2];\n    void *r[2];\n    int before = threads();\n    pthread_create(&t[0], 0, run, (void *)20);\n    while (threads() != before) usleep(1000);\n    pthread_create(&t[1], 0, run, (void *)21);\n    for (int i = 0; i < 2; i++) pthread_join(t[i], &r[i]);\n    printf(\"%d\", (int)((uintptr_t)r[0] + (uintptr_t)r[1]));\n}\n";
    const LEFT_OUT: &str = "{\n   dream_library_helgrind\n   Helgrind:Race\n   obj:*/libr.so\n}\n{\n   dream_library_drd\n   drd:ConflictingAccess\n   obj:*/libr.so\n}\n";
    par_map(ALL_MODES.len(), 1, |i| {
        let dir = folder(&format!("after-{i}"), &repository().join("tests/foreign/library"));
        std::fs::write(dir.join("r.dream"), LIBRARY).unwrap();
        std::fs::write(dir.join("p.c"), PROGRAM).unwrap();
        std::fs::write(dir.join("left.out"), LEFT_OUT).unwrap();
        good(dream(&dir, &[&["build", "r.dream", "-o", "libr.so"], ALL_MODES[i]].concat()), "libr.so");
        good(run("cc", &["-Wall", "-pthread", "p.c", "./libr.so", "-Wl,-rpath,$ORIGIN", "-o", "p"], &dir), "cc");
        for tool in ["--tool=helgrind", "--tool=drd"] {
            assert_eq!(good(run("valgrind", &[tool, "-q", "--suppressions=left.out", "--error-exitcode=9", "./p"], &dir), tool), "427");
        }
    });
}

#[cfg(any(target_os = "linux", target_os = "freebsd"))]
#[test]
fn a_host_that_forks_calls_the_library_in_its_children() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    const LIBRARY: &str = "@trusted\n\nuse std.lock.Lock\nuse std.thread.par_workers\n\npub foreign type Tally { n: i32 }\n\npub foreign fn tally_new(n: i32) -> Tally { Tally { n } }\n\npub foreign fn tally_count(t: Tally) -> i32 { t.n }\n\npub foreign fn tally_free(move t: Tally) {}\n\npub foreign fn many() -> i32 {\n    provide Alloc = Heap {}\n    let numbers = (0..64usize).iter().collect()\n    var sum = 0usize\n    for n in numbers.par_map(|x| {\n        provide Alloc = Arena(1.kib)\n        let v: Vec<u8> = [1; 1000000]\n        v.len / 1000000 + x\n    }) { sum += n }\n    sum as i32\n}\n\npub foreign fn everyone() -> i32 {\n    provide Alloc = Heap {}\n    let sum = Lock.new(0i32)\n    par_workers(2, |_| { sum.change(|mut s| { s += 1 }) })\n    sum.read(|s| s)\n}\n";
    const PROGRAM: &str = "#include <pthread.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <sys/wait.h>\n#include <unistd.h>\nint many(void);\nint everyone(void);\nvoid *tally_new(int n);\nint tally_count(const void *t);\nvoid tally_free(void *t);\nstatic volatile int done;\nstatic int kind;\nstatic int objects(int count) {\n    int right = 1;\n    void *t[300];\n    for (int r = 0; r < count; r++) {\n        for (int i = 0; i < 300; i++) t[i] = tally_new(i);\n        for (int i = 0; i < 300; i++) { right &= tally_count(t[i]) == i; tally_free(t[i]); }\n    }\n    return right;\n}\nstatic void *busy(void *x) { while (!done) if (kind & 8) objects(1); else many(); return x; }\nint main(int n, char **given) {\n    int beside = atoi(given[1]), rounds = atoi(given[2]), wrong = 0;\n    kind = atoi(given[3]);\n    void *old = tally_new(77);\n    many();\n    int all = everyone();\n    pthread_t t[4];\n    for (int k = 0; k < beside; k++) pthread_create(&t[k], 0, busy, 0);\n    for (int r = 0; r < rounds; r++) {\n        pid_t c = fork();\n        if (!c) {\n            alarm(20);\n            int right = (!(kind & 1) || many() == 2080) && (!(kind & 2) || everyone() == all);\n            if (kind & 8) right &= tally_count(old) == 77 && objects(20) && tally_count(old) == 77;\n            if (kind & 4) exit(!right);\n            _exit(!right);\n        }\n        int s = 1;\n        if (c < 0 || waitpid(c, &s, 0) != c || s != 0) { wrong++; break; }\n    }\n    done = 1;\n    for (int k = 0; k < beside; k++) pthread_join(t[k], 0);\n    printf(\"%d\", wrong);\n}\n";
    const KINDS: [[&str; 3]; 7] = [["0", "20", "1"], ["0", "20", "2"], ["0", "20", "4"], ["0", "20", "7"], ["3", "60", "3"], ["3", "60", "7"], ["3", "60", "8"]];
    par_map(2, 1, |i| {
        let dir = folder(&format!("forked-host-{i}"), &repository().join("tests/foreign/library"));
        std::fs::write(dir.join("u.dream"), LIBRARY).unwrap();
        std::fs::write(dir.join("p.c"), PROGRAM).unwrap();
        let mut args = vec!["build", "--accept-assume", "u.dream", "-o", "libu.so"];
        args.extend(MODES[i]);
        good(dream(&dir, &args), "libu.so");
        good(run("cc", &["-Wall", "-pthread", "p.c", "-L.", "-lu", BESIDE_IT, "-o", "p"], &dir), "cc");
        for kind in KINDS {
            assert_eq!(good(run("./p", &kind, &dir), "the program"), "0", "{kind:?}");
        }
    });
}

#[cfg(target_os = "linux")]
#[test]
fn a_thread_of_c_ends_with_the_threads_that_worked_for_it() {
    const PROGRAM: &str = "@trusted\n\nuse std.c.{Foreign, Outside}\nuse std.intrinsics.addr_of_mut\n\nforeign \"c\" {\n    fn pthread_create(at: ptr<usize>, how: usize, run: foreign fn(usize) -> usize, given: usize) -> i32\n    fn pthread_join(t: usize, into: usize) -> i32\n    fn usleep(micros: u32) -> i32\n}\n\nforeign fn work(given: usize) -> usize {\n    provide Alloc = Heap {}\n    let numbers = (0..64usize).iter().collect()\n    for _ in 0..given {\n        let all = numbers.par_map(|x| {\n            provide Alloc = Arena(1.kib)\n            let v: Vec<u8> = [1; 1000000]\n            v.len + x\n        })\n        if all.len != 64 { panic(\"not all were made\") }\n    }\n    0\n}\n\nfn main()\n    needs Out, Fs, Alloc\n    fails IoError\n{\n    provide Foreign = Outside {}\n    for round in 1..=12usize {\n        var t = 0usize\n        if pthread_create(addr_of_mut(mut t), 0, work, round % 3) != 0 { panic(\"no thread\") }\n        pthread_join(t, 0)\n    }\n    for _ in 0..1000 {\n        if Fs.read_text(\"/proc/self/status\")?.contains(\"Threads:\\t1\\n\") {\n            Out.println(\"alone\")\n            return\n        }\n        usleep(10000)\n    }\n    Out.println(Fs.read_text(\"/proc/self/status\")?)\n}\n";
    par_map(2, 1, |i| {
        let dir = folder(&format!("ended-threads-{i}"), &repository().join("tests/foreign/library"));
        std::fs::write(dir.join("t.dream"), PROGRAM).unwrap();
        let mut args = vec!["build", "--accept-assume", "t.dream", "-o", "t"];
        args.extend(MODES[i]);
        good(dream(&dir, &args), "t");
        assert_eq!(good(run("./t", &[], &dir), "the program"), "alone\n");
    });
}

#[test]
fn bits_lie_where_c_puts_them() {
    if !has("cc") || !has("python3") {
        return skipped("the bits of C", "this system has no cc or no python3");
    }
    let root = repository();
    let kept = Path::new(env!("CARGO_TARGET_TMPDIR")).join("bits");
    let programs = std::env::var("DREAM_ROUNDS").unwrap_or("6".into());
    let judge = |target: &str, files: &str| {
        let mut python = generator::generator();
        python.args(["crates/dreamfuzz/bits.py", "1", &programs, "4"]).current_dir(&root).env("DREAM", env!("CARGO_BIN_EXE_dream")).env("DREAM_FUZZ_KEEP", kept.join(target)).env("DREAM_FUZZ_TARGET", target).env("QEMU_LD_PREFIX", files);
        let o = python.output().unwrap();
        assert!(o.status.success(), "{target}: {}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        generator::has_looked_at_something(&python, &o);
    };
    judge("", "");
    for machine in ["aarch64", "riscv64"] {
        let files = format!("/usr/{machine}-linux-gnu");
        if cfg!(all(target_os = "linux", target_arch = "x86_64")) && has(&format!("{machine}-linux-gnu-gcc")) && Path::new(&files).exists() && Path::new("/proc/sys/fs/binfmt_misc").join(format!("qemu-{machine}")).exists() {
            judge(&format!("{machine}-linux"), &files);
        } else {
            skipped(&format!("bits that C takes on {machine}"), &format!("this system has no C compiler for {machine} or runs no programs for it (the packages gcc-{machine}-linux-gnu and qemu-user-binfmt do)"));
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn programs_and_libraries_meet_c(machine: &str, modes: &[&[&str]]) {
    let (files, cc) = (format!("/usr/{machine}-linux-gnu"), format!("{machine}-linux-gnu-gcc"));
    let cc = cc.as_str();
    if !has(cc) || !Path::new(&files).exists() || !Path::new("/proc/sys/fs/binfmt_misc").join(format!("qemu-{machine}")).exists() {
        return skipped(&format!("libraries of C on {machine}"), &format!("this system has no C compiler for {machine} or runs no programs for it (the packages gcc-{machine}-linux-gnu and qemu-user-binfmt do)"));
    }
    let emulated = |program: &str, dir: &Path| good(Command::new(program).current_dir(dir).env("QEMU_LD_PREFIX", &files).output().unwrap(), program);
    const LIBRARIES: [(&str, &str); 5] = [("shapes", "use"), ("tally", "tally"), ("given", "given"), ("signals", "signals"), ("marked", "marked")];
    let from = repository().join("tests/foreign");
    let is_dream = |p: &PathBuf| p.extension().is_some_and(|x| x == "dream") && libraries_of(&std::fs::read_to_string(p).unwrap()).all(|n| n == "c");
    let programs: Vec<PathBuf> = std::fs::read_dir(&from).unwrap().map(|e| e.unwrap().path()).filter(is_dream).collect();
    assert!(programs.len() >= 10);
    par_map((programs.len() + 2 * LIBRARIES.len()) * modes.len(), 1, |i| {
        let mut args = vec!["build", "--accept-assume", "--target"];
        let target = format!("{machine}-linux");
        args.push(&target);
        args.extend(modes[i % modes.len()]);
        if let Some(program) = programs.get(i / modes.len()) {
            let file = program.file_name().unwrap().to_str().unwrap();
            let dir = folder(&format!("{machine}-{file}-{}", i % modes.len()), &from);
            args.extend([file, "-o", "program"]);
            good(dream(&dir, &args), file);
            let said = emulated("./program", &dir);
            if let Some(why) = said.strip_prefix("skipped: ") {
                return skipped(&format!("{file} on {machine}"), why.trim_end());
            }
            return assert_eq!(said, std::fs::read_to_string(program.with_extension("expect")).unwrap(), "{file} {:?}", modes[i % modes.len()]);
        }
        let dir = folder(&format!("{machine}-library-{i}"), &from.join("library"));
        let at = i / modes.len() - programs.len();
        let (name, user) = LIBRARIES[at / 2];
        let (library, source, user) = (format!("lib{name}.{}", ["so", "a"][at % 2]), format!("{name}.dream"), format!("{user}.c"));
        let (library, source, user) = (library.as_str(), source.as_str(), user.as_str());
        args.extend([source, "-o", library]);
        good(dream(&dir, &args), library);
        good(run(cc, &["-Wall", "-Wextra", "-Werror", "-pthread", user, library, BESIDE_IT, "-o", "in_c"], &dir), cc);
        let said = match name {
            "given" => "0: ok\n0: ok\n",
            "signals" => "ok 0\n",
            _ => "ok\n",
        };
        assert_eq!(emulated("./in_c", &dir), said, "{name} {:?}", modes[i % modes.len()]);
    });
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn programs_and_libraries_for_arm_linux_meet_c() {
    programs_and_libraries_meet_c("aarch64", &ALL_MODES);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn programs_and_libraries_for_riscv_linux_meet_c() {
    programs_and_libraries_meet_c("riscv64", &ALL_MODES);
}

#[test]
fn random_signatures_agree_with_c() {
    if !IS_MACOS && !has("gcc") || !has("clang") || !has("python3") {
        return skipped("the bits of other compilers", "this system lacks gcc, clang or python3");
    }
    let root = repository();
    let kept = Path::new(env!("CARGO_TARGET_TMPDIR")).join("signatures");
    let judge = |target: &str, files: &str, programs: &str| {
        for mode in ["-O", "--small"] {
            let mut python = generator::generator();
            python.args(["crates/dreamfuzz/foreign.py", "1", &std::env::var("DREAM_ROUNDS").unwrap_or(programs.into()), "4"]).current_dir(&root);
            python.env("DREAM", env!("CARGO_BIN_EXE_dream")).env("DREAM_FUZZ_KEEP", kept.join(target).join(mode)).env("DREAM_FUZZ_OPTIMIZED", mode);
            if !target.is_empty() {
                python.env("DREAM_FUZZ_TARGET", target).env("QEMU_LD_PREFIX", files);
            }
            let o = python.output().unwrap();
            assert!(o.status.success(), "{target} {mode}: {}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
            generator::has_looked_at_something(&python, &o);
        }
    };
    judge("", "", "8");
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        for machine in ["aarch64", "riscv64"] {
            let files = format!("{}/{machine}-linux-gnu", std::env::var("DREAM_CROSS").unwrap_or("/usr".into()));
            if has(&format!("{machine}-linux-gnu-gcc")) && Path::new(&files).exists() && has(&format!("qemu-{machine}")) {
                judge(&format!("{machine}-linux"), &files, "4");
            } else {
                skipped(&format!("random signatures of C on {machine}"), &format!("this system has no C compiler for {machine} or runs no programs for it (the packages gcc-{machine}-linux-gnu and qemu-user do)"));
            }
        }
    }
}

#[test]
fn a_function_that_the_library_may_not_have_is_an_address_or_none() {
    const PROGRAM: &str = "@trusted\n\nuse std.c.Foreign\n\nforeign \"one\" {\n    fn one() -> i32\n    @optional\n    fn two(x: i32) -> i32\n}\n\nfn main()\n    needs Foreign, Out\n{\n    Out.println(\"{one()}\")\n    match two() {\n        Some(f) => Out.println(\"{f(21)}\")\n        None => Out.println(\"no two\")\n    }\n}\n";
    const OLD: &str = "@trusted\n\npub foreign fn one() -> i32 { 1 }\n";
    let file = format!("libone.{SHARED}");
    par_map(MODES.len(), 1, |i| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(format!("optional-{i}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("a.dream"), PROGRAM).unwrap();
        let build = |args: &[&str]| good(dream(&dir, &[&["build", "--accept-assume"], MODES[i], args].concat()), args[0]);
        for (made, said) in [(OLD.to_owned(), "1\nno two\n"), (format!("{OLD}\npub foreign fn two(x: i32) -> i32 {{ 2 * x }}\n"), "1\n42\n")] {
            std::fs::write(dir.join("one.dream"), made).unwrap();
            build(&["one.dream", "-o", &file]);
            if !dir.join("a").exists() {
                build(&["a.dream", "--library-path=.", "--rpath=$ORIGIN", "-o", "a"]);
            }
            assert_eq!(good(run("./a", &[], &dir), "a"), said);
        }
    });
}

#[test]
fn a_panic_in_the_first_call_of_a_thread_of_c_is_told_in_every_mode() {
    const PROGRAM: &str = "@trusted\n\nuse std.c.Foreign\nuse std.intrinsics.addr_of_mut\n\ntype ThreadId = u64\n\nforeign \"c\" {\n    fn pthread_create(\n        out thread: ThreadId,\n        attributes: ptr<u8>?,\n        start: foreign fn(ptr<u32>) -> ptr<u32>,\n        given: ptr<u32>\n    ) -> i32\n    fn pthread_join(thread: ThreadId, result: usize) -> i32\n}\n\nforeign fn looks(p: ptr<u32>) -> ptr<u32> {\n    p.store(third([1, 2, 3], p.load() as usize))\n    p\n}\n\n@noinline\nfn third(all: [u32], at: usize) -> u32 { all[at] }\n\nfn main() needs Foreign, Out {\n    var number = 6u32\n    let (r, t) = pthread_create(None, looks, addr_of_mut(mut number))\n    pthread_join(t, 0)\n    Out.println(\"{r}\")\n}\n";
    par_map(ALL_MODES.len(), 1, |i| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(format!("first-call-{i}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("a.dream"), PROGRAM).unwrap();
        let o = dream(&dir, &[&["run", "--accept-assume"], ALL_MODES[i], &["a.dream"]].concat());
        let said = String::from_utf8_lossy(&o.stderr);
        assert!(o.status.code() == Some(101) && said.contains("panic: index out of bounds at a.dream:24:") && !said.contains("internal compiler error"), "{:?} {:?} {said}", ALL_MODES[i], o.status);
    });
}

#[test]
fn a_panic_below_a_frame_of_c_ends_the_program_with_its_message() {
    const PROGRAM: &str = "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn qsort(mut base: [i32], count: usize, size: usize, order: foreign fn(ptr<i32>, ptr<i32>) -> i32)\n}\n\nforeign fn stops(a: ptr<i32>, b: ptr<i32>) -> i32 {\n    if a.load() != b.load() { panic(\"in a callback\") }\n    0\n}\n\nfn sorted(n: i32) -> i32\n    needs Foreign\n{\n    var list = [n, 2]\n    qsort(mut list, 2, 4, stops)\n    list[0]\n}\n\nfn main(args: [str])\n    needs Foreign, Out, Io, Alloc\n{\n    Out.println(\"before\")\n    if args.len > 1 {\n        Io.map([2, 1, 2], 3, |n| sorted(n)) catch { _ => return }\n    } else {\n        sorted(1)\n    }\n    Out.println(\"after\")\n}\n";
    par_map(MODES.len(), 1, |i| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(format!("panics-{i}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("a.dream"), PROGRAM).unwrap();
        good(dream(&dir, &[&["build", "--accept-assume", "a.dream", "-o", "a"], MODES[i]].concat()), "the program");
        for args in [&[][..], &["in tasks"]] {
            let o = run("./a", args, &dir);
            let said = String::from_utf8_lossy(&o.stderr);
            assert!(o.status.code() == Some(101) && o.stdout == b"before\n" && said.starts_with("panic: in a callback at a.dream:10:"), "{args:?} {:?} {said}", o.status);
        }
    });
}

#[test]
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn a_lock_is_only_taken_apart_from_threads_of_c_when_c_can_call_the_program() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join("doors");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let text = "@trusted\n\nuse std.c.Foreign\nuse std.lock.Lock\n\nforeign \"c\" {\n    fn abs(x: i32) -> i32\n    fn signal(number: i32, run: foreign fn(i32)) -> usize\n    fn qsort_r(mut all: [i32], count: usize, bytes: usize, by: fn(view i32, view i32, user) -> i32, user)\n}\n\n@noinline\nfn change(total: Lock<u64>, by: u64) { total.change(|mut n| n +%= by) }\n\n{entry}fn main()\n    needs Out, Alloc, Foreign\n{\n    let total = Lock.new(0u64)\n    {called}\n    change(total, abs(-3) as u64)\n    Out.println(\"{total.read(|n| n)}\")\n}\n";
    let entry = "foreign fn hears(number: i32) {}\n\n";
    for (called, entry, is_entered) in [("", "", false), ("abs(1)", entry, false), ("signal(10, hears)", entry, true), ("var all = [2i32, 1]\n    qsort_r(mut all, 2, 4, |a, b| a - b)", "", true)] {
        std::fs::write(dir.join("a.dream"), text.replace("{called}", called).replace("{entry}", entry)).unwrap();
        let listing = good(dream(&dir, &["build", "--release", "--no-cache", "--accept-assume", "--emit=asm", "a.dream", "-o", "a.s"]), called) + &std::fs::read_to_string(dir.join("a.s")).unwrap_or_default();
        good(dream(&dir, &["build", "--release", "--no-cache", "--accept-assume", "a.dream", "-o", "a"]), called);
        let change = listing.split("<a.change>:").nth(1).unwrap_or_else(|| panic!("{called}: {listing}"));
        let (before, _) = change.split_once("lock cmpxchg").unwrap();
        assert_eq!(!before.contains("\tje "), is_entered, "{called}\n{before}");
        assert_eq!(good(run("./a", &[], &dir), called), "3\n");
    }
}

#[test]
fn what_cannot_be_built_says_why() {
    let file = format!("liba.{SHARED}");
    let library = &["build", "--accept-assume", "a.dream", "-o", &file][..];
    const PROGRAM: &[&str] = &["build", "--accept-assume", "a.dream", "-o", "a"];
    refused("no-exports", "@trusted\n\nforeign fn one() -> i32 { 1 }\n", library, "error[E0904]");
    refused("one-name", "@trusted\n\n@symbol(\"add\")\npub foreign fn plus(a: i32) -> i32 { a }\n\n@symbol(\"add\")\npub foreign fn sum(a: i32) -> i32 { a }\n", library, "error[E0722]");
    refused("own-question", "pub foreign fn a_ready() -> bool { true }\n", library, "every library has a function of its own named after it, and here that is `a_ready`");
    if cfg!(target_arch = "x86_64") {
        refused("disputed", "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    union Value {\n        a: [f64; 4]\n        b: Simd<f32, 4>\n    }\n    fn take(v: Value)\n}\n\nfn main()\n    needs Foreign\n{\n    take(Value.of_b(Simd.splat(1.0f32)))\n}\n", PROGRAM, "gcc and clang do not pass such a union");
    }
    refused("interpreted", "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn getpid() -> i32\n}\n\nfn main()\n    needs Foreign\n{\n    getpid()\n}\n", &["run", "--interp", "--accept-assume", "a.dream"], "getpid");
    refused("optional", "@trusted\n\n@optional\nfn main() {}\n", PROGRAM, "only a function in a `foreign` block");
    refused("no-such-function", "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn no_such_function_at_all()\n}\n\nfn main()\n    needs Foreign\n{\n    no_such_function_at_all()\n}\n", PROGRAM, "no_such_function_at_all");
}

#[test]
fn a_library_is_made_for_every_system_that_has_them() {
    const LIBRARY: &str = "@trusted\n\npub foreign fn one() -> i32 { 1 }\n";
    const SYSTEMS: [(&str, &[&str]); 9] = [("x86_64-linux", &["so", "a"]), ("aarch64-linux", &["so", "a"]), ("riscv64-linux", &["so", "a"]), ("x86_64-freebsd", &["so", "a"]), ("aarch64-freebsd", &["so", "a"]), ("x86_64-android", &["so"]), ("aarch64-android", &["so"]), ("aarch64-macos", &["dylib", "a"]), ("x86_64-windows", &["dll"])];
    par_map(SYSTEMS.len(), 1, |i| {
        let (system, kinds) = SYSTEMS[i];
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(format!("made-{system}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("one.dream"), LIBRARY).unwrap();
        for (kind, mode) in kinds.iter().flat_map(|k| MODES.map(|m| (k, m))) {
            let output = format!("libone.{kind}");
            good(dream(&dir, &[&["build", "--accept-assume", "one.dream", "-o", &output, &format!("--target={system}")], mode].concat()), &output);
        }
    });
}

#[test]
fn an_address_of_c_that_becomes_a_number_is_no_mistake_of_the_compiler_on_any_system() {
    const SYSTEMS: [&str; 7] = ["x86_64-linux", "aarch64-linux", "riscv64-linux", "aarch64-macos", "x86_64-windows", "x86_64-freebsd", "wasm32-wasi"];
    const PROGRAMS: [&str; 2] = ["addresses_of_c_as_numbers", "a_stack_that_begins_in_a_function_for_c"];
    const MODES: [&str; 3] = ["--debug", "-O", "--small"];
    par_map(SYSTEMS.len() * PROGRAMS.len() * MODES.len() * 2, 1, |i| {
        let (strict, i) = (["", "1"][i % 2], i / 2);
        let (mode, i) = (MODES[i % MODES.len()], i / MODES.len());
        let (program, system) = (PROGRAMS[i % PROGRAMS.len()], SYSTEMS[i / PROGRAMS.len()]);
        let dir = folder(&format!("numbers-{program}-{system}{mode}{strict}"), &repository().join("tests/foreign"));
        let args = ["build", mode, "--no-cache", "--accept-assume", "--target", system, "-o", "made"];
        let made = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).arg(format!("{program}.dream")).current_dir(&dir).env("DREAM_VERIFY", strict).output().unwrap();
        let said = String::from_utf8_lossy(&made.stderr);
        assert!(made.status.success() && !said.contains("made a mistake"), "{program} {system} {mode} {strict}: {said}");
    });
}

#[test]
fn small_arguments_that_share_a_word_of_the_stack_pass_the_check_of_the_finished_code() {
    const KINDS: [&str; 8] = ["u8, u8", "i16, u8", "i32, i32", "u32, i8, u16", "bool, u8, i8, i16", "u8, u64, u8, u8", "f32, i32, u8", "i8, f32, bool, i32, u16"];
    let functions = KINDS.iter().enumerate().map(|(k, kinds)| {
        let all: Vec<&str> = "u64, u64, u64, u64, u64, u64, u64, u64".split(", ").chain(kinds.split(", ")).collect();
        let params: Vec<String> = all.iter().enumerate().map(|(i, t)| format!("a{i}: {t}")).collect();
        let given: Vec<String> = (0..all.len()).map(|i| format!("a{i}")).collect();
        let sum: String = (0..all.len()).map(|i| format!("    n = n *% 31 +% a{i} as u64\n")).collect();
        let (params, given, all) = (params.join(", "), given.join(", "), all.join(", "));
        format!("@noinline\npub foreign fn taken{k}({params}) -> u64 {{\n    var n = 0u64\n{sum}    n\n}}\n\n@noinline\npub foreign fn handed{k}(f: foreign fn({all}) -> u64, {params}) -> u64\n    needs Foreign\n{{ f({given}) +% 1 }}\n\n")
    });
    let library = format!("@trusted\n\nuse std.c.Foreign\n\n{}", functions.collect::<String>());
    const SYSTEMS: [&str; 5] = ["aarch64-macos", "aarch64-linux", "x86_64-linux", "riscv64-linux", "x86_64-freebsd"];
    par_map(SYSTEMS.len(), 1, |i| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(format!("shared-word-{}", SYSTEMS[i]));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("words.dream"), &library).unwrap();
        for mode in MODES {
            let mut made = Command::new(env!("CARGO_BIN_EXE_dream"));
            made.args(["build", "--no-cache", "--accept-assume", "words.dream", "-o", "libwords.a", &format!("--target={}", SYSTEMS[i])]).args(mode);
            good(made.current_dir(&dir).env("DREAM_VERIFY", "1").output().unwrap(), SYSTEMS[i]);
        }
    });
}

#[cfg(target_os = "macos")]
#[test]
fn a_library_that_the_program_would_not_find_is_an_error() {
    const PROGRAM: &str = "@trusted\n\nuse std.c.Foreign\n\nforeign \"one\" {\n    fn one() -> i32\n}\n\nfn main()\n    needs Foreign, Out\n{\n    Out.println(\"{one()}\")\n}\n";
    const LIBRARY: &str = "@trusted\n\npub foreign fn one() -> i32 { 1 }\n";
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join("not-found");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), PROGRAM).unwrap();
    std::fs::write(dir.join("one.dream"), LIBRARY).unwrap();
    let without = dream(&dir, &["build", "--accept-assume", "a.dream", "-o", "a"]);
    assert!(!without.status.success() && String::from_utf8_lossy(&without.stderr).contains("there is no `libone.dylib`"));
    good(dream(&dir, &["build", "--accept-assume", "one.dream", "-o", "libone.dylib"]), "the library");
    let nowhere = dream(&dir, &["build", "--accept-assume", "--library-path=.", "a.dream", "-o", "a"]);
    assert!(!nowhere.status.success() && String::from_utf8_lossy(&nowhere.stderr).contains("--rpath"));
    good(dream(&dir, &["build", "--accept-assume", "--library-path=.", "--rpath=$ORIGIN", "a.dream", "-o", "a"]), "the program");
    assert_eq!(good(run("./a", &[], &dir), "a"), "1\n");
}

#[cfg(target_os = "macos")]
#[test]
fn a_library_that_was_closed_stays_for_the_threads_that_used_it() {
    const USE: &str = "#include <dlfcn.h>\n#include <stdio.h>\n#include <pthread.h>\nint (*f)(void);\nstatic void *work(void *x) { f(); return x; }\nint main(int n, char **a) {\n    void *l = dlopen(a[1], RTLD_NOW);\n    if (!l) { puts(dlerror()); return 1; }\n    f = dlsym(l, a[2]);\n    pthread_t t;\n    pthread_create(&t, 0, work, 0);\n    int v = f();\n    dlclose(l);\n    pthread_join(t, 0);\n    printf(\"%d\\n\", v);\n}\n";
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join("closed");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("one.dream"), "@trusted\n\npub foreign fn one() -> i32 { 1 }\n").unwrap();
    std::fs::write(dir.join("use.c"), USE).unwrap();
    std::fs::write(dir.join("more.c"), "int one(void);\nint two(void) { return one() + 1; }\n").unwrap();
    for file in ["libone.dylib", "libone.a"] {
        good(dream(&dir, &["build", "--accept-assume", "one.dream", "-o", file]), file);
    }
    good(run("cc", &["use.c", "-o", "use"], &dir), "cc");
    good(run("cc", &["-dynamiclib", "more.c", "libone.a", "-o", "libmore.dylib"], &dir), "cc");
    assert_eq!(good(run("./use", &["./libone.dylib", "one"], &dir), "use"), "1\n");
    assert_eq!(good(run("./use", &["./libmore.dylib", "two"], &dir), "use"), "2\n");
}

#[cfg(target_os = "macos")]
#[test]
fn the_gpu_counts_what_the_processor_counts() {
    const WITHOUT: &str = "this machine has no GPU that Metal can use\n";
    let from = repository().join("examples/gpu");
    let whole = std::fs::read_to_string(from.join("main.output")).unwrap();
    par_map(MODES.len(), 1, |i| {
        let dir = folder(&format!("gpu-{i}"), &from);
        good(dream(&dir, &[&["build", "main.dream", "-o", "program"], MODES[i]].concat()), "the program");
        let said = good(run("./program", &[], &dir), "the program");
        assert!(said == whole || said == format!("{}\n{WITHOUT}", whole.lines().next().unwrap()), "{said}");
    });
}

#[cfg(target_os = "macos")]
#[test]
fn a_test_reaches_the_services_that_its_program_reaches() {
    let from = repository().join("tests/foreign/macos/services");
    par_map(2 * MODES.len(), 1, |i| {
        let (name, mode) = (["shader", "helper"][i / MODES.len()], MODES[i % MODES.len()]);
        let dir = folder(&format!("services-{i}"), &from);
        let file = format!("{name}.dream");
        good(dream(&dir, &[&["build", "--accept-assume", &file, "-o", "program"], mode].concat()), name);
        let said = good(run("./program", &[], &dir), name);
        if said == "without\n" {
            return skipped(name, "this system has no GPU for it");
        }
        assert_eq!(said, "answered\n", "{name} {mode:?}");
        let o = dream(&dir, &[&["test", "--again", "--accept-assume", &file], mode].concat());
        assert!(o.status.success() && o.stderr == b"1 passed, 0 failed\n", "{name} {mode:?}: {}", String::from_utf8_lossy(&o.stderr));
    });
}

#[cfg(target_os = "macos")]
#[test]
fn work_for_the_gpu_that_is_left_open_is_refused() {
    let from = repository().join("tests/foreign/macos/mistakes");
    let dir = folder("mistakes", &from);
    for file in std::fs::read_dir(&from).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream")) {
        let o = dream(&dir, &["check", file.file_name().unwrap().to_str().unwrap()]);
        assert_eq!(o.status.code(), Some(1), "{file:?}");
        assert_eq!(String::from_utf8_lossy(&o.stderr), std::fs::read_to_string(file.with_extension("expect")).unwrap(), "{file:?}");
    }
}

#[cfg(target_os = "macos")]
#[test]
fn a_program_with_a_window_is_tested_without_a_screen() {
    let dir = folder("planner", &repository().join("examples/spineless"));
    std::fs::write(dir.join("dream.toml"), "[dependencies]\nui = \"0.1.0\"\n").unwrap();
    par_map(2, 1, |i| match i {
        0 => good(dream(&dir, &["test", "sheet.dream"]), "the tests of the sheet"),
        _ => good(dream(&dir, &["build", "-O", "planner.dream", "-o", "planner"]), "the planner"),
    });
}

#[cfg(target_os = "macos")]
#[test]
fn objective_c_uses_classes_of_dream() {
    if !has("cc") {
        return skipped("libraries and programs with C", "this system has no cc");
    }
    let from = repository().join("tests/foreign/objects");
    par_map(4, 1, |i| {
        let dir = folder(&format!("objects-{i}"), &from);
        let library = ["libcounting.dylib", "libcounting.a"][i / 2];
        good(dream(&dir, &[&["build", "--accept-assume", "counting.dream", "-o", library], MODES[i % 2]].concat()), library);
        good(run("cc", &["-fobjc-arc", "-Wall", "-Werror", "use.m", library, "-framework", "Foundation", BESIDE_IT, "-o", "use"], &dir), "cc");
        assert_eq!(good(run("./use", &[], &dir), "the program in Objective-C"), "1 2 1 7\n");
    });
}

#[cfg(target_os = "macos")]
#[test]
fn what_an_object_must_not_do_stops_the_program() {
    let from = repository().join("tests/foreign/objects");
    par_map(MODES.len(), 1, |i| {
        let dir = folder(&format!("stops-{i}"), &from);
        good(dream(&dir, &[&["build", "--accept-assume", "stops.dream", "-o", "a"], MODES[i]].concat()), "the program");
        for (args, printed, wanted) in [(&[][..], "before\n", "panic: a method changes the state of an object while another method of it still runs"), (&["in tasks"], "before\n2\n", "panic: a task cannot wait for others inside of an autorelease pool"), (&["on", "another", "thread"], "before\n5\n", "panic: an object that belongs to one thread got a message on another one")] {
            let o = run("./a", args, &dir);
            let said = String::from_utf8_lossy(&o.stderr);
            assert!(o.status.code() == Some(101) && o.stdout == printed.as_bytes() && said.starts_with(wanted), "{args:?} {:?} {said}", o.status);
        }
    });
}

#[test]
fn a_call_to_nowhere_says_where_it_went() {
    use std::os::unix::process::ExitStatusExt;
    const PROGRAM: &str = "@trusted\n\nuse std.c.Foreign\nuse std.intrinsics.addr_of\n\nfn main(args: [str])\n    needs Foreign, Out\n{\n    let at = args.len * 0x10_0000\n    let nowhere = addr_of(at).cast<foreign fn()>().load()\n    Out.println(\"before\")\n    nowhere()\n}\n";
    par_map(MODES.len(), 1, |i| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(format!("nowhere-{i}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("a.dream"), PROGRAM).unwrap();
        good(dream(&dir, &[&["build", "--accept-assume", "a.dream", "-o", "a"], MODES[i]].concat()), "the program");
        let o = run("./a", &[], &dir);
        let said = String::from_utf8_lossy(&o.stderr);
        assert!(o.status.signal() == Some(11) || o.status.code() == Some(139), "{:?}", o.status);
        assert!(o.stdout == b"before\n" && said.contains("0000000000100000"), "{:?} {said}", o.status);
    });
}

#[cfg(target_os = "linux")]
#[test]
fn a_program_that_names_functions_of_a_page_asks_for_no_library_of_c() {
    const OF_THE_PAGE: &str = "@trusted\n\nforeign \"dream\"\n    needs ()\n{\n    fn page_says(what: i32) -> i32\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"no page\")\n}\n";
    const OF_C: &str = "@trusted\n\nforeign \"c\"\n    needs ()\n{\n    fn abs(n: i32) -> i32\n}\n\nfn main()\n    needs Out\n{\n    Out.println(\"{abs(-4)}\")\n}\n";
    par_map(MODES.len(), 1, |i| {
        let dir = folder(&format!("page-{i}"), &repository().join("tests/foreign/library"));
        for (name, text, said, asks) in [("page", OF_THE_PAGE, "no page\n", false), ("of_c", OF_C, "4\n", true)] {
            let file = format!("{name}.dream");
            std::fs::write(dir.join(&file), text).unwrap();
            let mut args = vec!["build", "--accept-assume", &file, "-o", name];
            args.extend(MODES[i]);
            good(dream(&dir, &args), name);
            assert_eq!(good(run(&format!("./{name}"), &[], &dir), name), said);
            let bytes = std::fs::read(dir.join(name)).unwrap();
            assert_eq!(bytes.windows(7).any(|w| w == b"libc.so"), asks, "{name}");
        }
    });
}

#[test]
#[cfg(not(target_os = "macos"))]
fn frameworks_of_macos_are_named_without_a_version_that_nobody_looked_up() {
    let dir = folder("frameworks-from-elsewhere", &repository().join("tests/foreign/linux"));
    let text = "@trusted\n\nuse std.c.Foreign\n\nforeign \"Foundation.framework\" {\n    fn NSTemporaryDirectory() -> usize\n}\n\nfn main()\n    needs Foreign, Out\n{\n    Out.println(\"{NSTemporaryDirectory()}\")\n}\n";
    std::fs::write(dir.join("main.dream"), text).unwrap();
    good(dream(&dir, &["build", "--accept-assume", "--target=aarch64-macos", "main.dream", "-o", "main"]), "main");
    let made = std::fs::read(dir.join("main")).unwrap();
    let has = |name: &[u8]| made.windows(name.len()).any(|w| w == name);
    assert!(has(b"/System/Library/Frameworks/Foundation.framework/Foundation\0") && !has(b"/Versions/"));
}

#[test]
fn a_view_at_any_place_among_many_parameters_reaches_c_and_dream() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join("many-parameters");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let cases: Vec<(usize, Vec<usize>)> = vec![(3, vec![0]), (24, vec![23]), (25, vec![24]), (32, vec![0, 31]), (33, vec![0]), (33, vec![32]), (40, vec![7, 8, 39]), (64, vec![1, 63]), (70, vec![1, 40])];
    let list = |n: usize, of: &dyn Fn(usize) -> String| (0..n).map(of).collect::<Vec<_>>().join(", ");
    let (mut c, mut declared, mut own, mut main, mut wanted) = (String::new(), String::new(), String::new(), String::new(), String::new());
    for (k, (n, views)) in cases.iter().enumerate() {
        let n = *n;
        let is_view = |i: usize| views.contains(&i);
        let sum = (0..n).map(|i| format!("p{i} * {}", i + 1)).collect::<Vec<_>>().join(" + ");
        let expected: usize = (0..n).map(|i| (i * 3 + 1) * (i + 1)).sum();
        let values: String = views.iter().map(|i| format!(" int x{i} = {};", i * 3 + 1)).collect();
        let in_c = |i: usize| if is_view(i) { "const int*".to_owned() } else { "int".to_owned() };
        let given = |i: usize| if is_view(i) { format!("&x{i}") } else { (i * 3 + 1).to_string() };
        let plain = |i: usize| (i * 3 + 1).to_string();
        c += &format!("int sum{k}({}) {{ return {}; }}\n", list(n, &|i| format!("{} p{i}", in_c(i))), (0..n).map(|i| format!("{}p{i} * {}", if is_view(i) { "*" } else { "" }, i + 1)).collect::<Vec<_>>().join(" + "));
        c += &format!("int by_address{k}(int (*f)({})) {{{values} return f({}); }}\n", list(n, &in_c), list(n, &given));
        let ty = |i: usize| if is_view(i) { "view i32".to_owned() } else { "i32".to_owned() };
        let pointed = |i: usize| if is_view(i) { "ptr<i32>".to_owned() } else { "i32".to_owned() };
        declared += &format!("    fn sum{k}({}) -> i32\n    fn by_address{k}(f: foreign fn({}) -> i32) -> i32\n", list(n, &|i| format!("p{i}: {}", ty(i))), list(n, &pointed));
        own += &format!("foreign fn own{k}({}) -> i32 {{ {sum} }}\n", list(n, &|i| format!("p{i}: {}", ty(i))));
        main += &format!("    Out.println(\"{{sum{k}({})}} {{by_address{k}(own{k})}} {{by_address{k}(sum{k})}}", list(n, &plain));
        if views.iter().all(|i| *i < 32) {
            c += &format!("int with_user{k}(int (*f)({}, void*), void* user) {{{values} return f({}, user); }}\n", list(n, &in_c), list(n, &given));
            declared += &format!("    fn with_user{k}(f: fn({}, user) -> i32, user) -> i32\n", list(n, &ty));
            main += &format!(" {{with_user{k}(|{}| {sum} + more)}}", list(n, &|i| format!("p{i}")));
        }
        main += "\")\n";
        wanted += &format!("{expected} {expected} {expected}");
        wanted += &if views.iter().all(|i| *i < 32) { format!(" {}\n", expected + 5) } else { "\n".to_owned() };
    }
    std::fs::write(dir.join("many.c"), c).unwrap();
    good(run("cc", &["-shared", "-fPIC", "-O1", "many.c", "-o", &format!("libmany.{SHARED}")], &dir), "cc");
    std::fs::write(dir.join("many.dream"), format!("@trusted\n\nuse std.c.Foreign\n\nforeign \"many\" {{\n{declared}}}\n\n{own}\nfn main()\n    needs Out, Foreign\n{{\n    let more = 5\n{main}}}\n")).unwrap();
    par_map(MODES.len(), 1, |i| {
        let program = format!("many{i}");
        good(dream(&dir, &[&["build", "--accept-assume", "--library-path=.", "--rpath=$ORIGIN", "many.dream", "-o", &program], MODES[i]].concat()), "the program");
        let ran = Command::new(dir.join(&program)).output().unwrap();
        assert_eq!((String::from_utf8_lossy(&ran.stdout).as_ref(), String::from_utf8_lossy(&ran.stderr).as_ref()), (&wanted[..], ""), "{:?}", MODES[i]);
    });
    let far = |n: usize, last: &str| list(n, &|i| if i + 1 == n { last.to_owned() } else { "i32".to_owned() });
    let named = |n: usize| list(n, &|i| format!("p{i}: {}", if i + 1 == n { "view i32" } else { "i32" }));
    for (what, text) in [
        ("only the first 64 parameters of a function that C calls", format!("foreign fn far({}) -> i32 {{ p64 }}\n", named(65))),
        ("only the first 32 parameters can be a `view`", format!("foreign \"many\" {{\n    fn far(f: fn({}, user), user)\n}}\n", far(33, "view i32"))),
    ] {
        std::fs::write(dir.join("far.dream"), format!("@trusted\n\n{text}\nfn main() {{}}\n")).unwrap();
        let said = dream(&dir, &["check", "--accept-assume", "far.dream"]);
        let said = String::from_utf8_lossy(&said.stderr);
        assert!(said.contains("E0717") && said.contains(what), "{said}");
    }
}
