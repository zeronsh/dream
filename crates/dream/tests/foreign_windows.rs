#![cfg(not(target_os = "macos"))]

#[path = "common/foreign.rs"]
mod shared;
#[path = "common/wine.rs"]
mod wine;

use dream_base::par::par_map;
use shared::*;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use wine::runs_windows;

const MODES: [&[&str]; 3] = [&[], &["-O"], &["--small"]];
const USE_THE_SCREEN_OR_THE_GRAPHICS_CARD: [&str; 11] = ["pictures_of_other_sizes.dream", "buffers_on_the_card.dream", "direct.dream", "frames.dream", "groups.dream", "groups_that_sort.dream", "gpu_surfaces.dream", "paint.dream", "pictures_many.dream", "reads_beyond_pictures.dream", "window_by_hand.dream"];

const CALL_WHAT_WINE_LACKS: [&str; 1] = ["variables_of_threads.dream"];

fn programs_for_windows() -> Vec<PathBuf> {
    let files = std::fs::read_dir(repository().join("tests/foreign/windows")).unwrap().map(|e| e.unwrap().path());
    let mut all: Vec<PathBuf> = files.filter(|p| p.extension().is_some_and(|x| x == "dream")).collect();
    all.extend(["conventions", "own_variables", "variables_of_threads", "packages/paint", "linux/frames", "linux/pictures_many", "linux/gpu_surfaces", "linux/reads_beyond_pictures", "linux/pictures_of_other_sizes", "linux/groups", "linux/groups_that_sort"].map(|n| repository().join(format!("tests/foreign/{n}.dream"))));
    all
}

#[test]
fn programs_use_libraries_of_windows() {
    let all = programs_for_windows();
    let is_run = runs_windows();
    if !is_run {
        skipped("runs of programs for Windows", "this system has no wine");
    }
    par_map(all.len() * MODES.len(), 1, |i| {
        let (path, mode) = (&all[i / MODES.len()], MODES[i % MODES.len()]);
        let file = path.file_name().unwrap().to_str().unwrap();
        let dir = folder(&format!("windows-{file}-{}", i % MODES.len()), path.parent().unwrap());
        let text = std::fs::read_to_string(dir.join(file)).unwrap();
        std::fs::write(dir.join(file), text.replace("gpu.vulkan", "gpu.direct")).unwrap();
        good(dream(&dir, &[&["build", "--accept-assume", "--target=x86_64-windows"], mode, &[file, "-o", "program.exe"]].concat()), file);
        if is_run {
            let uses_the_screen = USE_THE_SCREEN_OR_THE_GRAPHICS_CARD.contains(&file);
            if uses_the_screen && std::env::var_os("DREAM_WITHOUT_A_SCREEN").is_some() {
                return skipped(&format!("the run of {file} {mode:?}"), "DREAM_WITHOUT_A_SCREEN keeps the tests away from the screen and the graphics card");
            }
            if uses_the_screen && !cfg!(windows) {
                return skipped(&format!("the run of {file} {mode:?}"), "this system has no screen and no card for programs of Windows");
            }
            if !cfg!(windows) && CALL_WHAT_WINE_LACKS.contains(&file) {
                return skipped(&format!("the run of {file} {mode:?}"), "wine lacks a function of Windows that it calls");
            }
            let said = good(on_windows("program.exe", &[], &dir), file);
            if is_skipped(file, &said) {
                return;
            }
            assert_eq!(said.replace("\r\n", "\n"), std::fs::read_to_string(path.with_extension("expect")).unwrap(), "{file} {mode:?}");
        }
    });
}

const C: &str = "x86_64-w64-mingw32-gcc";

fn on_windows(program: &str, words: &[&str], dir: &Path) -> Output {
    let program = if cfg!(windows) { dir.join(program) } else { program.into() };
    wine::ran(wine::on_windows(program).args(words).current_dir(dir))
}

fn has(c: &str) -> bool {
    Command::new(c).arg("--version").output().is_ok_and(|o| o.status.success())
}

#[test]
fn a_jump_into_memory_without_code_ends_a_program_for_windows() {
    let is_run = runs_windows();
    if !is_run {
        skipped("jumps into memory on Windows", "this system has no wine");
    }
    par_map(MODES.len(), 1, |i| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("foreign/jumped-on-windows-{i}"));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("a.dream"), JUMPS_INTO_MEMORY).unwrap();
        good(dream(&dir, &[&["build", "--accept-assume", "--target=x86_64-windows"], MODES[i], &["a.dream", "-o", "program.exe"]].concat()), "a.dream");
        for args in WHERE_IT_JUMPS.into_iter().filter(|_| is_run) {
            let o = on_windows("program.exe", args, &dir);
            let said = String::from_utf8_lossy(&o.stderr);
            assert!(!o.status.success() && is_told_as_a_jump(&said, "exception 0xc0000005") && o.stdout == b"before\n", "{:?} {args:?} {:?}\n{said}", MODES[i], o.stdout);
        }
    });
}

#[test]
fn constants_are_laid_out_as_programs_for_windows_read_them() {
    if !runs_windows() {
        return skipped("constants on Windows", "this system has no wine");
    }
    let programs = ["constant_variants", "comptime_values_are_read_where_they_lie"];
    par_map(programs.len() * MODES.len(), 1, |i| {
        let (name, mode) = (programs[i / MODES.len()], MODES[i % MODES.len()]);
        let (from, dir) = (repository().join("tests/run"), Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("foreign/{name}-{}", i % MODES.len())));
        std::fs::create_dir_all(&dir).unwrap();
        let source = from.join(format!("{name}.dream"));
        good(dream(&dir, &[&["build", "--no-cache", "--target=x86_64-windows"], mode, &[source.to_str().unwrap(), "-o", "program.exe"]].concat()), name);
        let ran = good(on_windows("program.exe", &[], &dir), name);
        assert_eq!(ran, std::fs::read_to_string(from.join(format!("{name}.expect"))).unwrap(), "{name} {mode:?}");
    });
}

#[test]
fn programs_of_c_use_libraries_for_windows() {
    if !has(C) {
        return skipped("libraries for Windows", "this system has no C compiler of MinGW");
    }
    let is_run = runs_windows();
    if !is_run {
        skipped("runs of libraries for Windows", "this system has no wine");
    }
    const LIBRARIES: [(&str, &str); 9] = [("tests/foreign/library", "carried"), ("tests/foreign/library", "ends"), ("tests/foreign/library", "shapes"), ("tests/foreign/windows_library", "guest"), ("tests/foreign/windows_library", "peaks"), ("tests/foreign/windows_library", "returns"), ("tests/foreign/library", "tally"), ("tests/foreign/library", "given"), ("examples/quill", "quill")];
    par_map(MODES.len() * LIBRARIES.len(), 1, |i| {
        let (mode, (from, name)) = (MODES[i / LIBRARIES.len()], LIBRARIES[i % LIBRARIES.len()]);
        let dir = folder(&format!("{name}-on-windows-{}", i / LIBRARIES.len()), &repository().join(from));
        let (source, file) = (&*format!("{name}.dream"), &*format!("{name}.dll"));
        good(dream(&dir, &[&["build", "--accept-assume", "--target=x86_64-windows"], mode, &[source, "-o", file]].concat()), source);
        let c = |words: &[&str]| good(run(C, &[&["-O1", "-Wall", "-Wextra", "-Werror", "-Wno-pointer-to-int-cast", "-Wno-int-to-pointer-cast", "-pthread", "-static"], words].concat(), &dir), C);
        let runs: &[(&str, &[&str])] = match name {
            "shapes" => {
                c(&["use.c", "shapes.lib", "-o", "use.exe"]);
                c(&["use.c", "shapes.dll", "-o", "straight.exe"]);
                &[("use.exe", &[]), ("straight.exe", &[])]
            }
            "carried" => {
                c(&["carried.c", "carried.lib", "-o", "carried.exe"]);
                &[("carried.exe", &["1"])]
            }
            "ends" => {
                c(&["ends.c", "ends.lib", "-o", "ends.exe"]);
                &[("ends.exe", &["100"])]
            }
            "tally" => {
                c(&["tally.c", "tally.lib", "-o", "tally.exe"]);
                &[("tally.exe", &[])]
            }
            "given" => {
                c(&["given.c", "given.lib", "-o", "given.exe"]);
                &[("given.exe", &[]), ("given.exe", &["near"])]
            }
            "peaks" => {
                c(&["peaks.c", "peaks.lib", "-o", "peaks.exe"]);
                &[("peaks.exe", &[])]
            }
            "returns" => {
                c(&["returns.c", "-o", "returns.exe"]);
                &[("returns.exe", &[])]
            }
            "quill" => {
                for host in ["host.c", "script.quill"] {
                    std::fs::copy(repository().join(from).join("hosts").join(host), dir.join(host)).unwrap();
                }
                c(&["-I.", "host.c", "quill.lib", "-o", "quill.exe"]);
                &[("quill.exe", &["script.quill"])]
            }
            _ => {
                c(&["host.c", "-o", "host.exe"]);
                &[("host.exe", if mode.is_empty() { &["watched"] } else { &[] })]
            }
        };
        if !is_run {
            return;
        }
        for (program, words) in runs {
            let o = on_windows(program, words, &dir);
            assert!(o.status.success() && (words == &["near"] || String::from_utf8_lossy(&o.stdout).contains("ok")), "{program} {words:?} {mode:?}: {o:?}");
        }
        for (at, wanted) in REFUSED_BY_TALLY.iter().enumerate().filter(|_| name == "tally") {
            let o = on_windows("tally.exe", &[&(at + 1).to_string()], &dir);
            let works_alone = *wanted == IN_PARALLEL_WORK;
            assert!(o.status.code() == Some(if works_alone { 0 } else { 101 }) && String::from_utf8_lossy(&o.stderr).contains(&format!("panic: {wanted}")), "{at} {mode:?}: {o:?}");
        }
        for (words, wanted) in REFUSED_BY_CARRIED.iter().filter(|_| name == "carried") {
            let o = on_windows("carried.exe", words, &dir);
            assert!(o.status.code() == Some(101) && o.stdout.is_empty() && String::from_utf8_lossy(&o.stderr).contains(&format!("panic: {wanted} at ")), "{words:?} {mode:?}: {o:?}");
        }
        if name == "guest" {
            let o = on_windows("host.exe", &["divides"], &dir);
            assert!(o.status.code() == Some(101) && String::from_utf8_lossy(&o.stderr).contains("panic: division by zero"), "{mode:?}: {o:?}");
            for how in ["pokes", "deep"] {
                assert!(!on_windows("host.exe", &[how], &dir).status.success(), "{how} {mode:?}");
            }
        }
    });
}

#[test]
fn what_windows_cannot_do_says_why() {
    const PROGRAM: &[&str] = &["build", "--accept-assume", "--target=x86_64-windows", "a.dream", "-o", "a.exe"];
    let calls = |library: &str, function: &str, call: &str| format!("@trusted\n\nuse std.c.{{CStr, Foreign}}\n\nforeign \"{library}\" {{\n    fn {function}\n}}\n\nfn main()\n    needs Foreign\n{{\n    {call}\n}}\n");
    let refuses = |name: &str, text: &str, more: &[&str], wanted: &str| refused(&format!("windows-{name}"), text, &[PROGRAM, more].concat(), wanted);
    refuses("header", &calls("c", "printf(format: CStr, ...) -> i32", "printf(\"%d\", 1)"), &[], "the headers of C hold its code");
    refuses("other-name", &calls("c", "access(path: CStr, mode: i32) -> i32", "access(\"a\", 0)"), &[], "did you mean `_access`?");
    let optional = calls("kernel32", "GetTickCount64() -> u64", "GetTickCount64()").replace("    fn GetTick", "    @optional\n    fn GetTick").replace("\n    GetTickCount64()\n", "\n    if GetTickCount64() is Some(f) { f() }\n");
    refuses("optional", &optional, &[], "cannot be `@optional`");
    let right = calls("kernel32", "GetTickCount64() -> u64", "GetTickCount64()");
    refuses("rpath", &right, &["--rpath=/a"], "`--rpath` cannot add a folder");
    refuses("library", &right.replace("fn main()", "pub foreign fn one()"), &["-o", "a.lib"], "static ones cannot be made yet");
    refuses("run", &right, &["--run", "-o", "a.dll"], "is a library, and only `dream build` makes one");
    refuses("other-system", &right, &["--target=x86_64-linux", "-o", "a.dll"], "does not make such a library for x86_64-linux");
    let packed = calls("fuzzed", "take(x: Packed)\n    struct Inner { a: Simd<f32, 4> }\n    @packed\n    struct Packed { a: u8, b: Inner }", "take(Packed { a: 1, b: Inner { a: Simd.splat(1.0f32) } })");
    refuses("packed", &packed, &[], "do not agree on where the parts of such a packed record lie");
    if cfg!(windows) {
        refuses("absent", &calls("no_such_library", "f()", "f()"), &[], "there is no `no_such_library.dll`");
        refuses("absent-function", &calls("kernel32", "GetTickCount65() -> u64", "GetTickCount65()"), &[], "did you mean `GetTickCount64`?");
    }
}
