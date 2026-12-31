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
const FLAGS: [&str; 8] = ["-O1", "-Wall", "-Wextra", "-Werror", "-Wno-pointer-to-int-cast", "-Wno-int-to-pointer-cast", "-pthread", "-static"];
const WHOLE: &str = "whole.exe";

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
    const LIBRARIES: [(&str, &str); 10] = [("tests/foreign/library", "searched"), ("tests/foreign/library", "carried"), ("tests/foreign/library", "ends"), ("tests/foreign/library", "shapes"), ("tests/foreign/windows_library", "guest"), ("tests/foreign/windows_library", "peaks"), ("tests/foreign/windows_library", "returns"), ("tests/foreign/library", "tally"), ("tests/foreign/library", "given"), ("examples/quill", "quill")];
    par_map(MODES.len() * LIBRARIES.len(), 1, |i| {
        let (mode, (from, name)) = (MODES[i / LIBRARIES.len()], LIBRARIES[i % LIBRARIES.len()]);
        let dir = folder(&format!("{name}-on-windows-{}", i / LIBRARIES.len()), &repository().join(from));
        let (source, file) = (&*format!("{name}.dream"), &*format!("{name}.dll"));
        good(dream(&dir, &[&["build", "--accept-assume", "--target=x86_64-windows"], mode, &[source, "-o", file]].concat()), source);
        let c = |words: &[&str]| good(run(C, &[&FLAGS, words].concat(), &dir), C);
        let whole = |host: &[&str]| {
            let archive = &*format!("{name}.a");
            good(dream(&dir, &[&["build", "--accept-assume", "--target=x86_64-windows"], mode, &[source, "-o", archive]].concat()), archive);
            c(&[host, &[archive, "-o", WHOLE]].concat());
        };
        let runs: &[(&str, &[&str])] = match name {
            "shapes" => {
                c(&["use.c", "shapes.lib", "-o", "use.exe"]);
                c(&["use.c", "shapes.dll", "-o", "straight.exe"]);
                whole(&["use.c"]);
                &[("use.exe", &[]), ("straight.exe", &[]), (WHOLE, &[])]
            }
            "carried" => {
                c(&["carried.c", "carried.lib", "-o", "carried.exe"]);
                whole(&["carried.c"]);
                &[("carried.exe", &["1"]), (WHOLE, &["1"])]
            }
            "ends" => {
                c(&["ends.c", "ends.lib", "-o", "ends.exe"]);
                &[("ends.exe", &["100"])]
            }
            "tally" => {
                c(&["tally.c", "tally.lib", "-o", "tally.exe"]);
                whole(&["tally.c"]);
                &[("tally.exe", &[]), (WHOLE, &[])]
            }
            "given" => {
                c(&["given.c", "given.lib", "-o", "given.exe"]);
                whole(&["given.c"]);
                &[("given.exe", &[]), ("given.exe", &["near"]), (WHOLE, &[]), (WHOLE, &["near"])]
            }
            "searched" => {
                c(&["searched.c", "searched.lib", "-o", "searched.exe"]);
                &[("searched.exe", &[])]
            }
            "peaks" => {
                c(&["peaks.c", "peaks.lib", "-o", "peaks.exe"]);
                whole(&["peaks.c"]);
                &[("peaks.exe", &[]), (WHOLE, &[])]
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
                whole(&["-I.", "host.c"]);
                &[("quill.exe", &["script.quill"]), (WHOLE, &["script.quill"])]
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
            for program in ["tally.exe", WHOLE] {
                let o = on_windows(program, &[&(at + 1).to_string()], &dir);
                let works_alone = *wanted == IN_PARALLEL_WORK;
                assert!(o.status.code() == Some(if works_alone { 0 } else { 101 }) && String::from_utf8_lossy(&o.stderr).contains(&format!("panic: {wanted}")), "{program} {at} {mode:?}: {o:?}");
            }
        }
        for (words, wanted) in REFUSED_BY_CARRIED.iter().filter(|_| name == "carried") {
            for program in ["carried.exe", WHOLE] {
                let o = on_windows(program, words, &dir);
                assert!(o.status.code() == Some(101) && o.stdout.is_empty() && String::from_utf8_lossy(&o.stderr).contains(&format!("panic: {wanted} at ")), "{program} {words:?} {mode:?}: {o:?}");
            }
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

fn called_through_pointers(object: &[u8]) -> (Vec<u32>, Vec<u32>) {
    let word = |at: usize| u32::from_le_bytes(object[at..at + 4].try_into().unwrap());
    let half = |at: usize| u16::from_le_bytes(object[at..at + 2].try_into().unwrap());
    let (table, count) = (word(8) as usize, word(12) as usize);
    let symbol = |n: u32| table + n as usize * 18;
    let of_guard = (0..half(2) as usize).map(|s| 20 + s * 40).find(|s| object[*s..].starts_with(b".gfids$y")).unwrap();
    let (size, start) = (word(of_guard + 16) as usize, word(of_guard + 20) as usize);
    let named: Vec<usize> = (start..start + size).step_by(4).map(|at| symbol(word(at))).collect();
    const FUNCTION_IN_TEXT: (u16, u16) = (1, 0x20);
    let is_function = |s: &usize| (half(s + 12), half(s + 14)) == FUNCTION_IN_TEXT;
    assert!(named.iter().all(is_function));
    let all = || (0..count as u32).map(symbol);
    assert!(all().any(|s| object[s..].starts_with(b"@feat.00") && word(s + 8) == 0x800 && half(s + 12) == u16::MAX));
    (named.iter().map(|s| word(s + 8)).collect(), all().filter(|s| is_function(s) && object[s + 16] == 2).map(|s| word(s + 8)).collect())
}

fn linker_of_rust() -> Option<PathBuf> {
    let asked = |words: &[&str]| Command::new("rustc").args(words).output().ok().filter(|o| o.status.success()).and_then(|o| String::from_utf8(o.stdout).ok());
    let host = asked(&["-vV"])?.lines().find_map(|l| l.strip_prefix("host: ").map(str::to_owned))?;
    let linker = Path::new(asked(&["--print", "sysroot"])?.trim()).join("lib/rustlib").join(host).join("bin/rust-lld");
    linker.is_file().then_some(linker)
}

#[test]
fn static_libraries_for_windows_become_parts_of_other_programs() {
    if !has(C) {
        return skipped("static libraries for Windows", "this system has no C compiler of MinGW");
    }
    let is_run = runs_windows();
    if !is_run {
        skipped("runs of static libraries for Windows", "this system has no wine");
    }
    let lld = linker_of_rust();
    if lld.is_none() {
        skipped("static libraries for Windows with the linker of LLVM", "this toolchain of Rust does not hold it");
    }
    par_map(MODES.len(), 1, |i| {
        let mode = MODES[i];
        let dir = folder(&format!("residents-on-windows-{i}"), &repository().join("tests/foreign/windows_library"));
        let resident = std::fs::read_to_string(dir.join("resident.dream")).unwrap();
        std::fs::write(dir.join("lodger.dream"), resident.replace("resident", "lodger")).unwrap();
        for (source, file) in [("resident.dream", "resident.lib"), ("lodger.dream", "lodger.a"), ("lodger.dream", "lodger.obj")] {
            good(dream(&dir, &[&["build", "--accept-assume", "--target=x86_64-windows"], mode, &[source, "-o", file]].concat()), file);
        }
        assert!(!std::fs::read_to_string(dir.join("resident.h")).unwrap().contains("dllimport"));
        let object = std::fs::read(dir.join("lodger.obj")).unwrap();
        let (named, functions) = called_through_pointers(&object);
        assert!(named.contains(&0) && functions.len() == resident.matches("pub foreign fn").count() && functions.iter().all(|at| named.contains(at)), "{mode:?}: {named:?} {functions:?}");
        let c = |words: &[&str]| good(run(C, words, &dir), C);
        let host = |words: &[&str]| c(&[&FLAGS, words].concat());
        host(&["residents.c", "resident.lib", "lodger.a", "-o", "archives.exe"]);
        host(&["residents.c", "lodger.obj", "resident.lib", "-Wl,--gc-sections", "-o", "object.exe"]);
        host(&["-shared", "-DPLUGIN", "late.c", "resident.lib", "-o", "plugin.dll"]);
        host(&["late.c", "-o", "late.exe"]);
        let bare = ["-O1", "-ffreestanding", "-nostdlib", "bare.c"];
        c(&[&bare[..], &["-e", "begin", "resident.lib", "-o", "bare.exe"]].concat());
        let mut runs = vec![("archives.exe", 0), ("object.exe", 0), ("late.exe", 0), ("bare.exe", 7)];
        if let Some(lld) = &lld {
            let lld = lld.to_str().unwrap();
            c(&[&bare[..], &["-c", "-o", "bare.o"]].concat());
            good(run(lld, &["-flavor", "link", "-nodefaultlib", "-subsystem:console", "-entry:begin", "-out:bare_of_lld.exe", "bare.o", "resident.lib"], &dir), lld);
            runs.push(("bare_of_lld.exe", 7));
            host(&["-c", "residents.c", "-o", "residents.o"]);
            let place = |file: &str| c(&[&format!("-print-file-name={file}")]).trim().to_owned();
            let (start, begin, end) = (place("crt2.o"), place("crtbegin.o"), place("crtend.o"));
            let folders = [&start, &begin].map(|f| format!("-L{}", Path::new(f).parent().unwrap().display()));
            let libraries = ["-lpthread", "-lmingw32", "-lgcc", "-lgcc_eh", "-lmoldname", "-lmingwex", "-lmsvcrt", "-ladvapi32", "-lshell32", "-luser32", "-lkernel32"];
            let parts = ["-flavor", "gnu", "-m", "i386pep", "-Bstatic", "-o", "of_lld.exe", &start, &begin, "residents.o", "lodger.a", "resident.lib", &folders[0], &folders[1]];
            good(run(lld, &[&parts[..], &libraries, &[&*end]].concat(), &dir), lld);
            runs.push(("of_lld.exe", 0));
        }
        let twice = run(C, &["-static", "-O1", "bare.c", "-Wl,--whole-archive", "resident.lib", "again.lib", "-o", "twice.exe"], &{
            std::fs::copy(dir.join("resident.lib"), dir.join("again.lib")).unwrap();
            dir.clone()
        });
        assert!(!twice.status.success() && String::from_utf8_lossy(&twice.stderr).contains("multiple definition of `resident_words'"), "{twice:?}");
        if !is_run {
            return;
        }
        for (program, code) in runs {
            let o = on_windows(program, &[], &dir);
            assert!(o.status.code() == Some(code) && (code != 0 || String::from_utf8_lossy(&o.stdout).contains("ok")), "{program} {mode:?}: {o:?}");
        }
        let o = on_windows("archives.exe", &["divides"], &dir);
        assert!(o.status.code() == Some(101) && String::from_utf8_lossy(&o.stderr).contains("panic: division by zero"), "{mode:?}: {o:?}");
        assert!(!on_windows("archives.exe", &["deep"], &dir).status.success(), "{mode:?}");
        const NEEDS: &[u8] = b"x86-64-v3\0\x00\x00SSE3\0";
        const NEEDS_WHAT_NO_CPU_HAS: &[u8] = b"x86-64-v3\0\x05\x1fSSE3\0";
        let mut program = std::fs::read(dir.join("archives.exe")).unwrap();
        let at = program.windows(NEEDS.len()).position(|w| w == NEEDS).unwrap();
        program[at..at + NEEDS.len()].copy_from_slice(NEEDS_WHAT_NO_CPU_HAS);
        std::fs::write(dir.join("newer.exe"), program).unwrap();
        let o = on_windows("newer.exe", &[], &dir);
        assert!(o.status.code() == Some(132) && o.stdout.is_empty() && String::from_utf8_lossy(&o.stderr).contains("needs SSE3, which this CPU does not have"), "{mode:?}: {o:?}");
    });
}

#[test]
fn two_kinds_of_file_under_one_name_are_told() {
    let dir = folder("two-kinds-on-windows", &repository().join("tests/foreign/windows_library"));
    let made = |output: &str| {
        let o = dream(&dir, &["build", "--accept-assume", "--target=x86_64-windows", "guest.dream", "-o", output]);
        assert!(o.status.success(), "{output}: {o:?}");
        String::from_utf8_lossy(&o.stderr).lines().find(|l| l.contains("over it")).unwrap_or_default().to_owned()
    };
    assert_eq!(made("guest.dll"), "");
    assert_eq!(made("guest.dll"), "");
    assert_eq!(made("guest.lib"), "warning: guest.lib was the import library of a `.dll`, and this build writes a static library over it: give one of the two another name");
    assert_eq!(made("guest.lib"), "");
    assert_eq!(made("guest.dll"), "warning: guest.lib was a static library, and this build writes the import library of a `.dll` over it: give one of the two another name");
    assert_eq!([made("guest.a"), made("guest.obj")], ["", ""]);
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
    refuses("run-archive", &right, &["--run", "-o", "a.lib"], "is a library, and only `dream build` makes one");
    refuses("run", &right, &["--run", "-o", "a.dll"], "is a library, and only `dream build` makes one");
    refuses("other-system", &right, &["--target=x86_64-linux", "-o", "a.dll"], "does not make such a library for x86_64-linux");
    let packed = calls("fuzzed", "take(x: Packed)\n    struct Inner { a: Simd<f32, 4> }\n    @packed\n    struct Packed { a: u8, b: Inner }", "take(Packed { a: 1, b: Inner { a: Simd.splat(1.0f32) } })");
    refuses("packed", &packed, &[], "do not agree on where the parts of such a packed record lie");
    if cfg!(windows) {
        refuses("absent", &calls("no_such_library", "f()", "f()"), &[], "there is no `no_such_library.dll`");
        refuses("absent-function", &calls("kernel32", "GetTickCount65() -> u64", "GetTickCount65()"), &[], "did you mean `GetTickCount64`?");
    }
}
