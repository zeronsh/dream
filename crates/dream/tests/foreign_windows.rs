#![cfg(not(target_os = "macos"))]

#[path = "common/foreign.rs"]
mod shared;

use dream_base::par::par_map;
use shared::*;
use std::path::PathBuf;

const MODES: [&[&str]; 3] = [&[], &["-O"], &["--small"]];

fn programs_for_windows() -> Vec<PathBuf> {
    let files = std::fs::read_dir(repository().join("tests/foreign/windows")).unwrap().map(|e| e.unwrap().path());
    let mut all: Vec<PathBuf> = files.filter(|p| p.extension().is_some_and(|x| x == "dream")).collect();
    all.extend(["conventions", "packages/paint", "linux/frames"].map(|n| repository().join(format!("tests/foreign/{n}.dream"))));
    all
}

#[test]
fn programs_use_libraries_of_windows() {
    let all = programs_for_windows();
    par_map(all.len() * MODES.len(), 1, |i| {
        let (path, mode) = (&all[i / MODES.len()], MODES[i % MODES.len()]);
        let file = path.file_name().unwrap().to_str().unwrap();
        let dir = folder(&format!("windows-{file}-{}", i % MODES.len()), path.parent().unwrap());
        good(dream(&dir, &[&["build", "--accept-assume", "--target=x86_64-windows"], mode, &[file, "-o", "program.exe"]].concat()), file);
        if cfg!(windows) {
            let said = good(run(dir.join("program.exe").to_str().unwrap(), &[], &dir), file);
            if is_skipped(file, &said) {
                return;
            }
            assert_eq!(said.replace("\r\n", "\n"), std::fs::read_to_string(path.with_extension("expect")).unwrap(), "{file} {mode:?}");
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
    refuses("library", &right, &["-o", "a.dll"], "libraries for x86_64-windows cannot be made yet");
    let packed = calls("fuzzed", "take(x: Packed)\n    struct Inner { a: Simd<f32, 4> }\n    @packed\n    struct Packed { a: u8, b: Inner }", "take(Packed { a: 1, b: Inner { a: Simd.splat(1.0f32) } })");
    refuses("packed", &packed, &[], "do not agree on where the parts of such a packed record lie");
    if cfg!(windows) {
        refuses("absent", &calls("no_such_library", "f()", "f()"), &[], "there is no `no_such_library.dll`");
        refuses("absent-function", &calls("kernel32", "GetTickCount65() -> u64", "GetTickCount65()"), &[], "did you mean `GetTickCount64`?");
    }
}
