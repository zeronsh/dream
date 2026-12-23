use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}
fn folder(name: &str, from: &Path) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for e in std::fs::read_dir(from).unwrap().map(|e| e.unwrap().path()).filter(|p| p.is_file()) {
        std::fs::copy(&e, dir.join(e.file_name().unwrap())).unwrap();
    }
    dir
}
fn run(program: &str, args: &[&str], dir: &Path) -> Output {
    Command::new(program).args(args).current_dir(dir).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").output().unwrap()
}
fn dream(dir: &Path, args: &[&str]) -> Output {
    run(env!("CARGO_BIN_EXE_dream"), args, dir)
}
fn good(o: Output, what: &str) -> String {
    let said = String::from_utf8_lossy(&o.stderr);
    assert!(o.status.success(), "{what}: {:?}\n{said}", o.status);
    String::from_utf8_lossy(&o.stdout).into_owned()
}
fn has(program: &str) -> bool {
    Command::new(program).arg("--version").output().is_ok_and(|o| o.status.success())
}
fn has_library(name: &str) -> bool {
    const PLACES: [&str; 6] = ["/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu", "/lib64", "/usr/lib64", "/usr/lib", "/usr/local/lib"];
    let (exact, versioned) = (format!("lib{name}.so"), format!("lib{name}.so."));
    PLACES.iter().filter_map(|p| std::fs::read_dir(p).ok()).flatten().flatten().any(|e| e.file_name().to_str().is_some_and(|f| f == exact || f.starts_with(&versioned)))
}
fn is_here(source: &str) -> bool {
    let named = |l: &str| l.strip_prefix("foreign \"").and_then(|l| l.split_once('"')).map(|x| x.0.to_owned());
    source.lines().filter_map(named).all(|n| n == "c" || has_library(&n))
}

const MODES: [&[&str]; 2] = [&[], &["-O"]];

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn programs_use_libraries_of_c() {
    let root = repository();
    let mut all: Vec<(String, PathBuf, String, PathBuf)> = vec![];
    for e in std::fs::read_dir(root.join("tests/foreign")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream")) {
        let name = e.file_stem().unwrap().to_str().unwrap().to_owned();
        all.push((name.clone(), root.join("tests/foreign"), format!("{name}.dream"), e.with_extension("expect")));
    }
    let example = root.join("examples/sqlite");
    all.push(("sqlite".into(), example.clone(), "main.dream".into(), example.join("main.output")));
    let ran = par_map(all.len() * 2, 1, |i| {
        let (name, from, file, expected) = &all[i / 2];
        let wrapper = if name == "sqlite" { "sqlite.dream" } else { file };
        if !is_here(&std::fs::read_to_string(from.join(wrapper)).unwrap()) {
            return false;
        }
        let dir = folder(&format!("{name}-{}", i % 2), from);
        let mut args = vec!["build"];
        if name != "sqlite" {
            args.push("--accept-assume");
        }
        args.extend(MODES[i % 2]);
        args.extend([file.as_str(), "-o", "program"]);
        good(dream(&dir, &args), file);
        let said = good(run("./program", &[], &dir), name);
        assert_eq!(said, std::fs::read_to_string(expected).unwrap(), "{name} {:?}", MODES[i % 2]);
        true
    });
    assert!(ran.iter().filter(|r| **r).count() >= 10);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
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

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn c_and_rust_use_a_library_of_dream() {
    if !has("cc") {
        return;
    }
    let from = repository().join("tests/foreign/library");
    let rust = has("rustc");
    par_map(4, 1, |i| {
        let dir = folder(&format!("library-{i}"), &from);
        let library = ["libshapes.so", "libshapes.a"][i / 2];
        let mut args = vec!["build", "--accept-assume"];
        args.extend(MODES[i % 2]);
        args.extend(["shapes.dream", "-o", library]);
        good(dream(&dir, &args), library);
        good(run("cc", &["-Wall", "-Wextra", "-Werror", "-pthread", "use.c", library, "-Wl,-rpath,$ORIGIN", "-o", "in_c"], &dir), "cc");
        assert_eq!(good(run("./in_c", &[], &dir), "the program in C"), "ok\n");
        if rust {
            good(run("rustc", &["--edition=2024", "use.rs", "-L", ".", "-C", "link-arg=-Wl,-rpath,$ORIGIN", "-o", "in_rust"], &dir), "rustc");
            assert_eq!(good(run("./in_rust", &[], &dir), "the program in Rust"), "rust ok\n");
        }
    });
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn random_signatures_agree_with_c() {
    if !has("gcc") || !has("clang") || !has("python3") {
        return;
    }
    let root = repository();
    let kept = Path::new(env!("CARGO_TARGET_TMPDIR")).join("signatures");
    let programs = std::env::var("DREAM_ROUNDS").unwrap_or("8".into());
    let o = Command::new("python3").args(["crates/dreamfuzz/foreign.py", "1", &programs, "4"]).current_dir(&root).env("DREAM", env!("CARGO_BIN_EXE_dream")).env("DREAM_FUZZ_KEEP", kept).output().unwrap();
    assert!(o.status.success(), "{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
}

fn refused(name: &str, text: &str, args: &[&str], wanted: &str) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), text).unwrap();
    let o = dream(&dir, args);
    let said = String::from_utf8_lossy(&o.stderr);
    assert!(!o.status.success() && said.contains(wanted), "{name}: {said}");
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn what_cannot_be_built_says_why() {
    const LIBRARY: &[&str] = &["build", "--accept-assume", "a.dream", "-o", "liba.so"];
    const PROGRAM: &[&str] = &["build", "--accept-assume", "a.dream", "-o", "a"];
    refused("no-exports", "@trusted\n\nforeign fn one() -> i32 { 1 }\n", LIBRARY, "error[E0904]");
    refused("one-name", "@trusted\n\n@symbol(\"add\")\npub foreign fn plus(a: i32) -> i32 { a }\n\n@symbol(\"add\")\npub foreign fn sum(a: i32) -> i32 { a }\n", LIBRARY, "error[E0722]");
    refused("disputed", "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    union Value {\n        a: [f64; 4]\n        b: Simd<f32, 4>\n    }\n    fn take(v: Value)\n}\n\nfn main()\n    needs Foreign\n{\n    take(Value.of_b(Simd.splat(1.0f32)))\n}\n", PROGRAM, "gcc and clang do not pass such a union");
    refused("interpreted", "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn getpid() -> i32\n}\n\nfn main()\n    needs Foreign\n{\n    getpid()\n}\n", &["run", "--interp", "--accept-assume", "a.dream"], "getpid");
    refused("no-such-function", "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn no_such_function_at_all()\n}\n\nfn main()\n    needs Foreign\n{\n    no_such_function_at_all()\n}\n", PROGRAM, "no_such_function_at_all");
}

#[cfg(target_os = "macos")]
#[test]
fn what_does_not_work_beside_c_on_macos_is_no_program() {
    const PROGRAM: &str = "@trusted\n\nuse std.c.Foreign\n\nforeign \"odd\" {\n    fn twice(x: i32) -> i32\n}\n\nfn main()\n    needs Foreign\n{\n    twice(4)\n}\n";
    const LIBRARY: &str = "@trusted\n\npub foreign fn one() -> i32 { 1 }\n";
    refused("a-library", PROGRAM, &["build", "--accept-assume", "a.dream", "-o", "a"], "aarch64-macos that use or are libraries of C are not part of this compiler yet");
    refused("as-a-library", LIBRARY, &["build", "--accept-assume", "a.dream", "-o", "liba.a"], "libraries are only made for x86_64-linux yet");
}
