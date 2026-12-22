use dream_base::par::par_for;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn fresh(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn dream(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(dir).env("NO_COLOR", "1").output().unwrap()
}

fn succeeds(dir: &Path, args: &[&str]) -> String {
    let o = dream(dir, args);
    assert!(o.status.success(), "dream {args:?}: {}", String::from_utf8_lossy(&o.stderr));
    String::from_utf8(o.stdout).unwrap()
}

#[test]
fn a_project_of_several_modules_is_rebuilt_exactly_when_it_changed() {
    let dir = fresh("project");
    let write = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    write("src/main.dream", "use shapes.square.area\n\nfn main()\n    needs Out\n{\n    Out.println(\"{area(4)}\")\n}\n");
    write("src/shapes/square.dream", "pub fn area(side: i32) -> i32 { side * side }\n");
    let was_compiled = |args: &[&str]| {
        let o = dream(&dir, args);
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        String::from_utf8_lossy(&o.stderr).contains("codegen")
    };
    for mode in ["--debug", "--release"] {
        assert_eq!(succeeds(&dir, &["run", mode]), "16\n");
        std::thread::sleep(Duration::from_millis(40));
        let build = ["build", mode, "--time", "-o", "program"];
        assert!(was_compiled(&build));
        assert!(!was_compiled(&build));
        std::fs::remove_file(dir.join("program")).unwrap();
        assert!(was_compiled(&build));
        write("src/shapes/square.dream", "pub fn area(side: i32) -> i32 { side + side }\n");
        std::thread::sleep(Duration::from_millis(40));
        assert!(was_compiled(&build));
        assert_eq!(succeeds(&dir, &["run", mode]), "8\n");
        write("src/shapes.dream", "pub fn unrelated() {}\n");
        write("src/shapes/square.dream", "pub fn area(side: i32) -> i32 { side * side }\n");
        assert_eq!(succeeds(&dir, &["run", mode]), "16\n");
    }
    write("src/shapes/square.dream", "pub fn area(side: i32) -> i32 { side * missing }\n");
    let failed = dream(&dir, &["build"]);
    assert_eq!(failed.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&failed.stderr).contains("src/shapes/square.dream:1:"), "{}", String::from_utf8_lossy(&failed.stderr));
    succeeds(&dir, &["clean"]);
    assert!(!dir.join(".dream").exists());
}

#[test]
fn cached_programs_are_byte_identical_to_clean_ones() {
    let root = fresh("cached-programs");
    let mut programs = vec![];
    for directory in ["tests/run", "examples"] {
        let entries = std::fs::read_dir(repository().join(directory)).unwrap().flatten().map(|e| e.path());
        programs.extend(entries.filter(|p| p.extension().is_some_and(|e| e == "dream") && p.with_extension("expect").exists()));
    }
    programs.sort();
    assert!(programs.len() > 20);
    par_for(programs.len(), 1, |i| {
        let name = programs[i].file_stem().unwrap().to_str().unwrap();
        let dir = root.join(name);
        std::fs::create_dir_all(&dir).unwrap();
        let text = std::fs::read_to_string(&programs[i]).unwrap();
        let build = |cache: &str, output: &str| {
            let _ = std::fs::remove_file(dir.join(output));
            succeeds(&dir, &["build", "--release", "main.dream", cache, "-o", output]);
            std::fs::read(dir.join(output)).unwrap()
        };
        let added = format!("fn added_before(x: i64) -> i64 {{ x * 3 + 1 }}\n\n{text}");
        for version in [&text, &text, &added, &text] {
            std::fs::write(dir.join("main.dream"), version).unwrap();
            assert!(build("--cache=store", "cached") == build("--no-cache", "clean"), "{name}");
        }
    });
}
