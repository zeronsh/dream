use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn text(o: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr))
}

fn dream(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(repository()).env("NO_COLOR", "1").output().unwrap()
}

#[test]
fn a_broken_requirement_of_std_stops_the_program() {
    let program = "tests/promises/broken_requirements.dream";
    let cases = std::fs::read_to_string(repository().join(program)).unwrap().lines().filter(|l| l.trim_start().starts_with(|c: char| c.is_ascii_digit())).count();
    assert!(cases > 30);
    for mode in ["--debug", "-O"] {
        let output = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("broken{mode}"));
        let built = dream(&["build", program, mode, "-o", output.to_str().unwrap()]);
        assert!(built.status.success(), "{}", text(&built));
        for case in 0..=cases {
            let ran = Command::new(&output).arg(case.to_string()).output().unwrap();
            let said = text(&ran);
            let right = if case == cases { said == "none left\n" } else { ran.status.code() == Some(101) && said.contains(" requires `") && !said.contains("it went on") };
            assert!(right, "case {case} {mode}: {said}");
        }
    }
}

#[test]
fn std_does_nothing_undefined_in_its_tests() {
    let modules = [
        "address", "aes", "alloc", "btree", "bytes", "char", "checksum", "collections", "derive", "flags", "fmt", "glob", "hash", "ignore", "index", "io", "iter", "map", "math", "mem", "num", "option", "path", "patternsyntax", "ptr", "rand", "range", "refs",
        "result", "ring", "simd", "slice", "string", "sync", "traits", "vec",
    ];
    let ran = par_map(modules.len(), 1, |i| dream(&["test", "--interp", &format!("std/{}.dream", modules[i])]));
    for (module, ran) in modules.iter().zip(&ran) {
        let said = text(ran);
        assert!(ran.status.success() && said.contains(" passed, 0 failed") && !said.starts_with("0 passed"), "{module}: {said}");
    }
}
