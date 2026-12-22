use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dream-library-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn intermediate(compiler: &Path, program: &Path, output: &Path, options: &[&str]) -> Output {
    Command::new(compiler).args(["build", "--no-cache", "--emit=ir", "-o"]).arg(output).args(options).arg(program).output().unwrap()
}

#[test]
fn programs_are_the_same_when_std_is_checked_along_with_them() {
    let dir = scratch("same");
    for name in ["tests/run/services", "tests/run/collections", "examples/json_report", "examples/wordfreq", "tests/run/copies", "tests/run/hello"] {
        let program = repository().join(name).with_extension("dream");
        if !program.exists() {
            continue;
        }
        let compiler = Path::new(env!("CARGO_BIN_EXE_dream"));
        let [prepared, afresh] = [&["-O"][..], &["-O", "--all"]].map(|options| intermediate(compiler, &program, &dir.join("program"), options));
        assert!(prepared.status.success(), "{name}: {}", String::from_utf8_lossy(&prepared.stderr));
        assert!(prepared.stdout == afresh.stdout && !prepared.stdout.is_empty(), "{name}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn the_image_is_made_anew_when_it_does_not_fit() {
    let dir = scratch("image");
    let compiler = dir.join("dream");
    std::fs::copy(env!("CARGO_BIN_EXE_dream"), &compiler).unwrap();
    let image = dir.join("dream.std");
    let program = repository().join("tests/run/hello.dream");
    let build = || {
        let built = intermediate(&compiler, &program, &dir.join("program"), &[]);
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        built.stdout
    };
    let first = build();
    let made = std::fs::read(&image).unwrap();
    assert!(build() == first && std::fs::read(&image).unwrap() == made);
    let mut other = made.clone();
    other[8] ^= 1;
    for damaged in [&other[..], &made[..made.len() / 2], b"short", b""] {
        std::fs::write(&image, damaged).unwrap();
        assert!(build() == first);
        assert!(std::fs::read(&image).unwrap().starts_with(&made[..24]));
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
