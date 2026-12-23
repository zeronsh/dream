use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const MOST_KILOBYTES: u64 = 40_000;

fn package() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../packages/signals")
}
fn dream(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(package()).output().unwrap()
}
fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn every_module_passes_its_tests() {
    let mut modules: Vec<PathBuf> = std::fs::read_dir(package().join("src")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    modules.retain(|p| std::fs::read_to_string(p).unwrap().contains("\ntest \"") || p.ends_with("signals.dream"));
    assert!(modules.len() >= 8);
    let wrong: Vec<String> = std::thread::scope(|s| {
        let runs: Vec<_> = modules.iter().map(|p| s.spawn(|| dream(&["test", p.strip_prefix(package()).unwrap().to_str().unwrap()]))).collect();
        runs.into_iter().zip(&modules).map(|(r, p)| (r.join().unwrap(), p)).filter(|(o, _)| !o.status.success()).map(|(o, p)| format!("{}\n{}{}", p.display(), text(&o.stdout), text(&o.stderr))).collect()
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn what_needs_no_thread_passes_in_webassembly() {
    if Command::new("node").arg("--version").output().is_err() {
        eprintln!("no node here");
        return;
    }
    std::thread::scope(|s| {
        for (module, tests) in [("behaviour", 11), ("choice", 2), ("ends", 7), ("model", 1), ("forest", 1)] {
            s.spawn(move || {
                let o = dream(&["test", "--target=wasm32-web", &format!("src/{module}.dream")]);
                let said = text(&o.stdout) + &text(&o.stderr);
                let passed = said.lines().last().and_then(|l| l.split_once(" passed, 0 failed")).and_then(|l| l.0.parse().ok());
                assert!(passed.is_some_and(|n: u32| n >= tests), "{module}: {said}");
            });
        }
    });
}

#[test]
fn all_orders_of_letters_between_threads() {
    let o = dream(&["test", "--orders", "src/signals.dream", "all orders"]);
    assert!(o.status.success(), "{}{}", text(&o.stdout), text(&o.stderr));
}

#[test]
fn a_handle_that_means_nothing_is_said_to_and_what_ends_is_given_back() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR"));
    for mode in ["--debug", "--release"] {
        let program = folder.join(format!("stray{mode}"));
        let built = dream(&["build", mode, "src/stray.dream", "-o", program.to_str().unwrap()]);
        assert!(built.status.success(), "{}", text(&built.stderr));
        let run = |what: &str| Command::new(&program).arg(what).output().unwrap();
        for (what, said) in [
            ("dead", "this outlived its scope"),
            ("cycle", "this memo depends on itself"),
            ("astray", "this belongs to another graph"),
            ("row", "this row is not in the list"),
            ("closed", "this outlived its scope"),
            ("crowd", "a list names no more than 16777216 rows"),
        ] {
            let o = run(what);
            assert!(!o.status.success() && o.stdout.is_empty(), "{what} {mode}");
            assert!(text(&o.stderr).contains(said), "{what} {mode}: {}", text(&o.stderr));
        }
        if mode == "--release" && cfg!(target_os = "linux") {
            let o = run("leak");
            let said = text(&o.stdout);
            let most: u64 = said.split_whitespace().rev().nth(1).unwrap().parse().unwrap();
            assert!(o.status.success() && most < MOST_KILOBYTES, "{said}");
        }
    }
}
