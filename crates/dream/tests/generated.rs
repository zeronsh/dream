mod common;

use common::modes;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn number(name: &str, otherwise: usize) -> usize {
    std::env::var(name).map_or(otherwise, |v| v.parse().unwrap())
}

fn run(mut command: Command, what: &str) -> Output {
    let out = command.output().unwrap();
    assert!(out.status.success(), "{what}\n{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    out
}

fn python() -> Command {
    let mut python = Command::new(if cfg!(windows) { "python" } else { "python3" });
    python.env("PYTHONUTF8", "1");
    python
}

fn made(lines: usize, seed: usize) -> PathBuf {
    let folder = std::env::temp_dir().join(format!("dream-packages-{}-{seed}", std::process::id()));
    let maker = concat!(env!("CARGO_MANIFEST_DIR"), "/../../bench/compile/packages.py");
    let mut python = python();
    python.arg(maker).arg(lines.to_string()).arg(&folder).arg(seed.to_string());
    run(python, "the package cannot be made");
    folder
}

fn dream(args: &[&str], main: &Path) -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_dream"));
    c.args(args).arg("--no-cache").arg(main);
    c
}

#[test]
fn packages_of_many_modules_give_what_their_model_gives() {
    let (lines, first) = (number("DREAM_LINES", 4000), number("DREAM_FUZZ_FROM", 1));
    for seed in first..first + number("DREAM_FUZZ", 3) {
        let folder = made(lines, seed);
        let main = folder.join("dream/main.dream");
        let expected = std::fs::read(folder.join("dream/main.expect")).unwrap();
        let mut built = vec![];
        for mode in modes(&["--debug", "--release"]) {
            let flag = if mode == "--debug" { "--diagnostics=brief" } else { "--release" };
            for jobs in ["1", "8"] {
                let program = folder.join(format!("program{mode}{jobs}"));
                run(dream(&["build", flag, "-j", jobs, "-o", program.to_str().unwrap()], &main), &format!("seed {seed} {mode} does not compile"));
                built.push(std::fs::read(&program).unwrap());
                assert!(run(Command::new(&program), &format!("seed {seed} {mode} stops")).stdout == expected, "seed {seed} {mode} gives something else");
            }
        }
        assert!(built.chunks(2).all(|two| two[0] == two[1]), "seed {seed} depends on the number of threads");
        assert!(run(dream(&["run", "--interp"], &main), &format!("seed {seed} stops in the interpreter")).stdout == expected, "seed {seed} gives something else in the interpreter");
        std::fs::remove_dir_all(folder).unwrap();
    }
}

fn model(name: &str, programs: usize) {
    checked(name, programs, false);
}

fn checked(name: &str, programs: usize, out_of_reach: bool) {
    let folder = std::env::temp_dir().join(format!("dream-{name}-{out_of_reach}-{}", std::process::id()));
    let mut python = python();
    let tools = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz"));
    if out_of_reach {
        python.arg(tools.join("out_of_reach.py")).arg(if cfg!(windows) { "python" } else { "python3" });
    }
    python.arg(tools.join(name).with_extension("py"));
    python.arg(number("DREAM_FUZZ_FROM", 1).to_string()).arg(number("DREAM_FUZZ", programs).to_string());
    python.env("DREAM", env!("CARGO_BIN_EXE_dream")).env("DREAM_FUZZ_KEEP", &folder);
    run(python, "a program differs from its model");
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn places_out_of_lists_that_change_give_what_their_model_gives() {
    model("lists", 8);
}

#[test]
fn moved_loops_and_places_that_functions_give_do_what_their_model_does() {
    model("given", 8);
}

#[test]
fn large_values_that_blocks_give_are_what_their_model_gives() {
    model("blocks", 8);
}

#[test]
fn every_kind_of_value_does_in_generic_and_in_written_out_code_what_its_model_does() {
    model("kinds", 60);
}

#[test]
fn closures_that_take_and_fill_again_give_what_their_model_gives() {
    model("refilled", 8);
}

#[test]
fn what_patterns_ignore_goes_back() {
    model("ignored", 8);
}

#[test]
fn what_was_given_back_is_not_read_again() {
    checked("refilled", 4, true);
}
