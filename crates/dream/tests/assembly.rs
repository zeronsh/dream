mod common;
#[path = "common/skipped.rs"]
mod told;

use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use told::skipped;

const MODES: [&[&str]; 2] = [&[], &["-O"]];

fn cases(folder: &str) -> Vec<PathBuf> {
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/asm").join(folder);
    let mut all: Vec<PathBuf> = std::fs::read_dir(from).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream")).collect();
    all.sort();
    all
}

fn built(name: &str, source: &Path, more: &[&str]) -> (PathBuf, Output) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("assembly").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::copy(source, dir.join("a.dream")).unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--accept-assume", "a.dream", "-o", "program"]).args(more).current_dir(&dir).output().unwrap();
    (dir.join("program"), o)
}

const HERE: &str = if cfg!(windows) { "--target=x86_64-windows" } else { "--target=x86_64-linux" };

fn good(o: Output, what: &str) -> String {
    assert!(o.status.success(), "{what}: {}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    String::from_utf8(o.stdout).unwrap()
}

fn agree(folder: &str, target: &str) {
    let all = cases(folder);
    assert!(!all.is_empty());
    par_map(all.len() * 2, 1, |i| {
        let (source, mode) = (&all[i / 2], MODES[i % 2]);
        let name = source.file_stem().unwrap().to_str().unwrap();
        let (program, o) = built(&format!("{folder}-{name}-{}", i % 2), source, &[mode, &[target]].concat());
        good(o, name);
        let said = good(Command::new(program).env("QEMU_CPU", "max").output().unwrap(), name);
        assert_eq!(said, std::fs::read_to_string(source.with_extension("expect")).unwrap(), "{name} {mode:?}");
    });
}

#[test]
fn assembly_of_x64_does_what_it_says() {
    if cfg!(target_arch = "x86_64") {
        return agree("x64", HERE);
    }
    skipped("assembly of x86-64", "this processor is another");
}

#[test]
fn assembly_of_arm_does_what_it_says() {
    if cfg!(target_arch = "aarch64") || Path::new("/proc/sys/fs/binfmt_misc/qemu-aarch64").exists() {
        agree("arm64", if cfg!(target_os = "macos") { "--target=aarch64-macos" } else { "--target=aarch64-linux" });
    } else {
        skipped("assembly of ARM", "this system runs no programs for ARM (the package qemu-user-binfmt does)");
    }
}

#[test]
fn assembly_of_riscv_does_what_it_says() {
    if cfg!(target_arch = "riscv64") || Path::new("/proc/sys/fs/binfmt_misc/qemu-riscv64").exists() {
        agree("riscv64", "--target=riscv64-linux");
    } else {
        skipped("assembly of RISC-V", "this system runs no programs for RISC-V (the package qemu-user-binfmt does)");
    }
}

#[test]
fn what_would_break_the_code_around_is_refused() {
    let all = cases("refused");
    par_map(all.len(), 1, |i| {
        let name = all[i].file_stem().unwrap().to_str().unwrap();
        let (_, o) = built(&format!("refused-{name}"), &all[i], &["--target=x86_64-linux"]);
        let said = String::from_utf8_lossy(&o.stderr);
        let wanted = std::fs::read_to_string(all[i].with_extension("expect")).unwrap();
        assert!(!o.status.success() && said.contains("E0908") && said.contains(wanted.trim()), "{name}: {said}");
    });
}

#[test]
fn a_file_without_main_is_refused_only_where_others_reach_another_processor() {
    let all = cases("without_main");
    let targets = [("x86_64-linux", "one_on_arm"), ("aarch64-linux", "one_on_x64")];
    par_map(all.len() * targets.len(), 1, |i| {
        let (source, (target, wrong)) = (&all[i / targets.len()], targets[i % targets.len()]);
        let name = source.file_stem().unwrap().to_str().unwrap();
        let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--no-cache", &format!("--target={target}")]).arg(source).env("DREAM_DIAGNOSTICS", "short").output().unwrap();
        let said = String::from_utf8_lossy(&o.stderr).into_owned() + &String::from_utf8_lossy(&o.stdout);
        if !name.starts_with("refused") {
            return assert!(o.status.success() && !said.contains("E0908"), "{name} for {target}: {said}");
        }
        let wanted = format!("this {} `{wrong}`, assembly of", if name == "refused_as_a_value_with_a_name" { "passes on" } else { "calls" });
        assert!(!o.status.success() && said.contains("E0908") && said.contains(&wanted), "{name} for {target}: {said}");
    });
}

#[test]
fn newer_instructions_are_refused_before_avx_and_accepted_behind_a_question() {
    let runs_here = cfg!(all(target_arch = "x86_64", any(target_os = "linux", windows))) || Path::new("/proc/sys/fs/binfmt_misc/qemu-x86_64").exists();
    if !runs_here {
        skipped("runs of newer instructions", "this system runs no programs for x86-64");
    }
    let all = cases("before_avx");
    par_map(all.len() * 2, 1, |i| {
        let (source, mode) = (&all[i / 2], MODES[i % 2]);
        let name = source.file_stem().unwrap().to_str().unwrap();
        let (program, o) = built(&format!("before-avx-{name}-{}", i % 2), source, &[mode, &[HERE, "--cpu=x86-64-v2"]].concat());
        let wanted = std::fs::read_to_string(source.with_extension("expect")).unwrap();
        let passes_it_by_its_place = cfg!(windows) && name == "refused_vector_of_c";
        if name.starts_with("refused") && !passes_it_by_its_place {
            let said = String::from_utf8_lossy(&o.stderr);
            assert!(!o.status.success() && said.contains(wanted.trim()), "{name}: {said}");
            return good(built(&format!("after-avx-{name}-{}", i % 2), source, &[mode, &[HERE]].concat()).1, name);
        }
        let made = good(o, name);
        if !runs_here {
            return made;
        }
        let said = good(Command::new(program).env("QEMU_CPU", "max").output().unwrap(), name);
        assert_eq!(said, if passes_it_by_its_place { "16\n" } else { &wanted }, "{name} {mode:?}");
        said
    });
}

#[test]
fn programs_that_only_people_of_c_wrote_are_accepted() {
    let bench = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../bench");
    let all = ["expert/coroutines_raw/main", "expert/machine_code_raw/main", "expert/stealing", "malloc/malloc", "plugins/host", "plugins/plugin"];
    par_map(all.len(), 1, |i| {
        let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--no-cache"]).arg(bench.join(all[i]).with_extension("dream")).output().unwrap();
        good(o, all[i]);
    });
}
