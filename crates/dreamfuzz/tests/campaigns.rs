#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

#[path = "../../dream/tests/common/skipped.rs"]
mod told;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const FUZZER: &str = env!("CARGO_BIN_EXE_dreamfuzz");
const NEEDS_THE_STACK_OF_A_PROCESS: [&str; 1] = ["frames_past_the_guard_page"];
const READS_FILES_BESIDE_IT: [&str; 2] = ["files", "packages"];

fn fuzzer(words: &[&str]) -> Output {
    Command::new(FUZZER).args(words).current_dir(env!("CARGO_TARGET_TMPDIR")).output().unwrap()
}
fn text(done: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&done.stdout), String::from_utf8_lossy(&done.stderr))
}

fn programs_in(folder: &Path, found: &mut Vec<PathBuf>) {
    for path in std::fs::read_dir(folder).unwrap().map(|e| e.unwrap().path()) {
        if path.is_dir() {
            programs_in(&path, found);
        } else if path.extension().is_some_and(|e| e == "dream") {
            found.push(path);
        }
    }
}

#[test]
fn a_panic_ends_a_program_the_same_way_everywhere() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("over.dream");
    for main in ["fn main() needs Out {", "fn main(args: [str]) needs Out { Out.println(args[0])"] {
        std::fs::write(&file, format!("{main}\n    Out.println(\"before\")\n    panic(\"over\") }}\n")).unwrap();
        let said = text(&fuzzer(&[file.to_str().unwrap()]));
        assert!(said.ends_with(": agreed, Trap(Panic)\n"), "{said}");
    }
}

#[test]
fn a_program_that_sleeps_for_weeks_is_no_compiler_that_hangs() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("sleeps.dream");
    std::fs::write(&file, "use std.time.millis\n\nfn main()\n    needs Io\n{\n    Io.sleep(millis(4294967296)) else {}\n}\n").unwrap();
    assert_eq!(text(&fuzzer(&["survive", file.to_str().unwrap()])), format!("{}: does not end\n", file.display()));
}

#[test]
fn a_wrong_assumption_that_nobody_recorded_is_rejected() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/debug/assumed.dream");
    let said = text(&fuzzer(&["survive", file.to_str().unwrap()]));
    assert!(said.contains(": rejected, prove: E# this assumption is not in ``"), "{said}");
}

#[test]
fn a_program_that_needs_c_is_compiled_but_not_run() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("needs_c.dream");
    std::fs::write(&file, "use std.c.{Foreign, Library}\n\nfn main()\n    needs Foreign, Alloc\n{\n    let Ok(_) = try Library.of_program() else { return }\n}\n").unwrap();
    assert_eq!(text(&fuzzer(&["survive", file.to_str().unwrap()])), format!("{}: discarded\n", file.display()));
}

#[test]
fn programs_behave_the_same_everywhere() {
    let mut programs = vec![];
    programs_in(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run"), &mut programs);
    programs.retain(|p| !NEEDS_THE_STACK_OF_A_PROCESS.contains(&p.file_stem().unwrap().to_str().unwrap()));
    programs.retain(|p| p.parent().and_then(Path::file_name).is_none_or(|f| READS_FILES_BESIDE_IT.iter().all(|name| f != *name)));
    let (programs, modules): (Vec<_>, Vec<_>) = programs.into_iter().partition(|p| p.with_extension("expect").exists());
    let stands_beside = |module: &Path, p: &Path| module.parent() == p.parent() && std::fs::read_to_string(p).unwrap().contains(&format!("use {}.", module.file_stem().unwrap().to_str().unwrap()));
    let programs: Vec<_> = programs.into_iter().filter(|p| !modules.iter().any(|m| stands_beside(m, p))).collect();
    let wanted = std::env::var("DREAM_TEST").unwrap_or_default();
    let programs: Vec<_> = programs.into_iter().filter(|p| wanted.split(',').any(|part| p.to_str().unwrap().contains(part))).collect();
    let names: Vec<&str> = programs.iter().map(|p| p.to_str().unwrap()).collect();
    let jobs = std::thread::available_parallelism().map_or(4, |n| n.get());
    let said: String = std::thread::scope(|s| {
        let started: Vec<_> = (0..jobs).map(|k| names.iter().copied().skip(k).step_by(jobs).collect::<Vec<_>>()).map(|mine| s.spawn(move || text(&fuzzer(&mine)))).collect();
        started.into_iter().map(|t| t.join().unwrap()).collect()
    });
    let count = |what: &str| said.lines().filter(|l| l.contains(what)).count();
    let wrong: Vec<&str> = said.lines().filter(|l| l.contains(".dream: failed, ") || l.contains(".dream: rejected, ")).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let skipped: Vec<&str> = said.lines().filter(|l| l.contains("/promises/") && l.contains("not interpreted")).collect();
    assert!(skipped.is_empty(), "{}", skipped.join("\n"));
    assert!(!wanted.is_empty() || count(".dream: agreed, ") * 10 > programs.len() * 9, "only {} of {} programs could be judged\n{said}", count(".dream: agreed, "), programs.len());
}

#[test]
fn a_heap_decides_nothing_by_bytes_that_nobody_wrote() {
    let run = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run");
    let programs: Vec<PathBuf> = ["long_blocks_where_values_with_gaps_lay", "a_text_outgrows_the_blocks_of_its_heap", "pairs_of_variants", "released_buffers"].iter().map(|name| run.join(format!("{name}.dream"))).collect();
    for closes in ["never", "rests", "always"] {
        let done = Command::new(FUZZER).args(&programs).env("DREAM_CLOSES", closes).current_dir(env!("CARGO_TARGET_TMPDIR")).output().unwrap();
        let said = text(&done);
        assert!(said.lines().filter(|l| l.ends_with(": agreed, Exit(0)")).count() == programs.len(), "{closes}: {said}");
    }
}

#[test]
fn valid_programs_print_what_the_reference_expects() {
    let done = fuzzer(&["run", "valid", "160", "1", "4", "1200", "valid", "0"]);
    assert!(done.status.success() && text(&done).contains("160 valid"), "{}", text(&done));
}

#[test]
fn valid_programs_print_the_same_when_ended_memory_is_closed() {
    let words = ["run", "valid", "160", "5000001", "4", "1200", "closed", "0"];
    let done = Command::new(FUZZER).args(words).env("DREAM_CLOSES", "always").current_dir(env!("CARGO_TARGET_TMPDIR")).output().unwrap();
    assert!(done.status.success() && text(&done).contains("160 valid"), "{}", text(&done));
}

#[test]
fn what_a_let_moves_away_is_not_read_by_the_value_of_its_break() {
    let done = fuzzer(&["case", "valid", "115342684275"]);
    assert!(done.status.success(), "{}", text(&done));
}

#[test]
fn valid_programs_print_the_same_on_other_processors() {
    for machine in ["aarch64", "riscv64"] {
        let name = format!("qemu-{machine}");
        let is_at_hand = std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()).any(|folder| folder.join(&name).is_file());
        if !is_at_hand && !Path::new("/proc/sys/fs/binfmt_misc").join(&name).exists() {
            told::skipped(&format!("programs for {machine}"), "there is no emulator for it (the package qemu-user has it)");
            continue;
        }
        let words = ["run", "valid", "40", "1", "4", "1200", machine, "0"];
        let done = Command::new(FUZZER).args(words).env("DREAM_FUZZ_TARGET", format!("{machine}-linux")).env_remove("QEMU_LD_PREFIX").current_dir(env!("CARGO_TARGET_TMPDIR")).output().unwrap();
        assert!(done.status.success() && text(&done).contains("40 valid"), "{machine}: {}", text(&done));
    }
}

#[test]
fn damaged_programs_get_a_clean_error() {
    let done = fuzzer(&["run", "damaged", "1200", "1", "4", "1200", "damaged", "0"]);
    assert!(done.status.success() && text(&done).contains("1200 damaged"), "{}", text(&done));
}
