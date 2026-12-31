mod common;

use common::cases::*;
use common::modes;
use dream_base::par::par_map;
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;

const UNFINISHED: &str = "not part of this compiler yet";

fn needs_cards(ran: &Ran) -> Option<Verdict> {
    let is_refused = cfg!(windows) && ran.stderr.contains("functions for graphics cards are not made for x86_64-windows yet");
    is_refused.then(|| Verdict::Skipped("functions for graphics cards are not made for Windows yet".into()))
}

fn runs_in_every_mode(path: &Path, command: &[&str], wanted: &[&str]) -> Verdict {
    let e = Expectation::parse(&std::fs::read_to_string(path.with_extension("expect")).unwrap());
    let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
    let tag = command.join("-") + "-" + &relative.replace('/', "-");
    if cfg!(windows) && e.needs_unix {
        return Verdict::Skipped("only a Unix has what it uses".into());
    }
    for mode in &modes(wanted) {
        let output = scratch().join(format!("{tag}{mode}"));
        let (set, options): (Vec<&str>, Vec<&str>) = mode.split(' ').partition(|word| word.starts_with("DREAM_"));
        let proven = proven(relative);
        let (cache, program) = proven.as_ref().map_or(("--no-cache", relative), |p| (&p.cache, &p.program));
        let built = compiler_that_is_told(&set, &[command, &options, &[program, cache, "--locked", "-o", output.to_str().unwrap()]].concat());
        drop(proven);
        if built.exit != 0 {
            return Verdict::Failed(format!("{relative} {mode}: does not compile\n{}{}", built.stdout, built.stderr));
        }
        if let Some(why) = lacks(&output) {
            std::fs::remove_file(&output).unwrap();
            return Verdict::Skipped(why);
        }
        let args: Vec<&str> = e.args.iter().map(String::as_str).collect();
        let ran = execute(&output, &args, &e.stdin);
        std::fs::remove_file(&output).unwrap();
        if let Err(message) = compare(&format!("{relative} {mode}"), &ran, &e) {
            return Verdict::Failed(message);
        }
    }
    Verdict::Passed
}

fn is_rejected(path: &Path) -> Verdict {
    let expectation = path.with_extension("expect");
    let expected = std::fs::read_to_string(&expectation).unwrap_or_default();
    let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
    let target = path.parent().and_then(|d| d.file_name()?.to_str()?.strip_prefix("on_")).map(|t| format!("--target={t}"));
    let with = |args: &[&str]| compiler(&[args, target.as_deref().as_slice()].concat());
    let mut ran = with(&["check", relative, "--no-cache", "--locked"]);
    if ran.exit == 0 && expected.starts_with("== error") {
        let output = scratch().join(relative.replace('/', "-"));
        ran = with(&["build", relative, "--no-cache", "-o", output.to_str().unwrap()]);
    }
    if let Some(skipped) = needs_cards(&ran) {
        return skipped;
    }
    if expected.is_empty() && ran.stderr.contains(UNFINISHED) {
        return Verdict::Pending;
    }
    if !expected.starts_with("== ") {
        let status = ran.stderr.lines().any(|l| l.starts_with("error[")) as i32;
        let exact = Expectation { exit: status, stdout: Some(String::new()), ..Default::default() };
        if let Err(message) = compare(relative, &ran, &exact) {
            return Verdict::Failed(message);
        }
        if ran.stderr == expected {
            return Verdict::Passed;
        }
        if std::env::var_os("DREAM_BLESS").is_some() {
            std::fs::write(expectation, &ran.stderr).unwrap();
            return Verdict::Passed;
        }
        return Verdict::Failed(format!("{relative}: the messages differ (`DREAM_BLESS=1` accepts them)\n--- expected\n{expected}\n--- got\n{}", ran.stderr));
    }
    let e = Expectation::parse(&expected);
    let mut lines = ran.stderr.lines();
    let mut got = vec![];
    while let Some(line) = lines.next() {
        if let Some(code) = line.strip_prefix("error[").and_then(|l| l.split(']').next()) {
            let position = lines.next().unwrap_or("").rsplit(':').nth(1).and_then(|l| l.parse().ok()).unwrap_or(0);
            got.push((code.to_owned(), position));
        }
    }
    if ran.exit == 1 && !e.errors.is_empty() && got == e.errors {
        Verdict::Passed
    } else {
        Verdict::Failed(format!("{relative}: expected errors {:?}, got {got:?} and exit status {}\n{}", e.errors, ran.exit, ran.stderr))
    }
}

#[test]
fn ir_programs() {
    summarize("IR programs", &cases("tests/ir", "ir", true), |path| {
        let e = Expectation::parse(&std::fs::read_to_string(path.with_extension("expect")).unwrap());
        if e.stdin.is_empty() && e.args.is_empty() {
            let interpreted = compiler(&["ir", path.to_str().unwrap(), "--interp"]);
            if let Err(message) = compare(&format!("{} --interp", path.display()), &interpreted, &e) {
                return Verdict::Failed(message);
            }
        }
        if cfg!(not(all(target_arch = "x86_64", target_os = "linux"))) {
            return Verdict::Passed;
        }
        runs_in_every_mode(path, &["ir"], &["--fast", "--opt", "--opt --cpu=native"])
    });
}

#[test]
fn every_program_to_run_says_what_it_prints() {
    let has_main = |p: &PathBuf| std::fs::read_to_string(p).unwrap().lines().any(|l| l.starts_with("fn main("));
    let silent: Vec<PathBuf> = ["tests/run", "tests/programs", "tests/guide"].into_iter().flat_map(|d| cases(d, "dream", false)).filter(|p| !p.with_extension("expect").exists() && has_main(p)).collect();
    assert!(silent.is_empty(), "without an .expect these never run: {silent:?}");
}

fn programs_run(what: &str, mode: &str) {
    let all = [cases("tests/run", "dream", true), cases("tests/programs", "dream", true), cases("tests/guide", "dream", true), cases("examples", "dream", true)].concat();
    let all: Vec<PathBuf> = all.into_iter().filter(|p| !p.ends_with("examples/spineless/main.dream")).collect();
    summarize(what, &all, |path| runs_in_every_mode(path, &["build"], &[mode]));
}

#[test]
fn programs() {
    programs_run("programs", "--release");
}

#[cfg(target_os = "macos")]
const NOT_INTERPRETED: [(&str, &str); 4] = [("tests/run/frames_past_the_guard_page.dream", NO_GUARD), ("tests/run/frames_beyond_the_stack.dream", NO_GUARD), ("tests/run/twenty_thousand_tasks_at_once.dream", TOO_MANY_STACKS), ("tests/run/twenty_thousand_tasks_that_keep_a_value.dream", TOO_MANY_STACKS)];
#[cfg(target_os = "macos")]
const TOO_MANY_STACKS: &str = "each of its tasks has a stack, and all of them need more than the 4 GB of the interpreter";
#[cfg(target_os = "macos")]
const NO_GUARD: &str = "its stack ends at a page nobody may use, and the interpreter has no such page";

#[cfg(target_os = "macos")]
fn says_the_same_when_it_is_interpreted(path: &Path) -> Verdict {
    const REFUSED: [&str; 2] = ["which the interpreter does not have", "`--interp` has only one"];
    let e = Expectation::parse(&std::fs::read_to_string(path.with_extension("expect")).unwrap());
    let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
    if let Some((_, why)) = NOT_INTERPRETED.iter().find(|(name, _)| relative == *name) {
        return Verdict::Skipped((*why).into());
    }
    let args: Vec<&str> = ["run", "--interp", relative].into_iter().chain(e.args.iter().map(String::as_str)).collect();
    let ran = execute(Path::new(env!("CARGO_BIN_EXE_dream")), &args, &e.stdin);
    if let Some(line) = ran.stderr.lines().find(|l| REFUSED.iter().any(|r| l.contains(r))) {
        return Verdict::Skipped(line.into());
    }
    compare(&format!("{relative} --interp"), &ran, &e).map_or_else(Verdict::Failed, |()| Verdict::Passed)
}

#[test]
#[cfg(target_os = "macos")]
fn interpreted_programs() {
    summarize("interpreted programs", &cases("tests/run", "dream", true), says_the_same_when_it_is_interpreted);
}

#[test]
fn programs_to_debug() {
    programs_run("programs to debug", "--debug");
}

#[test]
fn programs_for_this_processor() {
    programs_run("programs for this processor", "--release --cpu=native");
}

#[test]
fn small_programs() {
    programs_run("small programs", "--small");
}

fn compiler_that_is_told(set: &[&str], args: &[&str]) -> Ran {
    execute_with(Path::new(env!("CARGO_BIN_EXE_dream")), args, "", |command| {
        command.envs(set.iter().filter_map(|s| s.split_once('=')));
    })
}

#[test]
fn right_programs_that_the_check_of_their_code_once_called_wrong() {
    let all = ["a_law_that_ends_with_an_error", "a_value_made_for_a_call_is_used_until_its_end", "channels_of_a_closure_beside_services", "lists_from_maps_hold_every_entry"];
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("once-called-wrong");
    std::fs::create_dir_all(&folder).unwrap();
    for name in all {
        let ran = compiler_that_is_told(&["DREAM_VERIFY=1"], &["build", "--debug", "--no-cache", &format!("tests/run/{name}.dream"), "-o", folder.join(name).to_str().unwrap()]);
        assert_eq!(ran.exit, 0, "{name}: {}", ran.stderr);
    }
}

const CLOSES: &str = "DREAM_CLOSES=always";
const RESTS: &str = "DREAM_CLOSES=rests";

#[test]
fn programs_whose_memory_is_closed_when_it_ends() {
    programs_run("programs whose memory is closed when it ends", &format!("--release {CLOSES}"));
}

#[test]
fn debug_programs_whose_memory_is_closed_when_it_ends() {
    programs_run("debug programs whose memory is closed when it ends", &format!("--debug {CLOSES}"));
}

const WITH_MUCH_MEMORY: &[&str] = &["a_callback_gives_memory_on_another_thread", "a_closure_in_a_function_with_a_heap_of_its_own_keeps_to_its_allocs", "a_closure_takes_values_on_another_thread", "a_comparison_leaves_at_any_step", "a_function_gives_back_the_large_block_it_was_handed", "a_heap_frees_only_what_is_its_own", "a_heap_gets_back_only_what_it_made", "a_list_with_items_of_a_heap_further_out_leaves_them_there", "a_long_list_of_values_with_padding_grows", "a_map_grows_where_it_lies", "a_text_outgrows_the_blocks_of_its_heap", "a_tree_with_an_order_that_contradicts_itself", "an_iterator_kept_below_another_alloc", "buffers_a_handler_may_read", "closures_with_values_of_an_outer_alloc", "collection_models", "failing_callbacks", "floats_with_few_places", "heap_beside_an_arena", "iterators_of_one_function_below_two_allocs", "laws_at_work", "lists_of_records_that_are_all_zeros", "long_blocks_where_values_with_gaps_lay", "map_models", "memory_that_ends_while_compiling", "no_text_out_of_bytes_that_are_none", "numbers_nearly_in_order", "numbers_out_of_range_in_loops", "pairs_of_variants", "parallel_reduce", "pile_of_threads", "records_in_order_of_several_numbers", "records_nearly_in_order", "released_buffers", "text_is_cut_between_characters", "texts_in_order", "tree_models", "twenty_thousand_tasks_that_keep_a_value", "what_a_call_leaves_in_a_lent_value", "what_a_closure_gets_from_a_heap_further_out_stays_there", "what_a_closure_holds_goes_back_to_the_heap_of_its_turn"];

#[test]
fn programs_with_much_memory_run_in_every_state_of_closing() {
    let all: Vec<PathBuf> = WITH_MUCH_MEMORY.iter().map(|name| repository().join(format!("tests/run/{name}.dream"))).collect();
    let rests = format!("--debug {RESTS}");
    let always = format!("--debug {CLOSES}");
    summarize("programs with much memory", &all, |path| runs_in_every_mode(path, &["build"], &[&always, &rests]));
    let modules: Vec<PathBuf> = ["alloc", "gone", "collections", "btree"].iter().map(|m| repository().join(format!("std/{m}.dream"))).collect();
    for told in [CLOSES, RESTS] {
        summarize(&format!("modules with much memory and {told}"), &modules, |path| tests_pass_in(&modes(&["--debug"]), path, Some(told)));
    }
}

#[test]
fn an_interpreted_heap_asks_nothing_of_what_a_program_left_in_its_blocks() {
    let program = repository().join("tests/run/long_blocks_where_values_with_gaps_lay.dream");
    for closes in ["DREAM_CLOSES=never", CLOSES, RESTS] {
        let ran = compiler_that_is_told(&[closes], &["run", "--interp", program.to_str().unwrap()]);
        assert!(ran.exit == 0 && ran.stdout == "22\n", "{closes}: {}{}", ran.stdout, ran.stderr);
    }
}

fn modules_pass_when_told(mode: &str, told: &'static str) {
    let all: Vec<PathBuf> = ["std", "tests/std", "tests/heaps", "packages", "tests/packages"].into_iter().flat_map(|d| cases(d, "dream", false)).collect();
    summarize(&format!("modules with {mode} and {told}"), &all, |path| tests_pass_in(&modes(&[mode]), path, Some(told)));
}

#[test]
fn modules_whose_ended_memory_stays_open_with_debug() {
    modules_pass_when_told("--debug", if cfg!(target_os = "linux") { "DREAM_CLOSES=never" } else { CLOSES });
}

#[test]
fn modules_whose_ended_memory_is_closed_with_release() {
    modules_pass_when_told("--release", CLOSES);
}

#[cfg(target_os = "linux")]
#[test]
fn no_late_use_of_memory_is_right_by_luck() {
    let text = std::fs::read_to_string(repository().join("tests/promises/late_uses.dream")).unwrap();
    let folder = scratch().join("late-uses");
    std::fs::create_dir_all(&folder).unwrap();
    let program = folder.join("late_uses.dream");
    std::fs::write(&program, &text).unwrap();
    let names: Vec<&str> = text.lines().filter_map(|l| Some(l.trim().strip_prefix('"')?.split_once("\" => ")?.0)).collect();
    assert!(names.len() == 22, "{names:?}");
    let states = [CLOSES, RESTS];
    for (mode, closes) in modes(&["--debug", "--release", "--small"]).into_iter().flat_map(|mode| states.map(|closes| (mode.clone(), closes))) {
        let output = folder.join(format!("late{mode}"));
        let built = compiler_that_is_told(&[closes], &["build", &mode, program.to_str().unwrap(), "--accept-assume", "--no-cache", "--locked", "-o", output.to_str().unwrap()]);
        assert!(built.exit == 0, "{}{}", built.stdout, built.stderr);
        for (name, size) in names.iter().flat_map(|name| ["1", "100", "5000", "100000"].map(|size| (*name, size))) {
            if name.contains(" in an arena") && size.len() > 3 {
                continue;
            }
            let ran = execute(&output, &[name, size], "");
            let (is_right, has_ended) = (ran.stdout == "reads 7\n", ran.exit != 0);
            let is_as_it_should = if name == "nothing" { is_right && !has_ended } else { has_ended || ran.stdout.starts_with("reads ") && !is_right };
            assert!(is_as_it_should, "{name} of {size} words {mode} {closes}: exit status {}\n{}{}", ran.exit, ran.stdout, ran.stderr);
        }
    }
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn programs_hold_what_was_proven_and_never_see_what_died() {
    let promises = |path: &PathBuf| ["requires ", "ensures ", "invariant ", "\nlaw ", "Alloc"].iter().any(|w| std::fs::read_to_string(path).unwrap().contains(w));
    let all = [cases("tests/run", "dream", true), cases("tests/programs", "dream", true), cases("examples", "dream", true)].concat();
    let all: Vec<PathBuf> = all.into_iter().filter(promises).collect();
    summarize("programs with checked facts", &all, |path| runs_in_every_mode(path, &["build"], &["--release --check-facts"]));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
const BEYOND_THE_EMULATOR: [(&str, &str); 3] = [
    ("tests/run/children_that_do_not_start.dream", "its children do not share the memory of the parent"),
    ("std/process.dream", "its children do not share the memory of the parent"),
    ("tests/std/net_of_systems.dream", "its children do not share the memory of the parent"),
];

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
struct Emulated {
    target: &'static str,
    emulator: &'static str,
    cpu: Option<(&'static str, &'static str)>,
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn programs_and_std_run_on(machine: &Emulated) {
    use common::processors::*;
    let Emulated { target, emulator, cpu } = machine;
    if !Path::new("/proc/sys/fs/binfmt_misc").join(emulator).exists() {
        return skipped(&format!("programs for {target}"), "this system runs no programs for it (the package qemu-user-binfmt does)");
    }
    let (ours, theirs) = cpu.unzip();
    let ours = ours.map(|c| format!("--cpu={c}"));
    let target_option = format!("--target={target}");
    let options: Vec<&str> = [target_option.as_str()].into_iter().chain(ours.as_deref()).collect();
    let name = options.join("").replace("--", "-");
    let run_there = |program: &Path, args: &[&str], stdin: &str| execute_with(program, args, stdin, |command| in_the_order_of_one_core(command.envs(theirs.map(|cpu| ("QEMU_CPU", cpu)))));
    if theirs.is_some() {
        let (source, program) = (scratch().join(format!("nothing{name}.dream")), scratch().join(format!("nothing{name}")));
        std::fs::write(&source, "fn main() { }\n").unwrap();
        let built = compiler(&[&["build", "--release", source.to_str().unwrap(), "-o", program.to_str().unwrap()], &options[..]].concat());
        assert!(built.exit == 0, "{}", built.stderr);
        if run_there(&program, &[], "").exit != 0 {
            return skipped(&format!("programs for{name}"), "the emulator has no such processor or does not tell what it can do (version 10 does)");
        }
    }
    let is_known = |path: &PathBuf| !BEYOND_THE_EMULATOR.iter().any(|(name, _)| path.ends_with(name));
    let programs = ["tests/run", "tests/programs", "examples"].into_iter().flat_map(|d| cases(d, "dream", true)).filter(is_known);
    let modules = ["std", "tests/std", "tests/heaps", "packages", "tests/packages"].into_iter().flat_map(|d| cases(d, "dream", false)).filter(is_known);
    let jobs: Vec<PathBuf> = once_per_circle(modules.collect(), 1).into_iter().chain(programs).collect();
    summarize(&format!("programs for{name}"), &jobs, |path| {
        let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
        let expected = std::fs::read_to_string(path.with_extension("expect")).map(|text| Expectation::parse(&text));
        let modes: &[&str] = if expected.is_ok() && cpu.is_none() { &["--debug", "--release"] } else { &["--release"] };
        for mode in modes {
            let output = scratch().join(format!("{}{mode}-for{name}", relative.replace('/', "-")));
            let _ = std::fs::remove_file(&output);
            let command: &[&str] = if expected.is_ok() { &["build", "--no-cache", "--locked"] } else { &["test", "--no-run", "--locked"] };
            let built = compiler(&[command, &options[..], &[mode, relative, "-o", output.to_str().unwrap()]].concat());
            if built.exit != 0 {
                return Verdict::Failed(format!("{relative} {mode}: exit status {}\n{}", built.exit, built.stderr));
            }
            if !output.exists() {
                return Verdict::Passed;
            }
            if let Some(why) = lacks(&output) {
                std::fs::remove_file(&output).unwrap();
                return Verdict::Skipped(why);
            }
            let judge = |processor: &str, run: &dyn Fn(&[&str], &str) -> Ran| {
                let what = format!("{relative} {mode} on {processor}");
                match &expected {
                    Ok(e) => compare(&what, &run(&e.args.iter().map(String::as_str).collect::<Vec<_>>(), &e.stdin), e),
                    Err(_) => {
                        let names = tests_that_can_run(path);
                        let ran = run(&names.iter().map(String::as_str).collect::<Vec<_>>(), "");
                        if ran.exit == 0 { Ok(()) } else { Err(format!("{what}: exit status {}\n{}{}", ran.exit, ran.stdout, ran.stderr)) }
                    }
                }
            };
            let result = if *target == "aarch64-linux" { on_every_processor(&output, judge) } else { judge(emulator, &|args, stdin| run_there(&output, args, stdin)) };
            let _ = std::fs::remove_file(&output);
            if let Err(why) = result {
                return Verdict::Failed(why);
            }
        }
        Verdict::Passed
    });
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn programs_and_std_run_on_arm_linux() {
    programs_and_std_run_on(&Emulated { target: "aarch64-linux", emulator: "qemu-aarch64", cpu: None });
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn programs_and_std_run_on_riscv_linux() {
    programs_and_std_run_on(&Emulated { target: "riscv64-linux", emulator: "qemu-riscv64", cpu: None });
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn programs_and_std_run_on_riscv_linux_with_vectors() {
    programs_and_std_run_on(&Emulated { target: "riscv64-linux", emulator: "qemu-riscv64", cpu: Some(("rva23", "rva23s64")) });
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn an_optional_instruction_nobody_asked_for_is_noticed() {
    use common::processors::*;
    if !Path::new("/proc/sys/fs/binfmt_misc/qemu-aarch64").exists() {
        return skipped("optional instructions of ARM", "this system runs no programs for ARM (the package qemu-user-binfmt does)");
    }
    let source = include_str!("data/optional_on_arm.dream");
    for (question, is_asked) in [("has_carryless()", true), ("x > 0", false)] {
        let (file, output) = (scratch().join(format!("optional-{is_asked}.dream")), scratch().join(format!("optional-{is_asked}")));
        std::fs::write(&file, source.replace("is_there(x)", question)).unwrap();
        let built = compiler(&["build", "--release", "--no-cache", "--accept-assume", "--target=aarch64-linux", file.to_str().unwrap(), "-o", output.to_str().unwrap()]);
        assert!(built.exit == 0, "{}", built.stderr);
        let judge = |processor: &str, run: &dyn Fn(&[&str], &str) -> Ran| if run(&[], "").stdout == "5\n" { Ok(()) } else { Err(format!("wrong on {processor}")) };
        let read = reached_without_a_question(&output);
        let ran = on_a_processor_with_nothing(&output, &judge);
        assert_eq!(read.is_ok(), is_asked, "{read:?}");
        assert_eq!(ran.is_ok(), is_asked, "{ran:?}");
        assert!(is_asked || read.unwrap_err().contains("a carry-less product") && ran.unwrap_err().contains("a carry-less product"));
        assert_eq!(on_every_processor(&output, judge).is_ok(), is_asked);
    }
}

fn is_beside_a_link_kept_as_text(path: &Path) -> bool {
    static OF_FOLDERS: Mutex<std::collections::BTreeMap<PathBuf, bool>> = Mutex::new(std::collections::BTreeMap::new());
    let is_link = |p: &Path| p.extension().is_some_and(|e| e == "dream") && std::fs::read_to_string(p).is_ok_and(|t| t.starts_with("../") && t.lines().count() == 1);
    let folder = path.parent().unwrap();
    *OF_FOLDERS.lock().unwrap().entry(folder.to_owned()).or_insert_with(|| folder.read_dir().unwrap().any(|e| is_link(&e.unwrap().path())))
}

const CHECKED_TOGETHER: usize = 100;
const CHECKS_AT_ONCE: usize = 8;
const ENOUGH_TO_STOP: usize = 8;

fn settings_of(path: &Path) -> [String; 2] {
    let owner = path.ancestors().skip(1).take_while(|d| *d != repository()).find(|d| d.join("dream.toml").exists());
    ["dream.toml", "dream.lock"].map(|name| owner.and_then(|d| std::fs::read_to_string(d.join(name)).ok()).unwrap_or_default())
}

struct Together {
    place: PathBuf,
    programs: BTreeMap<String, PathBuf>,
}

impl Together {
    fn new(place: PathBuf, [settings, lock]: &[String; 2], programs: &[PathBuf]) -> Together {
        let _ = std::fs::remove_dir_all(&place);
        std::fs::create_dir_all(&place).unwrap();
        std::fs::write(place.join("dream.toml"), format!("[workspace]\nmembers = [\"programs\"]\n\n{settings}")).unwrap();
        if !lock.is_empty() {
            std::fs::write(place.join("dream.lock"), lock).unwrap();
        }
        let name = |p: &Path| p.strip_prefix(repository()).unwrap().with_extension("").to_str().unwrap().replace(['/', '\\'], "~");
        let together = Together { place, programs: programs.iter().map(|p| (name(p), p.clone())).collect() };
        for (name, path) in &together.programs {
            let mut text = std::fs::read_to_string(path).unwrap();
            if !text.lines().any(|l| l.trim_start_matches("pub ").starts_with("fn main(")) {
                text.push_str("\nfn main() {}\n");
            }
            let within = path.parent().unwrap();
            let is_named = |p: &Path| text.lines().any(|l| l.trim_start_matches("pub ").strip_prefix("use ").is_some_and(|l| l.split(['.', ' ']).next() == p.file_stem().unwrap().to_str()));
            let beside: Vec<PathBuf> = std::fs::read_dir(within).unwrap().map(|e| e.unwrap().path()).filter(|p| p != path && p.extension().is_some_and(|e| e == "dream")).collect();
            let modules = if path.ends_with("main.dream") { cases(within.to_str().unwrap(), "dream", false) } else if beside.iter().any(|p| is_named(p)) { beside } else { vec![] };
            for module in modules {
                let copy = together.folder(name).join(module.strip_prefix(within).unwrap());
                std::fs::create_dir_all(copy.parent().unwrap()).unwrap();
                std::fs::copy(module, copy).unwrap();
            }
            std::fs::create_dir_all(together.folder(name)).unwrap();
            std::fs::write(together.folder(name).join("main.dream"), text).unwrap();
        }
        together
    }

    fn folder(&self, name: &str) -> PathBuf {
        self.place.join("programs").join(name)
    }

    fn check(&self, flags: &[&str]) -> Ran {
        compiler(&[&["check", "--release", "--no-cache", "--locked", "--accept-assume", self.place.to_str().unwrap()], flags].concat())
    }

    fn named_in_errors(&self) -> Option<Vec<String>> {
        let plain = self.check(&[]);
        let mut proven = if plain.exit == 0 { self.check(&["--check-proofs"]) } else { Ran { stderr: String::new(), ..plain } };
        proven.stderr = without_what_was_searched(&self.place, proven.stderr);
        if proven.exit == 0 {
            return (proven.stderr != plain.stderr).then(Vec::new);
        }
        let errors = plain.stderr + &proven.stderr;
        let of_errors = errors.split("\n\n").filter(|told| told.trim_start().starts_with("error"));
        let places = of_errors.flat_map(str::lines).filter(|l| l.contains("--> ")).flat_map(|l| l.split(['/', '\\']));
        Some(places.filter(|n| self.programs.contains_key(*n)).map(str::to_owned).collect())
    }
}

fn say(what: &str) {
    std::io::stderr().write_all(format!("\n{what}\n").as_bytes()).unwrap();
}

static SEARCHED: Mutex<Vec<String>> = Mutex::new(vec![]);

fn without_what_was_searched(place: &Path, said: String) -> String {
    let (told, others): (Vec<&str>, Vec<&str>) = said.split_inclusive('\n').partition(|l| l.starts_with("note: ") && l.contains("were searched for: "));
    SEARCHED.lock().unwrap().extend(told.iter().map(|l| format!("{}: {l}", place.strip_prefix(repository()).unwrap_or(place).display())));
    others.concat()
}

fn proofs_hold_alone(path: &Path) -> Verdict {
    let checked = |flags: &[&str]| compiler(&[&["check", "--release", "--no-cache", "--locked", path.to_str().unwrap()], flags].concat());
    let (plain, proven) = std::thread::scope(|s| {
        let plain = s.spawn(|| checked(&[]));
        let mut proven = checked(&["--check-proofs"]);
        proven.stderr = without_what_was_searched(path, proven.stderr);
        (plain.join().unwrap(), proven)
    });
    let compiles_here = cfg!(all(target_os = "linux", target_arch = "x86_64")) && ["bench", "examples"].iter().any(|d| path.starts_with(repository().join(d)));
    if compiles_here && plain.exit != 0 {
        return Verdict::Failed(format!("{} is refused, by a check with --check-proofs and one without:\n{}", path.display(), plain.stderr));
    }
    if plain.exit == proven.exit && plain.stderr == proven.stderr {
        return Verdict::Passed;
    }
    Verdict::Failed(format!("{} with --check-proofs:\n{}instead of:\n{}", path.display(), proven.stderr, plain.stderr))
}

fn whose_proofs_do_not_hold_together(place: &Path, settings: &[String; 2], programs: &[PathBuf], failures: &Mutex<Vec<String>>) -> Vec<PathBuf> {
    if failures.lock().unwrap().len() >= ENOUGH_TO_STOP {
        return vec![];
    }
    let mut together = Together::new(place.into(), settings, programs);
    let mut aside = vec![];
    while !together.programs.is_empty()
        && let Some(wrong) = together.named_in_errors()
    {
        if wrong.is_empty() {
            let left: Vec<PathBuf> = together.programs.into_values().collect();
            if let [one] = &left[..] {
                match proofs_hold_alone(one) {
                    Verdict::Failed(why) => failures.lock().unwrap().push(why),
                    _ => aside.push(one.clone()),
                }
                return aside;
            }
            aside.extend(left.chunks(left.len().div_ceil(2)).flat_map(|half| whose_proofs_do_not_hold_together(place, settings, half, failures)));
            return aside;
        }
        for name in wrong {
            let _ = std::fs::remove_dir_all(together.folder(&name));
            aside.extend(together.programs.remove(&name));
        }
    }
    aside
}

#[test]
fn every_proof_holds_before_an_independent_checker() {
    let how = if std::env::var_os("DREAM_SEARCH_PROOFS").is_some() { "SEARCHES for every proof anew, as for each release" } else { "follows dream.proofs and searches for what has no record; DREAM_SEARCH_PROOFS=1 searches for every proof anew and is for each release" };
    say(&format!("every_proof_holds {how}"));
    let all = ["tests", "examples", "bench"].into_iter().flat_map(|d| cases(d, "dream", false)).filter(|p| is_wanted(p.to_str().unwrap()));
    let all = all.filter(|p| ["tests/prove", "tests/fail"].iter().all(|d| !p.starts_with(repository().join(d))) && !belongs_to_a_program(p) && !(cfg!(windows) && is_beside_a_link_kept_as_text(p)));
    let is_a_project = |p: &PathBuf| p.ends_with("main.dream") && ["dream.toml", "dream.proofs"].iter().any(|name| p.with_file_name(name).exists());
    let (mut projects, others): (Vec<PathBuf>, Vec<PathBuf>) = all.partition(is_a_project);
    let mut groups: BTreeMap<[String; 2], Vec<PathBuf>> = BTreeMap::new();
    for path in others {
        groups.entry(settings_of(&path)).or_default().push(path);
    }
    let groups: Vec<_> = groups.iter().flat_map(|(settings, paths)| paths.chunks(CHECKED_TOGETHER).map(move |c| (settings, c))).collect();
    projects.sort_by_key(|p| !p.with_file_name("dream.proofs").exists());
    let failures = Mutex::new(vec![]);
    projects.extend(Some(repository().join("std")).filter(|_| std::env::var_os("DREAM_TEST").is_none()));
    let aside = few_at_once(CHECKS_AT_ONCE, projects.len() + groups.len(), |i| {
        if let Some(project) = projects.get(i) {
            if let Verdict::Failed(why) = proofs_hold_alone(project) {
                failures.lock().unwrap().push(why);
            }
            return vec![];
        }
        let (place, group) = (scratch().join(format!("proofs-{}-{i}", std::process::id())), groups[i - projects.len()]);
        let aside = whose_proofs_do_not_hold_together(&place, group.0, group.1, &failures);
        let _ = std::fs::remove_dir_all(&place);
        aside
    });
    let (mut aside, failures) = (aside.concat(), failures.into_inner().unwrap());
    assert!(failures.is_empty(), "{} programs failed, the others were not all looked at\n\n{}", failures.len(), failures.join("\n\n"));
    println!("{} projects, {} programs checked together in {} groups, {} alone", projects.len(), groups.iter().map(|g| g.1.len()).sum::<usize>() - aside.len(), groups.len(), aside.len());
    aside.sort();
    summarize_few_at_once(CHECKS_AT_ONCE / 2, "programs checked alone", &aside, proofs_hold_alone);
    let mut searched = std::mem::take(&mut *SEARCHED.lock().unwrap());
    searched.sort();
    say(&format!("records of proofs that did not fit or were missing: told of by {} checks\n{}", searched.len(), searched.concat()));
}

fn std_together(mode: &str, all: usize) -> Option<Vec<String>> {
    let output = scratch().join(format!("std{mode}-together"));
    let ran = compiler(&["test", "std", mode, "--locked", "--no-cache", "-o", output.to_str().unwrap()]);
    let _ = std::fs::remove_file(&output);
    let count = |what: &str| ran.stderr.lines().last()?.split(", ").find_map(|part| part.strip_suffix(what)?.parse::<usize>().ok());
    let told = count(" passed").zip(count(" failed")).is_some_and(|(passed, failed)| passed + failed == all);
    told.then(|| ran.stderr.lines().filter_map(|l| l.strip_prefix("FAILED ").map(str::to_owned)).collect())
}

fn modules_that_fail_together(mode: &str) -> (Vec<PathBuf>, Vec<String>) {
    let modules = cases("std", "dream", false);
    let texts: Vec<String> = modules.iter().map(|m| std::fs::read_to_string(m).unwrap()).collect();
    let all: usize = texts.iter().map(|t| t.lines().filter(|l| l.starts_with("test \"")).count()).sum();
    let Some(failed) = std_together(mode, all) else { return (modules, vec![]) };
    let again = if failed.is_empty() { vec![] } else { std_together(mode, all).unwrap_or_default() };
    let is_there = |text: &str| failed.iter().any(|name| text.contains(&format!("\ntest \"{name}\"")));
    let modules = modules.into_iter().zip(texts).filter(|(_, text)| is_there(text)).map(|(m, _)| m).collect();
    (modules, failed.into_iter().filter(|name| again.contains(name)).map(|name| format!("{name} {mode}")).collect())
}

const FEW_WORLDS_IN_DEBUG: [&str; 3] = ["tests/packages/actors.dream", "tests/packages/actors_on_simulated_cores.dream", "examples/embers/games.dream"];

fn tests_pass(path: &Path) -> Verdict {
    tests_pass_in(&modes(&["--debug", "--release"]), path, None)
}
fn tests_pass_in(modes: &[String], path: &Path, told: Option<&str>) -> Verdict {
    let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
    let release_tries_all = modes.iter().any(|m| m == "--release") && FEW_WORLDS_IN_DEBUG.iter().any(|p| path.ends_with(p));
    let names = tests_that_can_run(path);
    for mode in modes {
        let output = scratch().join(format!("{}{mode}-tests{}", relative.replace('/', "-"), told.map_or("", |_| "-other-way")));
        let proven = proven(relative);
        let cache = proven.iter().map(|p| p.cache.as_str());
        let program = proven.as_ref().map_or(relative, |p| &p.program);
        let fewer = (release_tries_all && mode == "--debug").then_some("--seeds=50");
        let ran = compiler_that_is_told(told.as_slice(), &["test", program, mode, "--locked", "-o", output.to_str().unwrap()].into_iter().chain(cache).chain(fewer).chain(names.iter().map(String::as_str)).collect::<Vec<_>>());
        drop(proven);
        let _ = std::fs::remove_file(&output);
        if let Some(skipped) = needs_cards(&ran) {
            return skipped;
        }
        if ran.exit != 0 {
            return Verdict::Failed(format!("{} {relative} {mode}: exit status {}\n{}{}", told.unwrap_or_default(), ran.exit, ran.stdout, ran.stderr));
        }
    }
    Verdict::Passed
}

#[test]
fn std_modules() {
    let ledger = repository().join("std/dream.assume");
    let recorded = std::fs::read_to_string(&ledger).unwrap();
    let modes = modes(&["--debug", "--release"]);
    let (alone, fail_twice): (Vec<_>, Vec<_>) = par_map(modes.len(), 1, |i| modules_that_fail_together(&modes[i])).into_iter().unzip();
    let (alone, fail_twice) = (alone.concat(), fail_twice.concat());
    let modules = ["tests/std", "tests/heaps", "packages", "tests/packages"].map(|d| cases(d, "dream", false)).concat();
    let mut all = [alone, once_per_circle(modules, 1)].concat();
    all.sort();
    all.dedup();
    summarize("modules of std", &all, tests_pass);
    assert_eq!(recorded, std::fs::read_to_string(&ledger).unwrap(), "running the tests of std changed its ledger");
    assert!(fail_twice.is_empty(), "these fail each time all modules of std are tested together, though their modules pass alone: {fail_twice:?}");
}

#[test]
fn std_is_built_for_freebsd() {
    let modules = ["tests/std", "packages", "tests/packages"].map(|d| cases(d, "dream", false)).concat();
    let all = [vec![repository().join("std")], once_per_circle(modules, 1)].concat();
    summarize("modules of std for FreeBSD", &all, |path| {
        let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
        let output = scratch().join(format!("{}-freebsd", relative.replace('/', "-")));
        let built = compiler(&["test", "--no-run", "--debug", "--target=x86_64-freebsd", relative, "-o", output.to_str().unwrap()]);
        let _ = std::fs::remove_file(&output);
        if built.exit == 0 { Verdict::Passed } else { Verdict::Failed(format!("{relative}: {}", built.stderr)) }
    });
}

const LEFT_WITH_ANYTHING_IN_THEM: &str = "ptr_set(int_to_ptr<u8>(at), 0xa5, bytes)";
const TAKEN_AWAY: &str = "forbid(at, bytes)";

const ASKED_BACK: &str = "linux(10, at, bytes, 3, 0, 0, 0)";
const NOT_ASKED_BACK: &str = "0isize";

fn std_that_takes_runs_away(name: &str, how: &str) -> PathBuf {
    let copy = scratch().join(name).join("std");
    let _ = std::fs::remove_dir_all(&copy);
    std::fs::create_dir_all(&copy).unwrap();
    for file in std::fs::read_dir(repository().join("std")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.is_file()) {
        std::fs::copy(&file, copy.join(file.file_name().unwrap())).unwrap();
    }
    let allocator = std::fs::read_to_string(copy.join("alloc.dream")).unwrap();
    let changed = allocator.replace("sys.leave_pages(", "sys.take_away(").replace("sys.use_left_pages(", "sys.ask_back(").replace("sys.leaves_for_good()", "true");
    assert!(changed.contains("sys.take_away(") && changed.contains("sys.ask_back(") && changed.matches("true").count() > allocator.matches("true").count());
    std::fs::write(copy.join("alloc.dream"), changed).unwrap();
    let more = format!("\npub fn take_away(at: usize, bytes: usize) {{\n    let (at, bytes) = whole_pages(at, bytes)\n    if bytes != 0 {{ forbid(at, bytes) }}\n}}\npub fn ask_back(from: usize, count: usize) -> bool {{\n    let at = from & ~4095\n    let bytes = (from + count + 4095 & ~4095) - at\n    {how} >= 0 && bytes != 0\n}}\n");
    let system = std::fs::read_to_string(copy.join("sys.dream")).unwrap();
    std::fs::write(copy.join("sys.dream"), system + &more).unwrap();
    copy
}

fn std_that_leaves_pages(name: &str, how: &str) -> PathBuf {
    let copy = scratch().join(name).join("std");
    let _ = std::fs::remove_dir_all(&copy);
    std::fs::create_dir_all(&copy).unwrap();
    for file in std::fs::read_dir(repository().join("std")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.is_file()) {
        let place = copy.join(file.file_name().unwrap());
        if file.extension().is_none_or(|e| e != "dream") {
            std::fs::copy(&file, place).unwrap();
            continue;
        }
        let text = std::fs::read_to_string(&file).unwrap().replace("sys.forget_pages(", "sys.pages_left(");
        let more = if file.ends_with("sys.dream") { format!("\npub fn pages_left(at: usize, bytes: usize) {{\n    let (at, bytes) = whole_pages(at, bytes)\n    if bytes != 0 {{ {how} }}\n}}\n") } else { String::new() };
        std::fs::write(place, text + &more).unwrap();
    }
    copy
}

#[test]
fn what_std_leaves_to_the_system_is_neither_missed_nor_out_of_reach() {
    let callers = |call: &str| -> Vec<String> {
        let files = cases("std", "dream", false).into_iter().filter(|f| std::fs::read_to_string(f).unwrap().contains(call));
        files.map(|f| f.file_name().unwrap().to_str().unwrap().to_owned()).collect()
    };
    assert_eq!((callers("windows.forget_pages("), callers("sys.leave_pages(")), (vec!["sys.dream".to_owned()], vec!["alloc.dream".to_owned(), "thread.dream".to_owned()]), "only the stack of a thread that has ended and the free runs of a SharedHeap are taken away from Windows for good");
    assert_eq!(callers("sys.use_left_pages("), vec!["alloc.dream".to_owned()]);
    if !cfg!(target_os = "linux") {
        return skipped("pages that are left to the system", "only Linux takes them away");
    }
    let runs = [("left-debug", LEFT_WITH_ANYTHING_IN_THEM, "--debug", ""), ("left-release", LEFT_WITH_ANYTHING_IN_THEM, "--release", ""), ("taken", TAKEN_AWAY, "--release", "map.dream"), ("asked-back", ASKED_BACK, "--release", "alloc.dream"), ("not-asked-back", NOT_ASKED_BACK, "--release", "alloc.dream")];
    let ends = par_map(runs.len(), 1, |i| {
        let (name, how, mode, part) = runs[i];
        let std = if name.ends_with("asked-back") { std_that_takes_runs_away(name, how) } else { std_that_leaves_pages(name, how) };
        compiler(&["test", std.join(part).to_str().unwrap(), mode, "--no-cache", "-o", std.with_extension("tests").to_str().unwrap()])
    });
    for ((name, ..), end) in runs.iter().zip(&ends).take(2) {
        assert!(end.exit == 0, "{name}\n{}{}", end.stdout, end.stderr);
    }
    assert!(ends[2].exit != 0 && ends[2].stderr.contains("fatal: signal"), "pages that are out of reach are used again, and nobody sees it\n{}", ends[2].stderr);
    assert!(ends[3].exit == 0, "the free runs of a SharedHeap are out of reach on Windows until they are asked back, and something uses them before\n{}{}", ends[3].stdout, ends[3].stderr);
    assert!(ends[4].exit != 0 && ends[4].stderr.contains("fatal: signal"), "runs that nobody asks back are used, and nobody sees it\n{}", ends[4].stderr);
}

#[test]
fn what_std_rests_on_is_recorded() {
    let copy = scratch().join("recorded/std");
    let _ = std::fs::remove_dir_all(&copy);
    std::fs::create_dir_all(&copy).unwrap();
    for file in std::fs::read_dir(repository().join("std")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.is_file()) {
        std::fs::copy(&file, copy.join(file.file_name().unwrap())).unwrap();
    }
    let recorded = || std::fs::read_to_string(copy.join("dream.assume")).unwrap();
    let before = recorded();
    for part in ["net.dream", "vec.dream", ""] {
        let checked = compiler(&["check", "--release", "--check-proofs", copy.join(part).to_str().unwrap()]);
        assert!(checked.exit == 0, "std/{part}\n{}", checked.stderr);
        assert!(recorded() == before, "`dream check --release --check-proofs std/{part}` changed std/dream.assume");
    }
}

#[test]
fn example_tests() {
    let has_tests = |path: &PathBuf| std::fs::read_to_string(path).unwrap().lines().any(|l| l.starts_with("test \""));
    let is_run_by_its_program = |path: &PathBuf| belongs_to_a_program(path) && path.ancestors().skip(1).map(|d| d.join("main.dream")).any(|main| main.exists() && has_tests(&main));
    let modules: Vec<PathBuf> = cases("examples", "dream", false).into_iter().filter(has_tests).filter(|p| !is_run_by_its_program(p)).collect();
    summarize("examples with tests", &once_per_circle(modules, 1), tests_pass);
}

#[test]
fn rejected_programs() {
    summarize("rejected programs", &cases("tests/fail", "dream", false), is_rejected);
}

const PARTS_WITHOUT_A_PREPARED_STD: usize = 4;
const HAS_PROOFS_FOR_MINUTES: &str = "examples/spineless";
const OTHER_WAYS: [&str; 3] = ["--check-facts", "--release", "--small"];

fn is_told_alike_by(relative: &str, path: &Path, as_usual: &Ran, set: &[&str], how: &[&str]) -> Result<(), String> {
    let mut other = compiler_that_is_told(set, &[how, &["--no-cache", "--locked", "-j1", relative]].concat());
    other.stderr = without_what_was_searched(path, other.stderr);
    if (as_usual.exit, &as_usual.stdout, &as_usual.stderr) == (other.exit, &other.stdout, &other.stderr) {
        return Ok(());
    }
    Err(format!("{relative} by {how:?} {set:?}, exit {}:\n{}{}instead of exit {}:\n{}{}", other.exit, other.stdout, other.stderr, as_usual.exit, as_usual.stdout, as_usual.stderr))
}

fn is_told_alike_without_a_prepared_std(part: usize) {
    let all = ["tests", "examples", "packages"].into_iter().flat_map(|d| cases(d, "dream", false)).filter(|p| !belongs_to_a_program(p) && !(cfg!(windows) && is_beside_a_link_kept_as_text(p)));
    let all: Vec<(usize, PathBuf)> = all.enumerate().skip(part).step_by(PARTS_WITHOUT_A_PREPARED_STD).collect();
    let nth: std::collections::HashMap<PathBuf, usize> = all.iter().map(|(i, p)| (p.clone(), *i)).collect();
    let all: Vec<PathBuf> = all.into_iter().map(|p| p.1).collect();
    summarize("programs told of without a prepared std", &all, |path| {
        let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
        let as_usual = compiler(&["check", "--no-cache", "--locked", "-j1", relative]);
        let other = OTHER_WAYS[nth[path] / PARTS_WITHOUT_A_PREPARED_STD % OTHER_WAYS.len()];
        let own_std = format!("DREAM_STD={}", repository().join("std").display());
        let read_anew: (&[&str], &[&str]) = if relative.replace('\\', "/").starts_with(HAS_PROOFS_FOR_MINUTES) { (&[&own_std], &["check"]) } else { (&[], &["check", "--check-proofs"]) };
        let differ = [read_anew, (&[], &["check", other])].into_iter().find_map(|(set, how)| is_told_alike_by(relative, path, &as_usual, set, how).err());
        differ.map_or(Verdict::Passed, Verdict::Failed)
    });
}

const HAS_A_MISTAKE_IN_WHAT_NOTHING_USES: &str = "tests/fail/spec/constant_overflows.dream";

#[test]
fn a_build_refuses_a_program_with_the_words_of_a_check() {
    let all: Vec<PathBuf> = cases("tests/fail", "dream", false).into_iter().filter(|p| !p.ends_with(HAS_A_MISTAKE_IN_WHAT_NOTHING_USES)).collect();
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("refused-by-a-build");
    std::fs::create_dir_all(&folder).unwrap();
    summarize("programs a build refuses", &all, |path| {
        let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
        let as_usual = compiler(&["check", "--no-cache", "--locked", "-j1", relative]);
        if as_usual.exit == 0 {
            return Verdict::Skipped("a check lets it pass".to_string());
        }
        let to = folder.join(relative.replace(['/', '\\'], "."));
        is_told_alike_by(relative, path, &as_usual, &[], &["build", "-o", to.to_str().unwrap()]).map_or_else(Verdict::Failed, |()| Verdict::Passed)
    });
}

#[test]
fn a_first_quarter_is_told_alike_without_a_prepared_std() {
    is_told_alike_without_a_prepared_std(0);
}

#[test]
fn a_second_quarter_is_told_alike_without_a_prepared_std() {
    is_told_alike_without_a_prepared_std(1);
}

#[test]
fn a_third_quarter_is_told_alike_without_a_prepared_std() {
    is_told_alike_without_a_prepared_std(2);
}

#[test]
fn a_last_quarter_is_told_alike_without_a_prepared_std() {
    is_told_alike_without_a_prepared_std(3);
}

#[test]
fn a_close_look_says_nothing_where_a_first_one_is_silent() {
    let all = ["tests/run", "tests/std", "tests/heaps", "tests/stops", "tests/programs", "tests/fail", "bench", "examples"].into_iter().flat_map(|d| cases(d, "dream", false));
    summarize("programs looked at twice", &all.filter(|p| !belongs_to_a_program(p)).collect::<Vec<_>>(), |path| {
        let seen = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--no-cache", "--locked"]).arg(path).env("DREAM_VERIFY", "1").output().unwrap();
        let said = String::from_utf8_lossy(&seen.stderr);
        if said.contains("a first look says") || seen.status.code().is_none_or(|c| c > 1) { Verdict::Failed(format!("{}\n{said}", path.display())) } else { Verdict::Passed }
    });
}

#[test]
fn a_program_that_runs_twice_at_once_has_a_folder_for_each_run() {
    let folders = |run: &dyn Fn(&str)| with_a_folder_of_its_own(&["{folder}/one", "two"], |args| {
        assert!(args[1] == "two" && Path::new(args[0]).parent().unwrap().is_dir());
        run(args[0]);
        args[0].to_owned()
    });
    let mut inner = None;
    let slot = std::cell::RefCell::new(&mut inner);
    let outer = folders(&|_| **slot.borrow_mut() = Some(folders(&|_| ())));
    let inner = inner.unwrap();
    assert!(inner != outer && [&inner, &outer].iter().all(|f| f.ends_with("/one") && !Path::new(f).parent().unwrap().exists()));
    let output = scratch().join("guide-files-many-times");
    let built = compiler(&["build", "--no-cache", "--locked", "tests/guide/files.dream", "-o", output.to_str().unwrap()]);
    assert_eq!(built.exit, 0, "{}", built.stderr);
    let e = Expectation::parse(&std::fs::read_to_string(repository().join("tests/guide/files.expect")).unwrap());
    let args: Vec<&str> = e.args.iter().map(String::as_str).collect();
    let wrong: Vec<String> = few_at_once(16, 200, |_| compare("files of the guide", &execute(&output, &args, &e.stdin), &e)).into_iter().filter_map(Result::err).collect();
    std::fs::remove_file(&output).unwrap();
    assert!(wrong.is_empty(), "{} of 200 runs: {}", wrong.len(), wrong[0]);
}

#[test]
fn expansions() {
    summarize("expansions", &cases("tests/expand", "dream", true), |path| {
        let e = Expectation::parse(&std::fs::read_to_string(path.with_extension("expect")).unwrap());
        let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
        compare(relative, &compiler(&["expand", relative]), &e).map_or_else(Verdict::Failed, |()| Verdict::Passed)
    });
}

fn function_of<'t>(listing: &'t str, kind: &str, name: &str) -> Option<&'t str> {
    let (starts, end) = match kind {
        "ir" => (vec![format!("\nfunc @{name}("), format!("\nfunc @\"{name}\"(")], "\n}"),
        _ => (vec![format!("<{name}>:\n")], "\n\n"),
    };
    let from = starts.iter().find_map(|s| listing.find(s.as_str()).map(|at| at + s.len()))?;
    let rest = &listing[from..];
    Some(&rest[..rest.find(end).unwrap_or(rest.len())])
}

fn warm_loops(ir: &str) -> String {
    let blocks: Vec<&str> = ir.split("\nb").skip(1).collect();
    let number = |t: &str| t.split(|c: char| !c.is_ascii_digit()).next().and_then(|n| n.parse::<usize>().ok());
    let mut inside = vec![false; blocks.len()];
    for (at, block) in blocks.iter().enumerate() {
        let last = block.trim_end().lines().last().unwrap();
        for target in last.split(" b").skip(1).filter_map(number).filter(|t| *t <= at) {
            inside[target..=at].fill(true);
        }
    }
    let warm = |b: &str| !b.lines().next().unwrap().ends_with("cold:");
    blocks.iter().zip(inside).filter(|(b, inside)| *inside && warm(b)).map(|(b, _)| *b).collect()
}

fn section_names(program: &[u8]) -> String {
    let word = |at: usize, n: usize| program[at..at + n].iter().rev().fold(0usize, |v, b| v << 8 | *b as usize);
    let (table, size, count, names) = (word(40, 8), word(58, 2), word(60, 2), word(62, 2));
    let names = word(table + names * size + 24, 8);
    let name = |k: usize| {
        let from = names + word(table + k * size, 4);
        String::from_utf8_lossy(program[from..].split(|b| *b == 0).next().unwrap()).into_owned()
    };
    (0..count).map(|k| name(k) + "\n").collect()
}

fn as_gnu_writes_it(line: &str) -> String {
    if let Some((jump, target)) = line.split_once(" 0x").filter(|(op, _)| op.rsplit(' ').next().is_some_and(|op| op.starts_with('j') || op == "call")) {
        return format!("{jump} {target}");
    }
    let Some((before, place)) = line.split_once('[') else { return line.into() };
    let Some((place, after)) = place.split_once(']') else { return line.into() };
    let before = before.strip_suffix("ds:").unwrap_or(before);
    let terms = place.replace(" + ", "+").replace(" - ", "-");
    let scaled = |term: &str| match term.split_once('*') {
        Some((scale, index)) if scale.starts_with(|c: char| c.is_ascii_digit()) => format!("{index}*{scale}"),
        _ => term.into(),
    };
    format!("{before}[{}]{after}", terms.split('+').map(scaled).collect::<Vec<_>>().join("+"))
}

fn listed(asm: &str) -> String {
    let lines = asm.lines().map(|l| as_gnu_writes_it(&l.split_whitespace().collect::<Vec<_>>().join(" ").to_lowercase()));
    lines.collect::<Vec<_>>().join("\n")
}

fn emits(path: &Path) -> Verdict {
    let expected = std::fs::read_to_string(path.with_extension("expect")).unwrap();
    let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
    let mut wrong = vec![];
    let mut built: Option<(&str, String, String)> = None;
    for section in expected.strip_prefix("== ").expect("a header").split("\n== ") {
        let (head, body) = section.split_once('\n').unwrap_or((section, ""));
        let mut words = head.split(' ');
        let (mode, kind, name) = (words.next().unwrap(), words.next().unwrap(), words.next().unwrap_or(""));
        if built.as_ref().is_none_or(|b| b.0 != mode) {
            let output = scratch().join(format!("{}-{mode}", relative.replace('/', "-")));
            let ran = compiler(&["build", relative, &format!("--{mode}"), "--target=x86_64-linux", "--no-cache", "--emit=ir,asm", "-o", output.to_str().unwrap()]);
            if ran.exit != 0 {
                return Verdict::Failed(format!("{relative} {mode}: does not compile\n{}", ran.stderr));
            }
            let sections = section_names(&std::fs::read(&output).unwrap());
            std::fs::remove_file(&output).unwrap();
            built = Some((mode, ran.stdout, sections));
        }
        let (_, listing, sections) = built.as_ref().unwrap();
        let warm;
        let plain;
        let text = match kind {
            "asm" => {
                plain = listed(function_of(listing, kind, name).unwrap_or("")).replace(", ", ",");
                plain.as_str()
            }
            "sections" => sections.as_str(),
            "loops" => {
                warm = warm_loops(function_of(listing, "ir", name).unwrap_or(""));
                warm.as_str()
            }
            _ => function_of(listing, kind, name).unwrap_or(""),
        };
        if text.is_empty() {
            wrong.push(format!("{head}: nothing found"));
        }
        for line in body.lines() {
            let (verb, what) = line.split_once(' ').expect("a verb and its text");
            let holds = match verb {
                "has" => text.contains(what),
                "lacks" => !text.contains(what),
                "same" => function_of(listing, kind, what) == Some(text),
                "count" => {
                    let (n, what) = what.split_once(' ').expect("a number and its text");
                    text.matches(what).count() == n.parse::<usize>().unwrap()
                }
                _ => panic!("unknown check `{verb}`"),
            };
            if !holds {
                wrong.push(format!("{head}: `{line}` does not hold\n{text}"));
            }
        }
    }
    if wrong.is_empty() { Verdict::Passed } else { Verdict::Failed(format!("{relative}\n{}", wrong.join("\n"))) }
}

#[test]
#[cfg_attr(windows, ignore = "`--emit=asm` prints through objdump, which Windows does not bring; the code that is looked at is made for Linux")]
fn emitted_code() {
    summarize("checks of emitted code", &cases("tests/emit", "dream", true), emits);
}

const VECTORIZED: &str = "crates/dream/tests/data/vectorized";
const AS_GOOD_AS_BEFORE: f64 = 0.9;

type LoopsOf = BTreeMap<String, (usize, usize)>;

fn loops_of(program: &str) -> Result<LoopsOf, String> {
    let ran = compiler(&["build", "-O", "--emit=loops", "--no-cache", "--locked", "--target=x86_64-linux", "--cpu=x86-64-v3", program]);
    if ran.exit != 0 {
        return Err(format!("{program}: does not compile\n{}", ran.stderr));
    }
    let mut all = LoopsOf::new();
    for line in ran.stdout.lines() {
        let [vectors, _, single, _, gone, _, rest] = line.splitn(7, ' ').collect::<Vec<_>>()[..] else { panic!("{line}") };
        let Some((place, text)) = rest.split_once(": ").filter(|r| r.0 != "?") else { continue };
        let [vectors, single, gone] = [vectors, single, gone].map(|n| n.parse::<usize>().unwrap());
        let of = all.entry(format!("{}: {text}", place.rsplitn(3, ':').last().unwrap())).or_default();
        *of = (of.0 + vectors, of.1 + vectors + single + gone);
    }
    Ok(all)
}

fn whole_programs() -> Vec<String> {
    let mut all = vec![];
    for file in ["tests/emit", "bench", "examples"].iter().flat_map(|d| cases(d, "dream", false)) {
        let relative = file.strip_prefix(repository()).unwrap();
        let is_part = relative.ancestors().skip(1).any(|d| repository().join(d).join("main.dream").is_file()) && !relative.ends_with("main.dream");
        if !is_part && std::fs::read_to_string(&file).unwrap().lines().any(|l| l.starts_with("fn main(")) {
            all.push(relative.to_str().unwrap().replace('\\', "/"));
        }
    }
    all
}

fn note_vectorized_loops() {
    let programs = whole_programs();
    let found = Mutex::new(vec![]);
    par_map(programs.len(), 1, |k| {
        let start = std::time::Instant::now();
        if let Ok(all) = loops_of(&programs[k]) {
            found.lock().unwrap().push((start.elapsed(), &programs[k], all));
        }
    });
    let mut found = found.into_inner().unwrap();
    found.sort_by_key(|f| (f.0.as_millis() / 500, f.1));
    let (mut chosen, mut noted) = (vec![], LoopsOf::new());
    for (_, program, all) in found {
        if all.iter().any(|(l, n)| n.0 > 0 && noted.get(l).is_none_or(|n| n.0 == 0)) {
            chosen.push(program.as_str());
            for (l, n) in all {
                let of = noted.entry(l).or_default();
                *of = (of.0 + n.0, of.1 + n.1);
            }
        }
    }
    chosen.sort();
    let loops: String = noted.iter().filter(|l| l.1.0 > 0).map(|(l, (vectors, all))| format!("{vectors} of {all} {l}\n")).collect();
    std::fs::write(repository().join(VECTORIZED), format!("{}\n\n{loops}", chosen.join("\n"))).unwrap();
}

#[test]
fn loops_that_were_vectorized_still_are() {
    if std::env::var_os("DREAM_RENEW_LOOPS").is_some() {
        return note_vectorized_loops();
    }
    let noted = std::fs::read_to_string(repository().join(VECTORIZED)).unwrap();
    let (programs, loops) = noted.split_once("\n\n").unwrap();
    let programs: Vec<&str> = programs.lines().filter(|p| repository().join(p).is_file()).collect();
    let (now, wrong) = (Mutex::new(LoopsOf::new()), Mutex::new(vec![]));
    par_map(programs.len(), 1, |k| match loops_of(programs[k]) {
        Ok(all) => all.into_iter().for_each(|(l, n)| {
            let mut now = now.lock().unwrap();
            let of = now.entry(l).or_default();
            *of = (of.0 + n.0, of.1 + n.1);
        }),
        Err(why) => wrong.lock().unwrap().push(why),
    });
    let now = now.into_inner().unwrap();
    let mut wrong = wrong.into_inner().unwrap();
    for line in loops.lines() {
        let [vectors, _, all, of] = line.splitn(4, ' ').collect::<Vec<_>>()[..] else { panic!("{line}") };
        let share = |vectors: usize, all: usize| vectors as f64 / all as f64;
        if let Some(n) = now.get(of).filter(|n| share(n.0, n.1) < AS_GOOD_AS_BEFORE * share(vectors.parse().unwrap(), all.parse().unwrap())) {
            wrong.push(format!("{} of {} vectorized, it was {vectors} of {all}: {of}", n.0, n.1));
        }
    }
    assert!(loops.lines().count() > 700, "{VECTORIZED} lost its loops");
    assert!(wrong.is_empty(), "loops that were vectorized are not any more (`dream build -O --cpu=x86-64-v3 --emit=loops` shows them, DREAM_VEC_DEBUG=1 says why). What is meant to change is noted by DREAM_RENEW_LOOPS=1 cargo test --profile fastrel -p dream --test programs loops_that_were\n{}", wrong.join("\n"));
}

#[test]
fn programs_for_macos_have_no_system_calls_by_number() {
    std::fs::create_dir_all(scratch().join("walking")).unwrap();
    std::fs::write(scratch().join("walking/dream.toml"), "[dependencies]\nwalk = \"0.1.0\"\n").unwrap();
    let source = scratch().join("walking/walks.dream");
    std::fs::write(&source, "use walk.Walk\n\nfn main() needs Fs, Out {\n    var states = [0usize; 2]\n    Walk { roots: [\".\"] }.run(mut states, |mut n, f| {}) |mut n, entry| {\n        n += 1\n        Continue\n    }\n    Out.println(\"{states[0]}\")\n}\n").unwrap();
    for (target, calls) in [("aarch64-linux", true), ("aarch64-macos", false)] {
        let ran = compiler(&["build", source.to_str().unwrap(), "--debug", &format!("--target={target}"), "--no-cache", "--emit=ir", "-o", scratch().join("walks").to_str().unwrap()]);
        assert_eq!(ran.exit, 0, "{}", ran.stderr);
        assert_eq!(ran.stdout.contains("= syscall("), calls, "{target}");
    }
}

#[test]
fn an_expect_that_fails_on_a_started_thread_fails_its_test() {
    let relative = "tests/expects/threads.dream";
    let text = std::fs::read_to_string(repository().join(relative)).unwrap();
    let names: Vec<&str> = text.lines().filter_map(|l| l.strip_prefix("test \"")).map(|l| l.split_once('"').unwrap().0).collect();
    assert!(names.len() > 16, "{names:?}");
    par_map(3, 1, |i| {
        let mode = ["--debug", "--release", "--small"][i];
        let ran = compiler(&["test", relative, mode, "--no-cache", "--locked"]);
        let said = format!("{}{}", ran.stdout, ran.stderr);
        let good = names.iter().filter(|n| n.starts_with("good")).count();
        assert!(ran.exit == 1 && said.contains(&format!("{good} passed, {} failed", names.len() - good)), "{mode} {said}");
        for name in names.iter().filter(|n| !n.starts_with("good")) {
            let report = said.split_once(&format!("FAILED {name}\n")).unwrap_or_else(|| panic!("{mode}: {name}\n{said}")).1;
            let report = report.split("FAILED ").next().unwrap();
            assert!(report.contains("threads.dream:") && report.contains(": expected ") && report.contains("left:  "), "{mode}: {name}\n{said}");
        }
    });
}

#[test]
fn no_test_ends_programs_that_it_did_not_start() {
    let asks_for = |text: &str, name: &str| [format!("new(\"{name}\")"), format!("bin/{name}\")"), format!("[\"{name}\""), format!("['{name}'")].iter().any(|way| text.contains(way));
    let mut wrong = vec![];
    for file in cases("crates", "rs", false).into_iter().chain(cases("crates", "py", false)) {
        let place = file.to_str().unwrap().replace('\\', "/");
        if place.ends_with("tests/common/ended.rs") || place.contains("/src/") || place.contains("/target/") {
            continue;
        }
        let text = std::fs::read_to_string(&file).unwrap();
        let calls = "kill,pkill,killall".split(',').any(|name| asks_for(&text, name));
        let has_its_own = text.contains(&["fn ", "kill("].concat()) || "pkill,killall".split(',').any(|name| text.contains(&format!("{name} ")));
        if calls || has_its_own {
            wrong.push(place);
        }
    }
    assert!(wrong.is_empty(), "a number that is read wrongly ends all programs of the user: `Started` in tests/common/ended.rs ends only what the test has started\n{}", wrong.join("\n"));
}

#[test]
fn a_mistake_of_the_compiler_ends_every_script_that_starts_it() {
    let scripts: Vec<(PathBuf, String)> = ["crates", "bench", "tests"].iter().flat_map(|d| cases(d, "py", false)).map(|f| (f.clone(), std::fs::read_to_string(f).unwrap())).collect();
    let words = |line: &str| line.split(|c: char| !c.is_alphanumeric() && c != '_').map(str::to_owned).collect::<Vec<_>>();
    let imported = |of: usize| -> Vec<usize> {
        let (file, text) = &scripts[of];
        let names = text.lines().filter(|l| l.starts_with("import ") || l.starts_with("from ")).flat_map(|l| words(l.split(" import ").next().unwrap())).collect::<Vec<_>>();
        let with_name = |n: &String| {
            let all = || (0..scripts.len()).filter(|k| *k != of && scripts[*k].0.file_stem().unwrap().to_str() == Some(n));
            all().find(|k| scripts[*k].0.parent() == file.parent()).or_else(|| all().next())
        };
        names.iter().filter_map(with_name).collect()
    };
    let starts_the_compiler = |text: &str| {
        let is_named = ["dream\"", "dream'", "dream)", "DREAM", "options.dream", "o.dream"].iter().any(|n| text.contains(n));
        is_named && ["subprocess", "Popen", "posix_spawn"].iter().any(|n| text.contains(n)) && ["build", "run", "check", "test"].iter().any(|n| text.contains(&format!("\"{n}\"")) || text.contains(&format!("'{n}'")))
    };
    let mut wrong = vec![];
    for k in (0..scripts.len()).filter(|k| starts_the_compiler(&scripts[*k].1)) {
        let mut all = vec![k];
        let mut at = 0;
        while at < all.len() {
            let more = imported(all[at]);
            more.into_iter().for_each(|m| if !all.contains(&m) { all.push(m) });
            at += 1;
        }
        if !all.iter().any(|k| scripts[*k].1.contains("DREAM_VERIFY")) {
            wrong.push(scripts[k].0.display().to_string());
        }
    }
    assert!(scripts.len() > 100, "the scripts were not found");
    assert!(wrong.is_empty(), "without DREAM_VERIFY the compiler builds slower code after a mistake of its own and only warns: `1` where programs are tested, `0` where they are measured\n{}", wrong.join("\n"));
}

#[test]
fn every_word_of_the_block_of_a_thread_has_one_use() {
    let mut names: std::collections::BTreeMap<usize, std::collections::BTreeSet<String>> = Default::default();
    for file in cases("std", "dream", false) {
        for line in std::fs::read_to_string(file).unwrap().lines() {
            let Some((name, number)) = line.split_once("const ").and_then(|l| l.1.split_once("_WORD: usize = ")) else { continue };
            if let Ok(number) = number.parse() {
                names.entry(number).or_default().insert(name.into());
            }
        }
    }
    assert!(names.len() > 20, "the words of the block were not found");
    let shared: Vec<_> = names.iter().filter(|(number, uses)| uses.len() > 1 && **number < dream_ir::THREAD_BLOCK_WORDS).collect();
    assert!(shared.is_empty(), "two uses of one word of the block of a thread\n{shared:?}");
    use dream_ir::*;
    for (name, number) in [("WRITE", WRITE_WORD), ("END", END_WORD), ("OTHER", OTHER_WORD), ("MIDDLE", MIDDLE_WORD), ("CURRENT", CURRENT_WORD), ("SCRATCH_START", SCRATCH_START_WORD)] {
        assert!(names.get(&(number as usize)).is_some_and(|n| n.contains(name)), "the compiler and std have different numbers for {name}_WORD");
    }
}

#[test]
fn nothing_of_std_lends_a_text_to_a_thread() {
    let only_for_tests = ["std/shared.dream exercise"];
    let starts = |l: &str| ["outside(", "threads("].iter().any(|call| l.match_indices(call).any(|(at, _)| !l[..at].ends_with(|c: char| c.is_alphanumeric() || c == '_') && !l[..at].ends_with("fn ")));
    let mut found: Vec<String> = vec![];
    for file in cases("std", "dream", false).iter().filter(|f| !f.ends_with("std/thread.dream")) {
        let mut inside = String::new();
        for line in std::fs::read_to_string(file).unwrap().lines() {
            if line.starts_with("test ") {
                inside.clear();
            } else if let Some((_, name)) = line.split_once("fn ").filter(|_| !line.trim_start().starts_with(['"', '|'])) {
                inside = name.split(['(', '<']).next().unwrap().into();
            }
            if !inside.is_empty() && starts(line) {
                found.push(format!("{} {inside}", file.strip_prefix(repository()).unwrap().to_str().unwrap().replace('\\', "/")));
            }
        }
    }
    found.dedup();
    assert_eq!(found, only_for_tests, "the compiler takes std for code that never lends a text of its caller to a thread (`may_lend` in crates/lower/src/turns.rs): this function does");
}

#[test]
fn what_std_asks_of_linux_has_a_side_for_macos() {
    let only_on_linux = ["linux", "answer_broken_pipes", "say_file_at", "say_library_of_maps", "end_over_cut_file", "is_closed", "remapped", "change_blocked", "thread_of_c_hands_on", "watch_folder", "unwatch_folder", "end_by_signal_after", "stop_waiting_for_end", "new_count", "describe_held", "own_files", "put_at", "join_group", "run_first", "take_screen", "close_in_program", "close_in_program_from", "be_child", "part", "mtu_of"];
    let text = std::fs::read_to_string(repository().join("std/sys.dream")).unwrap();
    let starts = |l: &str| l.starts_with("fn ") || l.starts_with("pub fn ");
    let mut functions: Vec<(&str, String)> = vec![];
    for line in text.lines() {
        if starts(line) {
            functions.push((line.split("fn ").nth(1).unwrap().split(['(', '<']).next().unwrap(), String::new()));
        }
        if let Some((_, body)) = functions.last_mut() {
            *body += line;
        }
    }
    let calls_linux = |body: &str| ["linux(", "syscall("].iter().any(|call| body.contains(call));
    let one_sided: Vec<&str> = functions.iter().filter(|(_, body)| calls_linux(body) && !["on_macos()", "on_bsd()"].iter().any(|side| body.contains(side))).map(|(name, _)| *name).collect();
    assert_eq!(one_sided, only_on_linux, "a function of std/sys.dream that calls Linux by number answers \"no such call\" on macOS: give it a side for macOS, or name it here when only the Linux side of others calls it");
}

#[test]
fn expansions_of_one_line() {
    let all = [cases("tests/expand", "dream", true), cases("tests/run/design", "dream", true)].concat();
    let expands = |l: &str| l.starts_with("@derive(") || !l.starts_with("macro ") && l.contains("! {");
    let using: Vec<PathBuf> = all.into_iter().filter(|p| std::fs::read_to_string(p).unwrap().lines().any(expands)).collect();
    assert!(using.len() >= 4);
    summarize("expansions of one line", &using, |path| {
        let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
        let whole = compiler(&["expand", relative]);
        for (at, _) in std::fs::read_to_string(path).unwrap().lines().enumerate().filter(|(_, l)| expands(l)) {
            let one = compiler(&["expand", &format!("{relative}:{}", at + 1)]);
            if one.exit != 0 || one.stdout.is_empty() || !whole.stdout.contains(&one.stdout) {
                return Verdict::Failed(format!("{relative}:{}: not a part of the whole expansion\n{}{}", at + 1, one.stdout, one.stderr));
            }
        }
        Verdict::Passed
    });
}

#[cfg(unix)]
#[test]
fn many_are_served_with_few_handles_on_every_count_of_cores() {
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/served_by_few_handles.dream");
    let program = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("served_by_few_handles");
    let made = std::process::Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "-O", source, "-o"]).arg(&program).output().unwrap();
    assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
    for handles in ["16", "24", "40"] {
        for cores in ["1", "2", "4", "8"] {
            let done = std::process::Command::new("sh").args(["-c", "ulimit -n $0; exec \"$@\"", handles]).arg(&program).arg(cores).output().unwrap();
            let said = String::from_utf8_lossy(&done.stdout);
            assert_eq!((said.trim(), done.status.code()), ("100 of 100 served", Some(0)), "{handles} handles, {cores} cores\n{}", String::from_utf8_lossy(&done.stderr));
        }
    }
}

#[cfg(target_os = "linux")]
fn ran_after(limit: &str, name: &str, words: &[&str]) -> String {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}{}", words.concat()));
    let (source, program) = (folder.join(format!("{name}.dream")), folder.join("program"));
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/data/{name}.dream")), &source).unwrap();
    let made = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "-O", "--accept-assume"]).arg(source).arg("-o").arg(&program).output().unwrap();
    assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
    let done = Command::new("sh").args(["-c", &format!("{limit} && exec \"$0\" \"$@\"")]).arg(&program).args(words).output().unwrap();
    assert!(done.status.success(), "{name} {limit} {words:?}\n{}", String::from_utf8_lossy(&done.stderr));
    String::from_utf8(done.stdout).unwrap()
}

#[cfg(target_os = "linux")]
#[test]
fn a_wait_without_a_queue_of_events_is_an_error_and_the_next_one_is_right() {
    for words in ["loop", "cores"] {
        assert_eq!(ran_after("ulimit -n 24", "waits_without_a_queue", &[words]), "4950\ntoo many open files\n4950\nread\n", "{words}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_program_that_gets_no_thread_does_its_work_with_those_it_has() {
    const ONE_THREAD: &str = "{ ulimit -u 1 2>/dev/null || ulimit -p 1; }";
    assert_eq!(ran_after(ONE_THREAD, "works_with_few_threads", &[]), "200 tasks, 499500\n");
    for words in ["loop", "cores"] {
        assert_eq!(ran_after(ONE_THREAD, "calls_c_without_a_helper", &[words]), "100\n", "{words}");
    }
}

#[test]
fn what_goes_too_deep_beside_the_first_stack_is_told_what_ran_out() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("goes-too-deep");
    std::fs::create_dir_all(&folder).unwrap();
    let source = folder.join("goes_too_deep_in_a_task.dream");
    std::fs::copy(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/goes_too_deep_in_a_task.dream"), &source).unwrap();
    let program = folder.join(format!("goes_too_deep{}", std::env::consts::EXE_SUFFIX));
    let made = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "-O", "--accept-assume"]).arg(&source).arg("-o").arg(&program).output().unwrap();
    assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
    let (stack, texts) = ("panic: stack overflow", "panic: out of memory: a text is longer than the room for texts");
    for (what, tasks, wanted) in [("deep", &["0", "16", "39"][..], stack), ("wide", &["0", "16", "39"], texts), ("deep_alone", &["0"], stack), ("deep_beside", &["0"], stack)] {
        for task in tasks {
            let ran = Command::new(&program).args([what, task]).output().unwrap();
            let said = String::from_utf8_lossy(&ran.stderr);
            assert!(!ran.status.success() && said.starts_with(wanted), "{what} {task}: {} {said}", ran.status);
        }
    }
}

fn without_sequences(said: &str) -> String {
    let mut parts = said.split('\x1b');
    let mut plain = parts.next().unwrap().to_string();
    for part in parts {
        let end = if part.starts_with(']') { part.find('\x07') } else { part.char_indices().skip(1).find(|(_, c)| ('@'..='~').contains(c)).map(|(i, _)| i) };
        plain += end.map_or(part, |end| &part[end + 1..]);
    }
    plain
}

fn waits_for_a_silent_end(name: &str) -> PathBuf {
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/waits_for_a_silent_end.dream");
    let program = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
    let made = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "-O", source, "-o"]).arg(&program).output().unwrap();
    assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
    program
}

#[test]
fn a_task_that_waits_for_a_silent_end_stops_when_its_time_is_over() {
    let program = waits_for_a_silent_end("waits_for_a_silent_end");
    std::thread::scope(|s| {
        for wait in ["small", "large", "line", "file", "child", "fed"].into_iter().take(if cfg!(windows) { 3 } else { 6 }) {
            let program = &program;
            s.spawn(move || {
                for words in [&[wait, "cores"][..], &[wait, "loop"], &[wait, "cores", "screen"], &[wait, "loop", "screen"]] {
                    let mut run = std::process::Command::new(program).args(words).stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn().unwrap();
                    let silent = run.stdin.take();
                    let done = patient::output(run);
                    drop(silent);
                    let said = String::from_utf8_lossy(&done.stdout);
                    assert_eq!((without_sequences(&said).trim(), done.status.code()), ("over", Some(0)), "{words:?}\n{}", String::from_utf8_lossy(&done.stderr));
                }
            });
        }
    });
}

#[test]
#[cfg(windows)]
fn a_task_stops_waiting_for_a_pipe_that_was_opened_to_answer_later() {
    use std::os::windows::fs::OpenOptionsExt;
    use std::os::windows::io::{FromRawHandle, RawHandle};
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn CreateNamedPipeW(name: *const u16, way: u32, kind: u32, most: u32, out: u32, into: u32, wait: u32, security: *const u8) -> RawHandle;
    }
    const TO_WRITE: u32 = 2;
    const ANSWERS_LATER: u32 = 0x4000_0000;
    let program = waits_for_a_silent_end("waits_for_a_later_answer");
    let pipe = |name: &str| {
        let name = format!(r"\\.\pipe\dream-later-{}-{name}", std::process::id());
        let wide: Vec<u16> = name.encode_utf16().chain([0]).collect();
        let ours = unsafe { CreateNamedPipeW(wide.as_ptr(), TO_WRITE, 0, 1, 65536, 65536, 0, std::ptr::null()) };
        assert_ne!(ours as isize, -1, "{}", std::io::Error::last_os_error());
        (unsafe { std::fs::File::from_raw_handle(ours) }, std::fs::File::options().read(true).custom_flags(ANSWERS_LATER).open(name).unwrap())
    };
    for words in ["small", "large", "line"].into_iter().flat_map(|wait| [[wait, "cores"], [wait, "loop"]]) {
        let (silent, theirs) = pipe(&words.concat());
        let mut run = Command::new(&program).args(words).stdin(theirs).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        let began = std::time::Instant::now();
        while run.try_wait().unwrap().is_none() {
            if began.elapsed().as_secs() > 20 {
                run.kill().unwrap();
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        let done = patient::output(run);
        drop(silent);
        assert_eq!((String::from_utf8_lossy(&done.stdout).trim(), done.status.code()), ("over", Some(0)), "{words:?}\n{}", String::from_utf8_lossy(&done.stderr));
    }
    let lines = numbered_lines();
    for (way, tasks) in [("pieces", "loop"), ("pieces", "cores")] {
        let (mut ours, theirs) = pipe(way);
        let run = Command::new(&program).args([way, tasks]).stdin(theirs).stdout(Stdio::piped()).spawn().unwrap();
        let seen = std::thread::scope(|s| {
            s.spawn(|| {
                for piece in lines.join("\n").as_bytes().chunks(7919) {
                    ours.write_all(piece).unwrap();
                    std::thread::sleep(std::time::Duration::from_millis(3));
                }
                drop(ours);
            });
            patient::output(run)
        });
        let seen: Vec<String> = String::from_utf8(seen.stdout).unwrap().lines().map(String::from).collect();
        assert!(seen == lines, "{way} {tasks}: {} of {} lines", seen.len(), lines.len());
    }
}

#[test]
fn many_reads_of_silent_ends_are_given_up_at_once() {
    let program = waits_for_a_silent_end("many_silent_ends");
    for tasks in ["loop", "cores"] {
        let mut run = Command::new(&program).args(["children", tasks]).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        let began = std::time::Instant::now();
        while run.try_wait().unwrap().is_none() {
            if began.elapsed().as_secs() > 600 {
                run.kill().unwrap();
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        let done = patient::output(run);
        assert_eq!((String::from_utf8_lossy(&done.stdout).trim(), done.status.code()), ("12 cut off, in time", Some(0)), "{tasks}\n{}", String::from_utf8_lossy(&done.stderr));
    }
}

fn numbered_lines() -> Vec<String> {
    (0..400).map(|i| format!("{i} {}", "y".repeat(i * 7919 % if i % 50 == 0 { 90_000 } else { 60 }))).collect()
}

#[test]
#[cfg(not(windows))]
fn a_task_that_writes_to_a_full_end_stops_when_its_time_is_over_and_no_text_is_lost() {
    let program = waits_for_a_silent_end("writes_to_a_full_end");
    for wait in ["out", "shared", "err"] {
        let mut run = Command::new(&program).args([wait, "cores"]).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        let mut said: Box<dyn Read + Send> = if wait == "err" { Box::new(run.stdout.take().unwrap()) } else { Box::new(run.stderr.take().unwrap()) };
        let (tell, told) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let mut word = [0; 5];
            let _ = said.read_exact(&mut word);
            let _ = tell.send(word);
        });
        let word = told.recv_timeout(std::time::Duration::from_secs(600));
        if word.is_err() { let _ = run.kill(); }
        assert_eq!(word.as_ref().map(|w| &w[..]), Ok(&b"over\n"[..]), "{wait}");
        let done = patient::output(run);
        let text = [done.stdout, done.stderr].concat();
        assert!(text.len() == 300_000 && text.iter().all(|b| *b == b'x'), "{wait}: {}", text.len());
        assert_eq!(done.status.code(), Some(0), "{wait}");
    }
}

#[test]
fn a_read_that_was_ended_or_met_another_loses_no_byte() {
    let program = waits_for_a_silent_end("reads_in_pieces");
    let lines = numbered_lines();
    let text = lines.join("\n");
    std::thread::scope(|s| {
        for (way, tasks) in [("pieces", "loop"), ("pieces", "cores"), ("two", "loop")] {
            let (program, lines, text) = (&program, &lines, &text);
            s.spawn(move || {
                let mut run = Command::new(program).args([way, tasks]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
                let mut input = run.stdin.take().unwrap();
                s.spawn(move || {
                    let mut at = 0;
                    for n in (0..).map(|i: usize| 1 + i * i * 7919 % 9000) {
                        let end = text.len().min(at + n);
                        while at < end {
                            let written = input.write(&text.as_bytes()[at..end]).unwrap();
                            assert!(written > 0, "{way} {tasks}: whoever writes is told that nothing of it was taken");
                            at += written;
                        }
                        if end == text.len() {
                            break;
                        }
                        std::thread::sleep(std::time::Duration::from_millis(3));
                    }
                });
                let done = patient::output(run);
                let mut seen: Vec<String> = String::from_utf8(done.stdout).unwrap().lines().map(String::from).collect();
                if way == "two" {
                    seen.sort_by_key(|l| l.split(' ').next().unwrap().parse::<usize>().unwrap());
                }
                assert!(seen == *lines && done.status.success(), "{way} {tasks}: {} of {} lines", seen.len(), lines.len());
            });
        }
    });
}

#[test]
fn a_writer_whose_reader_ends_its_reads_goes_on() {
    let program = waits_for_a_silent_end("writes_for_one_who_ends_its_reads");
    for _ in 0..if cfg!(windows) { 5 } else { 1 } {
        let (from, into) = std::io::pipe().unwrap();
        let writer = Command::new(&program).args(["writes", "loop"]).stdout(into).stderr(Stdio::piped()).spawn().unwrap();
        let done = Command::new(&program).args(["pieces", "loop"]).stdin(from).output().unwrap();
        let written = patient::output(writer);
        let (told, written) = (String::from_utf8_lossy(&written.stderr), written.status);
        let seen = String::from_utf8(done.stdout).unwrap();
        assert!(seen.lines().eq(numbered_lines().iter()) && done.status.success() && written.success(), "{} lines, {} {written}\n{told}", seen.lines().count(), done.status);
    }
}
