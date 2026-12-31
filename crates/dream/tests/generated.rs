mod common;
#[path = "common/generator.rs"]
mod generator;
#[cfg(target_os = "linux")]
#[path = "common/skipped.rs"]
mod skipped;

use common::modes;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const SHARE_OF_PLACES: usize = 160;
const PARTS_OF_THE_WAYS_IN: usize = 64;

fn number(name: &str, otherwise: usize) -> usize {
    std::env::var(name).map_or(otherwise, |v| v.parse().unwrap())
}

fn run(mut command: Command, what: &str) -> Output {
    let out = command.output().unwrap();
    let closes = command.get_envs().find(|(name, _)| *name == "DREAM_CLOSES").and_then(|(_, value)| value?.to_str()).map(|how| format!("DREAM_CLOSES={how}\n")).unwrap_or_default();
    assert!(out.status.success(), "{what}\n{closes}{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    generator::has_looked_at_something(&command, &out);
    out
}

fn python() -> Command {
    let mut python = generator::generator();
    if cfg!(target_os = "linux") && std::env::var_os("DREAM_CLOSES").is_none() {
        python.env("DREAM_CLOSES", if seed_of_this_commit() / PARTS_OF_THE_WAYS_IN % 2 == 0 { "always" } else { "never" });
    }
    python
}

#[test]
fn a_generator_that_looks_at_no_program_is_red_and_no_word_from_outside_makes_it() {
    let folder = std::env::temp_dir().join(format!("dream-nothing-{}", std::process::id()));
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/what_closures_give.py"));
    python.env("DREAM", env!("CARGO_BIN_EXE_dream")).env("DREAM_FUZZ_KEEP", &folder).env("CASES_WITH", "no case has this");
    let said = python.output().unwrap();
    assert!(said.status.success(), "{}", String::from_utf8_lossy(&said.stderr));
    let told = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| generator::has_looked_at_something(&python, &said))).unwrap_err();
    assert!(told.downcast_ref::<String>().is_some_and(|t| t.contains("looked at NO PROGRAM")));
    for name in ["CASES_WITH", "CASES_WITHOUT", "KINDS", "PART", "PROGRAMS"] {
        assert!(generator::choices().contains(name), "{name}");
    }
    _ = std::fs::remove_dir_all(folder);
}

fn made(lines: usize, seed: usize) -> PathBuf {
    let folder = std::env::temp_dir().join(format!("dream-packages-{}-{seed}", std::process::id()));
    let maker = concat!(env!("CARGO_MANIFEST_DIR"), "/../../bench/compile/packages.py");
    let mut python = python();
    python.env_remove("DREAM_LOOKED_AT");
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
    checked(name, programs, None, None);
}

fn checked(name: &str, programs: usize, below: Option<&str>, closes: Option<&str>) {
    let folder = std::env::temp_dir().join(format!("dream-{name}-{}-{}", below.or(closes).unwrap_or("alone"), std::process::id()));
    let mut python = python();
    let tools = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz"));
    if let Some(below) = below {
        python.arg(tools.join(below)).arg(if cfg!(windows) { "python" } else { "python3" });
    }
    python.arg(tools.join(name).with_extension("py"));
    python.arg(number("DREAM_FUZZ_FROM", 1).to_string()).arg(number("DREAM_FUZZ", programs).to_string());
    python.env("DREAM", env!("CARGO_BIN_EXE_dream")).env("DREAM_FUZZ_KEEP", &folder);
    python.envs(closes.map(|how| ("DREAM_CLOSES", how)));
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

#[cfg(target_os = "linux")]
#[test]
fn an_alloc_gets_back_only_what_it_made_and_what_is_kept_is_named() {
    model("whose_is_it", 24);
}

#[cfg(target_os = "linux")]
#[test]
fn what_is_handed_on_is_given_back_in_the_interpreter_as_in_a_program() {
    model("moved_in", 36);
}

#[test]
fn every_kind_of_value_does_in_generic_and_in_written_out_code_what_its_model_does() {
    model("kinds", 60);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn generic_functions_give_back_what_is_of_a_type_that_the_caller_chooses() {
    model("open_parts", 60);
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
    checked("refilled", 4, None, Some("always"));
}

#[cfg(target_os = "linux")]
fn with_a_book_of_blocks(args: &[&str]) -> Output {
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/own_blocks.py")).arg(env!("CARGO_BIN_EXE_dream")).args(args);
    python.output().unwrap()
}

#[cfg(target_os = "linux")]
#[test]
fn a_block_that_is_given_to_the_wrong_owner_is_found_at_every_size() {
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/promises/wrong_blocks.dream")).unwrap();
    let folder = std::env::temp_dir().join(format!("dream-wrong-blocks-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let program = folder.join("wrong_blocks.dream");
    std::fs::write(&program, &text).unwrap();
    let wrong = text.lines().filter_map(|l| Some(l.trim().strip_prefix('"')?.split_once("\" => ")?.0.to_string())).collect::<Vec<_>>();
    assert!(wrong.len() == 18 && wrong[0] == "right", "{wrong:?}");
    for mode in modes(&["--debug", "--release"]) {
        let built = folder.join(format!("wrong{mode}"));
        let done = with_a_book_of_blocks(&["build", &mode, "--accept-assume", "--no-cache", program.to_str().unwrap(), "-o", built.to_str().unwrap()]);
        assert!(done.status.success(), "{}{}", String::from_utf8_lossy(&done.stdout), String::from_utf8_lossy(&done.stderr));
        for owner in ["heap", "shared"] {
            for how in wrong.iter().filter(|how| mode != "--debug" || *how != "heap on threads") {
                for size in ["8", "700", "40000", "3000000"] {
                    let ran = Command::new(&built).args([owner, how, size]).output().unwrap();
                    let said = format!("{}{}", String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
                    let is_told = if how == "right" { ran.status.success() && said == "right\n" } else { !ran.status.success() && (said.contains("own blocks: ") || mode == "--debug" && said.contains("panic: freeing ")) };
                    assert!(is_told, "{owner} {how} {size} {mode}: {said}");
                }
            }
        }
    }
    std::fs::remove_dir_all(folder).unwrap();
}

#[cfg(target_os = "linux")]
#[test]
fn every_block_goes_back_to_its_own_heap() {
    let folder = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/heaps"));
    let mut files: Vec<PathBuf> = std::fs::read_dir(folder).unwrap().map(|f| f.unwrap().path()).filter(|f| f.extension().is_some_and(|e| e == "dream")).collect();
    assert!(files.len() > 90);
    files.push(folder.join("../../packages/walk/src/walk.dream"));
    let runs: Vec<(&PathBuf, String)> = files.iter().flat_map(|f| modes(&["--debug", "--release"]).into_iter().map(move |m| (f, m))).collect();
    let wrong = dream_base::par::par_map(runs.len(), 1, |i| {
        let ran = with_a_book_of_blocks(&["test", &runs[i].1, "--no-cache", runs[i].0.to_str().unwrap()]);
        (!ran.status.success()).then(|| format!("{:?}\n{}{}", runs[i], String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr)))
    });
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    checked("ignored", 4, Some("own_blocks.py"), None);
    checked("refilled", 4, Some("own_blocks.py"), None);
}

fn seed_of_this_commit() -> usize {
    let done = Command::new("git").args(["-C", env!("CARGO_MANIFEST_DIR"), "rev-parse", "--short=8", "HEAD"]).output();
    let commit = done.ok().filter(|done| done.status.success()).and_then(|done| usize::from_str_radix(String::from_utf8(done.stdout).ok()?.trim().get(..7)?, 16).ok());
    number("DREAM_FUZZ_FROM", commit.unwrap_or(1))
}

fn agrees(name: &str, seed: usize, words: &[usize]) {
    let folder = std::env::temp_dir().join(format!("dream-{name}-{}", std::process::id()));
    let mut python = python();
    python.arg(Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz")).join(name).with_extension("py")).args(words.iter().map(usize::to_string));
    python.env("DREAM", env!("CARGO_BIN_EXE_dream")).env("DREAM_FUZZ_KEEP", &folder);
    let noise = if seed % 2 == 1 { "1" } else { "" };
    python.env("DREAM_NOISE", noise);
    let done = run(python, &format!("a program differs from its model: {name}.py {words:?}, again with DREAM_FUZZ_FROM={seed} DREAM_NOISE={noise}"));
    let said = String::from_utf8(done.stdout).unwrap();
    let counts = said.lines().next().unwrap_or_default().replace(['{', '}', '(', ')', '\'', ':', ',', ';'], " ");
    let words: Vec<&str> = counts.split_whitespace().collect();
    let beside = |at: usize| [at.checked_sub(1), Some(at + 1)].into_iter().flatten().find_map(|i| words.get(i)?.parse::<usize>().ok());
    let agreed = words.iter().position(|w| ["agreed", "right"].contains(w)).and_then(beside).unwrap_or(0);
    let refused = words.iter().position(|w| *w == "refused").and_then(beside).unwrap_or(0);
    assert!(agreed > 0 && agreed * 3 > refused, "{name}.py, seed {seed}: too few programs ran: {said}");
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn a_variable_that_two_closures_use_is_one_variable() {
    let seed = seed_of_this_commit();
    agrees("used_twice", seed, &[seed, number("DREAM_FUZZ", 120)]);
}

#[cfg(target_os = "linux")]
#[test]
fn heaps_that_lie_in_frames_give_what_heaps_with_pages_of_their_own_give() {
    let seed = seed_of_this_commit();
    agrees("heaps_in_frames", seed, &[seed, number("DREAM_FUZZ", 24)]);
}

#[test]
fn loops_of_few_turns_give_the_same_with_and_without_optimizations() {
    let seed = seed_of_this_commit();
    agrees("few_turns", seed, &[seed, number("DREAM_FUZZ", 200)]);
}

#[cfg(target_os = "linux")]
#[test]
fn loops_over_parts_of_lists_read_nothing_outside_of_them() {
    let seed = seed_of_this_commit();
    agrees("parts_of_lists", seed, &[seed, number("DREAM_FUZZ", 24)]);
}

#[cfg(target_os = "linux")]
#[test]
fn sums_and_stores_behind_conditions_give_the_same_on_every_processor() {
    let seed = seed_of_this_commit();
    agrees("behind_conditions", seed, &[seed, number("DREAM_FUZZ", 24)]);
}

#[cfg(target_os = "linux")]
#[test]
fn values_of_every_shape_arrive_whichever_way_they_are_handed_over() {
    let seed = seed_of_this_commit();
    agrees("handed_over", seed, &[seed, number("DREAM_FUZZ", 40)]);
}

#[cfg(target_os = "linux")]
#[test]
fn bytes_that_no_field_names_arrive_whichever_way_they_are_handed_over() {
    let seed = seed_of_this_commit();
    agrees("moved_whole", seed, &[seed, number("DREAM_FUZZ", 40)]);
}

#[cfg(target_os = "linux")]
#[test]
fn words_put_together_and_taken_apart_keep_every_bit() {
    let seed = seed_of_this_commit();
    agrees("joined_words", seed, &[seed, number("DREAM_FUZZ", 24)]);
}

#[test]
fn what_runs_while_compiling_gives_the_same_in_the_program() {
    let seed = seed_of_this_commit();
    agrees("while_compiling", seed, &[seed, number("DREAM_FUZZ", 40)]);
}

#[test]
fn closures_that_are_kept_in_one_place_change_the_same_variable() {
    let seed = seed_of_this_commit();
    agrees("in_one_place", seed, &[seed % SHARE_OF_PLACES, SHARE_OF_PLACES]);
}

#[test]
fn a_whole_and_its_part_in_one_call_are_one_variable() {
    let seed = seed_of_this_commit();
    agrees("whole_and_part", seed, &[]);
}

#[cfg(target_os = "linux")]
#[test]
fn no_block_is_read_or_given_back_after_it_was_given_back() {
    let seed = seed_of_this_commit();
    let programs = number("DREAM_FUZZ", 400);
    let folder = std::env::temp_dir().join(format!("dream-given-back-{}", std::process::id()));
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/given_back.py")).arg(env!("CARGO_BIN_EXE_dream")).args(["1000000", &seed.to_string()]);
    python.env("DREAM_FUZZ_KEEP", &folder).env("PROGRAMS", programs.to_string()).env("CHAINS", "0.25");
    let done = run(python, &format!("a program uses what it gave back, again with DREAM_FUZZ_FROM={seed}"));
    let said = String::from_utf8(done.stdout).unwrap();
    let right = said.split_once("'right': ").and_then(|(_, n)| n.split([',', '}']).next()?.parse::<usize>().ok()).unwrap_or(0);
    assert!(right * 2 > programs, "seed {seed}: too few of {programs} programs ran: {said}");
    std::fs::remove_dir_all(folder).unwrap();
}

#[cfg(target_os = "linux")]
fn stays_until_done(script: &str, programs: usize) {
    let seed = seed_of_this_commit();
    let programs = number("DREAM_FUZZ", programs);
    let folder = std::env::temp_dir().join(format!("dream-{script}-{}", std::process::id()));
    let mut python = python();
    python.arg(format!("{}/../dreamfuzz/{script}.py", env!("CARGO_MANIFEST_DIR"))).arg(env!("CARGO_BIN_EXE_dream")).args(["1000000", &seed.to_string()]);
    python.env("DREAM_FUZZ_KEEP", &folder).env("PROGRAMS", programs.to_string()).env("KEPT_SHARE", "0.4");
    let done = run(python, &format!("a thread or a task uses what was given back, again with DREAM_FUZZ_FROM={seed}"));
    let said = String::from_utf8(done.stdout).unwrap();
    let right = said.split([',', ':']).find_map(|part| part.trim().strip_suffix(" right")?.parse::<usize>().ok()).unwrap_or(0);
    assert!(right * 4 > programs * 3, "seed {seed}: too few of {programs} programs ran: {said}");
    std::fs::remove_dir_all(folder).unwrap();
}

#[cfg(target_os = "linux")]
fn part_of_a_table(script: &str, parts: usize) {
    let seed = seed_of_this_commit();
    let part = std::env::var("DREAM_FUZZ_PART").unwrap_or_else(|_| format!("{}/{parts}", seed % parts));
    let folder = std::env::temp_dir().join(format!("dream-{script}-{}", std::process::id()));
    let mut python = python();
    python.arg(format!("{}/../dreamfuzz/{script}.py", env!("CARGO_MANIFEST_DIR")));
    python.env("DREAM", env!("CARGO_BIN_EXE_dream")).env("PART", &part).env("DREAM_FUZZ_KEEP", &folder);
    run(python, &format!("a wrong program is accepted or a right one refused, again with DREAM_FUZZ_PART={part}"));
    std::fs::remove_dir_all(folder).unwrap();
}

#[cfg(target_os = "linux")]
#[test]
fn a_view_of_an_array_lent_as_a_list_lives_as_long_as_the_array() {
    part_of_a_table("arrays_lent_as_lists", 40);
}

#[cfg(target_os = "linux")]
#[test]
fn memory_of_ours_is_followed_under_a_name_of_c() {
    part_of_a_table("memory_under_a_name_of_c", 13);
}

#[cfg(target_os = "linux")]
#[test]
fn a_place_behind_a_pointer_is_lent_where_it_lies() {
    part_of_a_table("lent_where_it_lies", 5);
}

#[cfg(target_os = "linux")]
#[test]
fn an_address_is_the_same_as_a_number_and_back() {
    part_of_a_table("addresses_as_numbers", 43);
}

#[cfg(target_os = "linux")]
#[test]
fn what_is_worked_out_while_compiling_never_holds_an_address_of_the_compiler() {
    part_of_a_table("addresses_worked_out", 60);
}

#[cfg(target_os = "linux")]
#[test]
fn a_search_finds_what_every_function_further_up_holds() {
    part_of_a_table("registers_of_callers", 60);
}

#[cfg(target_os = "linux")]
#[test]
fn an_alloc_takes_over_only_memory_that_it_made() {
    part_of_a_table("taken_over", 1500);
}

#[cfg(target_os = "linux")]
#[test]
fn a_box_of_a_closure_goes_back_to_the_alloc_that_made_it() {
    part_of_a_table("who_gets_the_box", 800);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_closure_gives_is_there_when_it_is_read() {
    part_of_a_table("what_closures_give", 40);
}

#[cfg(target_os = "linux")]
#[test]
fn a_closure_that_gives_away_what_it_took_is_kept_nowhere_as_one_that_runs_often() {
    part_of_a_table("runs_only_once", 90);
}

#[cfg(target_os = "linux")]
#[test]
fn a_box_that_shows_what_lies_in_it_goes_back_when_nobody_reads_it_again() {
    part_of_a_table("what_a_box_shows", 60);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_closure_showed_is_there_whatever_becomes_of_it() {
    part_of_a_table("what_becomes_of_closures", 1889);
}

#[cfg(target_os = "linux")]
#[test]
fn a_method_of_ones_own_trait_is_the_one_that_runs() {
    part_of_a_table("whose_method_is_it", 20);
}

#[cfg(target_os = "linux")]
#[test]
fn what_another_callback_reads_goes_back_and_what_it_keeps_stays() {
    part_of_a_table("read_by_a_callback", 80);
}

#[cfg(target_os = "linux")]
#[test]
fn a_closure_without_a_name_gives_back_once() {
    part_of_a_table("used_without_a_name", 40);
}

#[cfg(target_os = "linux")]
#[test]
fn a_large_struct_is_given_back_as_a_small_one_is() {
    part_of_a_table("large_structs", 60);
}

#[cfg(target_os = "linux")]
#[test]
fn a_value_is_there_wherever_it_came_from_and_went() {
    part_of_a_table("every_flow", 80);
}

#[cfg(target_os = "linux")]
#[test]
fn what_is_filled_shows_only_what_lives_as_long() {
    part_of_a_table("every_holder", 60);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_task_shows_is_there_when_it_is_read() {
    part_of_a_table("what_tasks_show", 40);
}

#[cfg(target_os = "linux")]
#[test]
fn a_view_in_a_piece_of_an_argument_is_given_back() {
    part_of_a_table("what_pieces_give_back", 120);
}

#[cfg(target_os = "linux")]
#[test]
fn what_an_iterator_takes_with_a_callback_is_given_back_once() {
    part_of_a_table("iterators_that_take_callbacks", 601);
}

#[cfg(target_os = "linux")]
#[test]
fn a_view_into_a_callback_is_there_after_a_closure_called_it() {
    part_of_a_table("callbacks_that_hold_places", 60);
}

#[cfg(target_os = "linux")]
#[test]
fn a_view_into_a_parameter_that_a_closure_took_along_is_there() {
    part_of_a_table("callbacks_that_hold_parameters", 60);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_function_runs_out_of_a_struct_shows_nothing_that_ends() {
    part_of_a_table("functions_that_run_what_they_hold", 1);
}

#[cfg(target_os = "linux")]
#[test]
fn a_callback_that_leaves_its_function_keeps_nothing_that_ends() {
    part_of_a_table("callbacks_that_leave", 3);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_callback_fills_is_judged_by_where_the_callback_was_made() {
    part_of_a_table("filled_by_callbacks", 4);
}

#[cfg(target_os = "linux")]
#[test]
fn an_object_hides_nothing_that_an_associated_type_shares() {
    part_of_a_table("behind_objects", 7);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_trait_fills_lives_as_long_as_what_it_puts_in() {
    part_of_a_table("filled_through_traits", 7);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_method_fails_with_is_judged_like_what_it_gives() {
    part_of_a_table("failing_methods", 12);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_method_lends_a_callback_lives_as_long_as_its_callers_may_keep_it() {
    part_of_a_table("lent_by_methods", 30);
}

#[cfg(target_os = "linux")]
#[test]
fn a_name_that_was_empty_is_filled_like_one_that_was_not() {
    part_of_a_table("empty_names", 9);
}

#[cfg(target_os = "linux")]
#[test]
fn a_place_is_read_as_it_is_after_something_else_changed_it() {
    part_of_a_table("seen_while_changed", 9);
}

#[cfg(target_os = "linux")]
#[test]
fn what_std_was_given_ends_and_std_does_not_look_at_it() {
    part_of_a_table("std_calls", 8);
}

#[cfg(target_os = "linux")]
#[test]
fn a_callback_that_is_handed_on_by_name_is_lent_nothing_that_ends_too_early() {
    part_of_a_table("handed_by_name", 24);
}

#[cfg(target_os = "linux")]
#[test]
fn a_helper_lends_a_callback_what_lives_long_enough_or_is_refused() {
    part_of_a_table("lent_by_helpers", 16);
}

#[cfg(target_os = "linux")]
#[test]
fn what_the_head_of_a_loop_makes_lives_as_long_as_a_closure_that_is_kept_shows_it() {
    part_of_a_table("made_in_heads", 24);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_closure_makes_above_a_heap_never_goes_back_to_the_one_below() {
    part_of_a_table("made_above", 120);
}

#[cfg(target_os = "linux")]
#[test]
fn what_leaves_a_handler_is_refused_only_where_it_shows_something_of_it() {
    part_of_a_table("what_a_service_leaves", 10);
}

#[cfg(target_os = "linux")]
#[test]
fn a_job_that_becomes_a_task_goes_back_once_when_the_task_is_over() {
    part_of_a_table("jobs_for_tasks", 6);
}

#[cfg(target_os = "linux")]
#[test]
fn what_owns_nothing_is_never_named_as_what_stays() {
    part_of_a_table("nothing_to_name", 12);
}

#[cfg(target_os = "linux")]
#[test]
fn a_callback_is_lent_nothing_that_ends_whichever_way_it_goes() {
    part_of_a_table("callbacks_by_name", 1);
}

#[cfg(target_os = "linux")]
#[test]
fn what_closures_in_loops_hold_goes_back_to_the_heap_it_came_from() {
    part_of_a_table("heaps_in_turns", 900);
}

#[cfg(target_os = "linux")]
#[test]
fn a_closure_in_hand_goes_back_to_the_heap_of_its_turn_when_a_later_argument_leaves() {
    part_of_a_table("left_in_hand", 280);
}

#[cfg(target_os = "linux")]
#[test]
fn items_of_an_open_type_end_with_who_gave_them() {
    part_of_a_table("items_of_an_open_type", 60);
}

#[cfg(target_os = "linux")]
#[test]
fn ghosts_that_turn_without_end_are_refused_and_no_others() {
    part_of_a_table("circles_of_ghosts", 5000);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_function_promises_is_known_for_a_type_that_breaks_the_laws_only_where_it_holds() {
    part_of_a_table("promises_in_any_order", 5000);
}

#[cfg(target_os = "linux")]
#[test]
fn a_type_that_breaks_the_laws_of_its_order_proves_nothing_false() {
    part_of_a_table("false_from_broken_laws", 4);
}

#[cfg(target_os = "linux")]
#[test]
fn fields_of_a_struct_are_told_apart_however_many_it_has() {
    part_of_a_table("fields_far_apart", 5000);
}

#[cfg(target_os = "linux")]
#[test]
fn what_nobody_waits_for_any_more_is_given_back_once() {
    part_of_a_table("nobody_waits", 400);
}

#[cfg(target_os = "linux")]
#[test]
fn a_view_ends_where_what_it_shows_is_changed_by_its_address() {
    part_of_a_table("views_behind_pointers", 100);
}

#[cfg(target_os = "linux")]
#[test]
fn a_type_changes_only_through_mut_where_its_module_shows_it() {
    part_of_a_table("what_exclusive_says", 100);
}

#[cfg(target_os = "linux")]
#[test]
fn many_handles_of_one_place() {
    part_of_a_table("many_handles", 200);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_loop_gives_is_given_back_by_whoever_only_reads_it() {
    part_of_a_table("read_of_a_loop", 24);
}

#[cfg(target_os = "linux")]
#[test]
fn what_is_put_where_the_caller_keeps_it_lives_as_long() {
    let seed = seed_of_this_commit();
    let part = format!("{}/{PARTS_OF_THE_WAYS_IN}", seed % PARTS_OF_THE_WAYS_IN);
    let folder = std::env::temp_dir().join(format!("dream-ways-in-{}", std::process::id()));
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/ways_in.py"));
    python.env("DREAM", env!("CARGO_BIN_EXE_dream")).env("DREAM_FUZZ_KEEP", &folder).env("PART", &part);
    run(python, &format!("something is put where the caller keeps it longer, or a program of the table is none any more, again with PART={part} python3 crates/dreamfuzz/ways_in.py"));
    std::fs::remove_dir_all(folder).unwrap();
}

#[cfg(target_os = "linux")]
fn a_closure_reaches_its_name(quarter: usize) {
    let part = format!("{}/4", (seed_of_this_commit() + quarter) % 4);
    let folder = std::env::temp_dir().join(format!("dream-ways-to-a-name-{}-{quarter}", std::process::id()));
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/ways_to_a_name.py"));
    python.env("DREAM", env!("CARGO_BIN_EXE_dream")).env("DREAM_FUZZ_KEEP", &folder).env("PART", &part).env("JOBS", "2");
    run(python, &format!("a closure or a task that reached its name in another way gives something back twice, not at all, or sees another value, again with PART={part} python3 crates/dreamfuzz/ways_to_a_name.py"));
    std::fs::remove_dir_all(folder).unwrap();
}

#[cfg(target_os = "linux")]
#[test]
fn a_closure_is_the_same_whichever_way_it_reaches_its_name() {
    a_closure_reaches_its_name(0);
}

#[cfg(target_os = "linux")]
#[test]
fn a_closure_is_the_same_whichever_way_it_reaches_its_name_second_quarter() {
    a_closure_reaches_its_name(1);
}

#[cfg(target_os = "linux")]
#[test]
fn a_closure_is_the_same_whichever_way_it_reaches_its_name_third_quarter() {
    a_closure_reaches_its_name(2);
}

#[cfg(target_os = "linux")]
#[test]
fn a_closure_is_the_same_whichever_way_it_reaches_its_name_last_quarter() {
    a_closure_reaches_its_name(3);
}

#[cfg(target_os = "linux")]
#[test]
fn a_task_keeps_what_it_holds_until_it_is_waited_for() {
    let part = format!("{}/32", seed_of_this_commit() % 32);
    let folder = std::env::temp_dir().join(format!("dream-tasks-in-turns-{}", std::process::id()));
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/tasks_in_turns.py"));
    python.env("DREAM", env!("CARGO_BIN_EXE_dream")).env("DREAM_FUZZ_KEEP", &folder).env("PART", &part).env("JOBS", "2");
    run(python, &format!("a task reads what is given back already, or keeps something for ever without a word, again with PART={part} python3 crates/dreamfuzz/tasks_in_turns.py"));
    std::fs::remove_dir_all(folder).unwrap();
}

#[cfg(target_os = "linux")]
#[test]
fn a_macro_sees_the_types_that_the_program_means_at_every_depth() {
    let seed = seed_of_this_commit();
    let folder = std::env::temp_dir().join(format!("dream-nested_types-{}", std::process::id()));
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/nested_types.py")).args([seed.to_string(), number("DREAM_FUZZ", 150).to_string()]);
    python.env("DREAM", env!("CARGO_BIN_EXE_dream")).env("DREAM_FUZZ_KEEP", &folder);
    run(python, &format!("a macro is told another type than the program has, again with DREAM_FUZZ_FROM={seed}"));
    std::fs::remove_dir_all(folder).unwrap();
}

#[cfg(target_os = "linux")]
#[test]
fn what_threads_and_tasks_were_handed_stays_until_they_are_done() {
    stays_until_done("shared_out", 200);
}

#[cfg(target_os = "linux")]
#[test]
fn what_tasks_that_are_waited_for_were_handed_stays_until_they_are_done() {
    stays_until_done("waited_for", 250);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_closure_carries_goes_back_to_the_alloc_it_came_from() {
    let seed = seed_of_this_commit();
    let programs = number("DREAM_FUZZ", 150);
    let folder = std::env::temp_dir().join(format!("dream-carried-{}", std::process::id()));
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/carried.py")).arg(env!("CARGO_BIN_EXE_dream")).args(["1000000", &seed.to_string()]);
    python.env("DREAM_FUZZ_KEEP", &folder).env("PROGRAMS", programs.to_string()).env("FUNCTIONS", "2");
    let done = run(python, &format!("a value goes back to another alloc than it came from, again with DREAM_FUZZ_FROM={seed}"));
    let said = String::from_utf8(done.stdout).unwrap();
    let refused: usize = said.split([',', ':']).filter_map(|part| part.trim().split_once(" refused ")?.0.parse::<usize>().ok()).sum();
    assert!(said.contains(&format!("seed {seed}: ")) && refused * 4 < programs, "seed {seed}: too few of {programs} programs ran: {said}");
    std::fs::remove_dir_all(folder).unwrap();
}

#[cfg(target_os = "linux")]
#[test]
fn connections_on_several_cores_get_their_answers() {
    let seed = seed_of_this_commit();
    let programs = number("DREAM_FUZZ", 45);
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/connections.py")).arg(env!("CARGO_BIN_EXE_dream")).args(["1000000", &seed.to_string()]);
    python.env("PROGRAMS", programs.to_string()).env("LONGEST", "300");
    let done = run(python, &format!("a connection waits for ever or gets another answer, again with DREAM_FUZZ_FROM={seed}"));
    let said = String::from_utf8(done.stdout).unwrap();
    for (what, why) in said.lines().filter_map(|l| l.strip_prefix("SKIPPED: ")?.split_once(": ")) {
        skipped::skipped(what, why);
    }
    assert!(said.contains(&format!("seed {seed}: {programs} right")), "not all of {programs} programs ran: {said}");
}

#[cfg(target_os = "linux")]
#[test]
fn limits_within_limits_end_what_they_hold_and_nothing_else() {
    let seed = seed_of_this_commit();
    let programs = number("DREAM_FUZZ", 150);
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/limits.py")).arg(env!("CARGO_BIN_EXE_dream")).args(["1000000", &seed.to_string()]);
    python.env("PROGRAMS", programs.to_string()).env("LONGEST", "300");
    let done = run(python, &format!("a task that a limit, a race or a failure ends does something else than its model, again with DREAM_FUZZ_FROM={seed}"));
    let said = String::from_utf8(done.stdout).unwrap();
    assert!(said.contains(&format!("seed {seed}: {programs} right")), "not all of {programs} programs ran: {said}");
}

#[cfg(target_os = "linux")]
#[test]
fn tasks_that_change_cores_beside_children_signals_and_input_lose_nothing() {
    let seed = seed_of_this_commit();
    let programs = number("DREAM_FUZZ", 100);
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/crowded.py")).arg(env!("CARGO_BIN_EXE_dream")).args(["1000000", &seed.to_string()]);
    python.env("PROGRAMS", programs.to_string()).env("LONGEST", "300").env("KINDS", "moved,beside,closing,full,busy").env("LATEST", "300000");
    let done = run(python, &format!("connections beside children, signals, input and long tasks are not what their model holds, again with DREAM_FUZZ_FROM={seed}"));
    let said = String::from_utf8(done.stdout).unwrap();
    for (what, why) in said.lines().filter_map(|l| l.strip_prefix("SKIPPED: ")?.split_once(": ")) {
        skipped::skipped(what, why);
    }
    assert!(said.contains(&format!("seed {seed}: {programs} right")), "not all of {programs} programs ran: {said}");
}

#[cfg(target_os = "linux")]
fn large_amounts(kinds: &str, programs: usize) {
    large_amounts_with(kinds, programs, &[]);
}

#[cfg(target_os = "linux")]
fn large_amounts_with(kinds: &str, programs: usize, also: &[(&str, &str)]) {
    let seed = seed_of_this_commit();
    let programs = number("DREAM_FUZZ", programs);
    let folder = std::env::temp_dir().join(format!("dream-large-{}-{programs}-{}", kinds.len(), std::process::id()));
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/large.py")).arg(env!("CARGO_BIN_EXE_dream")).args(["1000000", &seed.to_string()]);
    python.env("DREAM_FUZZ_KEEP", &folder).env("PROGRAMS", programs.to_string()).env("KINDS", kinds).env("LARGEST", "30000000").env("JOBS", "3").envs(also.iter().copied());
    if kinds.contains("over") {
        python.env("DREAM_CLOSES", "never");
    }
    let done = run(python, &format!("large amounts of values are not what their model holds, or the memory grows, again with DREAM_FUZZ_FROM={seed}"));
    let said = String::from_utf8(done.stdout).unwrap();
    assert!(said.contains(&format!("seed {seed}: {programs} right")), "not all of {programs} programs ran: {said}");
}

#[cfg(target_os = "linux")]
#[test]
fn large_amounts_are_what_their_model_holds() {
    large_amounts("heap,arena,shared,sharedarena,together,apart,handed,sent,pools", 110);
}

#[cfg(target_os = "linux")]
#[test]
fn a_heap_gives_no_block_twice_when_blocks_of_megabytes_come_and_go() {
    large_amounts_with("heavy", 80, &[("MODES", "-O")]);
    large_amounts_with("heap", 600, &[("MODES", "-O"), ("SMALLEST", "30000000")]);
}

#[cfg(target_os = "linux")]
#[test]
fn large_amounts_in_what_was_prepared_are_what_their_model_holds() {
    large_amounts("ready heap,ready arena,ready shared,ready sharedarena,ready together,ready apart,ready handed,ready heavy,ready sharedheavy", 90);
}

#[cfg(target_os = "linux")]
#[test]
fn what_is_made_and_dropped_over_and_over_does_not_grow() {
    large_amounts("over heap,over heaps,over arenas,over shared,over sharedheaps,over sharedarenas,over together,over arenatogether,over sent", 60);
}

#[test]
fn programs_like_games_keep_what_they_hold_whatever_the_order_of_their_tasks() {
    let seed = seed_of_this_commit();
    let programs = number("DREAM_FUZZ", 24);
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/games.py")).args([env!("CARGO_BIN_EXE_dream"), &seed.to_string(), &programs.to_string()]).env("MODES", "-O,--debug");
    let done = run(python, &format!("a game holds something else than it made, again with DREAM_FUZZ_FROM={seed}"));
    let said = String::from_utf8(done.stdout).unwrap();
    assert!(said.contains(&format!("seed {seed}: {} right", 2 * programs)), "not all of {programs} programs ran: {said}");
}

#[cfg(target_os = "linux")]
#[test]
fn blocks_of_many_megabytes_that_grow_over_and_over_do_not_pile_up() {
    large_amounts("wide", 12);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn numbers_agree(family: &str, programs: usize) {
    let seed = seed_of_this_commit();
    let programs = number("DREAM_FUZZ", programs);
    let folder = std::env::temp_dir().join(format!("dream-across-{family}-{}", std::process::id()));
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/across.py")).args([env!("CARGO_BIN_EXE_dream"), family, "1000000", &seed.to_string()]);
    python.env("DREAM_FUZZ_KEEP", &folder).env("PROGRAMS", programs.to_string()).env("SHOW_REFUSED", "1");
    let done = run(python, &format!("a program does something else than with --debug, again with DREAM_FUZZ_FROM={seed}"));
    let said = String::from_utf8(done.stdout).unwrap();
    let count = |what: &str| said.lines().last().unwrap_or_default().split([',', ':']).find_map(|part| part.trim().strip_suffix(what)?.trim().parse::<usize>().ok()).unwrap_or(0);
    assert!(count("right") * 2 > programs && count("right") + count("stops") == programs, "seed {seed}: too few of {programs} programs ran: {said}");
    std::fs::remove_dir_all(folder).unwrap();
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn numbers_are_the_same_however_a_program_is_built() {
    numbers_agree("here", 400);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn numbers_are_the_same_on_arm() {
    if Command::new("qemu-aarch64").arg("--version").output().is_err() {
        return skipped::skipped("numbers on ARM", "there is no qemu-aarch64");
    }
    numbers_agree("arm", 300);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn numbers_are_the_same_in_webassembly() {
    numbers_agree("wasm", 300);
}

#[cfg(target_os = "linux")]
#[test]
fn a_callback_of_a_generic_function_says_what_it_keeps() {
    part_of_a_table("promises_of_generics", 23);
}

#[cfg(target_os = "linux")]
#[test]
fn a_constant_of_a_trait_is_what_its_type_says() {
    part_of_a_table("every_constant", 100);
}

#[cfg(target_os = "linux")]
#[test]
fn an_address_says_what_the_name_says() {
    part_of_a_table("what_an_address_says", 25);
}

#[cfg(target_os = "linux")]
#[test]
fn a_callback_says_the_same_on_every_way_it_travels() {
    part_of_a_table("ways_a_callback_travels", 5);
}

#[cfg(target_os = "linux")]
#[test]
fn a_program_that_has_grown_is_told_the_same() {
    part_of_a_table("same_when_grown", 1);
}

#[cfg(target_os = "linux")]
#[test]
fn a_cell_that_is_reached_through_many_traits_is_seen() {
    part_of_a_table("cells_far_off", 1000);
}

#[cfg(target_os = "linux")]
#[test]
fn what_a_trait_fills_is_seen_inside_of_what_holds_it() {
    part_of_a_table("filled_through_a_bound", 1000);
}

#[cfg(target_os = "linux")]
#[test]
fn a_trait_whose_objects_are_of_ever_larger_types_is_judged_in_time() {
    part_of_a_table("objects_that_grow", 1000);
}

#[cfg(target_os = "linux")]
#[test]
fn a_measure_with_an_if_is_proven_whatever_stands_beside_it() {
    part_of_a_table("measures_with_an_if", 60);
}

#[cfg(target_os = "linux")]
#[test]
fn a_loop_is_proven_however_many_variables_stand_beside_it() {
    part_of_a_table("loops_with_more_variables", 40);
}

#[cfg(target_os = "linux")]
#[test]
fn what_is_proven_behind_a_loop_is_never_false() {
    part_of_a_table("claims_behind_loops", 100_000);
}

#[cfg(target_os = "linux")]
#[test]
fn a_list_of_defaults_holds_what_each_default_would() {
    let seed = seed_of_this_commit();
    let programs = number("DREAM_FUZZ", 40);
    let folder = std::env::temp_dir().join(format!("dream-lists-of-defaults-{}", std::process::id()));
    let mut python = python();
    python.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz/lists_of_defaults.py")).arg(env!("CARGO_BIN_EXE_dream")).args(["1000000", &seed.to_string()]);
    python.env("DREAM_FUZZ", programs.to_string()).env("DREAM_FUZZ_KEEP", &folder);
    let done = run(python, &format!("a list of defaults holds something else than its model, or is written although all of it is zero, again with DREAM_FUZZ_FROM={seed}"));
    let said = String::from_utf8(done.stdout).unwrap();
    assert!(said.contains(&format!("{programs} programs from {seed}, ")), "not all of {programs} programs ran: {said}");
    std::fs::remove_dir_all(folder).unwrap();
}
