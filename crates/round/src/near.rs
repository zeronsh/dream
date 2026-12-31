use crate::parts::{Part, Program};
use crate::reach::Reach;
use crate::times::Times;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const PROFILE: &str = "fastrel";
pub const SECONDS: f64 = 240.0;
pub const LEAST_SECONDS: f64 = 90.0;
const WORK_OF_A_PROGRAM: f64 = 6.0;
const MOST_WORK: f64 = 60.0;
const NEAR: usize = 1;
const ROOM: u64 = 20;

enum Of {
    Everything,
    Compiler,
    Below(&'static [&'static str]),
    Programs(&'static [&'static str]),
    Files(&'static str),
    All(&'static str, &'static [&'static str]),
    WithNamedClosures(&'static str, &'static [&'static str]),
}
use Of::*;

struct Check {
    program: &'static str,
    tests: &'static [&'static str],
    of: Of,
    work: f64,
}

const SYNTAX: [&str; 4] = ["crates/ast/", "crates/parse/", "crates/highlight/", "editors/"];
const RUN: [&str; 4] = ["tests/run/", "tests/programs/", "tests/guide/", "examples/"];
const MODULES: [&str; 5] = ["std/", "tests/std/", "tests/heaps/", "packages/", "tests/packages/"];
const NOT_IN_RECORDS: [&str; 4] = ["testing/", "judge/", "trails.rs", "report.rs"];
const RENEW: &str = "`DREAM_RENEW_PROOFS=1 cargo test --profile fastrel -p dream --test proofs the_records_of_std`, a build and `DREAM=target/fastrel/dream python3 crates/dreamfuzz/refreshed.py` write them anew";
const RANDOM_PROGRAMS: &str = "random programs of `dreamfuzz` (crates/opt was changed: after the push, build it and let `dreamfuzz run valid 4000 SEED` run with a SEED that nobody had)";
const COUNTED: &str = "dream.budget";
const MAY_COUNT: &str = "`sudo -n --preserve-env setpriv --reuid $(id -u) --regid $(id -g) --init-groups --inh-caps=+perfmon --ambient-caps=+perfmon env PATH=\"$PATH\" HOME=\"$HOME\" cargo round near` may";

const PROOFS: [&str; 4] = ["proofs::proven_random_programs", "proofs::proven_loop_kernels", "proofs::proven_edge_cases", "proofs::proven_native_programs"];
const CLOSED: [&str; 7] = ["std/alloc", "std/gone", "std/rt", "std/sys", "std/thread", "std/watch", "crates/lower/"];

const HEAPS: &str = "tests/heaps/";
const WHO_GIVES_BACK: [&str; 6] = ["std/alloc", "std/task", "crates/borrow/", "crates/lower/", "crates/sema/", "crates/thir/"];

const WHO_HANDS_ON: [&str; 3] = ["crates/borrow/", "crates/sema/", "crates/thir/"];

const WHO_WRITES_CODE: [&str; 3] = ["crates/codegen/", "crates/fast/", "crates/follow/"];

const WHO_KEEPS: [&str; 17] = ["crates/prove/", "crates/base/src/kept", "crates/dream/src/outline", "crates/dream/src/process/", "crates/dream/src/proofs", "crates/dream/src/rebuild", "crates/dream/src/spared", "crates/dream/src/state", "crates/lower/src/behind", "crates/lower/src/crossing", "crates/lower/src/cx", "crates/lower/src/notes", "crates/sema/src/lib.rs", "crates/sema/src/made_here", "crates/sema/src/mentions", "crates/sema/src/reshape", "crates/sema/src/signatures"];
const OWED: [&str; 2] = [COUNTED, "prove.lib"];
const RESTS: &str = "what_std_rests_on_is_recorded";

const CHECKS: &[Check] = &[
    Check { program: "dream.lib", tests: &["guide::tests::notes_have_a_place_and_texts_stay_short"], of: Below(&["crates/dream/src/guide", "tests/guide/"]), work: 0.1 },
    Check { program: "dream.programs", tests: &["programs_to_debug"], of: WithNamedClosures("tests/run/", &WHO_HANDS_ON), work: 25.0 },
    Check { program: "dream.cost", tests: &["programs_do_not_grow"], of: Compiler, work: 40.0 },
    Check { program: "dream.generated", tests: &["a_callback_is_lent_nothing_that_ends_whichever_way_it_goes"], of: Below(&["std/alloc", "crates/sema/", "crates/thir/", "crates/borrow/", "crates/lower/"]), work: 90.0 },
    Check { program: COUNTED, tests: &[], of: Compiler, work: 60.0 },
    Check { program: "dream.card", tests: &["what_is_like_the_last_one_asks_a_card_for_the_same", "all_that_a_program_takes_of_a_card_is_given_back"], of: Below(&["packages/gpu/", "tests/foreign/linux/metal/", "tests/foreign/linux/direct3d/", "tests/foreign/linux/given_back/"]), work: 14.0 },
    Check { program: "dream.generated", tests: &["values_of_every_shape_arrive_whichever_way_they_are_handed_over", "words_put_together_and_taken_apart_keep_every_bit"], of: Below(&["crates/lower/src/abi", "crates/opt/src/", "crates/codegen/src/", "crates/fast/src/", "crates/wasm/src/"]), work: 30.0 },
    Check { program: "dream.generated", tests: &["bytes_that_no_field_names_arrive_whichever_way_they_are_handed_over"], of: Below(&["std/room", "crates/lower/", "crates/opt/src/", "crates/codegen/src/", "crates/fast/src/", "crates/wasm/src/"]), work: 30.0 },
    Check { program: "dream.packages", tests: &[], of: Below(&["crates/sema/"]), work: 110.0 },
    Check { program: "dream.edits", tests: &["programs_with_shaders_are_rebuilt_as_clean_ones", "a_macro_may_name_a_variable_like_a_function_of_its_module"], of: Below(&["std/shader", "crates/ast/", "crates/base/", "crates/borrow/", "crates/dream/src/", "crates/expand/", "crates/gpu/", "crates/lower/", "crates/parse/", "crates/sema/", "crates/thir/"]), work: 6.0 },
    Check { program: "dream.edits", tests: &["edits_that_once_differed_equal_clean_builds", "builds_after_edits_of_closures_and_iterators_equal_clean_builds"], of: Below(&["crates/base/", "crates/borrow/", "crates/dream/src/", "crates/expand/", "crates/lower/", "crates/sema/", "crates/thir/"]), work: 35.0 },
    Check { program: "prove.lib", tests: &[], of: Below(&WHO_KEEPS), work: 200.0 },
    Check { program: "dream.programs", tests: &["std_modules"], of: All(HEAPS, &WHO_GIVES_BACK), work: 96.0 },
    Check { program: "dream.small", tests: &["programs_stay_within_their_sizes", "what_is_known_while_compiling_is_left_out_with_small_too"], of: Compiler, work: 12.0 },
    Check { program: "dream.small", tests: &["pages_stay_within_their_sizes"], of: Below(&["crates/", "packages/", "std/", "bench/frames/"]), work: 4.0 },
    Check { program: "dream.programs", tests: &["right_programs_that_the_check_of_their_code_once_called_wrong", "programs_to_debug"], of: Below(&WHO_WRITES_CODE), work: 34.0 },
    Check { program: "dream.programs", tests: &["programs"], of: Below(&WHO_WRITES_CODE), work: 55.0 },
    Check { program: "dream.programs", tests: &["small_programs"], of: Below(&WHO_WRITES_CODE), work: 55.0 },
    Check { program: "dream.foreign", tests: &[], of: Below(&WHO_WRITES_CODE), work: 95.0 },
    Check { program: "dream.browser", tests: &["what_is_written_during_a_pass_does_not_get_ahead_of_it", "a_run_of_many_groups_starts_hardly_more_than_it_needs"], of: Below(&["crates/dream/src/web/", "packages/gpu/", "tests/web/"]), work: 20.0 },
    Check { program: "dream.card", tests: &["what_comes_between_kernels_that_run_again_changes_nothing_of_them"], of: Below(&["packages/gpu/"]), work: 10.0 },
    Check { program: "dream.groups", tests: &[], of: Below(&["crates/gpu/src/", "std/shader"]), work: 40.0 },
    Check { program: "dream.generated", tests: &["what_runs_while_compiling_gives_the_same_in_the_program"], of: Below(&["std/alloc", "crates/borrow/", "crates/lower/", "crates/sema/", "crates/interp/"]), work: 10.0 },
    Check { program: "dream.edits", tests: &["builds_after_edits_of_files_mostly_look_at_what_changed_and_equal_clean_builds"], of: Below(&["crates/lower/src/", "crates/dream/src/"]), work: 80.0 },
    Check { program: "dream.edits", tests: &["an_editor_sees_the_same_errors_and_colors_with_and_without_the_last_state"], of: Below(&["crates/lower/src/", "crates/dream/src/"]), work: 115.0 },
    Check { program: "dream.edits", tests: &["builds_after_edits_of_some_of_the_corpus_equal_clean_builds"], of: Below(&["crates/lower/src/", "crates/dream/src/"]), work: 60.0 },
    Check { program: "dream.programs", tests: &["emitted_code"], of: Below(&["tests/emit/", "std/", "crates/lower/", "crates/opt/", "crates/codegen/"]), work: 5.0 },
    Check { program: "dream.memory", tests: &["a_list_collected_below_a_shared_arena_lies_where_the_one_it_came_from_lay"], of: Below(&["std/alloc", "std/iter", "std/vec", "crates/borrow/", "crates/lower/"]), work: 4.0 },
    Check { program: "opt.alone", tests: &["every_change_of_every_pass_keeps_the_meaning"], of: Files("crates/opt/src/"), work: 60.0 },
    Check { program: "opt.campaign", tests: &["generated_lanes_survive_the_optimizer_for_every_processor", "generated_lanes_are_defined_and_computed_in_vectors"], of: Below(&["crates/opt/src/loops/", "crates/opt/src/vec/", "crates/interp/src/"]), work: 20.0 },
    Check { program: "codegen.fuzz", tests: &PROOFS, of: Below(&["crates/interp/src/"]), work: 6.0 },
    Check { program: "fast.fuzz", tests: &PROOFS, of: Below(&["crates/interp/src/"]), work: 6.0 },
    Check { program: "dream.generated", tests: &["what_closures_in_loops_hold_goes_back_to_the_heap_it_came_from", "a_closure_in_hand_goes_back_to_the_heap_of_its_turn_when_a_later_argument_leaves"], of: Below(&["std/alloc", "crates/borrow/", "crates/lower/"]), work: 80.0 },
    Check { program: "dream.generated", tests: &["an_alloc_gets_back_only_what_it_made_and_what_is_kept_is_named"], of: Below(&["std/", "crates/borrow/", "crates/lower/"]), work: 40.0 },
    Check { program: "dream.generated", tests: &["an_alloc_takes_over_only_memory_that_it_made"], of: Below(&["std/alloc", "std/iter", "std/vec", "std/watch", "crates/lower/"]), work: 95.0 },
    Check { program: "dream.generated", tests: &["what_another_callback_reads_goes_back_and_what_it_keeps_stays"], of: Below(&["crates/lower/src/until", "crates/lower/src/scan", "crates/borrow/src/flow"]), work: 60.0 },
    Check { program: "dream.generated", tests: &["a_box_of_a_closure_goes_back_to_the_alloc_that_made_it"], of: Below(&["std/alloc", "std/task", "crates/borrow/", "crates/lower/"]), work: 40.0 },
    Check { program: "dream.generated", tests: &["a_list_of_defaults_holds_what_each_default_would"], of: Below(&["std/vec", "std/slice", "std/derive", "std/prim", "crates/lower/", "crates/interp/"]), work: 40.0 },
    Check { program: "dream.memory", tests: &["a_list_of_zeros_costs_the_same_whichever_way_its_element_is_written"], of: Below(&["std/alloc", "std/vec", "std/slice", "std/derive", "crates/lower/"]), work: 4.0 },
    Check { program: "dream.generated", tests: &["what_is_handed_on_is_given_back_in_the_interpreter_as_in_a_program"], of: Below(&["std/alloc", "std/vec", "std/box", "crates/interp/", "crates/lower/"]), work: 11.0 },
    Check { program: "dream.programs", tests: &["programs_with_much_memory_run_in_every_state_of_closing", "no_late_use_of_memory_is_right_by_luck", "an_interpreted_heap_asks_nothing_of_what_a_program_left_in_its_blocks"], of: Below(&CLOSED), work: 55.0 },
    Check { program: "dream.programs", tests: &["what_std_leaves_to_the_system_is_neither_missed_nor_out_of_reach"], of: Below(&CLOSED), work: 86.0 },
    Check { program: "dreamfuzz.campaigns", tests: &["a_heap_decides_nothing_by_bytes_that_nobody_wrote"], of: Below(&CLOSED), work: 4.0 },
    Check { program: "dream.wasm", tests: &["programs_run_on_wasm"], of: Programs(&RUN), work: 0.0 },
    Check { program: "dream.programs", tests: &["every_program_to_run_says_what_it_prints", "programs", "programs_to_debug", "small_programs"], of: Programs(&RUN), work: 0.0 },
    Check { program: "dream.programs", tests: &["rejected_programs", "a_build_refuses_a_program_with_the_words_of_a_check"], of: Programs(&["tests/fail/"]), work: 0.0 },
    Check { program: "dream.programs", tests: &["a_first_quarter_is_told_alike_without_a_prepared_std", "a_second_quarter_is_told_alike_without_a_prepared_std", "a_third_quarter_is_told_alike_without_a_prepared_std", "a_last_quarter_is_told_alike_without_a_prepared_std"], of: Programs(&["tests/", "examples/", "packages/"]), work: 0.0 },
    Check { program: "dream.programs", tests: &["expansions"], of: Programs(&["tests/expand/"]), work: 0.0 },
    Check { program: "dream.programs", tests: &["std_modules", "modules_whose_ended_memory_stays_open_with_debug", "modules_whose_ended_memory_is_closed_with_release"], of: Programs(&MODULES), work: 0.0 },
    Check { program: "dream.promises", tests: &["std_does_nothing_undefined_in_its_tests"], of: Programs(&["std/", "packages/"]), work: 0.0 },
    Check { program: "dream.wasm", tests: &["modules_with_tests_pass_on_wasm"], of: Programs(&["std/", "tests/std/", "packages/", "tests/packages/"]), work: 0.0 },
    Check { program: "borrow.promises", tests: &[], of: Everything, work: 3.0 },
    Check { program: "dream.cost", tests: &["chains_cost_what_loops_cost"], of: Compiler, work: 45.0 },
    Check { program: "dream.dreamfront", tests: &["every_file_of_the_repository_reads_alike"], of: Everything, work: 17.0 },
    Check { program: "dream.growth", tests: &["a_hundred_thousand_errors_on_one_line", "an_expression_has_at_most_four_thousand_links", "a_hundred_thousand_errors_in_calls_of_macros_and_in_the_code_they_make", "one_error_among_thousands_of_implementations_that_many_functions_lead_to"], of: Below(&["crates/ast/", "crates/base/", "crates/borrow/", "crates/dream/src/", "crates/expand/", "crates/parse/", "crates/sema/"]), work: 30.0 },
    Check { program: "highlight.grammars", tests: &[], of: Below(&SYNTAX), work: 32.0 },
    Check { program: "dream.programs", tests: &["what_std_asks_of_linux_has_a_side_for_macos", "nothing_of_std_lends_a_text_to_a_thread", "every_word_of_the_block_of_a_thread_has_one_use"], of: Below(&["std/"]), work: 2.0 },
    Check { program: "dream.programs", tests: &[RESTS], of: Below(&["std/"]), work: 15.0 },
    Check { program: "dream.system", tests: &["every_word_of_a_thread_has_one_name"], of: Below(&["std/", "packages/"]), work: 1.0 },
    Check { program: "dream.system", tests: &["what_reaches_the_system_stays_within_its_budget", "a_call_that_was_interrupted_or_not_ready_is_made_again_and_nothing_is_done_twice"], of: Below(&["std/"]), work: 12.0 },
    Check { program: "prove.lib", tests: &["testing::program::std_is_proven_up_to_its_ledger"], of: Below(&["std/", "crates/prove/"]), work: 10.0 },
    Check { program: "prove.lib", tests: &["testing::program::programs", "testing::program::proofs_take_no_more_work"], of: Programs(&["tests/prove/"]), work: 0.0 },
    Check { program: "dream.debugging", tests: &["reports_and_traces_are_as_written"], of: Below(&["std/", "tests/debug/", "crates/borrow/", "crates/lower/"]), work: 55.0 },
    Check { program: "dream.programs", tests: &["programs_to_debug"], of: Below(&["std/", "crates/borrow/", "crates/lower/", "crates/sema/", "crates/thir/"]), work: 32.0 },
    Check { program: "dream.packages", tests: &["programs_mean_the_same_when_their_code_is_in_a_package"], of: Below(&["std/", "packages/", "crates/borrow/", "crates/lower/"]), work: 20.0 },
    Check { program: "dreamfuzz.campaigns", tests: &["programs_behave_the_same_everywhere"], of: Programs(&["tests/run/"]), work: 0.0 },
    Check { program: "dream.under_wine", tests: &["fast_programs_and_std_run_under_wine"], of: Programs(&["tests/run/", "tests/std/"]), work: 0.0 },
    Check { program: "dream.under_wine", tests: &["programs_and_std_to_debug_run_under_wine"], of: Below(&["std/", "crates/link/"]), work: 330.0 },
    Check { program: "dream.generated", tests: &["a_closure_is_the_same_whichever_way_it_reaches_its_name"], of: Below(&["crates/sema/", "crates/thir/", "crates/borrow/", "crates/lower/"]), work: 52.0 },
    Check { program: "round.hosts", tests: &["everything_in_the_repository_compiles"], of: Below(&["crates/", "Cargo."]), work: 220.0 },
    Check { program: "round.hosts", tests: &["the_compiler_builds_for_every_host"], of: Below(&["crates/", "Cargo."]), work: 100.0 },
    Check { program: "round.hosts", tests: &["what_only_other_processors_can_run_is_run_there"], of: Below(&["crates/link/", "crates/codegen/", "crates/fast/", "crates/a64/", "crates/rv64/", "crates/cpu/"]), work: 200.0 },
    Check { program: "round.hosts", tests: &["some_random_programs_are_right_on_arm", "some_random_programs_are_right_on_riscv"], of: Below(&["crates/codegen/", "crates/fast/", "crates/asm/", "crates/a64/", "crates/rv64/"]), work: 80.0 },
    Check { program: "dream.progress", tests: &["several_programs_are_counted"], of: Compiler, work: 10.0 },
    Check { program: "dream.scenes", tests: &["scenes_are_drawn_as_the_processor_works_them_out"], of: Below(&["crates/gpu/src/", "packages/gpu/", "std/shader"]), work: 60.0 },
    Check { program: "dream.browser", tests: &["a_function_of_a_shader_stays_a_function"], of: Below(&["crates/gpu/src/", "packages/gpu/", "tests/web/kept."]), work: 6.0 },
    Check { program: "dream.programs", tests: &["no_test_ends_programs_that_it_did_not_start", "a_mistake_of_the_compiler_ends_every_script_that_starts_it"], of: Below(&["crates/", "bench/", "tests/freebsd/"]), work: 1.0 },
    Check { program: "dream.programs", tests: &["every_proof_holds_before_an_independent_checker"], of: Programs(&["tests/run/", "tests/programs/", "tests/guide/", "tests/std/", "tests/heaps/", "tests/packages/"]), work: 0.0 },
    Check { program: "dream.before_avx", tests: &["programs_run_before_avx"], of: Programs(&RUN), work: 0.0 },
    Check { program: "codegen.follow", tests: &[], of: Below(&["crates/codegen/", "crates/fast/", "crates/follow/", "crates/x64/"]), work: 75.0 },
    Check { program: "codegen.followed_elsewhere", tests: &[], of: Below(&["crates/codegen/", "crates/fast/", "crates/follow/", "crates/a64/", "crates/rv64/"]), work: 75.0 },
    Check { program: "dream.generated", tests: &["loops_of_few_turns_give_the_same_with_and_without_optimizations"], of: Below(&["crates/opt/src/", "crates/codegen/src/"]), work: 50.0 },
    Check { program: "dream.generated", tests: &["loops_over_parts_of_lists_read_nothing_outside_of_them"], of: Below(&["crates/opt/src/", "crates/codegen/src/"]), work: 60.0 },
    Check { program: "dream.generated", tests: &["sums_and_stores_behind_conditions_give_the_same_on_every_processor"], of: Below(&["crates/opt/src/", "crates/codegen/src/", "crates/a64/", "crates/wasm/"]), work: 60.0 },
    Check { program: "dream.programs", tests: &["loops_that_were_vectorized_still_are"], of: Below(&["crates/opt/src/"]), work: 150.0 },
    Check { program: "dream.generated", tests: &["a_value_is_there_wherever_it_came_from_and_went"], of: Below(&["crates/borrow/", "crates/lower/", "crates/sema/", "crates/thir/"]), work: 25.0 },
    Check { program: "dream.generated", tests: &["a_view_into_a_parameter_that_a_closure_took_along_is_there", "a_view_into_a_callback_is_there_after_a_closure_called_it", "what_a_function_runs_out_of_a_struct_shows_nothing_that_ends"], of: Below(&["crates/borrow/", "crates/lower/", "crates/sema/", "crates/thir/"]), work: 40.0 },
    Check { program: "dream.budget", tests: &["a_question_to_every_implementation_is_asked_once"], of: Below(&["crates/borrow/", "crates/sema/", "crates/thir/"]), work: 12.0 },
    Check { program: "dream.growth", tests: &["constants_that_rest_on_the_same_one_of_every_part"], of: Below(&["crates/borrow/", "crates/sema/", "crates/thir/"]), work: 3.0 },
    Check { program: "dream.generated", tests: &["a_measure_with_an_if_is_proven_whatever_stands_beside_it", "a_loop_is_proven_however_many_variables_stand_beside_it", "what_is_proven_behind_a_loop_is_never_false"], of: Below(&["crates/prove/"]), work: 15.0 },
    Check { program: "dream.generated", tests: &["what_a_function_promises_is_known_for_a_type_that_breaks_the_laws_only_where_it_holds", "a_type_that_breaks_the_laws_of_its_order_proves_nothing_false"], of: Below(&["crates/prove/"]), work: 75.0 },
    Check { program: "dream.growth", tests: &["a_ghost_that_reaches_thousands_of_functions_in_many_files", "circles_of_ghosts_through_thousands_of_functions"], of: Below(&["crates/prove/src/"]), work: 4.0 },
    Check { program: "dream.generated", tests: &["what_is_filled_shows_only_what_lives_as_long"], of: Below(&["crates/borrow/", "crates/lower/", "crates/sema/", "crates/thir/"]), work: 40.0 },
    Check { program: "dream.generated", tests: &["what_a_closure_gives_is_there_when_it_is_read"], of: Below(&["crates/borrow/", "crates/lower/", "crates/sema/"]), work: 20.0 },
    Check { program: "dream.generated", tests: &["what_leaves_a_handler_is_refused_only_where_it_shows_something_of_it"], of: Below(&["crates/borrow/"]), work: 12.0 },
    Check { program: "dream.generated", tests: &["a_job_that_becomes_a_task_goes_back_once_when_the_task_is_over"], of: Below(&["std/task", "crates/borrow/", "crates/lower/"]), work: 30.0 },
    Check { program: "dream.generated", tests: &["what_owns_nothing_is_never_named_as_what_stays"], of: Below(&["crates/borrow/", "crates/lower/"]), work: 8.0 },
    Check { program: "dream.generated", tests: &["what_a_task_shows_is_there_when_it_is_read"], of: Below(&["crates/borrow/", "crates/lower/", "crates/sema/", "std/task.dream", "std/until.dream", "std/cores.dream"]), work: 20.0 },
    Check { program: "dream.generated", tests: &["a_callback_of_a_generic_function_says_what_it_keeps"], of: Below(&["crates/sema/", "crates/thir/", "crates/borrow/"]), work: 40.0 },
    Check { program: "dream.generated", tests: &["a_constant_of_a_trait_is_what_its_type_says"], of: Below(&["crates/sema/", "crates/thir/", "crates/borrow/"]), work: 15.0 },
    Check { program: "dream.generated", tests: &["an_address_says_what_the_name_says"], of: Below(&["crates/sema/", "crates/thir/", "crates/borrow/"]), work: 40.0 },
    Check { program: "dream.generated", tests: &["items_of_an_open_type_end_with_who_gave_them"], of: Below(&["crates/borrow/", "crates/sema/", "crates/thir/"]), work: 40.0 },
    Check { program: "dream.generated", tests: &["fields_of_a_struct_are_told_apart_however_many_it_has"], of: Below(&["crates/borrow/", "crates/thir/"]), work: 12.0 },
    Check { program: "dream.generated", tests: &["ghosts_that_turn_without_end_are_refused_and_no_others"], of: Below(&["crates/prove/src/", "crates/sema/", "crates/thir/"]), work: 10.0 },
    Check { program: "dream.generated", tests: &["a_callback_says_the_same_on_every_way_it_travels"], of: Below(&["crates/sema/", "crates/thir/", "crates/borrow/"]), work: 20.0 },
    Check { program: "dream.generated", tests: &["a_view_ends_where_what_it_shows_is_changed_by_its_address"], of: Below(&["crates/borrow/"]), work: 60.0 },
    Check { program: "dream.generated", tests: &["a_place_behind_a_pointer_is_lent_where_it_lies"], of: Below(&["crates/borrow/", "crates/lower/"]), work: 15.0 },
    Check { program: "dream.generated", tests: &["a_view_of_an_array_lent_as_a_list_lives_as_long_as_the_array", "memory_of_ours_is_followed_under_a_name_of_c"], of: Below(&["crates/sema/", "crates/thir/", "crates/borrow/"]), work: 40.0 },
    Check { program: "dream.orders", tests: &["what_a_lock_does_on_macos_is_right_in_every_order"], of: Below(&["std/lock", "std/orders", "std/rt", "std/sync"]), work: 15.0 },
    Check { program: "dream.orders", tests: &["mistakes_in_what_std_does_without_locks_are_found", "every_order_is_looked_at_once"], of: Below(&["std/", "crates/interp/"]), work: 61.0 },
];

fn program_of(root: &Path, file: &str) -> Option<String> {
    let path = Path::new(file);
    let whole = path.ancestors().skip(1).take_while(|d| d.components().count() > 1).filter(|d| root.join(d).join("main.dream").is_file()).last();
    if let Some(folder) = whole {
        return Some(format!("{}/main.dream", folder.to_str()?));
    }
    let (folder, name) = file.rsplit_once('/')?;
    let source = format!("{folder}/{}.dream", name.split('.').next()?);
    root.join(&source).is_file().then_some(source)
}

fn programs_below(reach: &Reach, folders: &[&str]) -> BTreeSet<String> {
    let of_a_program = |f: &&String| [".dream", ".expect", ".toml", ".lock"].iter().any(|e| f.ends_with(e));
    reach.changed.iter().filter(|f| folders.iter().any(|d| f.starts_with(d))).filter(of_a_program).filter_map(|f| program_of(&reach.root, f)).collect()
}

fn programs_in(reach: &Reach, folder: &str) -> BTreeSet<String> {
    let there = std::fs::read_dir(reach.root.join(folder)).into_iter().flatten().flatten();
    there.filter_map(|f| f.file_name().into_string().ok()).filter(|f| f.ends_with(".dream")).map(|f| format!("{folder}{f}")).collect()
}

fn names_a_closure(text: &str) -> bool {
    let is_one = |line: &str| line.trim_start().strip_prefix("let ").and_then(|l| l.split_once(" = ")).is_some_and(|(_, value)| value.trim_start_matches("move ").starts_with('|'));
    text.lines().any(|l| l.split(['{', ';']).any(is_one))
}

fn concerns(check: &Check, reach: &Reach) -> Option<BTreeSet<String>> {
    match check.of {
        Everything => Some(BTreeSet::new()),
        Compiler => reach.changed.iter().any(|f| is_of_the_compiler(f)).then(BTreeSet::new),
        Below(folders) => reach.changed.iter().any(|f| folders.iter().any(|d| f.starts_with(d))).then(BTreeSet::new),
        Files(folder) => Some(reach.changed.iter().filter(|f| f.starts_with(folder)).cloned().collect()).filter(|f: &BTreeSet<String>| !f.is_empty()),
        All(folder, after) => reach.changed.iter().any(|f| after.iter().any(|d| f.starts_with(d))).then(|| programs_in(reach, folder)),
        WithNamedClosures(folder, after) => reach.changed.iter().any(|f| after.iter().any(|d| f.starts_with(d))).then(|| {
            let is_one = |f: &String| std::fs::read_to_string(reach.root.join(f)).is_ok_and(|text| names_a_closure(&text));
            programs_in(reach, folder).into_iter().filter(is_one).collect()
        }),
        Programs(folders) => Some(programs_below(reach, folders)).filter(|p| !p.is_empty()),
    }
}

fn is_of_the_compiler(file: &str) -> bool {
    let of_a_crate = |rest: &str| rest.split_once('/').is_some_and(|(krate, rest)| !["round", "bench", "dreamfuzz"].contains(&krate) && !rest.starts_with("tests/"));
    file.strip_prefix("crates/").is_some_and(of_a_crate) || ["std/", "packages/", "apps/", "Cargo."].iter().any(|d| file.starts_with(d)) || ["cost", "budget"].iter().any(|t| file == format!("crates/dream/tests/{t}.rs"))
}

fn chosen(reach: &Reach) -> Vec<(&'static Check, BTreeSet<String>)> {
    CHECKS.iter().filter_map(|c| Some((c, concerns(c, reach)?))).collect()
}

fn is_owed(check: &Check, reach: &Reach) -> bool {
    check.tests.contains(&RESTS) || check.tests.is_empty() && OWED.contains(&check.program) && reach.changed.iter().any(|f| WHO_KEEPS.iter().any(|d| f.starts_with(d)))
}

pub fn not_counted(reach: &Reach, counts: bool) -> Option<String> {
    let is_one = !counts && chosen(reach).iter().any(|c| c.0.program == COUNTED && is_owed(c.0, reach));
    is_one.then(|| format!("RED {COUNTED}: what builds keep, or how it is proven, was changed, and this process may not count instructions; {MAY_COUNT}"))
}

fn tests_in(folder: &Path) -> impl Iterator<Item = String> {
    let of = |path: std::path::PathBuf| (path.extension().is_some_and(|e| e == "rs") || path.join("main.rs").is_file()).then(|| path.file_stem().map(|n| n.to_string_lossy().into_owned())).flatten();
    std::fs::read_dir(folder).into_iter().flatten().flatten().filter_map(move |f| of(f.path()))
}

pub fn to_build(reach: &Reach) -> Vec<Vec<String>> {
    let mut tests: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (check, _) in chosen(reach) {
        let (krate, test) = check.program.split_once('.').unwrap_or((check.program, "lib"));
        tests.entry(krate.into()).or_default().insert(test.into());
    }
    for (krate, rest) in reach.changed.iter().filter_map(|f| f.strip_prefix("crates/")?.split_once('/')) {
        let own = reach.root.join("crates").join(krate).join("tests");
        let all = tests.entry(krate.into()).or_default();
        match rest.strip_prefix("tests/") {
            Some(file) if krate == "dream" => all.extend(file.strip_suffix(".rs").filter(|f| !f.contains('/')).map(str::to_owned)),
            _ if krate == "dream" => all.extend(rest.starts_with("src/").then(|| "lib".to_owned())),
            _ => all.extend(tests_in(&own).chain(["lib".into()])),
        }
    }
    tests.retain(|krate, _| reach.root.join("crates").join(krate).join("Cargo.toml").is_file());
    let (of_dream, of_others): (Vec<_>, Vec<_>) = tests.into_iter().partition(|(krate, _)| krate == "dream");
    let build = |some: &[(String, BTreeSet<String>)]| {
        let names: BTreeSet<&String> = some.iter().flat_map(|s| &s.1).filter(|n| *n != "lib").collect();
        let kinds = some.iter().any(|s| s.1.contains("lib")).then_some(["--lib", "--bins"]).into_iter().flatten().map(str::to_owned);
        some.iter().flat_map(|s| ["-p".to_owned(), reach.package(&s.0)]).chain(kinds).chain(names.into_iter().flat_map(|n| ["--test".to_owned(), n.clone()])).collect::<Vec<_>>()
    };
    [build(&of_dream), build(&of_others)].into_iter().filter(|b| !b.is_empty()).collect()
}

fn free(told: &str) -> Option<u64> {
    let kilobytes: u64 = told.lines().nth(1)?.split_whitespace().nth(3)?.parse().ok()?;
    Some(kilobytes >> 20)
}

fn warned(free: u64, target: &Path) -> Option<String> {
    (free < ROOM).then(|| format!("LITTLE ROOM: {free} GB are free where {} is, and a build with its tests wants {ROOM}: a full disk ends tests in ways that look like faults", target.display()))
}

pub fn little_room(target: &Path) -> Option<String> {
    let there = target.ancestors().find(|p| p.is_dir())?;
    let told = std::process::Command::new("df").arg("-Pk").arg(there).output().ok().filter(|o| o.status.success())?;
    warned(free(&String::from_utf8_lossy(&told.stdout))?, target)
}

pub fn forgotten(reach: &Reach) -> Vec<String> {
    let is_known_to_the_records = |f: &&String| f.strip_prefix("crates/prove/src/").is_some_and(|rest| !NOT_IN_RECORDS.iter().any(|n| rest.starts_with(n)));
    let changed = reach.changed.iter().find(is_known_to_the_records).filter(|_| !reach.changed.iter().any(|f| f == "std/dream.proofs"));
    changed.map(|f| format!("RED records of proofs: {f} was changed, so none of them fits any more and every build looks for its proofs again; {RENEW}")).into_iter().collect()
}

fn name_of(check: &Check) -> String {
    let over = match check.of {
        All(folder, _) => format!(" over {}", folder.trim_end_matches('/')),
        WithNamedClosures(folder, _) => format!(" over closures with names in {}", folder.trim_end_matches('/')),
        _ => String::new(),
    };
    format!("{}/{}{over}", check.program, check.tests.first().unwrap_or(&""))
}

fn is_cut(check: &Check, reach: &Reach) -> bool {
    check.program != COUNTED && check.tests.is_empty() && is_owed(check, reach)
}

fn runs_with_all_of_its_program(check: &Check, about: &BTreeSet<String>, reach: &Reach) -> bool {
    about.is_empty() && !check.tests.is_empty() && chosen(reach).iter().any(|(c, _)| c.program == check.program && is_cut(c, reach))
}

pub fn parts(reach: &Reach, programs: &[Program], times: &Times, counts: bool, left_out: &mut Vec<String>) -> Vec<Part> {
    let mut all: Vec<Part> = vec![];
    left_out.extend(reach.changed.iter().any(|f| f.starts_with("crates/opt/src/")).then(|| RANDOM_PROGRAMS.to_owned()));
    for (check, about) in chosen(reach) {
        if runs_with_all_of_its_program(check, &about, reach) {
            continue;
        }
        let Some(program) = programs.iter().find(|p| p.name == check.program) else {
            left_out.push(format!("{} (was not built)", check.program));
            continue;
        };
        let name = name_of(check);
        if check.program == COUNTED && !counts {
            left_out.push(format!("{} (NOT MEASURED: this process may not count instructions; {MAY_COUNT})", name));
            continue;
        }
        let listed = crate::parts::tests_of(program);
        left_out.extend(check.tests.iter().filter(|t| !listed.iter().any(|l| l == *t)).map(|t| format!("{}/{t} (there is no such test any more)", check.program)));
        let tests: Vec<String> = listed.into_iter().filter(|t| check.tests.is_empty() || check.tests.contains(&&**t)).collect();
        if is_cut(check, reach) {
            all.extend(crate::parts::cut(program, tests, times).into_iter().map(|p| Part { name: format!("near:{}", p.name), is_owed: true, ..p }));
            continue;
        }
        let work = if about.is_empty() || matches!(check.of, Files(_) | All(..) | WithNamedClosures(..)) { check.work } else { about.len() as f64 * WORK_OF_A_PROGRAM * tests.len() as f64 };
        all.push(Part { name: format!("near:{}", name.trim_end_matches('/')), program: program.clone(), tests, about: about.into_iter().collect(), is_whole: false, is_ignored: false, is_alone: false, is_owed: is_owed(check, reach), work });
    }
    let whole: BTreeSet<&str> = chosen(reach).into_iter().map(|c| c.0).filter(|c| c.tests.is_empty()).map(|c| c.program).collect();
    let near: Vec<(usize, &Program)> = programs.iter().filter(|p| !whole.contains(&*p.name)).map(|p| (reach.distance(p), p)).filter(|(d, p)| *d == 0 || *d <= NEAR && p.krate != "dream").collect();
    let runs_already = |p: &Program, test: &String| all.iter().any(|a| a.program.name == p.name && a.about.is_empty() && a.tests.contains(test));
    let left_of = |p: &Program| crate::parts::tests_of(p).into_iter().filter(|t| !runs_already(p, t)).collect::<Vec<_>>();
    let mut others: Vec<(usize, Part)> = near.into_iter().flat_map(|(d, p)| crate::parts::cut_with_the_short_ones_together(p, left_of(p), times).into_iter().map(move |part| (d, part))).collect();
    others.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.work.total_cmp(&b.1.work)));
    for (_, part) in others {
        if part.is_alone || part.work > MOST_WORK {
            left_out.push(format!("{} ({:.0} s of work: too long for `near`)", part.name, part.work));
        } else {
            all.push(part);
        }
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;

    fn after(files: &[&str]) -> Reach {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
        Reach::of(&root, files.iter().map(|f| f.to_string()).collect()).unwrap()
    }
    fn names(reach: &Reach) -> Vec<&'static str> {
        chosen(reach).iter().map(|c| c.0.tests.first().copied().unwrap_or(c.0.program)).collect()
    }

    #[test]
    fn a_new_program_is_looked_at_wherever_it_has_to_be_listed() {
        let reach = after(&["tests/run/a_bell_rings_only_without_a_system.dream", "tests/run/a_bell_rings_only_without_a_system.expect"]);
        let found = names(&reach);
        for name in ["programs_run_on_wasm", "every_program_to_run_says_what_it_prints", "programs_run_before_avx", "fast_programs_and_std_run_under_wine", "programs_behave_the_same_everywhere", "every_file_of_the_repository_reads_alike"] {
            assert!(found.contains(&name), "{found:?}");
        }
        assert!(!found.contains(&"programs_do_not_grow"));
    }

    #[test]
    fn a_new_program_to_prove_is_missed_in_the_records_of_work() {
        let reach = after(&["tests/prove/a_place_held_between_two.dream"]);
        let of_proofs: Vec<_> = chosen(&reach).into_iter().filter(|c| c.0.program == "prove.lib").collect();
        assert!(of_proofs.iter().any(|c| c.0.tests.contains(&"testing::program::proofs_take_no_more_work") && c.1.contains("tests/prove/a_place_held_between_two.dream")));
        assert!(to_build(&reach).concat().iter().any(|b| b == "dream-prove"));
    }

    #[test]
    fn a_word_of_a_thread_is_looked_at_after_a_change_of_std_or_of_a_package() {
        for file in ["std/thread.dream", "packages/tls/src/tls/tickets.dream"] {
            assert!(names(&after(&[file])).contains(&"every_word_of_a_thread_has_one_name"), "{file}");
        }
    }

    #[test]
    fn builds_after_edits_are_among_the_first_that_run_after_a_change_of_what_they_rest_on() {
        for file in ["crates/lower/src/cx.rs", "crates/dream/src/rebuild.rs", "crates/borrow/src/lib.rs"] {
            let found = names(&after(&[file]));
            let first = &found[..6.min(found.len())];
            assert!(first.contains(&"edits_that_once_differed_equal_clean_builds") && first.contains(&"programs_with_shaders_are_rebuilt_as_clean_ones"), "{file}: {found:?}");
        }
    }

    #[test]
    fn memory_that_is_closed_is_looked_at_after_a_change_of_who_gives_it_and_who_computes_with_it() {
        for file in ["std/alloc.dream", "std/gone.dream", "std/sys.dream", "crates/lower/src/consts.rs", "crates/lower/src/turns.rs"] {
            assert!(names(&after(&[file])).contains(&"programs_with_much_memory_run_in_every_state_of_closing"), "{file}");
            assert!(names(&after(&[file])).contains(&"a_heap_decides_nothing_by_bytes_that_nobody_wrote"), "{file}");
        }
    }

    #[test]
    fn a_changed_module_of_std_runs_its_tests_in_a_program_and_in_the_interpreter() {
        let reach = after(&["std/alloc.dream"]);
        for test in ["std_modules", "std_does_nothing_undefined_in_its_tests"] {
            assert!(chosen(&reach).iter().any(|c| c.0.tests.contains(&test) && c.1.iter().eq(["std/alloc.dream"])), "{test}");
        }
        assert!(to_build(&reach).concat().iter().any(|b| b == "promises"));
    }

    #[test]
    fn a_change_of_the_compiler_is_held_against_its_budgets() {
        let found = names(&after(&["crates/opt/src/lib.rs"]));
        assert!(found.contains(&"programs_do_not_grow") && found[..3].contains(&COUNTED) && !found.contains(&"programs_run_on_wasm"));
        let built = to_build(&after(&["crates/opt/src/lib.rs"])).concat();
        assert!(["dream-opt", "budget", "--lib"].iter().all(|a| built.iter().any(|b| b == a)), "{built:?}");
        assert!(found.contains(&"loops_of_few_turns_give_the_same_with_and_without_optimizations"));
        assert!(!names(&after(&["crates/opt/tests/edits.rs"])).contains(&"programs_do_not_grow"));
        assert!(["std/alloc.dream", "crates/opt/src/lib.rs"].iter().all(|file| chosen(&after(&[file])).iter().any(|c| c.0.tests.contains(&"chains_cost_what_loops_cost"))));
    }

    #[test]
    fn what_a_program_may_weigh_is_asked_first() {
        for file in ["packages/gpu/src/gpu/direct.dream", "std/vec.dream", "crates/codegen/src/lib.rs", "crates/opt/src/lib.rs", "crates/lower/src/lib.rs"] {
            assert_eq!(names(&after(&[file]))[0], "programs_do_not_grow", "{file}");
        }
        for file in ["packages/gpu/src/gpu/direct.dream", "std/vec.dream", "crates/codegen/src/lib.rs"] {
            assert!(names(&after(&[file]))[..6].contains(&"programs_stay_within_their_sizes"), "{file}");
        }
    }

    #[test]
    fn a_change_of_the_texts_for_the_card_is_held_against_their_list() {
        for file in ["crates/gpu/src/text.rs", "packages/gpu/src/gpu/web.dream", "tests/web/kept.expect"] {
            assert!(names(&after(&[file])).contains(&"a_function_of_a_shader_stays_a_function"), "{file}");
        }
    }

    #[test]
    fn a_change_of_what_draws_on_a_card_is_held_against_random_scenes() {
        for file in ["packages/gpu/src/gpu/vulkan.dream", "crates/gpu/src/text.rs", "std/shader.dream"] {
            assert!(names(&after(&[file])).contains(&"scenes_are_drawn_as_the_processor_works_them_out"), "{file}");
        }
    }

    #[test]
    fn a_change_of_the_package_for_cards_counts_what_is_given_back() {
        for file in ["packages/gpu/src/gpu/direct.dream", "packages/gpu/src/gpu/metal.dream", "tests/foreign/linux/direct3d/stand_in.c"] {
            assert!(chosen(&after(&[file])).iter().take(3).any(|c| c.0.tests.contains(&"all_that_a_program_takes_of_a_card_is_given_back")), "{file}");
        }
    }

    #[test]
    fn a_changed_pass_is_followed_change_by_change() {
        let reach = after(&["crates/opt/src/skips.rs", "crates/opt/tests/skips.rs"]);
        let found = chosen(&reach).into_iter().find(|c| c.0.program == "opt.alone").unwrap();
        assert_eq!(found.1.iter().collect::<Vec<_>>(), ["crates/opt/src/skips.rs"]);
        assert!(!chosen(&after(&["crates/opt/tests/skips.rs"])).iter().any(|c| c.0.program == "opt.alone"));
    }

    #[test]
    fn a_disk_that_is_almost_full_is_named_before_the_build() {
        let told = |kilobytes: u64| format!("Filesystem 1024-blocks Used Available Capacity Mounted on\n/dev/root 160000000 1 {kilobytes} 90% /home\n");
        assert_eq!([19 << 20, (20 << 20) - 1, 20 << 20].map(|k| free(&told(k))), [Some(19), Some(19), Some(20)]);
        assert_eq!(free("Filesystem\n"), None);
        assert!(warned(19, Path::new("/a/target")).is_some_and(|w| w.contains("19 GB") && w.contains("/a/target")) && warned(20, Path::new("/a/target")).is_none());
    }

    #[test]
    fn what_goes_back_too_early_is_looked_for_before_the_time_is_over() {
        for file in ["crates/lower/src/scan.rs", "crates/borrow/src/regions.rs"] {
            assert!(names(&after(&[file]))[..3].contains(&"a_callback_is_lent_nothing_that_ends_whichever_way_it_goes"), "{file}");
        }
    }

    #[test]
    fn programs_that_hand_closures_on_by_name_run_first_after_a_change_of_who_checks_them() {
        assert!(["let f = move || { a() };", "{ let x = 1; let f = |n: usize| n; g(f) }"].iter().all(|t| names_a_closure(t)));
        assert!(!["run(|n| n)", "let x = a | b", "let n = xs.map(|x| x)"].iter().any(|t| names_a_closure(t)));
        for file in ["crates/sema/src/body/call.rs", "crates/borrow/src/flow.rs"] {
            let reach = after(&[file]);
            let (check, about) = &chosen(&reach)[0];
            assert!(check.tests == ["programs_to_debug"] && about.len() > 80 && about.contains("tests/run/named_closures_look_at_what_a_turn_made.dream"), "{file}: {about:?}");
        }
    }

    #[test]
    fn a_change_of_who_writes_code_or_looks_at_it_builds_every_program() {
        for file in ["crates/follow/src/whole.rs", "crates/codegen/src/isel.rs", "crates/fast/src/lib.rs"] {
            let reach = after(&[file]);
            let first: Vec<&Check> = chosen(&reach).into_iter().take(12).map(|c| c.0).collect();
            for test in ["right_programs_that_the_check_of_their_code_once_called_wrong", "programs_to_debug", "programs", "small_programs"] {
                assert!(first.iter().any(|c| c.program == "dream.programs" && c.tests.contains(&test)), "{file}: {test}");
            }
            assert!(first.iter().any(|c| c.program == "dream.foreign" && c.tests.is_empty()), "{file}");
        }
    }

    #[test]
    fn a_change_of_what_builds_keep_or_of_who_proves_runs_every_proof_and_every_budget_whatever_time_is_left() {
        for file in ["crates/prove/src/trails.rs", "crates/dream/src/rebuild.rs", "crates/sema/src/reshape.rs", "crates/base/src/kept.rs"] {
            let reach = after(&[file]);
            let owed: BTreeSet<&str> = chosen(&reach).into_iter().filter(|c| is_owed(c.0, &reach)).map(|c| c.0.program).collect();
            assert!(owed.iter().eq(&OWED), "{file}: {owed:?}");
            assert!(not_counted(&reach, false).is_some_and(|r| r.starts_with("RED dream.budget")) && not_counted(&reach, true).is_none(), "{file}");
        }
        let reach = after(&["crates/opt/src/lib.rs"]);
        assert!(not_counted(&reach, false).is_none() && !chosen(&reach).iter().any(|c| is_owed(c.0, &reach)));
        assert!(WHO_KEEPS.iter().all(|w| Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(w).exists() || Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(format!("{w}.rs")).exists()));
    }

    #[test]
    fn a_change_of_std_looks_at_what_std_rests_on_whatever_time_is_left() {
        let is_owed_after = |file: &str| {
            let reach = after(&[file]);
            chosen(&reach).into_iter().any(|c| c.0.tests.contains(&RESTS) && is_owed(c.0, &reach))
        };
        assert!(["std/rt.dream", "std/net.dream", "std/dream.assume"].iter().all(|f| is_owed_after(f)));
        assert!(!is_owed_after("crates/opt/src/lib.rs"));
    }

    #[test]
    fn no_two_checks_write_into_one_log() {
        let mut seen = BTreeSet::new();
        let twice: Vec<String> = CHECKS.iter().map(name_of).filter(|n| !seen.insert(n.clone())).collect();
        assert!(twice.is_empty(), "{twice:?}");
    }

    #[test]
    fn a_test_that_runs_with_all_of_its_program_runs_once() {
        let runs_with_all = |file: &str| {
            let reach = after(&[file]);
            chosen(&reach).iter().filter(|(c, about)| runs_with_all_of_its_program(c, about, &reach)).map(|(c, _)| name_of(c)).collect::<Vec<_>>()
        };
        let ledger = "prove.lib/testing::program::std_is_proven_up_to_its_ledger".to_owned();
        assert!(runs_with_all("crates/prove/src/term.rs").contains(&ledger));
        assert!(!runs_with_all("std/alloc.dream").contains(&ledger));
    }

    #[test]
    fn a_change_of_who_gives_back_runs_every_program_about_heaps() {
        for file in ["std/task.dream", "crates/borrow/src/regions.rs", "crates/lower/src/scan.rs", "crates/sema/src/body/method.rs"] {
            let reach = after(&[file]);
            let heaps = chosen(&reach).into_iter().find(|c| c.0.tests == ["std_modules"] && c.1.contains("tests/heaps/a_lock_is_over.dream"));
            assert!(heaps.is_some_and(|c| c.1.len() > 180 && c.1.iter().all(|p| p.starts_with(HEAPS))), "{file}");
        }
        assert!(!chosen(&after(&["crates/opt/src/lib.rs"])).iter().any(|c| c.1.iter().any(|p| p.starts_with(HEAPS))));
    }

    #[test]
    fn a_change_of_what_names_mean_runs_the_tests_of_packages() {
        let of = |file: &str| chosen(&after(&[file])).iter().any(|c| c.0.program == "dream.packages" && c.0.tests.is_empty());
        assert!(of("crates/sema/src/body/method.rs") && !of("crates/opt/src/lib.rs"));
    }

    #[test]
    fn a_change_of_the_guide_or_of_its_programs_measures_its_texts() {
        let of = |file: &str| names(&after(&[file])).contains(&"guide::tests::notes_have_a_place_and_texts_stay_short");
        assert!(of("crates/dream/src/guide.rs") && of("tests/guide/shaders.dream") && !of("crates/opt/src/lib.rs"));
    }

    #[test]
    fn records_that_no_longer_fit_are_missed() {
        assert_eq!(forgotten(&after(&["crates/prove/src/term.rs"])).len(), 1);
        assert_eq!(forgotten(&after(&["crates/prove/src/term.rs", "std/dream.proofs"])).len() + forgotten(&after(&["crates/prove/src/judge/mod.rs"])).len(), 0);
    }

    #[test]
    fn every_check_names_a_program_of_tests() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        for c in CHECKS {
            let (krate, test) = c.program.split_once('.').unwrap();
            let source = |place: std::path::PathBuf| std::fs::read_to_string(place.with_extension("rs")).or_else(|_| std::fs::read_to_string(place.join("main.rs"))).unwrap();
            for t in c.tests {
                let (module, t) = t.rsplit_once("::").unwrap_or(("", t));
                let place = if test == "lib" { root.join(krate).join("src").join(module.strip_suffix("::tests").unwrap_or(module).replace("::", "/")) } else { root.join(krate).join("tests").join(test) };
                let text = source(place);
                assert!(text.contains(&format!("fn {t}(")), "{} has no test {t}", c.program);
            }
        }
    }
}
