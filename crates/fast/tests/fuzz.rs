#![cfg(any(all(target_arch = "x86_64", target_os = "freebsd"), all(any(target_arch = "x86_64", target_arch = "riscv64"), target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{BACKENDS, RANDOMS, TANGLES};
use dream_interp::diff::{Campaign, Source, check_natives, check_natives_after, means_the_same_here};
use dream_interp::fuzz::Case;
use dream_ir::Module;
use dream_opt::optimize;

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}
fn first() -> u64 {
    match setting("FUZZ_THREADS", 0) {
        0 => {}
        n => dream_base::par::set_threads(n as usize),
    }
    setting("FUZZ_FIRST", 0)
}
fn count(default: u64) -> u64 {
    setting("FUZZ_COUNT", default)
}
fn plain(c: &Case) -> Result<(), String> {
    check_natives(c, BACKENDS)
}
fn is_known(c: &Case) -> bool {
    means_the_same_here(&c.module) && Source::Corners.expected(c).is_ok()
}
fn for_the_host(m: &mut Module) {
    optimize(m, &common::options());
}
fn optimized(c: &Case) -> Result<(), String> {
    check_natives_after(c, &for_the_host, BACKENDS)
}
#[test]
fn random_programs() {
    Campaign::new(first(), count(RANDOMS)).expect_clean(&plain);
}
#[test]
fn optimized_random_programs() {
    Campaign::new(first(), count(2000)).expect_clean(&optimized);
}
#[test]
fn loop_kernels() {
    Campaign::kernels(first(), count(3000)).expect_clean(&plain);
}
#[test]
fn optimized_loop_kernels() {
    Campaign::kernels(first(), count(1500)).expect_clean(&optimized);
}
#[test]
fn loops_in_lanes() {
    Campaign::of(Source::Lanes, first(), count(1500)).expect_clean(&plain);
}
#[test]
fn optimized_loops_in_lanes() {
    Campaign::of(Source::Lanes, first(), count(3000)).expect_clean(&optimized);
}
#[test]
fn edge_cases() {
    Campaign::edges(first(), count(3000)).expect_clean(&plain);
}
#[test]
fn optimized_edge_cases() {
    Campaign::edges(first(), count(1500)).expect_clean(&optimized);
}
#[test]
fn rings() {
    Campaign::rings(first(), count(3000)).expect_clean(&plain);
}
#[test]
fn optimized_rings() {
    Campaign::rings(first(), count(3000)).expect_clean(&optimized);
}
#[test]
fn guarded_programs() {
    Campaign::guarded(first(), count(3000)).expect_clean(&plain);
}
#[test]
fn optimized_guarded_programs() {
    Campaign::guarded(first(), count(3000)).expect_clean(&optimized);
}
#[test]
fn corners() {
    Campaign::corners(first(), count(3000)).expect_clean(&|c| if is_known(c) { plain(c) } else { Ok(()) });
}
#[test]
fn optimized_corners() {
    Campaign::corners(first(), count(1500)).expect_clean(&|c| if is_known(c) { optimized(c) } else { Ok(()) });
}
#[test]
fn tangled_programs() {
    Campaign::tangles(first(), count(TANGLES)).expect_clean(&plain);
}
#[test]
fn optimized_tangled_programs() {
    Campaign::tangles(first(), count(400)).expect_clean(&optimized);
}
#[test]
fn native_programs() {
    Campaign::native(first(), count(6000)).expect_clean(&plain);
}
#[test]
fn optimized_native_programs() {
    Campaign::native(first(), count(1500)).expect_clean(&optimized);
}

#[cfg(target_arch = "x86_64")]
mod proofs {
    use super::*;
    use common::{BACKEND, validate, validate_every_way};
    use dream_validate::Report;

    fn proven(campaign: Campaign, optimize: bool, at_least: u64, undecided: [u64; 2]) {
        let report = Report::default();
        let is_usual = ["FUZZ_FIRST", "FUZZ_COUNT", "FUZZ_CPU"].iter().all(|n| std::env::var_os(n).is_none());
        Campaign { reduce: false, ..campaign.clone() }.expect_clean(&|c| match optimize {
            true => {
                let mut m = c.module.clone();
                for_the_host(&mut m);
                validate(&m, &report)
            }
            false => validate(&c.module, &report),
        });
        let c = report.counts(BACKEND);
        let all = c.proven + c.tested + c.inconclusive;
        assert!(100 * c.proven >= at_least * all, "{report}");
        let [of_the_optimizer, of_debug_code] = undecided;
        let undecided = if BACKEND == "optimizing" { of_the_optimizer } else { of_debug_code };
        let why = report.undecided(BACKEND);
        assert!(!is_usual || c.inconclusive <= undecided, "{} functions of these programs are neither proven nor tested, and there were {undecided}: {why:#?}", c.inconclusive);
        if is_usual && c.inconclusive < undecided {
            use std::io::Write;
            let _ = writeln!(std::io::stdout(), "FEWER: {} functions of {} programs are neither proven nor tested here, and {undecided} is written; it depends on the processors that this machine can run", c.inconclusive, campaign.count);
        }
    }

    #[test]
    fn proven_random_programs() {
        proven(Campaign::new(first(), count(60)), false, 38, [13, 10]);
    }
    #[test]
    fn proven_optimized_random_programs() {
        proven(Campaign::new(first(), count(40)), true, 16, [5, 4]);
    }
    #[test]
    fn proven_loop_kernels() {
        proven(Campaign::kernels(first(), count(100)), false, 75, [4, 4]);
    }
    #[test]
    fn proven_optimized_loop_kernels() {
        proven(Campaign::kernels(first(), count(30)), true, 25, [3, 3]);
    }
    #[test]
    fn proven_edge_cases() {
        proven(Campaign::edges(first(), count(150)), false, 75, [28, 25]);
    }
    #[test]
    fn proven_optimized_edge_cases() {
        proven(Campaign::edges(first(), count(60)), true, 50, [10, 7]);
    }
    #[test]
    fn proven_native_programs() {
        proven(Campaign::native(first(), count(60)), false, 25, [30, 31]);
    }

    #[test]
    #[cfg(target_arch = "x86_64")]
    fn a_function_of_windows_keeps_what_it_saves() {
        let text = "func @f(v0: i32, v1: i32, v2: i32, v3: i32, v4: i32) win64 -> i32 noinline {
b0:
  v5 = add v0, v4
  ret v5
}
func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = load.i32 v0 + 4 align 4
  v3 = call @f(v1, v2, v1, v2, v1)
  v4 = call @f(v2, v1, v3, v2, v2)
  v5 = add v4, v1
  v6 = add v5, v2
  v7 = zext.i64 v6
  ret v7
}
";
        let m = dream_ir::parse::parse_module(text).unwrap();
        let report = Report::default();
        validate(&m, &report).unwrap();
    }

    #[test]
    fn a_volatile_store_that_never_runs_is_no_other_store() {
        let text = "func @f(v0: ptr nonnull deref 64 align 8, v1: b1) -> i64 {
b0:
  v2 = iconst.i8 -1
  store v2, v0 + 40 align 1
  v3 = iconst.b1 1
  br v3, b1, b2
b1:
  v4 = iconst.i64 7
  ret v4
b2:
  store v1, v0 + 15 align 1 volatile
  v5 = iconst.i64 9
  ret v5
}
";
        let m = dream_ir::parse::parse_module(text).unwrap();
        validate(&m, &Report::default()).unwrap();
    }

    fn is_right_every_way(text: &str) {
        let m = dream_ir::parse::parse_module(text).unwrap_or_else(|e| panic!("{e}"));
        validate_every_way(&m, &Report::default()).unwrap();
    }

    #[test]
    fn a_function_of_windows_that_calls_itself_finds_its_registers_again() {
        is_right_every_way("func @f(v0: i64, v1: i64) win64 -> i64 noinline scalar {\nb0:\n  v2 = iconst.i64 0\n  v3 = call @f(v2, v2)\n  v4 = xor v3, v1\n  ret v4\n}\n");
    }

    #[test]
    fn a_copy_of_any_length_may_have_ways_that_leave_the_slot_and_never_run() {
        is_right_every_way("func @f(v0: i64) -> i64 {\n  slot s0 64 align 16\nb0:\n  v1 = slotaddr s0+0\n  v2 = slotaddr s0+32\n  v3 = iconst.i64 7\n  memcopy v1, v2, v0 align 1\n  ret v3\n}\n");
    }

    #[test]
    fn bytes_are_compared_up_to_the_end_of_a_page_also_beside_vectors_too_wide_to_lift() {
        is_right_every_way("func @main(v0: ptr nonnull deref 1024 align 32) -> i64 export {\nb0:\n  v1 = load.i8x32 v0 + 64 align 1\n  v2 = load.i8x32 v0 + 128 align 1\n  v3 = rotl v1, v2\n  store v3, v0 + 192 align 1\n  v4 = iconst.i64 1\n  v5 = load.i64 v0 + 0 align 8\n  v6 = umin v5, v4\n  v7 = addr v0 + 1023\n  v8 = memeq v0, v7, v6\n  v9 = zext.i64 v8\n  ret v9\n}\n");
    }

    #[test]
    fn what_a_pointer_leads_to_does_not_move_arguments_of_c() {
        for (conv, one, last) in [("win64", "ptr align 16", 48), ("sysv", "ptr align 16", 32), ("sysv", "i64 onstack align 16", 40)] {
            let text = format!(
                "func @f(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: {one}, v10: i64) {conv} -> i64 {{
b0:
  v11 = bitcast.i64 v9
  v12 = sub v11, v10
  ret v12
}}
"
            );
            let text = if one.starts_with("ptr") { text.replace("bitcast.i64", "ptrtoint.i64") } else { text.replace("bitcast.i64 v9", "add v9, v0") };
            let m = dream_ir::parse::parse_module(&text).unwrap();
            let places = dream_x64::abi::args(m.decls.raw[0].sig.conv, &m.decls.raw[0].sig.params).places;
            let shadow = if conv == "win64" { 32 } else { 0 };
            assert_eq!(places[10], dream_x64::abi::Place::Stack(last + shadow), "{text}");
            validate(&m, &Report::default()).unwrap();
        }
    }

    #[test]
    fn a_function_without_vectors_is_expanded_alike_for_code_and_proof() {
        let text = "func @main(v0: ptr nonnull deref 1024 align 32) -> i64 noinline export scalar {
  slot s0 40 align 8
  slot s1 8 align 8
  slot s2 16 align 8
b0:
  v1 = iconst.i64 0
  v2 = iconst.i64 64
  v3 = umin v1, v2
  v4 = addr v0 + 128
  memcopy v4, v0, v3 align 1
  v5 = load.i64 v0 + 0 align 8
  v6 = slotaddr s2+0
  store v5, v6 + 8 align 8
  v7 = call @seen(v6)
  v8 = slotaddr s1+0
  store v7, v8 + 0 align 8
  v9 = call @seen(v8)
  v10 = slotaddr s0+0
  store v9, v10 + 32 align 8
  v11 = call @seen(v10)
  v12 = load.i64 v6 + 8 align 8
  v13 = load.i64 v8 + 0 align 8
  v14 = load.i64 v10 + 32 align 8
  v15 = add v12, v13
  v16 = xor v15, v14
  ret v16
}
func @seen(v0: ptr) -> i64 noinline {
b0:
  v1 = ptrtoint.i64 v0
  v2 = iconst.i64 7
  v3 = and v1, v2
  ret v3
}
";
        let m = dream_ir::parse::parse_module(text).unwrap();
        let report = Report::default();
        validate(&m, &report).unwrap();
        assert_eq!(report.counts(BACKEND).failed, 0);
    }

    #[test]
    fn a_call_whose_exits_meet_is_not_taken_for_one_that_is_gone() {
        let text = "sig 0 (i64) -> i64
sig 1 (i16) -> i16 fails ()
global $p0 align 8 x0000000000000000 reloc 0 @f+0
global $p1 align 8 x0000000000000000 reloc 0 @g+0

func @f(v0: i64) -> i64 noinline {
b0:
  v1 = add v0, v0
  ret v1
}
func @g(v0: i16) -> i16 fails () noinline {
b0:
  v1 = iconst.i16 7
  v2 = cmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  fail
}
func @main(v0: ptr nonnull deref 1024 align 32) -> i64 noinline export {
b0:
  v1 = load.i16 v0 + 0 align 2
  v2 = global $p1+0
  v3 = load.ptr v2 + 0 align 8 invariant
  invoke v3:sig1(v1) ok b1(v0) err b2
b1(v4: i16, v5: ptr):
  jump b3
b2:
  jump b3
b3:
  v6 = load.i64 v0 + 8 align 8
  v7 = iconst.i64 0
  v8 = cmp.ult v6, v7
  br v8, b4, b5
b4:
  v9 = global $p0+0
  v10 = load.ptr v9 + 0 align 8 invariant
  v11 = call v10:sig0(v6)
  ret v11
b5:
  ret v7
}
";
        let m = dream_ir::parse::parse_module(text).unwrap();
        let report = Report::default();
        validate(&m, &report).unwrap();
        assert_eq!(report.counts(BACKEND).failed, 0);
    }
}
