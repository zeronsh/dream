#![cfg(any(all(any(target_arch = "x86_64", target_arch = "riscv64"), target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::BACKENDS;
use dream_interp::diff::{Campaign, check_natives, check_natives_after};
use dream_interp::fuzz::Case;
use dream_ir::Module;
use dream_obj::Target;
use dream_opt::{Opts, optimize};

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
fn for_the_host(m: &mut Module) {
    optimize(m, &Opts { cpu: Target::host().baseline(), ..Opts::default() });
}
fn optimized(c: &Case) -> Result<(), String> {
    check_natives_after(c, &for_the_host, BACKENDS)
}
#[test]
fn random_programs() {
    Campaign::new(first(), count(20000)).expect_clean(&plain);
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
fn edge_cases() {
    Campaign::edges(first(), count(3000)).expect_clean(&plain);
}
#[test]
fn optimized_edge_cases() {
    Campaign::edges(first(), count(1500)).expect_clean(&optimized);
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
    use common::{BACKEND, validate};
    use dream_validate::Report;

    fn proven(campaign: Campaign, optimize: bool, at_least: u64) {
        let report = Report::default();
        Campaign { reduce: false, ..campaign }.expect_clean(&|c| match optimize {
            true => {
                let mut m = c.module.clone();
                for_the_host(&mut m);
                validate(&m, &report)
            }
            false => validate(&c.module, &report),
        });
        println!("{report}");
        let c = report.counts(BACKEND);
        let all = c.proven + c.tested + c.inconclusive;
        assert!(100 * c.proven >= at_least * all, "{report}");
    }

    #[test]
    fn proven_random_programs() {
        proven(Campaign::new(first(), count(60)), false, 38);
    }
    #[test]
    fn proven_optimized_random_programs() {
        proven(Campaign::new(first(), count(40)), true, 16);
    }
    #[test]
    fn proven_loop_kernels() {
        proven(Campaign::kernels(first(), count(100)), false, 75);
    }
    #[test]
    fn proven_optimized_loop_kernels() {
        proven(Campaign::kernels(first(), count(30)), true, 25);
    }
    #[test]
    fn proven_edge_cases() {
        proven(Campaign::edges(first(), count(150)), false, 75);
    }
    #[test]
    fn proven_optimized_edge_cases() {
        proven(Campaign::edges(first(), count(60)), true, 50);
    }
    #[test]
    fn proven_native_programs() {
        proven(Campaign::native(first(), count(60)), false, 25);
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
