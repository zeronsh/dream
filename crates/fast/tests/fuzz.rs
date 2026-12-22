#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"), feature = "arm")))]

mod common;
use common::BACKENDS;
use dream_interp::diff::{Campaign, check_natives, guarded};
use dream_interp::fuzz::Case;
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
fn after_optimizing(c: &Case) -> Result<Case, String> {
    guarded("the optimizer", || {
        let mut c = c.clone();
        optimize(&mut c.module, &Opts { cpu: Target::host().baseline(), ..Opts::default() });
        c
    })
}
fn optimized(c: &Case) -> Result<(), String> {
    after_optimizing(c).map_or(Ok(()), |c| plain(&c))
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
            true => after_optimizing(c).map_or(Ok(()), |c| validate(&c.module, &report)),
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
}
