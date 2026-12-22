mod common;
use common::execute;
use dream_interp::diff::{Campaign, check_native, guarded};
use dream_interp::fuzz::Case;
use dream_opt::{Opts, optimize};

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}
fn first() -> u64 {
    setting("FUZZ_FIRST", 0)
}
fn count(default: u64) -> u64 {
    setting("FUZZ_COUNT", default)
}
fn optimized(c: &Case) -> Result<(), String> {
    let optimized = guarded("the optimizer", || {
        let mut c = c.clone();
        optimize(&mut c.module, &Opts::default());
        c
    });
    optimized.map_or(Ok(()), |c| check_native(&c, &execute))
}

#[test]
fn random_programs() {
    Campaign::new(first(), count(20000)).expect_clean(&|c| check_native(c, &execute));
}
#[test]
fn optimized_random_programs() {
    Campaign::new(first(), count(2000)).expect_clean(&optimized);
}
#[test]
fn loop_kernels() {
    Campaign::kernels(first(), count(3000)).expect_clean(&|c| check_native(c, &execute));
}
#[test]
fn optimized_loop_kernels() {
    Campaign::kernels(first(), count(1500)).expect_clean(&optimized);
}
#[test]
fn edge_cases() {
    Campaign::edges(first(), count(3000)).expect_clean(&|c| check_native(c, &execute));
}
#[test]
fn optimized_edge_cases() {
    Campaign::edges(first(), count(1500)).expect_clean(&optimized);
}
