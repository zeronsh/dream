mod common;
use common::{backends, can_run};
use dream_cpu::CpuName;
use dream_interp::diff::{Campaign, Source, check_natives, check_natives_after, well_defined};
use dream_interp::fuzz::Case;
use dream_ir::{Inst, Module};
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
fn plain(c: &Case) -> Result<(), String> {
    if can_run(c) { check_natives(c, backends()) } else { Ok(()) }
}
fn optimized(c: &Case) -> Result<(), String> {
    let better = |m: &mut Module| _ = optimize(m, &Opts { cpu: CpuName::WASM.get(), ..Opts::default() });
    if can_run(c) { check_natives_after(c, &better, backends()) } else { Ok(()) }
}

#[test]
fn random_programs() {
    Campaign::new(first(), count(4000)).expect_clean(&plain);
}
#[test]
fn optimized_random_programs() {
    Campaign::new(first(), count(1000)).expect_clean(&optimized);
}
#[test]
fn loop_kernels() {
    Campaign::kernels(first(), count(1000)).expect_clean(&plain);
}
#[test]
fn optimized_loop_kernels() {
    Campaign::kernels(first(), count(500)).expect_clean(&optimized);
}
#[test]
fn loops_in_lanes() {
    Campaign::of(Source::Lanes, first(), count(500)).expect_clean(&plain);
}
#[test]
fn optimized_loops_in_lanes() {
    Campaign::of(Source::Lanes, first(), count(1000)).expect_clean(&optimized);
}
#[test]
fn edge_cases() {
    Campaign::edges(first(), count(1000)).expect_clean(&plain);
}
#[test]
fn optimized_edge_cases() {
    Campaign::edges(first(), count(500)).expect_clean(&optimized);
}
#[test]
fn native_programs() {
    Campaign::native(first(), count(2000)).expect_clean(&plain);
}
#[test]
fn optimized_native_programs() {
    Campaign::native(first(), count(500)).expect_clean(&optimized);
}

#[test]
fn tangled_programs() {
    Campaign::tangles(first(), count(1500)).expect_clean(&plain);
}
#[test]
fn optimized_tangled_programs() {
    Campaign::tangles(first(), count(300)).expect_clean(&optimized);
}

#[test]
fn programs_with_short_pointers() {
    for all in [Campaign::new, Campaign::kernels, Campaign::edges, Campaign::native, Campaign::tangles] {
        all(first(), count(500)).narrow().expect_clean(&plain);
    }
}
#[test]
fn optimized_programs_with_short_pointers() {
    for all in [Campaign::new, Campaign::kernels, Campaign::edges, Campaign::native, Campaign::tangles] {
        all(first(), count(300)).narrow().expect_clean(&optimized);
    }
}

#[test]
fn programs_that_change_stacks_are_run() {
    const LOOKS: u64 = 3000;
    let changes = |m: &Module| m.bodies.iter().flatten().any(|f| f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::SwitchStack { .. }))));
    let mut run = 0;
    for campaign in [Campaign::new(0, 0), Campaign::native(0, 0)] {
        let campaign = campaign.narrow();
        for seed in 0..LOOKS {
            let c = campaign.case(seed);
            if changes(&c.module) && can_run(&c) && well_defined(&c).is_ok() {
                run += 1;
            }
        }
    }
    assert!(run >= 200, "{run} programs that change stacks are run");
}

#[test]
fn most_programs_are_run() {
    const LOOKS: u64 = 400;
    for (name, campaign, least) in [("random", Campaign::new(0, 0), 50), ("kernels", Campaign::kernels(0, 0), 50), ("lanes", Campaign::of(Source::Lanes, 0, 0), 50), ("edges", Campaign::edges(0, 0), 50), ("native", Campaign::native(0, 0), 50), ("tangles", Campaign::tangles(0, 0), 50)] {
        let run = (0..LOOKS).filter(|seed| can_run(&campaign.case(*seed))).count() as u64 * 100 / LOOKS;
        assert!(run >= least, "{run}% of the programs of {name} are run");
    }
}
