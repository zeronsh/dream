use dream_interp::diff::*;
use dream_opt::{Opts, optimize};

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(default)
}

fn programs(first: u64, count: u64) -> Campaign {
    Campaign { reduce: setting("DREAM_FUZZ_REDUCE", 1) != 0, ..Campaign::new(first, count) }
}
fn kernels(first: u64, count: u64) -> Campaign {
    Campaign { kernels: true, ..programs(first, count) }
}

#[test]
fn generated_programs_survive_the_optimizer() {
    let c = programs(setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 1500));
    c.expect_clean(&|c| {
        check_transform(c, &|m| {
            optimize(m, &Opts { verify: true, ..Opts::from_env() });
        })
    });
}

#[test]
fn generated_kernels_survive_the_optimizer() {
    let c = kernels(setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 1500));
    c.expect_clean(&|c| {
        check_transform(c, &|m| {
            optimize(m, &Opts { verify: true, ..Opts::from_env() });
        })
    });
}

#[test]
fn generated_programs_survive_the_loop_passes() {
    let c = programs(setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 1500));
    c.expect_clean(&|c| check_transform(c, &loops_only));
}

#[test]
fn generated_kernels_survive_the_loop_passes() {
    let c = kernels(setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 1500));
    c.expect_clean(&|c| check_transform(c, &loops_only));
}

#[test]
fn generated_kernels_are_worth_running() {
    let c = Campaign::kernels(0, 600);
    let (mut defined, mut finished, mut vectors, mut bulk, mut gone) = (0, 0, 0, 0, 0);
    for seed in 0..c.count {
        let case = c.case(seed);
        dream_ir::verify::module(&case.module).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", case.module));
        let Ok(r) = well_defined(&case) else { continue };
        defined += 1;
        finished += matches!(r.outcome, dream_interp::Outcome::Returned(_)) as u32;
        let mut m = case.module.clone();
        loops_only(&mut m);
        let bulk_op = |f: &dream_ir::Function| f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(f.insts[*i].op, dream_ir::Inst::MemSet(..) | dream_ir::Inst::MemCopy(..) | dream_ir::Inst::MemMove(..)));
        bulk += m.bodies.iter().flatten().any(bulk_op) as u32;
        let looped = |f: &dream_ir::Function| !dream_ir::cfg::Loops::compute(f, &dream_ir::cfg::Cfg::compute(f)).loops.is_empty();
        gone += !m.bodies.iter().flatten().any(looped) as u32;
        vectors += m.bodies.iter().flatten().any(|f| f.values.iter().any(|v| v.ty.is_vector())) as u32;
    }
    eprintln!("{defined} defined, {finished} finished, {vectors} vectorized, {bulk} with bulk memory operations, {gone} without loops of {}", c.count);
    assert!(defined > 500 && finished > 300 && vectors > 100 && bulk >= 4 && gone >= 15, "{defined} defined, {finished} finished, {vectors} vectorized");
}

fn loops_only(m: &mut dream_ir::Module) {
    let before = m.clone();
    for id in before.bodies.ids() {
        let Some(mut f) = m.bodies[id].take() else { continue };
        for _ in 0..2 {
            dream_opt::loops::optimize(&mut f, &before);
            f.compact();
        }
        m.bodies[id] = Some(f);
    }
}

#[test]
fn chosen_seeds_survive_every_single_pass() {
    let seed = setting("DREAM_FUZZ_SEED", u64::MAX);
    if seed == u64::MAX {
        return;
    }
    for c in [Campaign::new(seed, 1), Campaign::kernels(seed, 1)] {
        let case = c.case(seed);
        if well_defined(&case).is_err() {
            continue;
        }
        let step = |m: &dream_ir::Module, id: dream_ir::FuncId, _: &str, before: &dream_ir::Function, after: &dream_ir::Function| {
            let with = |f: &dream_ir::Function| {
                let mut m = m.clone();
                m.bodies[id] = Some(f.clone());
                run(&m, case.entry, &case.mem, FUZZ_LIMITS)
            };
            refines(&with(before), &with(after))
        };
        let mut m = case.module.clone();
        optimize(&mut m, &Opts { verify: true, validate: Some(&step), ..Opts::from_env() });
    }
}
