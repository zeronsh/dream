use dream_interp::diff::*;
use dream_ir::cfg::Loops;
use dream_ir::{FuncId, Function, Term, parse, verify};
use dream_opt::loops::canon::ask_at_the_end_what_is_begun_anyway;
use dream_opt::{Opts, optimize, optimize_with, pass_named};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(default)
}

fn programs(first: u64, count: u64) -> Campaign {
    Campaign { reduce: setting("DREAM_FUZZ_REDUCE", 1) != 0, ..Campaign::new(first, count) }
}
fn edges(first: u64, count: u64) -> Campaign {
    Campaign { source: Source::Edges, ..programs(first, count) }
}
fn kernels(first: u64, count: u64) -> Campaign {
    Campaign { source: Source::Kernels, ..programs(first, count) }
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
fn generated_programs_survive_the_optimizer_for_arm() {
    let (first, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 1000));
    for name in [dream_cpu::APPLE_M1, dream_cpu::ARMV8] {
        let cpu = dream_cpu::Cpu::named(name).unwrap();
        for c in [programs(first, count), kernels(first, count), edges(first, count)] {
            c.expect_clean(&|c| {
                check_transform(c, &|m| {
                    optimize(m, &Opts { verify: true, cpu, ..Opts::from_env() });
                })
            });
        }
    }
}

#[test]
fn generated_programs_survive_the_optimizer_for_wasm32_and_risc_v() {
    let (first, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 1000));
    for (name, narrow) in [("wasm", true), ("wasm-relaxed", true), ("rva23", false)] {
        let cpu = dream_cpu::Cpu::named(name).unwrap();
        for (source, count) in [(Source::Programs, count), (Source::Kernels, 2 * count), (Source::Corners, 4 * count)] {
            let c = Campaign { source, narrow, ..programs(first, count) };
            c.expect_clean(&|c| {
                check_transform_of(source, c, &|m| {
                    optimize(m, &Opts { verify: true, cpu, ..Opts::from_env() });
                })
            });
        }
    }
}

#[test]
fn generated_lanes_survive_the_optimizer_for_every_processor() {
    let (first, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 1000));
    for name in ["x86-64-v2", "x86-64-v3", "alderlake", "znver4", "znver5", "sapphirerapids", "armv8-a", "apple-m1", "neoverse-v1", "rva23", "wasm", "wasm-relaxed"] {
        let cpu = dream_cpu::Cpu::named(name).unwrap();
        let c = Campaign { source: Source::Lanes, narrow: name.starts_with("wasm"), ..programs(first, count) };
        c.expect_clean_by_seed(&|seed, c| {
            let small = seed % 4 == 3;
            let (after, traps_return) = if seed % 4 >= 2 { (AfterTrap::MemoryIsSeen, true) } else { (AfterTrap::NobodyLooks, false) };
            check_transform_for(after, Source::Lanes, c, &|m| drop(optimize(m, &Opts { verify: true, cpu, small, traps_return, ..Opts::from_env() }))).map_err(|e| format!("for {name}{}: {e}", if small { ", small" } else { "" }))
        });
    }
}

#[test]
fn generated_lanes_are_defined_and_computed_in_vectors() {
    const PROGRAMS: u64 = 600;
    let mut few = vec![];
    for (name, least) in [("x86-64-v3", 40), ("znver4", 45), ("armv8-a", 40), ("wasm", 22)] {
        let cpu = dream_cpu::Cpu::named(name).unwrap();
        let c = Campaign { source: Source::Lanes, narrow: name.starts_with("wasm"), ..Campaign::new(0, PROGRAMS) };
        let wide = AtomicU64::new(0);
        c.expect_clean(&|c| {
            Source::Lanes.expected(c)?;
            let mut m = c.module.clone();
            optimize(&mut m, &Opts { verify: true, cpu, ..Opts::default() });
            wide.fetch_add(m.bodies.iter().flatten().any(|f| f.values.iter().any(|v| v.ty.is_vector())) as u64, Relaxed);
            Ok(())
        });
        eprintln!("{} of {PROGRAMS} in vectors for {name}", wide.load(Relaxed));
        few.extend((wide.load(Relaxed) * 100 < least * PROGRAMS).then(|| format!("{} for {name}", wide.load(Relaxed))));
    }
    assert!(few.is_empty(), "computed in vectors of {PROGRAMS}: {few:?}");
}

#[test]
fn generated_edge_cases_survive_the_optimizer() {
    let c = edges(setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 3000));
    c.expect_clean(&|c| {
        check_transform(c, &|m| {
            optimize(m, &Opts { verify: true, ..Opts::from_env() });
        })
    });
}

#[test]
fn generated_reductions_by_lawful_functions_survive_the_optimizer() {
    let c = Campaign::laws(setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 3000));
    for check_laws in [false, true] {
        c.expect_clean(&|c| {
            check_transform(c, &|m| {
                optimize(m, &Opts { verify: true, check_laws, ..Opts::from_env() });
            })
        });
    }
}

#[test]
fn addresses_that_a_function_gives_back_out_of_what_it_is_given_survive_the_optimizer() {
    Campaign::holders(setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 3000)).expect_clean(&|c| {
        check_transform(c, &|m| {
            optimize(m, &Opts { verify: true, ..Opts::from_env() });
        })
    });
}

#[test]
fn generated_reductions_by_lawful_functions_use_every_law() {
    let c = Campaign::laws(0, 1500);
    let (mut wide, mut fewer_steps, mut trapped) = (0, 0, 0);
    for seed in 0..c.count {
        let case = c.case(seed);
        let built = |skip: &[&str]| {
            let mut m = case.module.clone();
            optimize(&mut m, &Opts { verify: true, skip: skip.iter().map(|s| s.to_string()).collect(), ..Opts::default() });
            m
        };
        let (with, without) = (built(&[]), built(&["laws"]));
        let vectors = |m: &dream_ir::Module| m.bodies.iter().flatten().any(|f| f.blocks.iter().any(|b| b.params.iter().any(|p| f.ty(*p).is_vector())));
        let (a, b) = (run(&with, case.entry, &case.mem, FUZZ_LIMITS), run(&without, case.entry, &case.mem, FUZZ_LIMITS));
        wide += (vectors(&with) && !vectors(&without)) as u32;
        fewer_steps += (a.steps * 4 < b.steps) as u32;
        trapped += matches!(a.outcome, dream_interp::Outcome::Trapped(..)) as u32;
    }
    assert!(wide > 25 && fewer_steps > 300 && trapped > 50, "{wide} vectorized, {fewer_steps} with far fewer steps, {trapped} trapped");
}

#[test]
fn generated_corners_survive_the_optimizer() {
    let c = Campaign { source: Source::Corners, ..programs(setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 4000)) };
    c.expect_clean(&|c| {
        check_transform_of(Source::Corners, c, &|m| {
            optimize(m, &Opts { verify: true, ..Opts::from_env() });
        })
    });
}

#[test]
fn generated_guarded_programs_survive_the_optimizer() {
    let c = Campaign::guarded(setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 4000));
    c.expect_clean(&|c| {
        check_transform(c, &|m| {
            optimize(m, &Opts { verify: true, ..Opts::from_env() });
        })
    });
}

#[test]
fn generated_guarded_programs_are_worth_running() {
    let c = Campaign::guarded(0, 1000);
    let (mut trapped, mut returned) = (0, 0);
    for seed in 0..c.count {
        let case = c.case(seed);
        match run(&case.module, case.entry, &case.mem, FUZZ_LIMITS).outcome {
            dream_interp::Outcome::Trapped(..) => trapped += 1,
            dream_interp::Outcome::Returned(_) => returned += 1,
            other => panic!("seed {seed}: {other:?}"),
        }
    }
    assert!(trapped > 250 && returned > 400, "{trapped} trapped, {returned} returned");
}

#[test]
fn variants_of_hard_programs_survive_the_optimizer() {
    let known = programs_in(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/soundness")).into_iter().map(|p| p.1).collect();
    let c = Campaign { source: Source::Mutants, known, ..programs(setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 4000)) };
    c.expect_clean(&|c| {
        check_transform_of(Source::Mutants, c, &|m| {
            optimize(m, &Opts { verify: true, ..Opts::from_env() });
        })
    });
}

#[test]
fn generated_edge_cases_are_worth_running() {
    let c = Campaign::edges(0, 2000);
    let runs: Vec<Run> = (0..c.count).map(|seed| c.case(seed)).map(|c| run(&c.module, c.entry, &c.mem, FUZZ_LIMITS)).collect();
    let count = |f: &dyn Fn(&Run) -> bool| runs.iter().filter(|r| f(r)).count();
    let returned = count(&|r| matches!(r.outcome, dream_interp::Outcome::Returned(_)));
    let trapped = count(&|r| matches!(r.outcome, dream_interp::Outcome::Trapped(..)));
    let seen_before_a_trap = count(&|r| matches!(r.outcome, dream_interp::Outcome::Trapped(..)) && !r.trace.is_empty());
    let undefined = runs.iter().enumerate().find(|r| r.1.outcome.is_ub());
    assert!(undefined.is_none(), "{:?}", undefined.map(|(seed, r)| (seed, r.outcome.clone(), r.at.clone())));
    assert!(returned > 1000 && trapped > 60 && seen_before_a_trap > 10, "{returned} returned, {trapped} trapped, {seen_before_a_trap} after an event");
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
    let (mut defined, mut finished, mut vectors, mut bulk, mut gone, mut nests, mut calm) = (0, 0, 0, 0, 0, 0, 0);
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
        if seed % 4 == 1 {
            nests += 1;
            calm += split_by_size(&m) as u32;
        }
        gone += !m.bodies.iter().flatten().any(looped) as u32;
        vectors += m.bodies.iter().flatten().any(|f| f.values.iter().any(|v| v.ty.is_vector())) as u32;
    }
    eprintln!("{defined} defined, {finished} finished, {vectors} vectorized, {bulk} with bulk memory operations, {gone} without loops of {}; {calm} of {nests} nests with a copy for small sizes", c.count);
    assert!(defined > 500 && finished > 300 && vectors > 100 && bulk >= 4 && gone >= 15, "{defined} defined, {finished} finished, {vectors} vectorized");
}

#[test]
fn generated_corners_are_worth_running() {
    use dream_interp::corners::KINDS;
    let c = Campaign::corners(0, 200 * KINDS.len() as u64);
    let mut defined = vec![0; KINDS.len()];
    for seed in 0..c.count {
        let case = c.case(seed);
        dream_ir::verify::module(&case.module).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", case.module));
        defined[seed as usize % KINDS.len()] += Source::Corners.expected(&case).is_ok() as usize;
    }
    let text: Vec<String> = KINDS.iter().zip(&defined).map(|(k, d)| format!("{} {d}", k.0)).collect();
    eprintln!("well defined of 200: {}", text.join(", "));
    assert!(defined.iter().all(|d| *d > 40), "{}", text.join(", "));
}

fn split_by_size(m: &dream_ir::Module) -> bool {
    m.bodies.iter().flatten().any(|f| f.values.ids().any(|v| matches!(f.def_inst(v), Some(dream_ir::Inst::Bin(dream_ir::BinOp::And, _, k)) if matches!(f.as_iconst(k), Some(0x7fff_ffff | 0x1ff_ffff)))))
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
    let sources = [Campaign::new(seed, 1), Campaign::kernels(seed, 1), Campaign::edges(seed, 1), Campaign::corners(seed, 1)];
    for (c, after_trap) in sources.iter().flat_map(|c| [(c, AfterTrap::NobodyLooks), (c, AfterTrap::MemoryIsSeen)]) {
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
            refines_for(after_trap, &with(before), &with(after))
        };
        let mut m = case.module.clone();
        optimize(&mut m, &Opts { verify: true, validate: Some(&step), traps_return: after_trap == AfterTrap::MemoryIsSeen, ..Opts::from_env() });
    }
}

#[test]
fn generated_loops_with_arms_are_computed_in_vectors() {
    let (mut wide, mut trapped, mut returned) = (0, 0, 0);
    let cpu = dream_cpu::Cpu::named("znver5").unwrap();
    for seed in 0..600 {
        let case = dream_interp::arms::generate(seed);
        let Ok(before) = well_defined(&case) else { continue };
        let mut m = case.module.clone();
        optimize(&mut m, &Opts { verify: true, cpu, ..Opts::default() });
        wide += m.bodies.iter().flatten().any(|f| f.insts.iter().any(|i| matches!(i.op, dream_ir::Inst::Select(c, ..) if f.ty(c).is_vector()))) as u32;
        trapped += matches!(before.outcome, dream_interp::Outcome::Trapped(..)) as u32;
        returned += matches!(before.outcome, dream_interp::Outcome::Returned(_)) as u32;
    }
    assert!(wide > 200 && trapped > 60 && returned > 300, "{wide} in vectors, {trapped} trapped, {returned} returned");
}

#[test]
fn generated_scanners_go_from_state_to_state_without_a_test() {
    let (mut direct, mut trapped, mut returned) = (0, 0, 0);
    for seed in 0..600 {
        let case = dream_interp::scanners::generate(seed);
        let Ok(before) = well_defined(&case) else { continue };
        let mut m = case.module.clone();
        optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[pass_named("promote").unwrap(), pass_named("simplify").unwrap(), pass_named("clean-cfg").unwrap()]);
        let blocks = |m: &dream_ir::Module| m.bodies.iter().flatten().map(|f| dream_ir::cfg::Cfg::compute(f).rpo.len()).sum::<usize>();
        let was = blocks(&m);
        optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[pass_named("join-states").unwrap()]);
        direct += (blocks(&m) > was) as u32;
        trapped += matches!(before.outcome, dream_interp::Outcome::Trapped(..)) as u32;
        returned += matches!(before.outcome, dream_interp::Outcome::Returned(_)) as u32;
    }
    assert!(direct > 200 && trapped > 20 && returned > 300, "{direct} split, {trapped} trapped, {returned} returned");
}

#[test]
fn memory_that_others_change_is_read_once() {
    let many = setting("DREAM_FUZZ", 6000);
    let from = setting("DREAM_FUZZ_FROM", 0);
    for (name, c) in [("kernels", kernels(from, many)), ("programs", programs(from, many)), ("laws", Campaign::laws(from, many)), ("rings", Campaign::rings(from, many)), ("tangles", Campaign::tangles(from, many))] {
        let checked = std::sync::atomic::AtomicU64::new(0);
        c.expect_clean(&|c| {
            let is_checked = check_reads_once(c, &|m| {
                optimize(m, &Opts { verify: true, ..Opts::from_env() });
            })?;
            checked.fetch_add(is_checked as u64, std::sync::atomic::Ordering::Relaxed);
            Ok(())
        });
        let checked = checked.into_inner();
        eprintln!("{name}: {checked} of {many} read no byte twice");
        assert!(checked > many / 50, "{name}: {checked}");
    }
}

#[test]
fn work_on_a_lent_copy_is_done_in_place() {
    let many = setting("DREAM_FUZZ", 600);
    let from = setting("DREAM_FUZZ_FROM", 0);
    let in_place = std::sync::atomic::AtomicU64::new(0);
    let c = |c: &dream_interp::fuzz::Case| {
        let c = on_a_lent_copy(c);
        let optimized = |m: &mut dream_ir::Module| _ = optimize(m, &Opts { verify: true, ..Opts::from_env() });
        check_transform(&c, &optimized)?;
        check_transform_for(AfterTrap::MemoryIsSeen, Source::Programs, &c, &|m| _ = optimize(m, &Opts { verify: true, traps_return: true, ..Opts::from_env() }))?;
        if check_reads_once(&c, &optimized)? {
            let mut m = c.module.clone();
            optimized(&mut m);
            let copies = |m: &dream_ir::Module| m.bodies[c.entry].as_ref().unwrap().slots.iter().any(|s| s.lent);
            in_place.fetch_add(!copies(&m) as u64, std::sync::atomic::Ordering::Relaxed);
        }
        Ok(())
    };
    let mut before = 0;
    for (name, all) in [("kernels", kernels(from, many)), ("programs", programs(from, many)), ("rings", Campaign::rings(from, many)), ("tangles", Campaign::tangles(from, many))] {
        all.expect_clean(&c);
        let now = in_place.load(std::sync::atomic::Ordering::Relaxed);
        eprintln!("{name}: {} of {many} in place", now - before);
        before = now;
    }
    assert!(before > many / 10, "{before}");
}

const NO_NUMBER_IS_ZERO: &str = "
func @main(v0: ptr nonnull deref 1024 align 32) export {
b0:
  v1 = iconst.i64 32
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jump b1(v2)
b1(v4: i64):
  v5 = addr v0 + v4 * 2 + 960
  v6 = load.i16 v5 + 0 align 2
  v7 = zext.i64 v6
  v8 = cmp.ne v7, v2
  check.bounds v8
  v9 = add v4, v3
  v10 = cmp.ult v9, v1
  br v10, b1(v9), b2
b2:
  ret
}
";

#[test]
fn what_is_looked_at_ahead_and_read_again_counts_once() {
    let module = dream_ir::parse::parse_module(NO_NUMBER_IS_ZERO).unwrap();
    let entry = module.find("main").unwrap();
    for zero in [None, Some(960), Some(990), Some(1022)] {
        let mut mem = vec![1; 1024];
        zero.into_iter().for_each(|at| mem[at..at + 2].fill(0));
        let c = on_a_lent_copy(&dream_interp::fuzz::Case { module: module.clone(), entry, mem });
        assert_eq!(check_reads_once(&c, &|m| drop(optimize(m, &Opts { verify: true, ..Opts::from_env() }))), Ok(true), "{zero:?}");
    }
}

fn seen_after_a_trap(source: Source) {
    let known = programs_in(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/soundness")).into_iter().map(|p| p.1).collect();
    let c = Campaign { source, known, ..programs(setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 2000)) };
    c.expect_clean(&|c| {
        check_transform_for(AfterTrap::MemoryIsSeen, source, c, &|m| {
            optimize(m, &Opts { verify: true, traps_return: true, ..Opts::from_env() });
        })
    });
}

#[test]
fn writes_before_a_trap_are_seen_in_programs() {
    seen_after_a_trap(Source::Programs);
}

#[test]
fn writes_before_a_trap_are_seen_in_edge_cases() {
    seen_after_a_trap(Source::Edges);
}

#[test]
fn writes_before_a_trap_are_seen_in_kernels() {
    seen_after_a_trap(Source::Kernels);
}

#[test]
fn writes_before_a_trap_are_seen_in_corners() {
    seen_after_a_trap(Source::Corners);
}

#[test]
fn writes_before_a_trap_are_seen_in_variants_of_hard_programs() {
    seen_after_a_trap(Source::Mutants);
}

#[test]
fn loops_that_are_begun_anyway_may_ask_at_their_end() {
    let (first, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 1000));
    for (name, all) in [("programs", programs(first, count)), ("kernels", kernels(first, count)), ("edges", edges(first, count))] {
        let turned = AtomicU64::new(0);
        for is_optimized in [false, true] {
            all.expect_clean(&|c| {
                check_transform(c, &|m| {
                    if is_optimized {
                        optimize(m, &Opts::from_env());
                    }
                    for f in m.bodies.iter_mut().flatten() {
                        turned.fetch_add(ask_at_the_end_what_is_begun_anyway(f) as u64, Relaxed);
                    }
                    verify::module(m).unwrap_or_else(|e| panic!("{e}"));
                })
            });
        }
        println!("{name}: {} functions turned", turned.load(Relaxed));
        assert!(turned.load(Relaxed) > 0 || name == "edges", "no loop of the {name} was turned");
    }
}

fn header_asks(f: &Function) -> bool {
    let loops = Loops::compute(f, &dream_ir::cfg::Cfg::compute(f));
    let l = loops.loops.iter().next().unwrap();
    let Term::Br { then, els, .. } = f.blocks[l.header].term else { return false };
    f.blocks[l.header].insts.len() < 3 && l.blocks.contains(&then.block) != l.blocks.contains(&els.block)
}

#[test]
fn only_a_loop_that_is_begun_anyway_asks_at_its_end() {
    for (turns, is_turned) in [("iconst.i32 6", true), ("iconst.i32 0", false), ("load.i32 v0 + 0 align 4", false)] {
        let text = format!(
            "func @main(v0: ptr) -> i32 export {{
b0:
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = {turns}
  jump b1(v1, v1)
b1(v4: i32, v5: i32):
  v6 = cmp.ult v4, v3
  br v6, b2, b3
b2:
  v7 = mul v5, v4
  v8 = add v7, v2
  store v8, v0 + 4 align 4
  v9 = add v4, v2
  jump b1(v9, v8)
b3:
  ret v5
}}
"
        );
        let mut m = parse::parse_module(&text).unwrap();
        let f = m.bodies[FuncId(0)].as_mut().unwrap();
        assert!(header_asks(f));
        assert_eq!(ask_at_the_end_what_is_begun_anyway(f), is_turned, "{turns}");
        assert_eq!(header_asks(f), !is_turned, "{turns}");
        verify::module(&m).unwrap();
    }
}
