#![cfg(any(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use dream_interp::diff::{Campaign, Source, check_natives_after, means_the_same_here};
use dream_interp::fuzz::Case;
use dream_interp::rng::Rng;
use dream_ir::{Callee, Conv, FuncDecl, Inst, Module, Param, Sym, Term};
use dream_opt::optimize;
use std::collections::HashSet;

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}
#[cfg(target_arch = "x86_64")]
fn usable() -> Vec<u8> {
    use dream_x64::{Reg, abi::INT_ARGS};
    [&INT_ARGS[..], &[Reg::RAX, Reg::RBX, Reg::RBP, Reg::R12, Reg::R13, Reg::R14]].concat().iter().map(|r| r.0).collect()
}
#[cfg(target_arch = "aarch64")]
fn usable() -> Vec<u8> {
    use dream_a64::abi::{INT_ARGS, Reg};
    INT_ARGS.iter().map(|r| r.0).chain(Reg::X19.0..=Reg::X26.0).collect()
}

fn chosen_at_random(m: &mut Module) -> usize {
    let mut closed: HashSet<u32> = m.entry.iter().map(|f| f.0).collect();
    closed.extend(m.globals.iter().flat_map(|g| &g.relocs).filter_map(|r| if let Sym::Func(f) = &r.1 { Some(f.0) } else { None }));
    for f in m.bodies.iter().flatten() {
        closed.extend(f.insts.iter().filter_map(|n| if let Inst::FuncAddr(g) = n.op { Some(g.0) } else { None }));
    }
    let mut r = Rng::new(m.bodies.iter().flatten().map(|f| f.values.len() as u64 * 31 + f.insts.len() as u64).fold(7, |h, n| h.wrapping_mul(1_000_003) ^ n));
    const MOST: usize = 8;
    let all = usable();
    let mut changed = 0;
    for id in m.decls.ids() {
        let has_body = m.bodies[id].is_some();
        let d = &mut m.decls[id];
        let counted = |p: &Param| p.ty.is_gpr() && !p.has(Param::CTX);
        let own = has_body && !closed.contains(&id.0) && d.sig.conv == Conv::Dream && !d.attrs.export && !d.attrs.task_entry && !d.attrs.own_stack && !d.attrs.scalar && d.attrs.block.is_none();
        if !own || d.sig.params.iter().any(|p| p.ty.bytes() > 16) || d.sig.params.iter().filter(|p| counted(p)).count() > MOST || r.chance(15) {
            continue;
        }
        let mut left = all.clone();
        d.given = d.sig.params.iter().map(|p| if counted(p) { left.swap_remove(r.below(left.len())) } else { FuncDecl::BY_ORDER }).collect();
        changed += 1;
    }
    changed
}
fn hand_out(m: &mut Module) {
    optimize(m, &common::options());
    chosen_at_random(m);
}

#[test]
fn any_register_may_hold_a_parameter() {
    let count = |n: u64| setting("FUZZ_COUNT", n);
    let first = setting("FUZZ_FIRST", 0);
    let test = |c: &Case| check_natives_after(c, &hand_out, &[&common::execute]);
    Campaign::rings(first, count(3000)).expect_clean(&test);
    Campaign::new(first, count(2000)).expect_clean(&test);
    Campaign::native(first, count(1500)).expect_clean(&test);
    Campaign::tangles(first, count(500)).expect_clean(&test);
    Campaign::corners(first, count(1500)).expect_clean(&|c| if means_the_same_here(&c.module) && Source::Corners.expected(c).is_ok() { test(c) } else { Ok(()) });
}
#[test]
fn many_registers_and_tail_calls_are_tried() {
    let (mut functions, mut tails) = (0, 0);
    for seed in 0..300 {
        let mut m = Campaign::rings(0, 1).case(seed).module;
        optimize(&mut m, &common::options());
        functions += chosen_at_random(&mut m);
        let ends = m.bodies.iter().flatten().flat_map(|f| f.blocks.iter()).filter(|b| matches!(b.term, Term::TailCall(Callee::Func(g), _) if !m.decls[g].given.is_empty()));
        tails += ends.count();
    }
    assert!(functions > 300 && tails > 50, "{functions} functions, {tails} tail calls");
}
