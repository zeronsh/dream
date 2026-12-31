use crate::flow::Flow;
use crate::live::Live;
use crate::mir::*;
use crate::emitted::Told;
use crate::resolve::{Allocation, Loc, Step};
use crate::{Ctx, check, compile, dump, needs};
use dream_base::BitSet;
use dream_cpu::Cpu;
use dream_interp::fuzz::{Config, generate};
use dream_follow::{Act, Callee, Do, Goes, Spot};
use dream_interp::rng::Rng;
use dream_ir::{FuncId, Module};
use dream_obj::Target;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

const TURNS: u64 = 12;
const PLACES: [(Target, &str); 6] = [(Target::X64_LINUX, "x86-64-v3"), (Target::X64_LINUX, "znver5"), (Target::A64_LINUX, "armv8-a"), (Target::RV64_LINUX, "rv64gc"), (Target::A64_MACOS, "apple-m1"), (Target::X64_WINDOWS, "x86-64-v3")];

thread_local! {
    static SAID: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
    static MOVES: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
    static REGISTERS: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
    static WAYS_OUT: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
    static LOST_HALVES: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
    static LEFT_OUT: Cell<Option<u64>> = const { Cell::new(None) };
}

fn spoiled(a: &Allocation, r: &mut Rng) -> Allocation {
    let mut m = Allocation { loc: a.loc.clone(), steps: a.steps.clone(), before: a.before.clone(), edges: a.edges.clone(), slots: a.slots.clone() };
    let two = |r: &mut Rng, n: usize| (r.below(n), r.below(n));
    for _ in 0..1 + r.below(2) {
        let (places, steps) = (two(r, m.loc.len().max(1)), two(r, m.steps.len().max(1)));
        match r.below(7) {
            0 | 1 if !m.loc.is_empty() => m.loc[places.0] = m.loc[places.1],
            2 if !m.before.is_empty() => {
                let k = two(r, m.before.len()).0;
                m.before[k].2 -= (m.before[k].1 < m.before[k].2) as u32;
            }
            3 if !m.edges.is_empty() => {
                let k = two(r, m.edges.len()).0;
                m.edges[k].0 += (m.edges[k].0 < m.edges[k].1) as u32;
            }
            4 if !m.steps.is_empty() => m.steps[steps.0].src = m.steps[steps.1].src,
            5 if !m.steps.is_empty() => m.steps[steps.0].dst = m.steps[steps.1].dst,
            6 if !m.steps.is_empty() => m.steps.swap(steps.0, steps.1),
            _ => {}
        }
    }
    m
}

pub fn both_find_what_is_spoiled<M: Machine>(f: &MFunc<M>, fl: &Flow, live: &Live, a: &Allocation, avail: RegSet) {
    let mut r = Rng::new((f.insts.len() as u64) << 32 | a.steps.len() as u64);
    for _ in 0..TURNS {
        let m = spoiled(a, &mut r);
        let one = catch_unwind(AssertUnwindSafe(|| check::check(f, fl, live, &m, avail)));
        let other = catch_unwind(AssertUnwindSafe(|| needs::check(f, fl, &m, avail)));
        let (Ok(one), Ok(other)) = (one, other) else { continue };
        assert!(one.is_ok() == other.is_ok(), "{one:?} {other:?}\n{}", dump::dump(f, Some(&m)));
        let mut said = SAID.get();
        said[one.is_ok() as usize] += 1;
        SAID.set(said);
    }
}

fn count(all: &'static std::thread::LocalKey<Cell<[usize; 2]>>, is_found: bool) {
    let mut n = all.get();
    n[is_found as usize] += 1;
    all.set(n);
}
fn effect(steps: &[Step]) -> BTreeMap<Loc, Loc> {
    let mut holds = BTreeMap::new();
    for s in steps {
        let [d, v] = [s.dst, s.src].map(|l| *holds.get(&l).unwrap_or(&l));
        holds.insert(s.dst, v);
        if s.swap {
            holds.insert(s.src, d);
        }
    }
    holds.retain(|to, from| to != from);
    holds
}
pub fn wrong_moves_are_found(steps: &[Step], mut is_found: impl FnMut(&[Step]) -> bool) {
    for k in 0..steps.len() {
        let mut fewer = steps.to_vec();
        fewer.remove(k);
        let mut other = steps.to_vec();
        if let Loc::Reg(r) = &mut other[k].src {
            r.0 ^= 1;
        }
        for wrong in [fewer, other].iter().filter(|s| effect(s) != effect(steps)) {
            count(&MOVES, is_found(wrong));
        }
    }
}
pub fn a_half_that_a_swap_loses_is_found(steps: &[Step], held: impl Fn(&Step) -> u8, mut is_found: impl FnMut(Act) -> bool) {
    for s in steps.iter().filter(|s| s.swap && s.class != Class::Gpr && steps.iter().all(|x| x.dst == s.dst || !x.swap || x.src != s.dst)) {
        let Loc::Reg(r) = s.dst else { continue };
        if steps.iter().filter(|x| x.dst == s.dst).count() == 1 {
            let half = Do::Move { to: Spot::Reg(r.0), from: Spot::Reg(r.0), bytes: held(s) / 2 };
            count(&LOST_HALVES, is_found(Act { at: 0, len: 0, does: vec![half], wide: vec![], goes: Goes::On }));
        }
    }
}
pub fn wrong_registers_are_found<M: Machine>(told: &mut Told, mut is_found: impl FnMut(&Told) -> bool) {
    let (uses, defs) = (told.must_read, told.must_write);
    for r in (0..96u8).filter(|r| (uses | defs) >> r & 1 != 0) {
        let other = r ^ 1;
        if (told.reads | told.writes) >> other & 1 != 0 || (told.uses & defs) >> r & 1 != 0 {
            continue;
        }
        let turned = |set: u128| if set >> r & 1 != 0 { set & !(1 << r) | 1 << other } else { set };
        let wrong = Told { reads: turned(told.reads), writes: turned(told.writes), uses: turned(told.uses), must_read: turned(uses), must_write: turned(defs), rooms: told.rooms.clone() };
        count(&REGISTERS, is_found(&wrong));
    }
}

pub fn wrong_ways_out_are_found(acts: &[Act], is_tail_call: bool, mut is_found: impl FnMut(&[Act]) -> bool) {
    let last = acts.len() - 1;
    let mut plant = |change: &dyn Fn(&mut Vec<Act>)| {
        let mut wrong = acts.to_vec();
        change(&mut wrong);
        count(&WAYS_OUT, is_found(&wrong));
    };
    if let Goes::Call(Callee::Func(f)) | Goes::Leave(Callee::Func(f)) = acts[last].goes {
        let other = Callee::Func(FuncId(f.0 ^ 1));
        plant(&|a| a[last].goes = if is_tail_call { Goes::Leave(other) } else { Goes::Call(other) });
    }
    if let Goes::Through(r) = acts[last].goes {
        plant(&|a| a[last].goes = Goes::Through(r ^ 1));
    }
    for (k, d) in acts[last].does.iter().enumerate() {
        if let Do::Read(r) = *d {
            plant(&|a| a[last].does[k] = Do::Read(r ^ 1));
        }
    }
    for k in (0..last).filter(|_| is_tail_call) {
        if acts[k].does.iter().any(|d| matches!(d, Do::Move { to: Spot::Cell(_), .. })) {
            plant(&|a| drop(a.remove(k)));
        }
    }
}
pub fn an_overwritten_operand_is_found(acts: &[Act], r: Reg, mut is_found: impl FnMut(&[Act]) -> bool) {
    let mut wrong = acts.to_vec();
    wrong.insert(0, Act { at: 0, len: 0, does: vec![Do::Set(r.0)], wide: vec![], goes: Goes::On });
    count(&WAYS_OUT, is_found(&wrong));
}

pub fn leave_one_out<M: Machine>(f: &MFunc<M>, again: &mut BitSet) {
    let Some(seed) = LEFT_OUT.get() else { return };
    let compares: Vec<usize> = (0..f.insts.len()).filter(|i| M::only_compares(&f.insts[*i]) && !again.contains(*i)).collect();
    LEFT_OUT.set(None);
    if !compares.is_empty() {
        again.insert(compares[Rng::new(seed).below(compares.len())]);
        LEFT_OUT.set(Some(seed));
    }
}

fn program(seed: u64) -> Module {
    let how = if seed % 5 == 4 { Config::tangled(seed) } else { Config::varied(seed) };
    generate(seed, &Config { digests: false, newer: false, stacks: false, ..how }).module
}

#[test]
fn a_wrong_place_or_move_or_register_is_found() {
    std::thread::scope(|all| PLACES.map(|(target, name)| all.spawn(move || wrong_ones_are_found(target, name))).map(|t| t.join().unwrap()));
}
fn wrong_ones_are_found(target: Target, name: &str) {
    let cpu = Cpu::named(name).unwrap();
    for seed in 0..60 {
        let m = program(seed);
        for (id, body) in m.bodies.iter_enumerated().filter_map(|(id, b)| Some((id, b.as_ref()?))) {
            compile(&m, id, body, &Ctx { cpu, target, check: true, withheld_registers: seed as u32 % 13, ..Ctx::default() });
        }
    }
    let [refused, taken] = SAID.get();
    println!("{name}: {refused} refused, {taken} taken");
    for (what, all) in [("moves", &MOVES), ("registers", &REGISTERS), ("ways out", &WAYS_OUT)] {
        let [missed, found] = all.get();
        println!("{name}: {found} wrong {what} found, {missed} missed");
        assert!(found > 1000 && missed == 0, "{name}: {found} wrong {what} found, {missed} missed");
    }
    assert!(refused > 1000 && taken > 100, "{name}: {refused} refused, {taken} taken");
}

fn turned_in_a_loop(ty: &str, count: usize) -> Module {
    let all = |of: &dyn Fn(usize) -> String| (0..count).map(of).collect::<String>();
    let loads = all(&|k| format!(" v{} = load.{ty} v0 + {}\n", k + 4, 16 * k));
    let first = all(&|k| format!(", v{}", k + 4));
    let params = all(&|k| format!(", v{}: {ty}", k + 50));
    let turned = all(&|k| format!(", v{}", (k ^ 1) + 50));
    let stores = all(&|k| format!(" store v{}, v0 + {}\n", k + 50, 16 * k));
    let text = format!("func @f(v0: ptr, v1: i64) export {{\nb0:\n v2 = iconst.i64 0\n v3 = iconst.i64 1\n{loads} jump b1(v2{first})\nb1(v90: i64{params}):\n v91 = add v90, v3\n v92 = cmp.ne v91, v1\n br v92, b1(v91{turned}), b2\nb2:\n{stores} ret\n}}\n");
    dream_ir::parse::parse_module(&text).unwrap()
}

#[test]
fn a_swap_that_loses_half_of_a_register_is_found() {
    for (target, name) in PLACES {
        LOST_HALVES.set([0; 2]);
        for (ty, count) in ["f64", "f32x4"].into_iter().flat_map(|ty| (7..=16).map(move |n| (ty, 2 * n))) {
            let m = turned_in_a_loop(ty, count);
            let id = m.find("f").unwrap();
            compile(&m, id, m.bodies[id].as_ref().unwrap(), &Ctx { cpu: Cpu::named(name).unwrap(), target, check: true, ..Ctx::default() });
        }
        let [missed, found] = LOST_HALVES.get();
        assert!(found > 0 && missed == 0, "{name}: {found} lost halves found, {missed} missed");
    }
}

#[test]
fn a_comparison_that_is_missing_stops_the_compiler() {
    for (target, name) in PLACES.into_iter().take(3) {
        let (mut refused, mut taken) = (0, 0);
        for seed in 0..40 {
            let m = program(seed);
            for (id, body) in m.bodies.iter_enumerated().filter_map(|(id, b)| Some((id, b.as_ref()?))) {
                LEFT_OUT.set(Some(seed));
                let done = catch_unwind(AssertUnwindSafe(|| compile(&m, id, body, &Ctx { cpu: Cpu::named(name).unwrap(), target, ..Ctx::default() })));
                if LEFT_OUT.take().is_some() {
                    *(if done.is_err() { &mut refused } else { &mut taken }) += 1;
                }
            }
        }
        println!("{name}: {refused} refused, {taken} taken");
        assert!(refused > 50 && taken * 20 < refused, "{name}: {refused} refused, {taken} taken");
    }
}

fn gives_back<M: crate::machine::Machine>(listed: u128) {
    let own = M::GPRS.union(M::VECS).union(M::MASK_REGS);
    let kept = own.minus(M::clobbered_by(dream_ir::Conv::Dream)).minus(RegSet::of([M::STACK])).inter(M::CALLEE_SAVED.union(RegSet(M::CALLEE_ORDER.iter().fold(0, |all, r| all | 1 << r.0))));
    let named: Vec<String> = kept.minus(RegSet(listed)).iter().map(M::name).collect();
    assert!(!kept.is_empty() && named.is_empty(), "{named:?} are given back and not in `PRESERVED`");
    let lost = M::clobbered_by(dream_ir::Conv::Dream).inter(RegSet(listed)).minus(M::HALF_SAVED);
    assert!(lost.is_empty(), "{:?} are in `PRESERVED` and lost by a call", lost.iter().map(M::name).collect::<Vec<_>>());
}

#[test]
fn all_that_a_function_gives_back_is_among_the_preserved_registers() {
    gives_back::<crate::x64::X64>(dream_x64::abi::PRESERVED.bits() as u128);
    gives_back::<crate::a64::A64>(dream_a64::abi::PRESERVED.0 as u128);
    gives_back::<crate::rv64::Rv64>(dream_rv64::abi::PRESERVED.0 as u128);
}
