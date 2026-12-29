use super::X64;
use super::memory::{INLINE_COPY, INLINE_EQ};
use super::judged::judge_after_the_loop;
use super::places::{amounts_cut_once, moved_out, scaled_first};
use super::timing::feature;
use super::vector::converts_directly;
use super::wide::has_masks;
use crate::expand::{b1_op, expand_ops, splat_bits};
use crate::walks::{Reach, walked};
use dream_base::{FxHashMap, FxHashSet};
use dream_cpu::{Cpu, Feature};
use dream_ir::build::Builder;
use dream_ir::floats::Span;
use dream_ir::*;
use dream_x64::asm::vop;

pub fn expand(f: &Function, cpu: &Cpu, masked: bool) -> Option<Function> {
    let wide = has_masks(cpu) && (masked || f.has_wide_or_masked());
    let walks = walked(f, REACH);
    let placed = scaled_first(walks.as_ref().unwrap_or(f)).or(walks);
    let placed = moved_out(placed.as_ref().unwrap_or(f)).or(placed);
    let placed = if cpu.has_avx() { amounts_cut_once(placed.as_ref().unwrap_or(f)) } else { None }.or(placed);
    let placed = lanes_by_quarters(placed.as_ref().unwrap_or(f)).or(placed);
    let each = expand_each(placed.as_ref().unwrap_or(f), cpu, wide).or(placed);
    let (judged, done) = judge_after_the_loop(each.as_ref().unwrap_or(f), wide).unzip();
    let judged = judged.or(each);
    let together = check_conversions_together(judged.as_ref().unwrap_or(f), wide, &done.unwrap_or_default()).or(judged);
    let checked = check_single_conversions(together.as_ref().unwrap_or(f));
    checked.or(together)
}

pub fn before_avx(f: &Function, cpu: &Cpu) -> Option<Function> {
    let whole = expand(f, cpu, false);
    let returns_wider = f.sig.rets.iter().chain(f.sig.errs.iter().flatten()).any(|t| t.bytes() > HALF);
    if !returns_wider && !whole.as_ref().unwrap_or(f).has_wider_or_masked(HALF) {
        return whole;
    }
    let mut now = whole.unwrap_or_else(|| f.clone());
    let mut part = now.values.iter().map(|v| v.ty.bytes()).max().unwrap_or(0).max(2 * HALF);
    while part > HALF {
        part /= 2;
        now = now.halved_to(part, true, &|_, _| false);
    }
    expand_each(&now, cpu, false).or(Some(now))
}

fn wants_check(f: &Function, i: InstId) -> bool {
    let Inst::Cast(o @ (CastOp::FpToSi | CastOp::FpToUi), to @ (Type::I32 | Type::I64), x) = f.insts[i].op else { return false };
    !f.ty(x).is_vector() && !converts_directly(f, x, to, o == CastOp::FpToSi)
}

fn check_single_conversions(f: &Function) -> Option<Function> {
    if f.attrs.is_small() || f.attrs.cold {
        return None;
    }
    let work: Vec<Block> = f.blocks.iter_enumerated().filter(|(_, d)| !d.cold && d.insts.iter().any(|i| wants_check(f, *i))).map(|b| b.0).collect();
    if work.is_empty() {
        return None;
    }
    let mut f = f.clone();
    for b in work {
        let all = std::mem::take(&mut f.blocks[b].insts);
        let (term, span) = (std::mem::replace(&mut f.blocks[b].term, Term::None), f.blocks[b].term_span);
        let mut cur = b;
        for i in all {
            if wants_check(&f, i) {
                cur = check_single(&mut f, cur, i);
            } else {
                f.blocks[cur].insts.push(i);
            }
        }
        f.blocks[cur].term = term;
        f.blocks[cur].term_span = span;
    }
    Some(f)
}

fn check_single(f: &mut Function, b: Block, i: InstId) -> Block {
    let (op, result) = (f.insts[i].op, f.insts[i].first);
    let Inst::Cast(o, to, v) = op else { unreachable!() };
    let (repair, join) = (f.blocks.push(BlockData::default()), f.blocks.push(BlockData::default()));
    f.blocks[repair].cold = true;
    let mut x = Builder::at(f, b);
    let signed = o == CastOp::FpToSi;
    let wide = if signed { to } else { Type::I64 };
    let from = x.f.ty(v);
    let power = 2f64.powi(wide.scalar_bits() as i32 - 1);
    let limit = x.ins(Inst::Fconst(from, if from == Type::F32 { (power as f32).to_bits() as u64 } else { power.to_bits() }));
    let worst = x.iconst(wide, if wide == Type::I32 { i32::MIN as i64 } else { i64::MIN });
    let fits = x.ins(Inst::Fcmp(Fcc::Lt, v, limit));
    let whole = x.cast(CastOp::FpToSi, wide, v);
    let raw = x.ins(Inst::Select(fits, whole, worst));
    let missed = match (signed, to) {
        (true, _) => x.cmp(Cc::Eq, raw, worst),
        (false, Type::I64) => {
            let zero = x.iconst(wide, 0);
            x.cmp(Cc::Slt, raw, zero)
        }
        _ => {
            let most = x.iconst(wide, u32::MAX as i64);
            x.cmp(Cc::Ugt, raw, most)
        }
    };
    let found = if wide == to { raw } else { x.cast(CastOp::Trunc, to, raw) };
    x.br(missed, repair, &[], join, &[found]);
    if let Term::Br { hint, .. } = &mut x.f.blocks[b].term {
        *hint = Hint::Unlikely;
    }
    x.switch_to(repair);
    let right = x.ins(op);
    x.jump(join, &[right]);
    x.f.values[result].def = Def::Param(join, 0);
    x.f.blocks[join].params.push(result);
    join
}

const HALF: u32 = 16;
const REACH: Reach = Reach { scales: true, folds: true, farthest: i32::MAX as i64 };
const QUARTER: usize = 16;
const FEWEST_LANES: usize = 3;

fn puts_a_lane_far(f: &Function, i: InstId) -> bool {
    matches!(f.insts[i].op, Inst::Insert(a, ..) if f.ty(a).bytes() as usize > QUARTER && f.ty(a).scalar() != Type::B1)
}

fn lanes_by_quarters(f: &Function) -> Option<Function> {
    let work: Vec<Block> = f.blocks.iter_enumerated().filter(|(_, d)| d.insts.iter().filter(|i| puts_a_lane_far(f, **i)).count() >= FEWEST_LANES).map(|b| b.0).collect();
    if work.is_empty() {
        return None;
    }
    let mut uses = vec![0u32; f.values.len()];
    for d in f.blocks.iter() {
        d.insts.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| uses[v.0 as usize] += 1));
        f.term_operands(&d.term, |v| uses[v.0 as usize] += 1);
    }
    let mut new = f.clone();
    let mut any = false;
    for b in work {
        let here: FxHashSet<InstId> = f.blocks[b].insts.iter().copied().filter(|i| puts_a_lane_far(f, *i)).collect();
        let mut taken: FxHashSet<InstId> = FxHashSet::default();
        for &i in f.blocks[b].insts.iter().rev().filter(|i| here.contains(i)) {
            if taken.contains(&i) {
                continue;
            }
            let ty = f.ty(f.insts[i].first);
            let mut lanes = vec![None; ty.lanes() as usize];
            let (mut at, mut chain) = (i, vec![]);
            let base = loop {
                let Inst::Insert(from, x, k) = f.insts[at].op else { unreachable!() };
                lanes[k as usize].get_or_insert(x);
                match f.values[from].def {
                    Def::Inst(j, _) if here.contains(&j) && uses[from.0 as usize] == 1 => {
                        chain.push(j);
                        at = j;
                    }
                    _ => break from,
                }
            };
            taken.extend(&chain);
            let rest = match f.def_inst(base) {
                Some(Inst::Vconst(_, c)) => f.consts[c].to_vec(),
                Some(Inst::Splat(_, x)) => {
                    lanes.iter_mut().for_each(|l| *l = l.or(Some(x)));
                    vec![0; ty.bytes() as usize]
                }
                _ if lanes.iter().all(|l| l.is_some()) => vec![0; ty.bytes() as usize],
                _ => continue,
            };
            if join_quarters(&mut new, b, i, lanes, rest) {
                new.blocks[b].insts.retain(|j| !chain.contains(j));
                any = true;
            }
        }
    }
    any.then_some(new)
}

fn join_quarters(f: &mut Function, b: Block, i: InstId, mut lanes: Vec<Option<Value>>, mut rest: Vec<u8>) -> bool {
    let ty = f.ty(f.insts[i].first);
    let size = ty.scalar_bytes() as usize;
    for (k, lane) in lanes.iter_mut().enumerate() {
        let known = match lane.and_then(|x| f.def_inst(x)) {
            Some(Inst::Iconst(_, c)) => Some(c as u64),
            Some(Inst::Fconst(_, c)) => Some(c),
            _ => None,
        };
        if let Some(c) = known {
            rest[k * size..(k + 1) * size].copy_from_slice(&c.to_le_bytes()[..size]);
            *lane = None;
        }
    }
    let set: Vec<Value> = lanes.iter().flatten().copied().collect();
    if set.len() < FEWEST_LANES || set.iter().all(|x| *x == set[0]) {
        return false;
    }
    let float = |x: Value| match f.def_inst(x) {
        Some(Inst::Cast(CastOp::Bitcast, _, y)) if f.ty(y).is_float() && !f.ty(y).is_vector() => Some(y),
        _ => None,
    };
    let own = match set.iter().map(|x| float(*x)).collect::<Option<Vec<Value>>>() {
        Some(first) => {
            lanes.iter_mut().for_each(|l| *l = l.and_then(float));
            f.ty(first[0])
        }
        None => ty.scalar(),
    };
    let (whole, quarter) = (own.vec(ty.lanes()), own.vec((QUARTER / size) as u32));
    let last = Builder::before(f, b, i, |x| {
        let mut parts: Vec<Value> = lanes
            .chunks(QUARTER / size)
            .zip(rest.chunks(QUARTER))
            .map(|(lanes, rest)| {
                let full = lanes.iter().all(|l| l.is_some());
                let start = if full { x.ins(Inst::Splat(quarter, lanes[0].unwrap())) } else { x.vconst(quarter, rest) };
                lanes.iter().enumerate().skip(full as usize).filter_map(|(k, l)| Some((k, (*l)?))).fold(start, |v, (k, l)| x.ins(Inst::Insert(v, l, k as u8)))
            })
            .collect();
        loop {
            let lanes = x.f.ty(parts[0]).lanes() * 2;
            let order = x.f.consts.push((0..lanes as u8).collect());
            if parts.len() == 2 && whole == ty {
                return Inst::Shuffle(parts[0], parts[1], order);
            }
            parts = parts.chunks(2).map(|c| x.ins(Inst::Shuffle(c[0], c[1], order))).collect();
            if parts.len() == 1 {
                return Inst::Cast(CastOp::Bitcast, ty, parts[0]);
            }
        }
    });
    f.insts[i].op = last;
    true
}

const MOST_TOGETHER: u32 = 8;

pub fn converts(f: &Function, i: InstId, wide: bool) -> Option<(Type, Type)> {
    let known = |s: Span| s.below(32) || wide && Span { nan: false, ..s }.below(32);
    match f.insts[i].op {
        Inst::Cast(CastOp::FpToSi, to, v) if to.is_vector() && to.scalar() == Type::I32 && !known(floats::span(f, v)) => Some((f.ty(v), to)),
        _ => None,
    }
}
pub fn registers(f: &Function, i: InstId, wide: bool) -> u32 {
    f.ty(f.insts[i].first).bytes().div_ceil(if wide { 64 } else { 32 })
}

fn check_conversions_together(f: &Function, wide: bool, done: &[Block]) -> Option<Function> {
    let least = if wide { 1 } else { 2 };
    let work: Vec<Block> = f.blocks.iter_enumerated().filter(|(b, d)| !d.cold && !done.contains(b) && d.insts.iter().filter(|i| converts(f, **i, wide).is_some()).map(|i| registers(f, *i, wide)).sum::<u32>() >= least).map(|b| b.0).collect();
    let mut new: Option<Function> = None;
    for b in work {
        let f = new.get_or_insert_with(|| f.clone());
        let mut rest = std::mem::take(&mut f.blocks[b].insts);
        let (written, mut order) = (rest.clone(), vec![]);
        let (term, span) = (std::mem::replace(&mut f.blocks[b].term, Term::None), f.blocks[b].term_span);
        let mut cur = b;
        loop {
            let (mut now, mut later, mut open) = (vec![], vec![], vec![]);
            let mut waiting: FxHashSet<Value> = FxHashSet::default();
            let (mut count, mut held) = (0, false);
            for &i in &rest {
                let op = &f.insts[i].op;
                let mut waits = held && (!op.is_pure() || op.may_ub());
                f.operands(op, |v| waits |= waiting.contains(&v));
                let member = converts(f, i, wide).is_some_and(|t| open.first().is_none_or(|o: &InstId| converts(f, *o, wide) == Some(t)));
                if waits || member && count >= MOST_TOGETHER {
                    held |= !op.is_pure();
                    later.push(i);
                    waiting.extend(f.insts[i].results());
                    continue;
                }
                now.push(i);
                if member {
                    count += registers(f, i, wide);
                    open.push(i);
                    waiting.extend(f.insts[i].results());
                }
            }
            if count < least {
                order.push((rest.clone(), vec![]));
                f.blocks[cur].insts.extend(rest);
                break;
            }
            order.push((now.clone(), open.clone()));
            f.blocks[cur].insts.extend(now);
            cur = check(f, cur, open);
            rest = later;
        }
        why_not_in_order(f, &written, &order).into_iter().for_each(|why| panic!("conversions are checked together, but {why}"));
        f.blocks[cur].term = term;
        f.blocks[cur].term_span = span;
    }
    new
}

fn why_not_in_order(f: &Function, written: &[InstId], parts: &[(Vec<InstId>, Vec<InstId>)]) -> Option<String> {
    let changes = |i: &InstId| !f.insts[*i].op.is_pure();
    let new = || parts.iter().flat_map(|p| p.0.iter().copied());
    if !written.iter().copied().filter(changes).eq(new().filter(changes)) {
        return Some("what reads or writes memory or traps comes in another order".into());
    }
    let mut before: FxHashMap<InstId, u32> = FxHashMap::default();
    let mut passed = 0;
    for i in written {
        before.insert(*i, passed);
        passed += changes(i) as u32;
    }
    let mut missing: FxHashSet<Value> = written.iter().flat_map(|i| f.insts[*i].results()).collect();
    passed = 0;
    for (part, checked) in parts {
        for i in part {
            let op = &f.insts[*i].op;
            let Some(was) = before.remove(i) else { return Some(format!("{op:?} is there twice")) };
            if op.may_ub() && passed < was {
                return Some(format!("{op:?} is done before what it stood behind"));
            }
            let mut is_early = false;
            f.operands(op, |v| is_early |= missing.contains(&v));
            if is_early {
                return Some(format!("{op:?} is done before its operands"));
            }
            passed += changes(i) as u32;
            if !checked.contains(i) {
                f.insts[*i].results().for_each(|v| _ = missing.remove(&v));
            }
        }
        checked.iter().flat_map(|i| f.insts[*i].results()).for_each(|v| _ = missing.remove(&v));
    }
    (!before.is_empty()).then(|| "an instruction is lost".into())
}

fn check(f: &mut Function, b: Block, same: Vec<InstId>) -> Block {
    let to = f.ty(f.insts[same[0]].first);
    let (repair, join) = (f.blocks.push(BlockData::default()), f.blocks.push(BlockData::default()));
    f.blocks[repair].cold = true;
    let old: Vec<(Inst, Value)> = same.iter().map(|i| (f.insts[*i].op, f.insts[*i].first)).collect();
    let mut x = Builder::at(f, b);
    let all = std::mem::take(&mut x.f.blocks[b].insts);
    let Inst::Cast(_, _, first) = old[0].0 else { unreachable!() };
    let from = x.f.ty(first);
    let double = from.scalar() == Type::F64;
    let each = |bytes: &[u8]| bytes.iter().copied().cycle().take(to.lanes() as usize * bytes.len()).collect::<Vec<u8>>();
    let limit = x.vconst(from, &if double { each(&2147483648f64.to_le_bytes()) } else { each(&2147483648f32.to_le_bytes()) });
    let worst = x.vconst(to, &each(&i32::MIN.to_le_bytes()));
    let mut raw: Vec<Value> = vec![];
    for i in all {
        let Some(Inst::Cast(o, _, v)) = same.contains(&i).then(|| x.f.insts[i].op) else {
            x.f.blocks[b].insts.push(i);
            continue;
        };
        let fits = x.ins(Inst::Fcmp(Fcc::Lt, v, limit));
        let fits = if double { x.cast(CastOp::Trunc, to, fits) } else { fits };
        let whole = x.cast(o, to, v);
        raw.push(x.ins(Inst::Select(fits, whole, worst)));
    }
    let mut least = raw.clone();
    while least.len() > 1 {
        least = least.chunks(2).map(|c| if c.len() == 2 { x.bin(BinOp::SMin, c[0], c[1]) } else { c[0] }).collect();
    }
    let hit = x.cmp(Cc::Eq, least[0], worst);
    let bits = x.un(UnOp::MoveMask, hit);
    let none = x.iconst(x.f.ty(bits), 0);
    let hit = x.cmp(Cc::Ne, bits, none);
    x.br(hit, repair, &[], join, &raw);
    if let Term::Br { hint, .. } = &mut x.f.blocks[b].term {
        *hint = Hint::Unlikely;
    }
    x.switch_to(repair);
    let right: Vec<Value> = old.iter().map(|o| x.ins(o.0)).collect();
    x.jump(join, &right);
    for (_, v) in old {
        x.f.values[v].def = Def::Param(join, x.f.blocks[join].params.len() as u32);
        x.f.blocks[join].params.push(v);
    }
    join
}

fn expand_each(f: &Function, cpu: &Cpu, wide: bool) -> Option<Function> {
    if wide || !f.has_wide_or_masked() {
        return expand_ops::<X64>(f, cpu, wide);
    }
    let f = f.halved(true, &|ty, by| by == ByMask::Load && cpu.features.has(Feature::Avx2) && ty.scalar_bytes() >= 4 && ty.bytes() >= 16);
    Some(expand_ops::<X64>(&f, cpu, false).unwrap_or(f))
}

fn small_step(f: &Function, a: Value, b: Value) -> bool {
    let small = |v: Value| match f.def_inst(v) {
        Some(Inst::Cast(CastOp::Zext, to, _)) => to == Type::I64,
        Some(Inst::Iconst(Type::I64, k)) => k >> 32 == 0,
        _ => false,
    };
    small(a) || small(b)
}

pub fn needed(f: &Function, cpu: &Cpu, wide: bool, cold: bool, op: &Inst) -> bool {
    use BinOp::*;
    let known = |n: Value, limit: i64| f.as_iconst(n).is_some_and(|k| (0..=limit).contains(&k));
    match *op {
        Inst::MemCopy(_, _, n, _) | Inst::MemSet(_, _, n, _) => !known(n, INLINE_COPY) && !cold,
        Inst::MemMove(_, _, n, _) => !known(n, INLINE_COPY),
        Inst::MemEq(_, _, n) => !known(n, INLINE_EQ),
        Inst::MemCmp(_, _, n) => !f.as_iconst(n).is_some_and(|k| matches!(k, 0 | 1 | 2 | 4 | 8)),
        Inst::Bin(o, a, b) => {
            let ty = f.ty(a);
            if o == UAddSat && small_step(f, a, b) {
                return true;
            }
            if !ty.is_vector() || o.is_float() {
                return false;
            }
            if ty.scalar() == Type::B1 {
                return b1_op(o).is_none();
            }
            let sb = ty.scalar_bytes();
            let has = |v| feature(v).is_some_and(|x| cpu.features.has(x));
            match o {
                Add | Sub | Mul | And | Or | Xor | AndNot => false,
                Shl | LShr | AShr if splat_bits(f, b).is_some() => false,
                Shl | LShr | AShr | SMulHi | UMulHi if wide && sb == 1 => false,
                Shl | LShr | AShr if sb == 2 => !has(vop::VPSLLVW),
                Shl | LShr | AShr if !cpu.has_avx() => true,
                Shl | LShr => sb < 4,
                AShr => sb < 4 || sb == 8 && !has(vop::VPSRAVQ),
                SMin | SMax | UMin | UMax => sb == 8 && !has(vop::VPMINSQ),
                Rotl | Rotr if sb > 1 && !wide && splat_bits(f, b).is_some_and(|n| n % 8 == 0) => false,
                Rotl | Rotr => sb < 4 || !has(vop::VPROLVD),
                SAddSat | SSubSat | UAddSat | USubSat => sb >= 4,
                SMulHi | UMulHi => matches!(sb, 1 | 8),
                _ => true,
            }
        }
        Inst::Un(o, a) => {
            let ty = f.ty(a);
            let leading = wide && o == UnOp::Clz && ty.is_int() && ty.scalar_bytes() >= 4 && cpu.features.has(Feature::Avx512cd);
            ty.is_vector() && !leading && (matches!(o, UnOp::Clz | UnOp::Ctz) || ty.scalar() == Type::B1 && !matches!(o, UnOp::Not | UnOp::MoveMask | UnOp::Popcnt))
        }
        Inst::Cast(o, to, a) => {
            let (from, to) = (f.ty(a), to);
            if !from.is_vector() || !to.is_vector() {
                return false;
            }
            let (s, t) = (from.scalar(), to.scalar());
            match o {
                CastOp::SiToFp | CastOp::UiToFp if wide && (s == Type::I32 || s == Type::I64 && t == Type::F64) => false,
                CastOp::SiToFp => s != Type::I32,
                CastOp::UiToFp => s != Type::I32 || t != Type::F64,
                CastOp::FpToSi => t != Type::I32,
                CastOp::FpToUi => true,
                _ => false,
            }
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_ir::parse::parse_module;

    #[test]
    fn what_may_not_move_before_a_check_is_told() {
        let m = parse_module("func @f(v0: ptr, v1: i32, v2: i32x4) {\nb0:\n  v3 = load.i32 v0 + 0 align 4\n  v4 = add v3, v1\n  store v4, v0 + 4 align 4\n  v5 = sdiv v1, v4\n  v6 = load.i32 v0 + 8 align 4\n  store v5, v0 + 12 align 4\n  ret\n}\n").unwrap();
        let f = m.bodies[m.find("f").unwrap()].as_ref().unwrap();
        let written = f.blocks[Function::ENTRY].insts.clone();
        let told = |order: &[usize]| why_not_in_order(f, &written, &[(order[..2].iter().map(|k| written[*k]).collect(), vec![]), (order[2..].iter().map(|k| written[*k]).collect(), vec![])]);
        assert_eq!(told(&[0, 1, 2, 3, 4, 5]), None);
        for wrong in [&[0, 1, 3, 2, 4, 5][..], &[0, 1, 4, 2, 3, 5], &[1, 0, 2, 3, 4, 5], &[0, 1, 2, 4, 3], &[0, 1, 1, 2, 3, 4, 5], &[0, 1, 2, 3, 5, 4]] {
            assert!(told(wrong).is_some(), "{wrong:?}");
        }
    }
}
