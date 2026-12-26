use super::X64;
use super::memory::{INLINE_COPY, INLINE_EQ};
use super::places::scaled_first;
use super::timing::feature;
use super::vector::converts_directly;
use super::wide::has_masks;
use crate::expand::{b1_op, expand_ops, splat_bits};
use crate::walks::{Reach, walked};
use dream_base::FxHashSet;
use dream_cpu::{Cpu, Feature};
use dream_ir::build::Builder;
use dream_ir::*;
use dream_x64::asm::vop;

pub fn expand(f: &Function, cpu: &Cpu, masked: bool) -> Option<Function> {
    let wide = has_masks(cpu) && (masked || f.has_wide_or_masked());
    let walks = walked(f, REACH);
    let placed = scaled_first(walks.as_ref().unwrap_or(f)).or(walks);
    let each = expand_each(placed.as_ref().unwrap_or(f), cpu, wide).or(placed);
    let together = check_conversions_together(each.as_ref().unwrap_or(f), wide).or(each);
    let checked = check_single_conversions(together.as_ref().unwrap_or(f));
    checked.or(together)
}

pub fn before_avx(f: &Function, cpu: &Cpu) -> Option<Function> {
    let whole = expand(f, cpu, false);
    if !whole.as_ref().unwrap_or(f).has_wider_or_masked(HALF) {
        return whole;
    }
    let mut now = whole.unwrap_or_else(|| f.clone());
    let mut part = now.values.iter().map(|v| v.ty.bytes()).max().unwrap_or(0).max(2 * HALF);
    while part > HALF {
        part /= 2;
        now = now.halved_to(part, true, &|_| false);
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
const MOST_TOGETHER: u32 = 8;

fn converts(f: &Function, i: InstId) -> Option<(Type, Type)> {
    match f.insts[i].op {
        Inst::Cast(CastOp::FpToSi, to, v) if to.is_vector() && to.scalar() == Type::I32 => Some((f.ty(v), to)),
        _ => None,
    }
}

fn check_conversions_together(f: &Function, wide: bool) -> Option<Function> {
    let registers = |f: &Function, i: InstId| f.ty(f.insts[i].first).bytes().div_ceil(if wide { 64 } else { 32 });
    let work: Vec<Block> = f.blocks.iter_enumerated().filter(|(_, d)| !d.cold && d.insts.iter().filter(|i| converts(f, **i).is_some()).map(|i| registers(f, *i)).sum::<u32>() > 1).map(|b| b.0).collect();
    let mut new: Option<Function> = None;
    for b in work {
        let f = new.get_or_insert_with(|| f.clone());
        let mut rest = std::mem::take(&mut f.blocks[b].insts);
        let (term, span) = (std::mem::replace(&mut f.blocks[b].term, Term::None), f.blocks[b].term_span);
        let mut cur = b;
        loop {
            let (mut now, mut later, mut open) = (vec![], vec![], vec![]);
            let mut waiting: FxHashSet<Value> = FxHashSet::default();
            let (mut count, mut held) = (0, false);
            for &i in &rest {
                let op = &f.insts[i].op;
                let mut waits = held && !op.is_pure();
                f.operands(op, |v| waits |= waiting.contains(&v));
                let member = converts(f, i).is_some_and(|t| open.first().is_none_or(|o: &InstId| converts(f, *o) == Some(t)));
                if waits || member && count >= MOST_TOGETHER {
                    held |= !op.is_pure();
                    later.push(i);
                    waiting.extend(f.insts[i].results());
                    continue;
                }
                now.push(i);
                if member {
                    count += registers(f, i);
                    open.push(i);
                    waiting.extend(f.insts[i].results());
                }
            }
            if count < 2 {
                f.blocks[cur].insts.extend(rest);
                break;
            }
            f.blocks[cur].insts.extend(now);
            cur = check(f, cur, open);
            rest = later;
        }
        f.blocks[cur].term = term;
        f.blocks[cur].term_span = span;
    }
    new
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
    let f = f.halved(true, &|_| false);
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
