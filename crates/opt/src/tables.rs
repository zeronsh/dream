use crate::facts::Fact;
use crate::pm::ModCx;
use dream_base::FxHashMap;
use dream_ir::*;

const MOST_ENTRIES: u64 = 8192;
const MOST_INDICES: usize = 3;

pub type Known = FxHashMap<(GlobalId, Type, u64, u64, u64), Option<Fact>>;

pub fn held(cx: &ModCx, f: &Function, op: &Inst, known: &mut Known, at: impl Fn(Value) -> Fact) -> Option<Fact> {
    let Inst::Load(ty, mut p, off, mem) = *op else { return None };
    if !Fact::tracks(ty) || ty.is_ptr() || mem.has(Mem::VOLATILE) {
        return None;
    }
    let (mut low, mut far, mut step, mut whole, mut indices) = (off as i64, 0u64, 0u64, false, 0);
    let g = loop {
        match f.def_inst(p)? {
            Inst::Addr { base, index, scale, disp } => {
                low = low.checked_add(disp as i64)?;
                p = base;
                if index.is_none() || scale == 0 {
                    continue;
                }
                indices += 1;
                if indices > MOST_INDICES {
                    return None;
                }
                step = gcd(step, scale as u64);
                let i = at(index);
                if i.is_empty() || i.smin < 0 {
                    whole = true;
                    continue;
                }
                low = low.checked_add(i.smin.checked_mul(scale as i64)?)?;
                far = far.saturating_add((i.smax as u64 - i.smin as u64).saturating_mul(scale as u64));
            }
            Inst::GlobalAddr(g, at) => {
                low = low.checked_add(at as i64)?;
                break g;
            }
            _ => return None,
        }
    };
    if step == 0 {
        return None;
    }
    let (global, bytes) = (cx.global(g), ty.bytes() as u64);
    let first = if whole || low < 0 { low.rem_euclid(step as i64) as u64 } else { low as u64 };
    let size = global.data.len() as u64 + global.zeroed;
    let last = size.checked_sub(bytes)?.min(if whole { u64::MAX } else { first.saturating_add(far) });
    if global.writable || first > last || (last - first) / step >= MOST_ENTRIES {
        return None;
    }
    *known.entry((g, ty, first, step, last)).or_insert_with(|| {
        let end = last + bytes;
        if global.relocs.iter().any(|r| (r.0 as u64) < end && first < r.0 as u64 + 8) {
            return None;
        }
        let read = |at: u64| (0..bytes).rev().fold(0u64, |v, k| v << 8 | global.data.get((at + k) as usize).copied().unwrap_or(0) as u64);
        let all = (first..=last).step_by(step as usize).map(|at| Fact::constant(ty, read(at)));
        all.reduce(|a, b| a.join(&b))
    })
}

pub fn lasting(f: &Function, v: Value) -> Fact {
    let ty = f.ty(v);
    match f.def_inst(v) {
        Some(Inst::Cast(CastOp::Zext, _, x)) => Fact::unsigned(ty, 0, Fact::top(f.ty(x)).umax),
        Some(Inst::Bin(BinOp::And, _, k)) if f.as_iconst(k).is_some_and(|k| k >= 0) => Fact::unsigned(ty, 0, f.as_iconst(k).unwrap() as u64),
        _ => Fact::top(ty),
    }
}

fn gcd(a: u64, b: u64) -> u64 {
    if a == 0 { b } else { gcd(b % a, a) }
}
