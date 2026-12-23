use super::edit::Emit;
use super::known::Known;
use super::poly::Poly;
use super::scev::Scev;
use dream_ir::cfg::LoopId;
use dream_ir::*;

struct Share {
    cmp: InstId,
    pre: Block,
    cc: Cc,
    whole: Value,
    by: i64,
    limit: Value,
}

pub fn run(f: &mut Function, k: &mut Known) -> bool {
    let n = k.nest(f);
    let mut found = vec![];
    for (l, shape) in n.shape.iter_enumerated() {
        let Some(shape) = shape else { continue };
        let own = n.loops.loops[l].blocks.iter().filter(|b| n.loops.of[**b] == l);
        let cmps: Vec<InstId> = own.flat_map(|b| &f.blocks[*b].insts).copied().filter(|i| matches!(f.insts[*i].op, Inst::Cmp(..))).collect();
        if cmps.iter().any(|c| compared(f, *c).is_some()) {
            let mut s = Scev::new(f, &n);
            s.focus(l);
            found.extend(cmps.iter().filter_map(|c| share(&mut s, l, shape.pre, *c)));
        }
    }
    for x in &found {
        let ty = f.ty(x.whole);
        let span = f.spans[x.cmp];
        let mut e = Emit::new(f, span);
        let most = e.iconst(ty, (whole(ty) / x.by as u64) as i64);
        let least = e.bin(BinOp::UMin, x.limit, most);
        let limit = e.bini(BinOp::Mul, least, x.by);
        e.append_to(x.pre);
        f.insts[x.cmp].op = Inst::Cmp(x.cc, x.whole, limit);
    }
    if !found.is_empty() {
        k.insts();
    }
    !found.is_empty()
}

fn whole(ty: Type) -> u64 {
    u64::MAX >> (64 - ty.scalar_bits())
}

fn compared(f: &Function, cmp: InstId) -> Option<(Cc, Value, i64, Value)> {
    let Inst::Cmp(cc, a, b) = f.insts[cmp].op else { return None };
    let part = |v: Value| match f.def_inst(v)? {
        Inst::Bin(BinOp::LShr, x, by) => f.as_iconst(by).filter(|k| (1..32).contains(k)).map(|k| (x, 1i64 << k)),
        Inst::Bin(BinOp::UDiv, x, by) => f.as_iconst(by).filter(|k| (2..1 << 31).contains(k)).map(|k| (x, k)),
        _ => None,
    };
    match (cc, part(a), part(b)) {
        (Cc::Ult | Cc::Uge, Some((x, by)), None) => Some((cc, x, by, b)),
        (Cc::Ugt | Cc::Ule, None, Some((x, by))) => Some((cc.swap(), x, by, a)),
        _ => None,
    }
}

fn share(s: &mut Scev, l: LoopId, pre: Block, cmp: InstId) -> Option<Share> {
    let (cc, of, by, limit) = compared(s.f, cmp)?;
    let ty = s.f.ty(of);
    if !matches!(ty, Type::I32 | Type::I64) || s.n.defined_in(l, limit) {
        return None;
    }
    let p = s.poly(of);
    let (_, step) = p.split_iter(l)?;
    step.as_const().filter(|k| *k != 0)?;
    let most = whole(ty) / by as u64;
    let end = most * by as u64;
    let exact = s.range(limit, false).1 <= most as i128;
    (exact || s.range(of, false).1 < end as i128 || ty == Type::I64 && s.prove(l, Cc::Ult, &p, &Poly::konst(end as i64))).then_some(Share { cmp, pre, cc, whole: of, by, limit })
}
