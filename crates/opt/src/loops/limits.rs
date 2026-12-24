use super::edit::*;
use super::known::Known;
use super::scev::*;
use dream_ir::cfg::LoopId;
use dream_ir::*;

struct Pair {
    before: Block,
    on: Target,
    stays: bool,
    x: Value,
    compare: InstId,
    known: Value,
    holds: bool,
    limit: Limit,
    pre: Block,
}

enum Limit {
    Below(Value),
    LessBy(Value, i64),
}

pub fn run(f: &mut Function, k: &mut Known) -> bool {
    let n = k.nest(f);
    let hot = n.loops.loops.ids().filter(|l| n.shape[*l].as_ref().is_some_and(|s| !n.cold.contains(s.header.0 as usize)));
    let pairs: Vec<Pair> = hot.flat_map(|l| n.loops.loops[l].blocks.iter().map(move |b| (l, *b))).filter(|(l, b)| n.loops.of[*b] == *l).filter_map(|(l, b)| pair(f, &n, l, b)).collect();
    for p in &pairs {
        join(f, p);
    }
    if pairs.is_empty() {
        return false;
    }
    k.blocks();
    true
}

fn moved(f: &Function, v: Value) -> (Value, i64) {
    match f.def_inst(v) {
        Some(Inst::Bin(BinOp::Add, from, by)) if f.as_iconst(by).is_some() => (from, f.as_iconst(by).unwrap_or(0)),
        _ => (v, 0),
    }
}

fn pair(f: &Function, n: &Nest, l: LoopId, before: Block) -> Option<Pair> {
    let Term::Br { cond: known, then, els, .. } = f.blocks[before].term else { return None };
    if then.block == els.block || n.defined_in(l, known) || const_cond(f, known).is_some() {
        return None;
    }
    let (holds, on, off) = [(true, then, els), (false, els, then)].into_iter().find(|(_, on, off)| {
        n.cfg.preds[on.block] == [before] && matches!(f.blocks[on.block].term, Term::Br { then, els, .. } if then.block != els.block && [then, els].iter().any(|t| t.block == off.block && f.vals[t.args] == f.vals[off.args]))
    })?;
    let inside = on.block;
    let Term::Br { cond, then, els, .. } = f.blocks[inside].term else { return None };
    let harmless = |i: &InstId| f.insts[*i].op.is_pure() && !f.insts[*i].op.may_trap() && !f.insts[*i].op.may_ub();
    if n.loops.of[inside] != l || !f.blocks[inside].insts.iter().all(harmless) {
        return None;
    }
    let stays = els.block == off.block;
    if stays && then.block == off.block {
        return None;
    }
    let Def::Inst(compare, 0) = f.values[cond].def else { return None };
    if !f.blocks[inside].insts.contains(&compare) {
        return None;
    }
    let Inst::Cmp(cc, a, b) = f.insts[compare].op else { return None };
    let cc = if stays { cc } else { cc.negate() };
    let (cc, x, m) = if n.defined_in(l, b) { (cc.swap(), b, a) } else { (cc, a, b) };
    if f.ty(x) != Type::I64 || !n.defined_in(l, x) || n.defined_in(l, m) {
        return None;
    }
    let limit = match cc {
        Cc::Ult => Limit::Below(m),
        Cc::Ule => {
            let Some(Inst::Cmp(cc, whole, least)) = f.def_inst(known) else { return None };
            let least = match if holds { cc } else { cc.negate() } {
                Cc::Ugt => f.as_iconst(least)?.checked_add(1)?,
                Cc::Uge => f.as_iconst(least)?,
                _ => return None,
            };
            let ((from, more), (same, less)) = (moved(f, whole), moved(f, m));
            let by = more.wrapping_sub(less);
            if f.ty(whole) != Type::I64 || from != same || by < 1 || least != by {
                return None;
            }
            Limit::LessBy(whole, by - 1)
        }
        _ => return None,
    };
    let given = match limit {
        Limit::Below(m) => m,
        Limit::LessBy(whole, _) => whole,
    };
    let mut outer = l;
    while let Some(up) = n.loops.loops[outer].parent.some().filter(|up| n.shape[*up].is_some() && ![known, given].iter().any(|v| n.defined_in(*up, *v))) {
        outer = up;
    }
    Some(Pair { before, on, stays, x, compare, known, holds, limit, pre: n.shape[outer].as_ref()?.pre })
}

fn join(f: &mut Function, p: &Pair) {
    let span = f.spans[p.compare];
    let mut e = Emit::new(f, span);
    let none = e.iconst(Type::I64, 0);
    let limit = match p.limit {
        Limit::LessBy(whole, 0) => whole,
        Limit::LessBy(whole, by) => {
            let by = e.iconst(Type::I64, by);
            e.bin(BinOp::USubSat, whole, by)
        }
        Limit::Below(m) => {
            let (yes, no) = if p.holds { (m, none) } else { (none, m) };
            e.select(p.known, yes, no)
        }
    };
    e.append_to(p.pre);
    f.insts[p.compare].op = Inst::Cmp(if p.stays { Cc::Ult } else { Cc::Uge }, p.x, limit);
    f.blocks[p.before].term = Term::Jump(p.on);
}
