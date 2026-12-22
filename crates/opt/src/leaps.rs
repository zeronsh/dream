use crate::pm::{Body, Change, Pass};
use crate::simplify::is_leaf;
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::*;

pub const LEAP: Pass = Pass { name: "leap", run };

const MAX_STEPS: usize = 8;
const MAX_LEAPS: usize = 16;

fn run(body: &mut Body) -> Change {
    let mut changed = false;
    for _ in 0..MAX_LEAPS {
        let loops = body.loops();
        if loops.loops.is_empty() {
            break;
        }
        let cfg = body.cfg();
        let Some(leap) = loops.loops.ids().find_map(|l| countdown(&body.f, &cfg, &loops, l)) else { break };
        apply(&mut body.f, &cfg, &leap);
        body.invalidate(Change::Cfg);
        changed = true;
    }
    Change::cfg(changed)
}

struct Leap {
    header: Block,
    place: usize,
    wait: usize,
    signed: bool,
    test: Block,
    arrive: Target,
    beside: Vec<(usize, i64)>,
    safe: Vec<InstId>,
}

fn countdown(f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId) -> Option<Leap> {
    let header = loops.loops[l].header;
    let params = &f.blocks[header].params;
    let Term::Br { cond, then, els, .. } = f.blocks[header].term else { return None };
    let (stays, leaves, cc) = match (loops.contains(l, then.block), loops.contains(l, els.block)) {
        (true, false) => (then, els, false),
        (false, true) => (els, then, true),
        _ => return None,
    };
    let Some(Inst::Cmp(k, a, b)) = f.def_inst(cond) else { return None };
    let k = if cc { k.negate() } else { k };
    let (at, end, signed) = match k {
        Cc::Ult => (a, b, false),
        Cc::Ugt => (b, a, false),
        Cc::Slt => (a, b, true),
        Cc::Sgt => (b, a, true),
        _ => return None,
    };
    let place = params.iter().position(|p| *p == at)?;
    if defined_in(f, loops, l, end) || cfg.preds[header].iter().any(|p| matches!(f.blocks[*p].term, Term::Invoke { .. })) {
        return None;
    }
    let safe = if signed { vec![] } else { lockstep(f, cfg, loops, l, place) };
    let calm = |i: &InstId| f.insts[*i].op.is_pure() && !f.insts[*i].op.may_ub() || safe.contains(i);
    let test = stays.block;
    if test == header || cfg.preds[test].len() != 1 || !f.blocks[header].insts.iter().all(calm) || !f.blocks[test].params.is_empty() {
        return None;
    }
    let harmless = |i: &InstId| calm(i) || matches!(f.insts[*i].op, Inst::Load(_, _, _, m) if !m.has(Mem::VOLATILE));
    let Term::Br { cond, then, els, .. } = f.blocks[test].term else { return None };
    if !f.blocks[test].insts.iter().all(harmless) || then.block == els.block {
        return None;
    }
    let (arrive, skip, left) = match f.def_inst(cond)? {
        Inst::Cmp(Cc::Eq, x, z) if f.as_iconst(z) == Some(0) => (then, els, x),
        Inst::Cmp(Cc::Ne, x, z) if f.as_iconst(z) == Some(0) => (els, then, x),
        _ => return None,
    };
    let wait = params.iter().position(|p| *p == left)?;
    if wait == place || f.ty(left) != f.ty(at) || !loops.contains(l, arrive.block) {
        return None;
    }
    let mut now: FxHashMap<Value, Value> = FxHashMap::default();
    let get = |now: &FxHashMap<Value, Value>, v: Value| now.get(&v).copied().unwrap_or(v);
    let mut to = skip;
    for _ in 0..MAX_STEPS {
        let args: Vec<Value> = f.vals[to.args].iter().map(|v| get(&now, *v)).collect();
        if to.block == header {
            let step = |v: Value, by: i64, from: Value| match f.def_inst(v) {
                Some(Inst::Bin(BinOp::Add, x, k)) => get(&now, x) == from && f.as_iconst(k) == Some(by),
                Some(Inst::Bin(BinOp::Sub, x, k)) => get(&now, x) == from && f.as_iconst(k) == Some(-by),
                _ => false,
            };
            if !step(args[place], 1, at) || !step(args[wait], -1, left) {
                return None;
            }
            let mut beside = vec![];
            for (k, v) in args.iter().enumerate().filter(|(k, v)| *k != place && *k != wait && **v != params[*k]) {
                let by = f.def_inst(*v).and_then(|op| match op {
                    Inst::Bin(BinOp::Add, x, c) | Inst::Ck(CkOp::UAdd, x, c) if get(&now, x) == params[k] => f.as_iconst(c),
                    _ => None,
                })?;
                if f.ty(*v) != f.ty(at) {
                    return None;
                }
                beside.push((k, by));
            }
            let counters: Vec<Value> = [at, left].into_iter().chain(beside.iter().map(|b| params[b.0])).collect();
            return unseen(f, header, leaves, &counters).then_some(Leap { header, place, wait, signed, test, arrive, beside, safe });
        }
        let b = to.block;
        if b == test || !loops.contains(l, b) || !f.blocks[b].insts.iter().all(calm) {
            return None;
        }
        let Term::Jump(next) = f.blocks[b].term else { return None };
        now.extend(f.blocks[b].params.iter().copied().zip(args));
        to = next;
    }
    None
}

fn lockstep(f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId, place: usize) -> Vec<InstId> {
    let header = loops.loops[l].header;
    let params = &f.blocks[header].params;
    let next = |v: Value, from: Value| match f.def_inst(v) {
        Some(Inst::Bin(BinOp::Add, x, k) | Inst::Ck(CkOp::UAdd, x, k)) => x == from && f.as_iconst(k) == Some(1),
        _ => false,
    };
    let mut found = vec![];
    for (k, p) in params.iter().enumerate().filter(|(k, p)| *k != place && f.ty(**p) == f.ty(params[place])) {
        let mut checks = vec![];
        let mut together = true;
        for q in &cfg.preds[header] {
            f.successors(*q, |t| {
                if t.block != header {
                    return;
                }
                let (own, at) = (f.vals[t.args][k], f.vals[t.args][place]);
                together &= if loops.contains(l, *q) { next(own, *p) && next(at, params[place]) } else { f.as_iconst(own).zip(f.as_iconst(at)).is_some_and(|(x, y)| 0 <= x && x <= y) };
                if let Def::Inst(i, 0) = f.values[own].def
                    && matches!(f.insts[i].op, Inst::Ck(..))
                    && !f.blocks[header].insts.contains(&i)
                {
                    checks.push(i);
                }
            });
        }
        if together {
            found.extend(checks);
        }
    }
    found
}

fn defined_in(f: &Function, loops: &Loops, l: LoopId, v: Value) -> bool {
    match f.values[v].def {
        Def::Param(b, _) => loops.contains(l, b),
        Def::Inst(i, _) => loops.loops[l].blocks.iter().any(|b| f.blocks[*b].insts.contains(&i)),
    }
}

fn unseen(f: &Function, header: Block, leaves: Target, counters: &[Value]) -> bool {
    let varying = f.blocks[header].insts.iter().filter(|i| !is_leaf(&f.insts[**i].op)).flat_map(|i| f.insts[*i].results());
    let moved: FxHashSet<Value> = counters.iter().copied().chain(varying).collect();
    if f.vals[leaves.args].iter().any(|v| moved.contains(v)) {
        return false;
    }
    let mut seen: FxHashSet<Block> = FxHashSet::default();
    let mut work = vec![leaves.block];
    while let Some(b) = work.pop() {
        if b == header || !seen.insert(b) {
            continue;
        }
        let mut used = false;
        for i in &f.blocks[b].insts {
            f.operands(&f.insts[*i].op, |v| used |= moved.contains(&v));
        }
        f.term_operands(&f.blocks[b].term, |v| used |= moved.contains(&v));
        if used {
            return false;
        }
        f.successors(b, |t| work.push(t.block));
    }
    true
}

fn apply(f: &mut Function, cfg: &Cfg, leap: &Leap) {
    let (at, left) = (f.blocks[leap.header].params[leap.place], f.blocks[leap.header].params[leap.wait]);
    let ty = f.ty(at);
    f.blocks[leap.test].term = Term::Jump(leap.arrive);
    for i in &leap.safe {
        if let Inst::Ck(op, a, b) = f.insts[*i].op {
            f.insts[*i].op = Inst::Bin(op.wrapping(), a, b);
        }
    }
    let mut leaves = vec![];
    let mut leaf = |f: &mut Function, c: i64| {
        let i = f.make_inst(Inst::Iconst(ty, c), &[ty], Span::NONE);
        leaves.push(i);
        f.insts[i].first
    };
    let zero = leaf(f, 0);
    let top = leaf(f, i64::MAX >> (64 - ty.scalar_bits()));
    let factors: Vec<(i64, Value)> = leap.beside.iter().map(|b| (b.1, leaf(f, b.1))).collect();
    f.blocks[Function::ENTRY].insts.splice(0..0, leaves);
    for &b in &cfg.rpo {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            f.map_operands(i, |v| if v == left { zero } else { v });
        }
        f.map_term_operands(b, |v| if v == left { zero } else { v });
    }
    let mut last = Block::NONE;
    for &p in &cfg.preds[leap.header] {
        if p == last {
            continue;
        }
        last = p;
        let mut edges = vec![];
        f.successors(p, |t| {
            if t.block == leap.header {
                edges.push(t);
            }
        });
        let span = f.blocks[p].term_span;
        let mut sums = vec![];
        for t in edges {
            let (x, w) = (f.vals[t.args][leap.place], f.vals[t.args][leap.wait]);
            let ins = |f: &mut Function, op: Inst, ty: Type| {
                let i = f.make_inst(op, &[ty], span);
                f.blocks[p].insts.push(i);
                f.insts[i].first
            };
            let mut changed: Vec<(usize, Value)> = vec![(leap.wait, zero)];
            for (k, by) in &leap.beside {
                let start = f.vals[t.args][*k];
                let far = if *by == 1 { w } else {
                    let by = factors.iter().find(|x| x.0 == *by).unwrap().1;
                    ins(f, Inst::Bin(BinOp::Mul, w, by), ty)
                };
                changed.push((*k, ins(f, Inst::Bin(BinOp::Add, start, far), ty)));
            }
            let sum = if leap.signed {
                let room = ins(f, Inst::Bin(BinOp::Sub, top, x), ty);
                let far = ins(f, Inst::Cmp(Cc::Ugt, w, room), Type::B1);
                let sum = ins(f, Inst::Bin(BinOp::Add, x, w), ty);
                ins(f, Inst::Select(far, top, sum), ty)
            } else {
                ins(f, Inst::Bin(BinOp::UAddSat, x, w), ty)
            };
            changed.push((leap.place, sum));
            sums.push(changed);
        }
        let mut sums = sums.into_iter();
        let mut vals = std::mem::take(&mut f.vals);
        f.map_targets(p, |t| {
            if t.block != leap.header {
                return t;
            }
            let mut args = vals[t.args].to_vec();
            sums.next().unwrap().into_iter().for_each(|(k, v)| args[k] = v);
            Target { block: t.block, args: vals.extend(args) }
        });
        f.vals = vals;
    }
}
