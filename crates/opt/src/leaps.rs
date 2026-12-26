use crate::pm::{Body, Change, Pass};
use crate::simplify::is_leaf;
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::claims::Claims;
use dream_ir::*;

pub const LEAP: Pass = Pass { name: "leap", run };

const MAX_STEPS: usize = 8;
const MAX_LEAPS: usize = 16;
const MAX_GUARDS: usize = 4;

fn run(body: &mut Body) -> Change {
    let mut changed = false;
    for _ in 0..MAX_LEAPS {
        let loops = body.loops();
        if loops.loops.is_empty() {
            break;
        }
        let cfg = body.cfg();
        let Some(leap) = loops.loops.ids().find_map(|l| {
            if !may_count_down(&body.f, &loops, l) {
                return None;
            }
            let claims = Claims::such(&body.f, |b, _| loops.contains(l, b));
            if claims.are_none() {
                return countdown(&body.f, &cfg, &loops, l);
            }
            let mut plain = body.f.clone();
            claims.forget(&mut plain);
            countdown(&plain, &cfg, &loops, l).inspect(|_| body.f = plain)
        }) else { break };
        apply(&mut body.f, &cfg, &leap);
        body.invalidate(Change::Cfg);
        changed = true;
    }
    Change::cfg(changed)
}

#[derive(Clone, Copy)]
struct Guard {
    place: usize,
    end: Option<Value>,
    signed: bool,
}

struct Leap {
    header: Block,
    guards: Vec<Guard>,
    wait: usize,
    test: Block,
    arrive: Target,
    body: Vec<Block>,
    exact: bool,
    beside: Vec<(usize, i64)>,
    safe: Vec<InstId>,
    late: Vec<InstId>,
}

fn guard(f: &Function, loops: &Loops, l: LoopId, b: Block) -> Option<(Guard, Target, Target)> {
    let params = &f.blocks[loops.loops[l].header].params;
    let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
    let (stays, leaves, cc) = match (loops.contains(l, then.block), loops.contains(l, els.block)) {
        (true, false) => (then, els, false),
        (false, true) => (els, then, true),
        _ => return None,
    };
    let Some(Inst::Cmp(k, a, b)) = f.def_inst(cond) else { return None };
    let zero = |v: Value| f.as_iconst(v) == Some(0);
    let (at, end, signed) = match if cc { k.negate() } else { k } {
        Cc::Ne | Cc::Ugt if zero(b) => (a, None, false),
        Cc::Ult if zero(a) => (b, None, false),
        Cc::Ult => (a, Some(b), false),
        Cc::Ugt => (b, Some(a), false),
        Cc::Slt => (a, Some(b), true),
        Cc::Sgt => (b, Some(a), true),
        _ => return None,
    };
    let place = params.iter().position(|p| *p == at)?;
    end.is_none_or(|v| !defined_in(f, loops, l, v)).then_some((Guard { place, end, signed }, stays, leaves))
}

fn may_count_down(f: &Function, loops: &Loops, l: LoopId) -> bool {
    let header = loops.loops[l].header;
    let waits = |b: &Block| match f.blocks[*b].term {
        Term::Br { cond, .. } => matches!(f.def_inst(cond), Some(Inst::Cmp(Cc::Eq | Cc::Ne, x, z)) if f.as_iconst(z) == Some(0) && f.blocks[header].params.contains(&x)),
        _ => false,
    };
    loops.loops[l].blocks.iter().any(waits) && guard(f, loops, l, header).is_some()
}

fn countdown(f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId) -> Option<Leap> {
    (1..=MAX_GUARDS).find_map(|n| countdown_behind(f, cfg, loops, l, n))
}

fn countdown_behind(f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId, count: usize) -> Option<Leap> {
    let header = loops.loops[l].header;
    let params = &f.blocks[header].params;
    let (first, mut stays, leaves) = guard(f, loops, l, header)?;
    if cfg.preds[header].iter().any(|p| matches!(f.blocks[*p].term, Term::Invoke { .. })) {
        return None;
    }
    let safe = if first.signed || first.end.is_none() { vec![] } else { lockstep(f, cfg, loops, l, first.place) };
    let calm = |i: &InstId| f.insts[*i].op.is_pure() && !f.insts[*i].op.may_ub() || safe.contains(i);
    let harmless = |i: &InstId| calm(i) || matches!(f.insts[*i].op, Inst::Load(_, _, _, m) if !m.has(Mem::VOLATILE));
    if !f.blocks[header].insts.iter().all(calm) {
        return None;
    }
    let mut guards = vec![first];
    let mut before = vec![header];
    let mut same_way_out = true;
    let test = loop {
        let b = stays.block;
        if before.contains(&b) || cfg.preds[b].len() != 1 || !f.blocks[b].params.is_empty() || !f.blocks[b].insts.iter().all(harmless) {
            return None;
        }
        if guards.len() == count {
            break b;
        }
        let (g, inner, out) = guard(f, loops, l, b)?;
        same_way_out &= out.block == leaves.block && f.vals[out.args] == f.vals[leaves.args];
        guards.push(g);
        before.push(b);
        stays = inner;
    };
    let Term::Br { cond, then, els, .. } = f.blocks[test].term else { return None };
    if then.block == els.block {
        return None;
    }
    let (arrive, skip, left) = match f.def_inst(cond)? {
        Inst::Cmp(Cc::Eq, x, z) if f.as_iconst(z) == Some(0) => (then, els, x),
        Inst::Cmp(Cc::Ne, x, z) if f.as_iconst(z) == Some(0) => (els, then, x),
        _ => return None,
    };
    let wait = params.iter().position(|p| *p == left)?;
    let places: Vec<Value> = guards.iter().map(|g| params[g.place]).collect();
    if places.contains(&left) || places.iter().any(|p| f.ty(*p) != f.ty(left)) {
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
            if !step(args[wait], -1, left) || !guards.iter().all(|g| step(args[g.place], if g.end.is_some() { 1 } else { -1 }, params[g.place])) {
                return None;
            }
            let guarded = |k: usize| guards.iter().any(|g| g.place == k);
            let mut beside = vec![];
            for (k, v) in args.iter().enumerate().filter(|(k, v)| !guarded(*k) && *k != wait && **v != params[*k]) {
                let by = f.def_inst(*v).and_then(|op| match op {
                    Inst::Bin(BinOp::Add, x, c) | Inst::Ck(CkOp::UAdd, x, c) if get(&now, x) == params[k] => f.as_iconst(c),
                    _ => None,
                })?;
                if f.ty(*v) != f.ty(left) {
                    return None;
                }
                beside.push((k, by));
            }
            let counters: Vec<Value> = places.iter().copied().chain([left]).chain(beside.iter().map(|b| params[b.0])).collect();
            let mixed = guards.iter().any(|a| guards.iter().any(|b| a.place == b.place && a.signed != b.signed));
            let late: Vec<InstId> = before[1..].iter().flat_map(|b| &f.blocks[*b].insts).copied().filter(|i| matches!(f.insts[*i].op, Inst::Load(..))).collect();
            let mut early = false;
            for b in &before {
                let mut look = |v: Value| early |= matches!(f.values[v].def, Def::Inst(i, _) if late.contains(&i));
                f.blocks[*b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut look));
                f.term_operands(&f.blocks[*b].term, look);
            }
            let exact = mixed || early || !same_way_out || !unseen(f, &before, leaves, &counters);
            let body = loops.loops[l].blocks.iter().copied().filter(|b| !before.contains(b) && *b != test).collect();
            return Some(Leap { header, guards, wait, test, arrive, body, exact, beside, safe, late: if exact { vec![] } else { late } });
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

fn unseen(f: &Function, before: &[Block], leaves: Target, counters: &[Value]) -> bool {
    let varying = before.iter().flat_map(|b| &f.blocks[*b].insts).filter(|i| !is_leaf(&f.insts[**i].op)).flat_map(|i| f.insts[*i].results());
    let moved: FxHashSet<Value> = counters.iter().copied().chain(varying).collect();
    if f.vals[leaves.args].iter().any(|v| moved.contains(v)) {
        return false;
    }
    let mut seen: FxHashSet<Block> = FxHashSet::default();
    let mut work = Vec::with_capacity(16);
    work.push(leaves.block);
    while let Some(b) = work.pop() {
        if b == before[0] || !seen.insert(b) {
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
    let left = f.blocks[leap.header].params[leap.wait];
    let ty = f.ty(left);
    f.blocks[leap.test].term = Term::Jump(leap.arrive);
    if !leap.late.is_empty() {
        f.blocks.raw.iter_mut().for_each(|b| b.insts.retain(|i| !leap.late.contains(i)));
        f.blocks[leap.test].insts.splice(0..0, leap.late.iter().copied());
    }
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
    for &b in &leap.body {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            f.map_operands(i, |v| if v == left { zero } else { v });
        }
        f.map_term_operands(b, |v| if v == left { zero } else { v });
    }
    f.map_term_operands(leap.test, |v| if v == left { zero } else { v });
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
            let wait = f.vals[t.args][leap.wait];
            let ins = |f: &mut Function, op: Inst, ty: Type| {
                let i = f.make_inst(op, &[ty], span);
                f.blocks[p].insts.push(i);
                f.insts[i].first
            };
            let mut far = wait;
            if leap.exact {
                for g in &leap.guards {
                    let x = f.vals[t.args][g.place];
                    let room = match g.end {
                        None => x,
                        Some(end) if g.signed => {
                            let inside = ins(f, Inst::Cmp(Cc::Slt, x, end), Type::B1);
                            let room = ins(f, Inst::Bin(BinOp::Sub, end, x), ty);
                            ins(f, Inst::Select(inside, room, zero), ty)
                        }
                        Some(end) => ins(f, Inst::Bin(BinOp::USubSat, end, x), ty),
                    };
                    far = ins(f, Inst::Bin(BinOp::UMin, far, room), ty);
                }
            }
            let rest = if leap.exact { ins(f, Inst::Bin(BinOp::Sub, wait, far), ty) } else { zero };
            let mut changed: Vec<(usize, Value)> = vec![(leap.wait, rest)];
            for (k, by) in &leap.beside {
                let start = f.vals[t.args][*k];
                let by = if *by == 1 {
                    far
                } else {
                    let by = factors.iter().find(|x| x.0 == *by).unwrap().1;
                    ins(f, Inst::Bin(BinOp::Mul, far, by), ty)
                };
                changed.push((*k, ins(f, Inst::Bin(BinOp::Add, start, by), ty)));
            }
            for (n, g) in leap.guards.iter().enumerate() {
                if leap.guards[..n].iter().any(|x| x.place == g.place) {
                    continue;
                }
                let x = f.vals[t.args][g.place];
                let sum = match (g.end, leap.exact) {
                    (None, true) => ins(f, Inst::Bin(BinOp::Sub, x, far), ty),
                    (None, false) => ins(f, Inst::Bin(BinOp::USubSat, x, far), ty),
                    (Some(_), true) => ins(f, Inst::Bin(BinOp::Add, x, far), ty),
                    (Some(_), false) if g.signed => {
                        let room = ins(f, Inst::Bin(BinOp::Sub, top, x), ty);
                        let beyond = ins(f, Inst::Cmp(Cc::Ugt, far, room), Type::B1);
                        let sum = ins(f, Inst::Bin(BinOp::Add, x, far), ty);
                        ins(f, Inst::Select(beyond, top, sum), ty)
                    }
                    (Some(_), false) => ins(f, Inst::Bin(BinOp::UAddSat, x, far), ty),
                };
                changed.push((g.place, sum));
            }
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
