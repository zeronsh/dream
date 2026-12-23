use crate::pm::{Body, Change, Pass};
use crate::residues;
use crate::{dce, members};
use dream_base::BitSet;
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::*;

pub const BALANCE: Pass = Pass { name: "balance", run: |b| run(b, false) };
pub const RESIDUES: Pass = Pass { name: "residues", run: |b| if residues::any(&b.f) { run(b, true) } else { Change::None } };

const LONGEST: usize = 32;
const FREE: u32 = 0;
const MOST_WAYS: usize = 4;

fn run(body: &mut Body, divided: bool) -> Change {
    let cfg = body.cfg();
    let sets = !divided && members::are_there(&body.f, &cfg);
    let loops = body.loops();
    if !sets && loops.loops.is_empty() {
        return Change::None;
    }
    let mut uses = count_uses(&body.f, &cfg);
    let joined = sets && members::join(&mut body.f, &cfg, &uses);
    if joined {
        dce::sweep_with(body, &cfg);
        uses = count_uses(&body.f, &cfg);
    }
    let mut changed = joined;
    for l in loops.loops.ids() {
        changed |= balance(&mut body.f, &cfg, &loops, l, &uses, divided);
    }
    Change::insts(changed)
}

fn count_uses(f: &Function, cfg: &Cfg) -> Vec<u32> {
    let mut uses = vec![0u32; f.values.len()];
    for &b in &cfg.rpo {
        for i in &f.blocks[b].insts {
            f.operands(&f.insts[*i].op, |v| uses[v.0 as usize] += 1);
        }
        f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize] += 1);
    }
    uses
}

fn joins(f: &Function, v: Value) -> Option<(BinOp, Value, Value)> {
    match f.def_inst(v) {
        Some(Inst::Bin(o @ (BinOp::Add | BinOp::Xor | BinOp::And | BinOp::Or), a, b)) if f.ty(v) != Type::B1 => Some((o, a, b)),
        _ => None,
    }
}

fn turns(op: &Inst) -> u32 {
    match op {
        Inst::Bin(BinOp::Mul, ..) => 3,
        Inst::Bin(o, ..) if o.is_div() => 12,
        Inst::Bin(o, ..) if o.is_float() => 4,
        Inst::Load(..) => 4,
        Inst::Cast(CastOp::Trunc | CastOp::Zext | CastOp::PtrToInt | CastOp::IntToPtr, ..) => 0,
        _ => 1,
    }
}

fn balance(f: &mut Function, cfg: &Cfg, loops: &Loops, l: LoopId, uses: &[u32], divided: bool) -> bool {
    let header = loops.loops[l].header;
    let mut ready = vec![FREE; f.values.len()];
    let counts = |f: &Function, p: Value, v: Value| matches!(f.def_inst(v), Some(Inst::Bin(BinOp::Add | BinOp::Sub, a, c)) if a == p && f.as_iconst(c).is_some());
    let mut moving = BitSet::new(f.blocks[header].params.len());
    let mut fed: Vec<Value> = vec![];
    for p in cfg.preds[header].iter().filter(|p| loops.contains(l, **p)) {
        f.successors(*p, |t| {
            if t.block == header {
                for (k, v) in f.vals[t.args].iter().enumerate() {
                    if *v != f.blocks[header].params[k] && !counts(f, f.blocks[header].params[k], *v) {
                        moving.insert(k);
                        fed.push(*v);
                    }
                }
            }
        });
    }
    for (k, p) in f.blocks[header].params.iter().enumerate() {
        if moving.contains(k) {
            ready[p.0 as usize] = 1;
        }
    }
    if moving.count() == 0 {
        return false;
    }
    let mut returns = BitSet::new(f.values.len());
    while let Some(v) = fed.pop() {
        if !returns.insert(v.0 as usize) {
            continue;
        }
        match f.values[v].def {
            Def::Inst(i, _) => f.operands(&f.insts[i].op, |x| fed.push(x)),
            Def::Param(b, k) if b != header && loops.contains(l, b) => {
                for p in &cfg.preds[b] {
                    f.successors(*p, |t| {
                        if t.block == b {
                            fed.extend(f.vals[t.args].get(k as usize));
                        }
                    });
                }
            }
            _ => {}
        }
    }
    let arrivals = |f: &Function, b: Block, k: u32| {
        let mut out = vec![];
        for p in &cfg.preds[b] {
            f.successors(*p, |t| {
                if t.block == b {
                    out.extend(f.vals[t.args].get(k as usize).copied());
                }
            });
        }
        if out.len() > MOST_WAYS { vec![] } else { out }
    };
    let mut changed = false;
    for &b in cfg.rpo.iter().filter(|b| loops.of[**b] == l) {
        let mut inside = BitSet::new(f.insts.len());
        let mut inner = BitSet::new(f.values.len());
        for &i in &f.blocks[b].insts {
            inside.insert(i.0 as usize);
            let Some((o, x, y)) = f.insts[i].first.some().and_then(|v| joins(f, v)) else { continue };
            for v in [x, y] {
                let Def::Inst(d, _) = f.values[v].def else { continue };
                if uses[v.0 as usize] == 1 && inside.contains(d.0 as usize) && joins(f, v).is_some_and(|j| j.0 == o) {
                    inner.insert(v.0 as usize);
                }
            }
        }
        let mut at = 0;
        while at < f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[at];
            let v = f.insts[i].first;
            if v.is_none() {
                at += 1;
                continue;
            }
            let mut when = FREE;
            f.operands(&f.insts[i].op, |x| when = when.max(ready.get(x.0 as usize).copied().unwrap_or(FREE)));
            let cost = turns(&f.insts[i].op);
            let direct = if when == FREE { FREE } else { when + cost };
            f.insts[i].results().for_each(|r| ready[r.0 as usize] = direct);
            if divided {
                if direct == FREE || !returns.contains(v.0 as usize) || !matches!(f.insts[i].op, Inst::Bin(BinOp::URem, ..)) {
                    at += 1;
                    continue;
                }
                let moves = |x: Value| ready.get(x.0 as usize).is_some_and(|r| *r != FREE);
                if let Some(made) = residues::hasten(f, &arrivals, i, &moves) {
                    ready.resize(f.values.len(), FREE);
                    let grown = made.len();
                    f.blocks[b].insts.splice(at..at, made);
                    at += grown;
                    changed = true;
                }
                at += 1;
                continue;
            }
            if direct != FREE
                && returns.contains(v.0 as usize)
                && let Some(Inst::Bin(BinOp::Add, s, k)) = f.def_inst(v)
                && f.as_iconst(k).is_some()
                && uses[s.0 as usize] == 1
                && let Some(Inst::Bin(BinOp::Sub, x, y)) = f.def_inst(s)
                && ready[y.0 as usize] > ready[x.0 as usize] + 1
            {
                let earlier = f.make_inst(Inst::Bin(BinOp::Add, x, k), &[f.ty(v)], f.spans[i]);
                f.insts[i].op = Inst::Bin(BinOp::Sub, f.insts[earlier].first, y);
                ready.resize(f.values.len(), FREE);
                ready[v.0 as usize] = ready[y.0 as usize] + 1;
                f.blocks[b].insts.insert(at, earlier);
                at += 2;
                changed = true;
                continue;
            }
            if let Some((o, ..)) = joins(f, v).filter(|_| direct != FREE && returns.contains(v.0 as usize) && !inner.contains(v.0 as usize)) {
                let mut leaves = vec![];
                let mut nodes = vec![];
                gather(f, v, o, &inner, &mut leaves, &mut nodes);
                if leaves.len() > 2 && leaves.len() <= LONGEST {
                    let (steps, best) = plan(f, &leaves, &ready);
                    if best < direct {
                        ready[v.0 as usize] = best;
                        let made = rebuild(f, i, o, &leaves, &steps);
                        ready.resize(f.values.len(), FREE);
                        let grown = made.len();
                        f.blocks[b].insts.splice(at..at, made);
                        at += grown;
                        changed = true;
                    }
                }
            }
            at += 1;
        }
    }
    changed
}

fn gather(f: &Function, v: Value, o: BinOp, inner: &BitSet, leaves: &mut Vec<Value>, nodes: &mut Vec<Value>) {
    let mut work = vec![v];
    while let Some(v) = work.pop() {
        match joins(f, v) {
            Some((p, a, b)) if p == o && (nodes.is_empty() || inner.contains(v.0 as usize)) => {
                nodes.push(v);
                work.extend([b, a]);
            }
            _ => leaves.push(v),
        }
    }
}

fn plan(f: &Function, leaves: &[Value], ready: &[u32]) -> (Vec<(usize, usize)>, u32) {
    let fixed = |k: usize| f.as_iconst(leaves[k]).is_some();
    let when = |k: usize| ready[leaves[k].0 as usize];
    let mut steps = vec![];
    let mut next = leaves.len();
    let mut open: Vec<(u32, usize)> = vec![];
    let mut free = None;
    for k in (0..leaves.len()).filter(|k| when(*k) == FREE && !fixed(*k)) {
        free = Some(match free {
            None => k,
            Some(x) => {
                steps.push((x, k));
                next += 1;
                next - 1
            }
        });
    }
    open.extend(free.map(|k| (FREE, k)));
    open.extend((0..leaves.len()).filter(|k| when(*k) != FREE).map(|k| (when(k), k)));
    open.sort();
    let mut open = std::collections::VecDeque::from(open);
    while open.len() > 1 {
        let ((_, a), (t, b)) = (open.pop_front().unwrap(), open.pop_front().unwrap());
        steps.push((a, b));
        let made = (t + 1, next);
        next += 1;
        let at = open.partition_point(|x| *x < made);
        open.insert(at, made);
    }
    let (mut end, mut last) = open[0];
    for k in (0..leaves.len()).filter(|k| fixed(*k)) {
        steps.push((last, k));
        last = next;
        next += 1;
        end += 1;
    }
    (steps, end)
}

fn rebuild(f: &mut Function, root: InstId, o: BinOp, leaves: &[Value], steps: &[(usize, usize)]) -> Vec<InstId> {
    let (span, ty) = (f.spans[root], f.ty(f.insts[root].first));
    let mut values = leaves.to_vec();
    let mut made = vec![];
    let (last, before) = steps.split_last().unwrap();
    for (a, b) in before {
        let i = f.make_inst(Inst::Bin(o, values[*a], values[*b]), &[ty], span);
        values.push(f.insts[i].first);
        made.push(i);
    }
    f.insts[root].op = Inst::Bin(o, values[last.0], values[last.1]);
    made
}
