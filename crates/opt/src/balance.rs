use crate::pm::{Body, Change, Pass};
use crate::residues;
use crate::{dce, members};
use dream_base::{BitSet, FxHashMap, FxHashSet, IndexVec};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::*;

pub const BALANCE: Pass = Pass { name: "balance", run: |b| run(b, false) };
pub const RESIDUES: Pass = Pass { name: "residues", run: |b| if residues::any(&b.f) { run(b, true) } else { Change::None } };

const LONGEST: usize = 32;
const FREE: u32 = 0;
const MOST_WAYS: usize = 4;
const MOST_CARRIED: usize = 32;

fn run(body: &mut Body, divided: bool) -> Change {
    let cfg = body.cfg();
    let settled = !divided && change_places_last(&mut body.f, &cfg);
    let sets = !divided && members::are_there(&body.f, &cfg);
    let loops = body.loops();
    if !sets && loops.loops.is_empty() {
        return Change::insts(settled);
    }
    let mut long = if divided { BitSet::new(0) } else { sums(&body.f, &cfg, &loops) };
    let is_long = |l: &BitSet| divided || l.iter().next().is_some();
    if !sets && !is_long(&long) {
        return Change::insts(settled);
    }
    let mut uses = count_uses(&body.f, &cfg);
    let joined = sets && members::join(&mut body.f, &cfg, &uses);
    if joined {
        dce::sweep_with(body, &cfg);
        uses = count_uses(&body.f, &cfg);
        long = sums(&body.f, &cfg, &loops);
    }
    let mut changed = joined | settled;
    if !is_long(&long) {
        return Change::insts(changed);
    }
    let homes = homes(&body.f, &cfg);
    for l in loops.loops.ids().filter(|l| divided || long.contains(l.0 as usize)) {
        for group in carried(&body.f, &cfg, &loops, &homes, l, divided) {
            changed |= balance(&mut body.f, &cfg, &loops, &homes, l, &uses, &group, divided);
        }
    }
    Change::insts(changed)
}

fn change_places_last(f: &mut Function, cfg: &Cfg) -> bool {
    let joined = |f: &Function, i: InstId| match f.insts[i].op {
        Inst::Store(v, ..) => joins(f, v).is_some_and(|(o, a, b)| [a, b].iter().any(|x| joins(f, *x).is_some_and(|j| j.0 == o))),
        _ => false,
    };
    if !cfg.rpo.iter().any(|b| f.blocks[*b].insts.iter().any(|i| joined(f, *i))) {
        return false;
    }
    let uses = count_uses(f, cfg);
    let mut homes = homes(f, cfg);
    let mut changed = false;
    for &b in &cfg.rpo {
        let mut moves = Moves::default();
        for i in f.blocks[b].insts.clone() {
            if joined(f, i) {
                change_last(f, b, i, &uses, &mut homes, &mut moves);
            }
        }
        if !moves.before.is_empty() {
            let insts = std::mem::take(&mut f.blocks[b].insts);
            f.blocks[b].insts = insts.into_iter().filter(|i| !moves.spare.contains(i)).flat_map(|i| moves.before.get(&i).copied().into_iter().chain([i])).collect();
            changed = true;
        }
    }
    changed
}

#[derive(Default)]
struct Moves {
    before: FxHashMap<InstId, InstId>,
    spare: FxHashSet<InstId>,
}

fn homes(f: &Function, cfg: &Cfg) -> IndexVec<InstId, Block> {
    let mut homes = IndexVec::from_elem(Block::NONE, f.insts.len());
    for &b in &cfg.rpo {
        f.blocks[b].insts.iter().for_each(|i| homes[*i] = b);
    }
    homes
}

fn change_last(f: &mut Function, b: Block, store: InstId, uses: &[u32], homes: &mut IndexVec<InstId, Block>, moves: &mut Moves) {
    let Inst::Store(root, to, off, _) = f.insts[store].op else { return };
    let here = |v: Value| match f.values[v].def {
        Def::Inst(i, _) => homes.get(i) == Some(&b),
        Def::Param(..) => false,
    };
    let is_place = |v: Value| matches!(f.def_inst(v), Some(Inst::Load(_, p, o, m)) if p == to && o == off && !m.has(Mem::VOLATILE));
    let is_done = matches!(f.values[root].def, Def::Inst(i, _) if moves.before.contains_key(&i));
    let Some((op, ..)) = joins(f, root).filter(|_| here(root) && !is_done) else { return };
    let inner = |v: Value| once(uses, v) && joins(f, v).is_some_and(|j| j.0 == op) && here(v);
    let mut open = vec![(root, vec![])];
    let mut found = None;
    let mut seen = 0;
    while let Some((v, way)) = open.pop() {
        seen += 1;
        if seen > LONGEST {
            return;
        }
        let (_, x, y) = joins(f, v).unwrap();
        for (a, other) in [(x, y), (y, x)] {
            let way: Vec<(Value, Value)> = way.iter().copied().chain([(v, other)]).collect();
            if is_place(a) && once(uses, a) && here(a) {
                found = Some((a, way));
            } else if inner(a) {
                open.push((a, way));
            }
        }
    }
    let Some((place, way)) = found.filter(|x| x.1.len() > 1) else { return };
    let ((_, beside_root), rest) = way.split_first().unwrap();
    let ((spare, innermost), between) = rest.split_last().unwrap();
    let mut sum = *innermost;
    for (v, other) in between.iter().rev() {
        let Def::Inst(i, _) = f.values[*v].def else { unreachable!() };
        f.insts[i].op = Inst::Bin(op, sum, *other);
        sum = *v;
    }
    let Def::Inst(last, _) = f.values[root].def else { unreachable!() };
    let whole = f.make_inst(Inst::Bin(op, sum, *beside_root), &[f.ty(root)], f.spans[last]);
    f.insts[last].op = Inst::Bin(op, place, f.insts[whole].first);
    let Def::Inst(spare, _) = f.values[*spare].def else { unreachable!() };
    homes.raw.resize(f.insts.len(), b);
    homes[spare] = Block::NONE;
    moves.before.insert(last, whole);
    moves.spare.insert(spare);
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

fn once(uses: &[u32], v: Value) -> bool {
    uses.get(v.0 as usize).is_none_or(|n| *n == 1)
}

fn joins(f: &Function, v: Value) -> Option<(BinOp, Value, Value)> {
    match f.def_inst(v) {
        Some(Inst::Bin(o @ (BinOp::Add | BinOp::Xor | BinOp::And | BinOp::Or), a, b)) if f.ty(v) != Type::B1 => Some((o, a, b)),
        _ => None,
    }
}

fn place(f: &Function, v: Value) -> Option<(Inst, Value, Value)> {
    let Some(at @ Inst::Addr { index, .. }) = f.def_inst(v).filter(|_| f.ty(v) == Type::PTR) else { return None };
    let Some((BinOp::Add, x, y)) = index.some().and_then(|i| joins(f, i)) else { return None };
    (f.as_iconst(x).is_none() && f.as_iconst(y).is_none()).then_some((at, x, y))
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

fn sums(f: &Function, cfg: &Cfg, loops: &Loops) -> BitSet {
    let of = |v: Value, o: BinOp| joins(f, v).is_some_and(|j| j.0 == o);
    let three = |v: Value| joins(f, v).is_some_and(|(o, a, b)| of(a, o) || of(b, o) || o == BinOp::Add && matches!(f.def_inst(a), Some(Inst::Bin(BinOp::Sub, ..))));
    let mut out = BitSet::new(loops.loops.len());
    for &b in &cfg.rpo {
        let l = loops.of[b];
        if l != LoopId::NONE && !out.contains(l.0 as usize) && f.blocks[b].insts.iter().any(|i| f.insts[*i].first.some().is_some_and(|v| three(v) || place(f, v).is_some())) {
            out.insert(l.0 as usize);
        }
    }
    out
}

#[derive(Default)]
struct Ready {
    at: FxHashMap<Value, u32>,
}
impl Ready {
    fn of(&self, v: Value) -> u32 {
        self.at.get(&v).copied().unwrap_or(FREE)
    }
    fn set(&mut self, v: Value, when: u32) {
        if when != FREE || self.at.contains_key(&v) {
            self.at.insert(v, when);
        }
    }
}

type Carried = Vec<(Value, Vec<Value>)>;

fn carried(f: &Function, cfg: &Cfg, loops: &Loops, homes: &IndexVec<InstId, Block>, l: LoopId, together: bool) -> Vec<Carried> {
    let header = loops.loops[l].header;
    let counts = |p: Value, v: Value| matches!(f.def_inst(v), Some(Inst::Bin(BinOp::Add | BinOp::Sub, a, c)) if a == p && f.as_iconst(c).is_some());
    let mut all: Carried = f.blocks[header].params.iter().map(|p| (*p, vec![])).collect();
    for p in cfg.preds[header].iter().filter(|p| loops.contains(l, **p)) {
        f.successors(*p, |t| {
            if t.block == header {
                for ((p, next), v) in all.iter_mut().zip(&f.vals[t.args]) {
                    if v != p && !counts(*p, *v) {
                        next.push(*v);
                    }
                }
            }
        });
    }
    all.retain(|x| !x.1.is_empty());
    if together || all.len() < 2 || all.len() > MOST_CARRIED {
        return if all.is_empty() { vec![] } else { vec![all] };
    }
    let mut needs: Vec<u32> = all
        .iter()
        .map(|x| {
            let seen = returning(f, cfg, loops, homes, l, x.1.clone());
            all.iter().enumerate().filter(|(_, y)| seen.contains(&y.0)).fold(0, |set, (k, _)| set | 1 << k)
        })
        .collect();
    for k in 0..needs.len() {
        for j in 0..needs.len() {
            if needs[j] >> k & 1 != 0 {
                needs[j] |= needs[k];
            }
        }
    }
    let mut left: Vec<Option<(Value, Vec<Value>)>> = all.into_iter().map(Some).collect();
    (0..needs.len()).map(|k| (k..needs.len()).filter(|j| *j == k || needs[k] >> j & needs[*j] >> k & 1 != 0).filter_map(|j| left[j].take()).collect()).filter(|g: &Carried| !g.is_empty()).collect()
}

fn returning(f: &Function, cfg: &Cfg, loops: &Loops, homes: &IndexVec<InstId, Block>, l: LoopId, mut fed: Vec<Value>) -> FxHashSet<Value> {
    let header = loops.loops[l].header;
    let mut returns = FxHashSet::default();
    while let Some(v) = fed.pop() {
        if !returns.insert(v) {
            continue;
        }
        match f.values[v].def {
            Def::Inst(i, _) if homes.get(i).is_none_or(|b| loops.contains(l, *b)) => f.operands(&f.insts[i].op, |x| fed.push(x)),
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
    returns
}

#[allow(clippy::too_many_arguments)]
fn balance(f: &mut Function, cfg: &Cfg, loops: &Loops, homes: &IndexVec<InstId, Block>, l: LoopId, uses: &[u32], group: &Carried, divided: bool) -> bool {
    let mut ready = Ready::default();
    group.iter().for_each(|x| ready.set(x.0, 1));
    let returns = returning(f, cfg, loops, homes, l, group.iter().flat_map(|x| x.1.iter().copied()).collect());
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
    for &b in loops.loops[l].blocks.iter().filter(|b| loops.of[**b] == l) {
        let (mut inside, mut inner) = (FxHashSet::default(), FxHashSet::default());
        for &i in &f.blocks[b].insts {
            inside.insert(i);
            let Some((o, x, y)) = f.insts[i].first.some().and_then(|v| joins(f, v)) else { continue };
            for v in [x, y] {
                let Def::Inst(d, _) = f.values[v].def else { continue };
                if once(uses, v) && inside.contains(&d) && joins(f, v).is_some_and(|j| j.0 == o) {
                    inner.insert(v);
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
            f.operands(&f.insts[i].op, |x| when = when.max(ready.of(x)));
            let cost = turns(&f.insts[i].op);
            let direct = if when == FREE { FREE } else { when + cost };
            f.insts[i].results().for_each(|r| ready.set(r, direct));
            if divided {
                if direct == FREE || !returns.contains(&v) || !matches!(f.insts[i].op, Inst::Bin(BinOp::URem, ..)) {
                    at += 1;
                    continue;
                }
                let moves = |x: Value| ready.of(x) != FREE;
                if let Some(made) = residues::hasten(f, &arrivals, i, &moves) {
                    let grown = made.len();
                    f.blocks[b].insts.splice(at..at, made);
                    at += grown;
                    changed = true;
                }
                at += 1;
                continue;
            }
            if direct != FREE
                && returns.contains(&v)
                && let Some(Inst::Bin(BinOp::Add, s, k)) = f.def_inst(v)
                && f.as_iconst(k).is_some()
                && once(uses, s)
                && let Some(Inst::Bin(BinOp::Sub, x, y)) = f.def_inst(s)
                && ready.of(y) > ready.of(x) + 1
            {
                let earlier = f.make_inst(Inst::Bin(BinOp::Add, x, k), &[f.ty(v)], f.spans[i]);
                f.insts[i].op = Inst::Bin(BinOp::Sub, f.insts[earlier].first, y);
                ready.set(v, ready.of(y) + 1);
                f.blocks[b].insts.insert(at, earlier);
                at += 2;
                changed = true;
                continue;
            }
            if direct != FREE
                && returns.contains(&v)
                && let Some((Inst::Addr { base, index, scale, disp }, x, y)) = place(f, v)
                && once(uses, index)
                && ready.of(base) == FREE
                && (ready.of(x) == FREE) != (ready.of(y) == FREE)
            {
                let (early, late) = if ready.of(x) == FREE { (x, y) } else { (y, x) };
                let row = f.make_inst(Inst::Addr { base, index: early, scale, disp: 0 }, &[Type::PTR], f.spans[i]);
                f.insts[i].op = Inst::Addr { base: f.insts[row].first, index: late, scale, disp };
                ready.set(v, ready.of(late) + 1);
                f.blocks[b].insts.insert(at, row);
                at += 2;
                changed = true;
                continue;
            }
            if let Some((o, ..)) = joins(f, v).filter(|_| direct != FREE && returns.contains(&v) && !inner.contains(&v)) {
                let mut leaves = vec![];
                let mut nodes = vec![];
                gather(f, v, o, &inner, &mut leaves, &mut nodes);
                if leaves.len() > 2 && leaves.len() <= LONGEST {
                    let (steps, best) = plan(f, &leaves, &ready);
                    if best < direct {
                        ready.set(v, best);
                        let made = rebuild(f, i, o, &leaves, &steps);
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

fn gather(f: &Function, v: Value, o: BinOp, inner: &FxHashSet<Value>, leaves: &mut Vec<Value>, nodes: &mut Vec<Value>) {
    let mut work = vec![v];
    while let Some(v) = work.pop() {
        match joins(f, v) {
            Some((p, a, b)) if p == o && (nodes.is_empty() || inner.contains(&v)) => {
                nodes.push(v);
                work.extend([b, a]);
            }
            _ => leaves.push(v),
        }
    }
}

fn plan(f: &Function, leaves: &[Value], ready: &Ready) -> (Vec<(usize, usize)>, u32) {
    let fixed = |k: usize| f.as_iconst(leaves[k]).is_some();
    let when = |k: usize| ready.of(leaves[k]);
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
