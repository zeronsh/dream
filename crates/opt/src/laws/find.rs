use super::Op;
use crate::loops::alias::{Alias, Effect, Loc, effect_of};
use crate::loops::checks::covers;
use crate::loops::scev::{LoopShape, Nest, Scev, Trip, edge_args};
use crate::pm::ModCx;
use crate::summary::Codes;
use dream_base::FxHashMap;
use dream_ir::cfg::{Cfg, LoopId};
use dream_ir::*;

#[derive(Clone)]
pub struct Reduction {
    pub op: Op,
    pub at: Vec<usize>,
    pub calls: Vec<(Block, InstId, bool)>,
    pub every_turn: bool,
}

#[derive(Clone)]
pub struct Site {
    pub l: LoopId,
    pub shape: LoopShape,
    pub blocks: Vec<Block>,
    pub depth: u32,
    pub trip: Trip,
    pub reds: Vec<Reduction>,
}

impl Reduction {
    pub fn has_unit(&self) -> bool {
        let (left, right) = (self.op.may(Laws::LEFT_IDENTITY), self.op.may(Laws::RIGHT_IDENTITY));
        if self.op.may(Laws::COMMUTATIVE) { left || right } else { left && (right || self.every_turn) }
    }
}

impl Site {
    pub fn fails(&self) -> Codes {
        self.reds.iter().fold(Codes::default(), |c, r| c.union(r.op.fails))
    }
    pub fn loads_are_mapped(&self, f: &Function, n: &Nest, m: &Module) -> bool {
        let (mut s, alias) = (Scev::new(f, n), Alias::new(f, n, m));
        s.focus(self.l);
        let mut fine = |b: Block, op: &Inst| {
            let (Inst::Load(ty, .., mem), Effect::Access([Some(a), None])) = (*op, effect_of(f, op)) else { return !matches!(op, Inst::MemEq(..) | Inst::MemCmp(..) | Inst::MaskLoad(..)) };
            let loc = alias.loc(&mut s, &a);
            let Some((first, step)) = loc.addr.split_iter(self.l).filter(|(p, _)| n.invariant(self.l, p)) else { return false };
            let Some(stride) = step.as_const() else { return false };
            stride == 0 && (mem.has(Mem::DEREF) || n.cfg.dominates(b, self.shape.latch)) || covers(&mut s, &alias, self.l, &Loc { addr: first, ..loc }, stride, &self.trip, ty.bytes()).is_some()
        };
        self.blocks.iter().all(|b| f.blocks[*b].insts.iter().all(|i| fine(*b, &f.insts[*i].op)))
    }
    pub fn others(&self, f: &Function) -> Vec<usize> {
        (0..f.blocks[self.shape.header].params.len()).filter(|k| !self.reds.iter().any(|r| r.at.contains(k))).collect()
    }
}

pub fn incoming(f: &Function, cfg: &Cfg, b: Block) -> Vec<(Block, Vec<Value>)> {
    let mut preds = cfg.preds[b].to_vec();
    preds.sort_unstable();
    preds.dedup();
    let mut out = vec![];
    for p in preds {
        f.successors(p, |t| {
            if t.block == b {
                out.push((p, f.vals[t.args].to_vec()));
            }
        });
    }
    out
}

pub fn sites(f: &Function, n: &Nest, cx: &ModCx, done: &[Block]) -> Vec<Site> {
    let mut s = Scev::new(f, n);
    let mut out = vec![];
    for l in n.loops.loops.ids() {
        let Some(shape) = n.shape[l].clone() else { continue };
        let counted_at_the_end = shape.exits.len() == 1 && shape.exits[0].0 == shape.latch;
        if !counted_at_the_end || done.contains(&shape.header) || n.cold.contains(shape.header.0 as usize) {
            continue;
        }
        let reds = reductions(f, n, cx, l, &shape);
        if reds.is_empty() {
            continue;
        }
        s.focus(l);
        let Some(trip) = s.exit_trip(l, shape.latch) else { continue };
        let lp = &n.loops.loops[l];
        out.push(Site { l, shape, blocks: lp.blocks.clone(), depth: lp.depth, trip, reds });
    }
    out
}

fn reductions(f: &Function, n: &Nest, cx: &ModCx, l: LoopId, shape: &LoopShape) -> Vec<Reduction> {
    let params = &f.blocks[shape.header].params;
    let place = |vs: &[Value]| vs.iter().map(|v| params.iter().position(|p| p == v)).collect::<Option<Vec<usize>>>();
    let mut out: Vec<Reduction> = vec![];
    for &b in n.loops.loops[l].blocks.iter().filter(|b| n.loops.of[**b] == l) {
        for i in &f.blocks[b].insts {
            let Inst::Call(c, args) = f.insts[*i].op else { continue };
            let Some(op) = Op::of(cx, c).filter(|o| o.may(Laws::ASSOCIATIVE)) else { continue };
            let (x, y) = f.vals[args].split_at(op.n);
            let at = place(x).or_else(|| place(y).filter(|_| op.may(Laws::COMMUTATIVE)));
            let Some(at) = at.filter(|at| (1..at.len()).all(|k| !at[..k].contains(&at[k]))) else { continue };
            if !out.iter().any(|r| r.at.iter().any(|k| at.contains(k))) {
                out.extend(trace(f, n, l, shape, op, at));
            }
        }
    }
    out
}

fn trace(f: &Function, n: &Nest, l: LoopId, shape: &LoopShape, op: Op, at: Vec<usize>) -> Option<Reduction> {
    let start: Vec<Value> = at.iter().map(|k| f.blocks[shape.header].params[*k]).collect();
    let mut tag: FxHashMap<Value, usize> = start.iter().enumerate().map(|(c, v)| (*v, c)).collect();
    let mut groups = vec![start.clone()];
    let mut calls = vec![];
    let blocks = || n.cfg.rpo.iter().copied().filter(|b| n.loops.contains(l, *b));
    for b in blocks() {
        if b != shape.header {
            let edges = incoming(f, &n.cfg, b);
            let fits = edges.iter().all(|e| e.1.len() == f.blocks[b].params.len());
            let of = |c: usize| (0..f.blocks[b].params.len()).find(|k| edges.iter().all(|e| tag.get(&e.1[*k]) == Some(&c)));
            if let Some(ks) = (0..op.n).map(|c| of(c).filter(|_| fits)).collect::<Option<Vec<usize>>>()
                && edges.iter().all(|e| groups.contains(&ks.iter().map(|k| e.1[*k]).collect()))
            {
                let group: Vec<Value> = ks.iter().map(|k| f.blocks[b].params[*k]).collect();
                group.iter().enumerate().for_each(|(c, v)| _ = tag.insert(*v, c));
                groups.push(group);
            }
        }
        for &i in &f.blocks[b].insts {
            let node = &f.insts[i];
            let mut touched = false;
            f.operands(&node.op, |v| touched |= tag.contains_key(&v));
            if !touched {
                continue;
            }
            let Inst::Call(Callee::Func(g), args) = node.op else { return None };
            if g != op.g || n.loops.of[b] != l {
                return None;
            }
            let (x, y) = f.vals[args].split_at(op.n);
            let free = |vs: &[Value]| vs.iter().all(|v| !tag.contains_key(v));
            let is_group = |vs: &[Value]| groups.iter().any(|g| g[..] == *vs);
            let left = if is_group(x) && free(y) {
                true
            } else if is_group(y) && free(x) && op.may(Laws::COMMUTATIVE) {
                false
            } else {
                return None;
            };
            calls.push((b, i, left));
            let group: Vec<Value> = node.results().collect();
            group.iter().enumerate().for_each(|(c, v)| _ = tag.insert(*v, c));
            groups.push(group);
        }
    }
    let mut untouched = 0;
    for b in blocks() {
        match f.blocks[b].term {
            Term::Br { cond: v, .. } | Term::Switch { val: v, .. } if tag.contains_key(&v) => return None,
            Term::Jump(_) | Term::Br { .. } | Term::Switch { .. } => {}
            _ => return None,
        }
        let mut fine = true;
        f.successors(b, |t| {
            if !n.loops.contains(l, t.block) {
                return;
            }
            for (k, v) in f.vals[t.args].iter().enumerate() {
                if tag.contains_key(v) {
                    fine &= if t.block == shape.header { at.contains(&k) } else { f.blocks[t.block].params.get(k).is_some_and(|p| tag.contains_key(p)) };
                    untouched += start.contains(v) as usize;
                }
            }
        });
        if !fine {
            return None;
        }
    }
    let back = edge_args(f, shape.latch, shape.header);
    let next: Vec<Value> = at.iter().map(|k| back[*k]).collect();
    if !groups[1..].contains(&next) {
        return None;
    }
    let every_turn = untouched == 0 && n.cfg.dominates(calls[0].0, shape.latch) && !calls[1..].iter().any(|c| f.vals[args_of(f, c.1)].iter().any(|v| start.contains(v)));
    Some(Reduction { op, at, calls, every_turn })
}

pub fn args_of(f: &Function, i: InstId) -> dream_base::List<Value> {
    match f.insts[i].op {
        Inst::Call(_, l) => l,
        _ => unreachable!("a reduction is made of calls"),
    }
}
