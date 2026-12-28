use crate::control::constant;
use crate::pm::{Body, Change, Pass};
use crate::states::{condition, eval, taken, targets};
use dream_base::{BitSet, FxHashMap};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::claims::Claims;
use dream_ir::*;
use std::cell::OnceCell;

pub const SETTLE_STATES: Pass = Pass { name: "settle-states", run };

const MAX_ROUNDS: usize = 16;
const MAX_ARM: usize = 8;

fn run(body: &mut Body) -> Change {
    let mut changed = false;
    for _ in 0..MAX_ROUNDS {
        let loops = body.loops();
        if loops.loops.is_empty() {
            break;
        }
        let cfg = body.cfg();
        let claims = OnceCell::new();
        let Some(plan) = loops.loops.ids().find_map(|l| plan(&body.f, &claims, &cfg, &loops, l)) else { break };
        apply(&mut body.f, &cfg, &plan);
        body.invalidate(Change::Cfg);
        changed = true;
    }
    Change::cfg(changed)
}

struct Edge {
    from: Block,
    index: usize,
    args: Vec<Value>,
    arm: Option<Target>,
}

struct Plan {
    header: Block,
    decides: Block,
    meets: Block,
    edges: Vec<Edge>,
}

fn plan(f: &Function, claims: &OnceCell<Claims>, cfg: &Cfg, loops: &Loops, l: LoopId) -> Option<Plan> {
    let header = loops.loops[l].header;
    let params = &f.blocks[header].params;
    if params.is_empty() || cfg.preds[header].iter().any(|p| matches!(f.blocks[*p].term, Term::Invoke { .. })) {
        return None;
    }
    let mut any = false;
    for &p in &cfg.preds[header] {
        f.successors(p, |t| any = any || t.block == header && f.vals[t.args].iter().any(|a| constant(f, *a).is_some()));
    }
    if !any {
        return None;
    }
    let mut incoming: Vec<(Block, usize, Vec<Value>)> = vec![];
    let mut last = Block::NONE;
    for &p in &cfg.preds[header] {
        if p != last {
            last = p;
            incoming.extend(targets(f, p).iter().enumerate().filter(|(_, t)| t.block == header).map(|(k, t)| (p, k, f.vals[t.args].to_vec())));
        }
    }
    let known: Vec<Vec<(Value, u64)>> = incoming.iter().map(|(_, _, args)| params.iter().zip(args).filter_map(|(p, a)| Some((*p, constant(f, *a)?))).collect()).collect();
    if known.iter().all(|k| k.is_empty()) {
        return None;
    }
    let look = Look { f, cfg, claims, params, blocks: &loops.loops[l].blocks, inside: OnceCell::new() };
    'blocks: for &b in &loops.loops[l].blocks {
        let Some(c) = condition(f, b).filter(|c| constant(f, *c).is_none()) else { continue };
        let chosen: Vec<Option<Target>> = known.iter().map(|env| eval(f, env, c, 0).map(|k| taken(f, f.blocks[b].term, c, k))).collect();
        let arms: Vec<Target> = chosen.iter().flatten().copied().collect();
        let Some(first) = arms.first() else { continue };
        if arms.iter().all(|a| a == first) {
            continue;
        }
        let Some(meets) = look.meeting(b, *first).or_else(|| arms.iter().find_map(|a| look.meeting(b, *a))) else { continue };
        let mut reads = vec![];
        if !loops.contains(l, meets) || meets == header || meets == b || f.blocks[meets].params.is_empty() || !look.formula(c, None, &mut reads, 0) {
            continue;
        }
        for a in &arms {
            let (own, args) = if a.block == meets { (&[][..], a.args) } else if look.meeting(b, *a) == Some(meets) { (&f.blocks[a.block].insts[..], look.leaves(a.block)) } else { continue 'blocks };
            if !f.vals[args].iter().all(|v| look.formula(*v, Some(own), &mut reads, 0)) {
                continue 'blocks;
            }
        }
        let edges: Option<Vec<Edge>> = incoming
            .iter()
            .zip(&chosen)
            .map(|((from, index, args), arm)| {
                let same = || reads.iter().all(|r| args[*r] == params[*r]);
                (arm.is_some() || same()).then(|| Edge { from: *from, index: *index, args: args.clone(), arm: *arm })
            })
            .collect();
        if let Some(edges) = edges {
            return Some(Plan { header, decides: b, meets, edges });
        }
    }
    None
}

struct Look<'a> {
    claims: &'a OnceCell<Claims>,
    f: &'a Function,
    cfg: &'a Cfg,
    params: &'a [Value],
    blocks: &'a [Block],
    inside: OnceCell<BitSet>,
}
impl Look<'_> {
    fn inside(&self) -> &BitSet {
        self.inside.get_or_init(|| {
            let mut inside = BitSet::new(self.f.values.len());
            for b in self.blocks {
                let bd = &self.f.blocks[*b];
                bd.params.iter().copied().chain(bd.insts.iter().flat_map(|i| self.f.insts[*i].results())).for_each(|v| _ = inside.insert(v.0 as usize));
            }
            inside
        })
    }
    fn meeting(&self, from: Block, arm: Target) -> Option<Block> {
        let bd = &self.f.blocks[arm.block];
        let claims = || self.claims.get_or_init(|| Claims::of(self.f));
        let light = |i: &InstId| claims().has(*i) || matches!(self.f.insts[*i].op, Inst::Valid(..)) || self.f.insts[*i].count == 1 && self.f.insts[*i].op.is_pure() && !self.f.insts[*i].op.may_ub();
        match bd.term {
            Term::Jump(t) if self.cfg.preds[arm.block] == [from] && bd.params.is_empty() && claims().size(self.f, &[arm.block]) <= MAX_ARM && bd.insts.iter().all(light) => Some(t.block),
            _ => None,
        }
    }
    fn leaves(&self, arm: Block) -> dream_base::List<Value> {
        match self.f.blocks[arm].term {
            Term::Jump(t) => t.args,
            _ => unreachable!(),
        }
    }
    fn formula(&self, v: Value, own: Option<&[InstId]>, reads: &mut Vec<usize>, depth: u32) -> bool {
        if let Some(k) = self.params.iter().position(|p| *p == v) {
            reads.push(k);
            return true;
        }
        if !self.inside().contains(v.0 as usize) {
            return true;
        }
        let Def::Inst(i, 0) = self.f.values[v].def else { return false };
        let op = self.f.insts[i].op;
        if own.is_some_and(|o| !o.contains(&i)) || depth > 6 || !op.is_pure() || op.may_ub() {
            return false;
        }
        let mut fine = true;
        self.f.operands(&op, |x| fine &= self.formula(x, own, reads, depth + 1));
        fine
    }
}

fn needed(f: &Function, arm: Block) -> Vec<InstId> {
    let mut wanted: Vec<Value> = vec![];
    f.successors(arm, |t| wanted.extend(&f.vals[t.args]));
    let mut found: Vec<InstId> = vec![];
    for &i in f.blocks[arm].insts.iter().rev() {
        if f.insts[i].results().any(|r| wanted.contains(&r)) {
            f.operands(&f.insts[i].op, |v| wanted.push(v));
            found.push(i);
        }
    }
    found.reverse();
    found
}

fn apply(f: &mut Function, cfg: &Cfg, plan: &Plan) {
    let params = f.blocks[plan.header].params.clone();
    let tys: Vec<Type> = f.blocks[plan.meets].params.iter().map(|p| f.ty(*p)).collect();
    let fresh: Vec<Value> = tys.iter().map(|t| f.add_param(plan.header, *t)).collect();
    let mut added: Vec<(Block, usize, Vec<Value>)> = vec![];
    for e in &plan.edges {
        let Some(arm) = e.arm else {
            added.push((e.from, e.index, fresh.clone()));
            continue;
        };
        let mut now: FxHashMap<Value, Value> = params.iter().copied().zip(e.args.iter().copied()).collect();
        let args = if arm.block == plan.meets {
            arm.args
        } else {
            for from in needed(f, arm.block) {
                let (node, span) = (f.insts[from], f.spans[from]);
                let mut op = node.op;
                let list = visit_direct(&mut op, |v| *v = now.get(v).copied().unwrap_or(*v));
                debug_assert!(list.is_none());
                let ty = f.ty(node.first);
                let i = f.make_inst(op, &[ty], span);
                f.blocks[e.from].insts.push(i);
                now.insert(node.first, f.insts[i].first);
            }
            let Term::Jump(t) = f.blocks[arm.block].term else { unreachable!() };
            t.args
        };
        let values = f.vals[args].iter().map(|v| now.get(v).copied().unwrap_or(*v)).collect();
        added.push((e.from, e.index, values));
    }
    debug_assert!(plan.edges.iter().all(|e| cfg.preds[plan.header].contains(&e.from)));
    for e in &plan.edges {
        let mut at = 0;
        let mut vals = std::mem::take(&mut f.vals);
        let more = &added.iter().find(|a| (a.0, a.1) == (e.from, e.index)).unwrap().2;
        f.map_targets(e.from, |t| {
            at += 1;
            if at - 1 != e.index {
                return t;
            }
            let args: Vec<Value> = vals[t.args].iter().chain(more).copied().collect();
            Target { block: t.block, args: vals.extend(args) }
        });
        f.vals = vals;
    }
    let args = f.vals.extend(fresh);
    f.blocks[plan.decides].term = Term::Jump(Target { block: plan.meets, args });
}
