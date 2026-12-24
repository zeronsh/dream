use super::alias::*;
use super::known::Known;
use super::scev::*;
use crate::clone::Cloner;
use crate::ssa;
use dream_base::{BitSet, FxHashMap};
use dream_ir::cfg::{Cfg, LoopId};
use dream_ir::*;

const FEWEST_LOADS: usize = 2;
const MOST_LOADS: usize = 16;
const ALWAYS_COPIED: usize = 48;
const MOST_COPIED: usize = 1024;
const MOST_LOOPS: usize = 8;
const OFTEN: f32 = 0.5;

pub fn run(f: &mut Function, k: &mut Known, m: &Module) -> bool {
    let mut changed = super::canon::run(f, k);
    for _ in 0..MOST_LOOPS {
        let n = k.nest(f);
        if n.loops.loops.is_empty() {
            break;
        }
        let mut alias = Alias::new(f, &n, m);
        let found = n.loops.loops.ids().rev().find_map(|l| plan(f, &n, &mut alias, l));
        let Some(plan) = found else { break };
        apart(f, &n, plan);
        k.blocks();
        super::canon::run(f, k);
        changed = true;
    }
    changed
}

struct Plan {
    l: LoopId,
    copied: Vec<Block>,
    leaving: Vec<(Block, Block)>,
    cold: bool,
}

fn plan(f: &Function, n: &Nest, alias: &mut Alias, l: LoopId) -> Option<Plan> {
    let shape = n.shape[l].as_ref().filter(|s| !n.cold.contains(s.header.0 as usize))?;
    let blocks = &n.loops.loops[l].blocks;
    if !blocks.iter().any(|b| disturbs(f, *b)) {
        return None;
    }
    alias.depth = n.loops.loops[l].depth;
    let unit = |b: Block| unit_of(n, l, b);
    let often = frequencies(f, n, l);
    let mut s = Scev::new(f, n);
    let spoiled = spoiled(f, n, alias, &mut s, l, &often)?;
    let spoils = |b: Block| spoiled.contains(unit(b).0 as usize);
    let inside = |b: Block| b != shape.header && n.loops.contains(l, b);
    let mut clean = BitSet::new(f.blocks.len());
    let mut later = BitSet::new(f.blocks.len());
    clean.insert(shape.header.0 as usize);
    let mut work = vec![shape.header];
    let mut after = vec![];
    while let Some(b) = work.pop() {
        f.successors(b, |t| {
            let t = t.block;
            if !inside(t) {
                return;
            }
            if spoils(b) && unit(t) != unit(b) {
                if later.insert(t.0 as usize) {
                    after.push(t);
                }
            } else if clean.insert(t.0 as usize) {
                work.push(t);
            }
        });
    }
    while let Some(b) = after.pop() {
        f.successors(b, |t| {
            if inside(t.block) && later.insert(t.block.0 as usize) {
                after.push(t.block);
            }
        });
    }
    if !clean.contains(shape.latch.0 as usize) {
        return None;
    }
    let copied: Vec<Block> = blocks.iter().copied().filter(|b| clean.contains(b.0 as usize) && later.contains(b.0 as usize)).collect();
    let size = |b: &[Block]| b.iter().map(|b| f.blocks[*b].insts.len() + 1).sum::<usize>();
    if size(&copied) > ALWAYS_COPIED.max(size(blocks) / 2).min(MOST_COPIED) {
        return None;
    }
    let mut leaving = vec![];
    for &b in blocks {
        let dirty = !clean.contains(b.0 as usize);
        if dirty || spoils(b) {
            f.successors(b, |t| {
                let t = t.block;
                if n.loops.contains(l, t) && (dirty || unit(t) != unit(b)) && (t == shape.header || clean.contains(t.0 as usize)) {
                    leaving.push((b, t));
                }
            });
        }
    }
    let cold = blocks.iter().filter(|b| spoils(**b) && clean.contains(b.0 as usize)).all(|b| n.cold.contains(b.0 as usize));
    Some(Plan { l, copied, leaving, cold })
}

fn disturbs(f: &Function, b: Block) -> bool {
    matches!(f.blocks[b].term, Term::Invoke { .. }) || f.blocks[b].insts.iter().any(|i| matches!(effect_of(f, &f.insts[*i].op), Effect::Opaque))
}

fn frequencies(f: &Function, n: &Nest, l: LoopId) -> FxHashMap<Block, f32> {
    let header = n.loops.loops[l].header;
    let mut often: FxHashMap<Block, f32> = FxHashMap::default();
    often.insert(header, 1.0);
    let mut blocks = n.loops.loops[l].blocks.clone();
    blocks.sort_by_key(|b| n.cfg.place(*b));
    for b in blocks {
        let here = often.get(&b).copied().unwrap_or(0.0);
        let mut ways = vec![];
        f.successors(b, |t| ways.push(t.block));
        let warm = ways.iter().filter(|t| !n.cold.contains(t.0 as usize)).count().max(1) as f32;
        for t in ways {
            if t != header && n.loops.contains(l, t) && n.cfg.place(t) > n.cfg.place(b) && !n.cold.contains(t.0 as usize) {
                *often.entry(t).or_insert(0.0) += here / warm;
            }
        }
    }
    often
}

fn spoiled(f: &Function, n: &Nest, alias: &Alias, s: &mut Scev, l: LoopId, often: &FxHashMap<Block, f32>) -> Option<BitSet> {
    let header = n.loops.loops[l].header;
    let mut kept = BitSet::new(f.values.len());
    let mut all = BitSet::new(f.blocks.len());
    let mut loads = 0;
    let mut certain = true;
    let mut writes: Option<Vec<(Block, Vec<Write>)>> = None;
    for &i in &f.blocks[header].insts {
        let op = f.insts[i].op;
        let mut same = true;
        f.operands(&op, |v| same &= !n.defined_in(l, v) || kept.contains(v.0 as usize));
        match op {
            Inst::Load(ty, _, _, mem) if same && !mem.has(Mem::VOLATILE) => {
                let Effect::Access([Some(a), _]) = effect_of(f, &op) else { unreachable!() };
                let loc = alias.loc(s, &a);
                if !(certain || ty.scalar() != Type::B1 && (mem.has(Mem::DEREF) || alias.dereferenceable(f, &loc))) {
                    continue;
                }
                if !loc.frozen {
                    let writes = writes.get_or_insert_with(|| writes_of(f, n, alias, s, l));
                    let by: Vec<Block> = writes.iter().filter(|(_, w)| w.iter().any(|w| w.may_change(f, n, alias, l, &loc))).map(|w| w.0).collect();
                    if by.iter().map(|b| often.get(b).copied().unwrap_or(0.0)).sum::<f32>() > OFTEN {
                        continue;
                    }
                    if !by.is_empty() {
                        loads += 1;
                    }
                    by.iter().for_each(|b| _ = all.insert(unit_of(n, l, *b).0 as usize));
                }
                f.insts[i].results().for_each(|v| _ = kept.insert(v.0 as usize));
            }
            Inst::Check(..) | Inst::Ck(..) => {
                certain &= same;
                if same {
                    f.insts[i].results().for_each(|v| _ = kept.insert(v.0 as usize));
                }
            }
            _ if op.is_pure() => {
                if same && (certain || !op.may_ub()) {
                    f.insts[i].results().for_each(|v| _ = kept.insert(v.0 as usize));
                }
            }
            _ => certain &= !op.has_effect() || matches!(op, Inst::Store(..) | Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_)),
        }
        if loads == MOST_LOADS {
            break;
        }
    }
    (loads >= FEWEST_LOADS && !all.contains(header.0 as usize)).then_some(all)
}

fn unit_of(n: &Nest, l: LoopId, b: Block) -> Block {
    let mut at = n.loops.of[b];
    let mut unit = b;
    while at != l {
        unit = n.loops.loops[at].header;
        at = n.loops.loops[at].parent;
    }
    unit
}

enum Write {
    To(Loc),
    Opaque(Inst),
    Call(Callee, dream_base::List<Value>),
}
impl Write {
    fn may_change(&self, f: &Function, n: &Nest, alias: &Alias, at: LoopId, l: &Loc) -> bool {
        match self {
            Write::To(x) => !alias.never_writes(f, x, l) && !(n.invariant(at, &x.addr) && alias.disjoint_now(f, x, l)),
            Write::Opaque(op) => alias.opaque_touches(f, op, l).1,
            Write::Call(c, a) => alias.call_touches(f, *c, *a, l).1,
        }
    }
}

fn writes_of(f: &Function, n: &Nest, alias: &Alias, s: &mut Scev, l: LoopId) -> Vec<(Block, Vec<Write>)> {
    let mut all = vec![];
    for &b in &n.loops.loops[l].blocks {
        let mut own = vec![];
        for &i in &f.blocks[b].insts {
            let op = f.insts[i].op;
            match effect_of(f, &op) {
                Effect::None => {}
                Effect::Access(a) => own.extend(a.iter().flatten().filter(|a| a.write).map(|a| Write::To(alias.loc(s, a)))),
                Effect::Opaque => own.push(Write::Opaque(op)),
            }
        }
        if let Term::Invoke { callee, args, .. } = f.blocks[b].term {
            own.push(Write::Call(callee, args));
        }
        if !own.is_empty() {
            all.push((b, own));
        }
    }
    all
}

fn apart(f: &mut Function, n: &Nest, plan: Plan) {
    let shape = n.shape[plan.l].clone().unwrap();
    let mut c = Cloner::default();
    c.region(f, &plan.copied);
    let outer = f.add_block();
    f.blocks[outer].term_span = f.blocks[shape.pre].term_span;
    let types: Vec<Type> = f.blocks[shape.header].params.iter().map(|p| f.ty(*p)).collect();
    let params: Vec<Value> = types.into_iter().map(|t| f.add_param(outer, t)).collect();
    let args = f.vals.extend(params);
    f.blocks[outer].term = Term::Jump(Target { block: shape.header, args });
    let to = |b: Block| if b == shape.header { outer } else { c.block(b) };
    for &(from, _) in &plan.leaving {
        f.map_targets(from, |t| if plan.leaving.contains(&(from, t.block)) { Target { block: to(t.block), args: t.args } } else { t });
    }
    let mut defs: FxHashMap<Value, Vec<(Block, Value)>> = FxHashMap::default();
    for &b in &plan.copied {
        let copy = c.block(b);
        f.map_targets(copy, |t| if t.block == shape.header { Target { block: outer, args: t.args } } else { t });
        f.blocks[copy].cold |= plan.cold;
        let values: Vec<Value> = f.blocks[b].params.iter().copied().chain(f.blocks[b].insts.iter().flat_map(|i| f.insts[*i].results())).collect();
        for v in values {
            let both = vec![(b, v), (copy, c.vals.get(v))];
            defs.insert(c.vals.get(v), both.clone());
            defs.insert(v, both);
        }
    }
    f.map_targets(shape.pre, |t| if t.block == shape.header { Target { block: outer, args: t.args } } else { t });
    let cfg = Cfg::compute(f);
    ssa::repair(f, &cfg, &defs);
}
