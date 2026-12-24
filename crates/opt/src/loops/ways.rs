use super::edit::*;
use super::known::Known;
use super::scev::*;
use super::unroll::forget_local;
use crate::clone::Cloner;
use dream_base::{FxHashSet, List};
use dream_ir::cfg::LoopId;
use dream_ir::*;

const MOST_INSTS: usize = 40;
const MOST_BLOCKS: usize = 8;
const TURNS: i64 = 8;
const DEEPEST: usize = 12;

#[derive(Clone, Copy)]
struct Choice {
    cond: Value,
    at: Block,
    pos: usize,
    param: usize,
    steps: [i64; 2],
}

pub fn run(f: &mut Function, k: &mut Known, done: &FxHashSet<Block>) -> bool {
    let n = k.nest(f);
    let work: Vec<(LoopId, Choice)> = n.loops.loops.ids().filter_map(|l| Some((l, choice(f, &n, l, done)?))).collect();
    for (l, c) in &work {
        split(f, &n, *l, c);
    }
    if !work.is_empty() {
        k.blocks();
    }
    !work.is_empty()
}

fn choice(f: &Function, n: &Nest, l: LoopId, done: &FxHashSet<Block>) -> Option<Choice> {
    let shape = n.shape[l].as_ref().filter(|s| s.innermost && !n.cold.contains(s.header.0 as usize) && !done.contains(&s.header))?;
    let blocks = &n.loops.loops[l].blocks;
    if blocks.len() > MOST_BLOCKS || blocks.iter().map(|b| f.blocks[*b].insts.len()).sum::<usize>() > MOST_INSTS {
        return None;
    }
    if !matches!(f.blocks[shape.latch].term, Term::Jump(_) | Term::Br { .. }) || !matches!(f.blocks[shape.pre].term, Term::Jump(_)) {
        return None;
    }
    let params = &f.blocks[shape.header].params;
    let next = edge_args(f, shape.latch, shape.header);
    (0..params.len()).filter(|k| matches!(f.ty(params[*k]), Type::I32 | Type::I64)).find_map(|param| {
        let x = params[param];
        let (cond, steps, by) = fed(f, n, l, shape.header, next[param]).into_iter().find_map(|v| {
            let (c, steps) = chosen(f, v, x)?;
            Some((c, steps, n.home[v]))
        })?;
        if !matches!(f.def_inst(cond), Some(Inst::Cmp(..))) || !n.defined_in(l, cond) || !steered(f, n, l, cond, x) {
            return None;
        }
        let pos = if n.home[cond] == by { f.blocks[by].insts.iter().position(|i| f.insts[*i].first == cond)? + 1 } else { 0 };
        let again = |i: &InstId| {
            let op = &f.insts[*i].op;
            !op.writes_mem() && (!op.has_effect() || matches!(op, Inst::Check(..) | Inst::Ck(..) | Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_)))
        };
        let mut way = blocks.iter().copied().filter(|b| n.cfg.dominates(*b, by));
        if way.clone().any(|b| b != shape.header && n.cfg.preds[b].len() != 1) {
            return None;
        }
        let repeatable = way.by_ref().filter(|b| *b != by).flat_map(|b| &f.blocks[b].insts).chain(&f.blocks[by].insts[..pos]).all(again);
        repeatable.then_some(Choice { cond, at: by, pos, param, steps })
    })
}

fn fed(f: &Function, n: &Nest, l: LoopId, header: Block, v: Value) -> Vec<Value> {
    let mut all = vec![v];
    let mut k = 0;
    while k < all.len() && all.len() < DEEPEST {
        if let Def::Param(b, at) = f.values[all[k]].def
            && b != header
            && n.loops.contains(l, b)
        {
            for p in &n.cfg.preds[b] {
                if let Some(v) = edge_args(f, *p, b).get(at as usize).filter(|v| !all.contains(v)) {
                    all.push(*v);
                }
            }
        }
        k += 1;
    }
    all
}

fn chosen(f: &Function, v: Value, x: Value) -> Option<(Value, [i64; 2])> {
    let step = |v: Value| match f.def_inst(v) {
        _ if v == x => Some(0),
        Some(Inst::Bin(BinOp::Add, y, k)) if y == x => f.as_iconst(k),
        _ => None,
    };
    let (c, steps) = match f.def_inst(v)? {
        Inst::Select(c, a, b) => (c, [step(a)?, step(b)?]),
        Inst::Bin(BinOp::Add, a, b) => {
            let flag = |v: Value| match f.def_inst(v) {
                Some(Inst::Cast(CastOp::Zext, _, c)) if f.ty(c) == Type::B1 => Some(c),
                _ => None,
            };
            let c = if a == x { flag(b)? } else { flag(a).filter(|_| b == x)? };
            (c, [1, 0])
        }
        _ => return None,
    };
    (f.ty(c) == Type::B1 && steps[0] != steps[1] && steps.iter().all(|s| (-64..=64).contains(s))).then_some((c, steps))
}

fn steered(f: &Function, n: &Nest, l: LoopId, cond: Value, x: Value) -> bool {
    let mut work = vec![(cond, false)];
    let mut left = 4 * DEEPEST;
    while let Some((v, loaded)) = work.pop() {
        if v == x && loaded {
            return true;
        }
        left -= 1;
        if left == 0 {
            return false;
        }
        if let Some(op) = f.def_inst(v).filter(|_| n.defined_in(l, v)) {
            let loaded = loaded || matches!(op, Inst::Load(..));
            f.operands(&op, |u| work.push((u, loaded)));
        }
    }
    false
}

fn split(f: &mut Function, n: &Nest, l: LoopId, c: &Choice) {
    let shape = n.shape[l].clone().unwrap();
    let blocks = &n.loops.loops[l].blocks;
    let (header, latch, span) = (shape.header, shape.latch, f.blocks[shape.latch].term_span);
    let x = f.blocks[header].params[c.param];
    let ty = f.ty(x);
    let next = edge_args(f, latch, header).to_vec();
    let entry = edge_args(f, shape.pre, header)[c.param];
    let aside = |t: Block| n.loops.contains(l, t) && t != header && !n.cfg.dominates(t, c.at);
    let before = || blocks.iter().copied().filter(|b| *b != c.at && n.cfg.dominates(*b, c.at));
    let mut apart = vec![];
    for b in before() {
        f.successors(b, |t| apart.extend(aside(t.block).then_some(b)));
    }
    let meets = matches!(apart[..], [b] if matches!(f.blocks[b].term, Term::Br { .. }));
    let twins: Vec<Cloner> = (0..2 + meets as usize)
        .map(|_| {
            let mut twin = Cloner::default();
            twin.region(f, blocks);
            twin
        })
        .collect();
    if let Some(twin) = twins.get(2) {
        let cloned: Vec<Block> = blocks.iter().map(|b| twin.block(*b)).collect();
        forget_local(f, &cloned, n.loops.loops[l].depth);
        let at = apart[0];
        let mut onward = at;
        f.successors(at, |t| onward = if aside(t.block) { onward } else { t.block });
        for b in blocks.iter().filter(|b| n.cfg.dominates(onward, **b)) {
            f.blocks[twin.block(*b)].insts.clear();
            f.blocks[twin.block(*b)].term = Term::Unreachable;
        }
        let mut b = Emit::new(f, span);
        let turns = b.iconst(Type::I32, TURNS);
        let start = twin.block(header);
        b.append_to(start);
        let mut state = f.blocks[start].params.to_vec();
        state.extend([turns, state[c.param]]);
        for_targets(f, twin.block(at), |t, vals| {
            if t.block == twin.block(onward) {
                *t = Target { block: header, args: vals.extend(state.iter().copied()) };
            }
        });
    }
    for (way, twin) in twins[..2].iter().enumerate() {
        let cloned: Vec<Block> = blocks.iter().map(|b| twin.block(*b)).collect();
        forget_local(f, &cloned, n.loops.loops[l].depth);
        let (at, rest) = (twin.block(c.at), f.add_block());
        f.blocks[rest].insts = f.blocks[at].insts.split_off(c.pos);
        f.blocks[rest].term = f.blocks[at].term;
        f.blocks[rest].term_span = f.blocks[at].term_span;
        let cond = twin.vals.get(c.cond);
        let truth = insert_before(f, rest, 0, Inst::Iconst(Type::B1, (way == 0) as i64), span);
        let after = blocks.iter().filter(|b| **b != c.at && **b != header && n.cfg.dominates(c.at, **b)).map(|b| twin.block(*b));
        let known: Subst = [(cond, truth)].into_iter().collect();
        replace_uses(f, std::iter::once(rest).chain(after), &known);
        let mut b = Emit::new(f, span);
        let turns = b.iconst(Type::I32, TURNS);
        let start = twin.block(header);
        b.append_to(start);
        let mut state = f.blocks[start].params.to_vec();
        state.extend([turns, state[c.param]]);
        let back = Target { block: header, args: f.vals.extend(state.iter().copied()) };
        let on = Target { block: rest, args: List::EMPTY };
        let (to, given) = twins.get(2).map_or((header, &state[..]), |t| (t.block(header), &state[..state.len() - 2]));
        for b in before() {
            let mut away = vec![];
            f.successors(b, |t| away.extend(aside(t.block).then(|| twin.block(t.block))));
            for_targets(f, twin.block(b), |t, vals| {
                if away.contains(&t.block) {
                    *t = Target { block: to, args: vals.extend(given.iter().copied()) };
                }
            });
        }
        let (then, els) = if way == 0 { (on, back) } else { (back, on) };
        f.blocks[at].term = Term::Br { cond, then, els, hint: Hint::None };
        f.blocks[at].term_span = span;
    }
    let left = f.add_param(header, Type::I32);
    let since = f.add_param(header, ty);
    let mut b = Emit::new(f, span);
    let turns = b.iconst(Type::I32, TURNS);
    b.append_to(shape.pre);
    push_args(f, shape.pre, header, &[turns, entry]);
    let [step, look, other] = [(); 3].map(|_| f.add_block());
    for_targets(f, latch, |t, _| {
        if t.block == header {
            *t = Target { block: step, args: List::EMPTY };
        }
    });
    let with = |more: &[Value]| next.iter().chain(more).copied().collect::<Vec<Value>>();
    let mut b = Emit::new(f, span);
    let fewer = b.bini(BinOp::Sub, left, 1);
    let none = b.iconst(Type::I32, 0);
    let over = b.cmp(Cc::Eq, fewer, none);
    let on = b.target(header, &with(&[fewer, since]));
    b.append_to(step);
    f.blocks[step].term = Term::Br { cond: over, then: Target { block: look, args: List::EMPTY }, els: on, hint: Hint::None };
    let mut b = Emit::new(f, span);
    let turns = b.iconst(Type::I32, TURNS);
    let moved = b.bin(BinOp::Sub, next[c.param], since);
    let one = b.iconst(ty, wrap(ty, TURNS * c.steps[0]));
    let is_first = b.cmp(Cc::Eq, moved, one);
    let first = b.target(twins[0].block(header), &next);
    b.append_to(look);
    f.blocks[look].term = Term::Br { cond: is_first, then: first, els: Target { block: other, args: List::EMPTY }, hint: Hint::None };
    let mut b = Emit::new(f, span);
    let two = b.iconst(ty, wrap(ty, TURNS * c.steps[1]));
    let is_second = b.cmp(Cc::Eq, moved, two);
    let second = b.target(twins[1].block(header), &next);
    let again = b.target(header, &with(&[turns, next[c.param]]));
    b.append_to(other);
    f.blocks[other].term = Term::Br { cond: is_second, then: second, els: again, hint: Hint::None };
    for b in [step, look, other] {
        f.blocks[b].term_span = span;
    }
}
