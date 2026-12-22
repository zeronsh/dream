use crate::fold;
use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, Span};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::*;

pub const REUSE_STEPS: Pass = Pass { name: "reuse-steps", run };

fn run(body: &mut Body) -> Change {
    let (cfg, loops) = (body.cfg(), body.loops());
    let after = go_on_from_the_next(&mut body.f, &cfg, &loops);
    let counted = count_to_zero(&mut body.f);
    if after { Change::Insts } else { counted }
}

struct Counter {
    lives_in: LoopId,
    next: Value,
    made_in: Block,
    step: i32,
    users: Vec<(Block, InstId)>,
    stays: bool,
}

fn go_on_from_the_next(f: &mut Function, cfg: &Cfg, loops: &Loops) -> bool {
    if loops.loops.is_empty() {
        return false;
    }
    let mut home = vec![Block::NONE; f.insts.len()];
    for b in &cfg.rpo {
        f.blocks[*b].insts.iter().for_each(|i| home[i.0 as usize] = *b);
    }
    let lies_in = |f: &Function, v: Value| match f.values[v].def {
        Def::Inst(i, _) => home[i.0 as usize],
        Def::Param(b, _) => b,
    };
    let mut counters: Vec<Counter> = vec![];
    let mut tied: FxHashMap<Value, usize> = FxHashMap::default();
    for (l, data) in loops.loops.iter_enumerated() {
        let mut again = cfg.preds[data.header].iter().filter(|p| loops.contains(l, **p));
        let (Some(latch), None) = (again.next(), again.next()) else { continue };
        let mut ways = vec![];
        f.successors(*latch, |t| {
            if t.block == data.header {
                ways.push(t);
            }
        });
        let [way] = ways[..] else { continue };
        let (params, args) = (&f.blocks[data.header].params, &f.vals[way.args]);
        if params.len() != args.len() {
            continue;
        }
        for (p, next) in params.iter().zip(args) {
            let step = match f.def_inst(*next) {
                Some(Inst::Bin(BinOp::Add, x, k)) if x == *p && f.ty(x) == Type::I64 => f.as_iconst(k).and_then(|k| i32::try_from(k).ok()),
                Some(Inst::Addr { base, index, disp, .. }) if base == *p && index.is_none() => Some(disp),
                _ => None,
            };
            let made_in = lies_in(f, *next);
            if let Some(step) = step.filter(|_| loops.contains(l, made_in)) {
                tied.insert(*p, counters.len());
                counters.push(Counter { lives_in: l, next: *next, made_in, step, users: vec![], stays: false });
            }
        }
    }
    if counters.is_empty() {
        return false;
    }
    let params = tied.clone();
    let counter_of = |f: &Function, op: &Inst| {
        let Inst::Addr { base, index, .. } = *op else { return None };
        let (c, other) = match (params.get(&base), params.get(&index)) {
            (Some(c), None) => (*c, index),
            (None, Some(c)) => (*c, base),
            _ => return None,
        };
        (other.is_none() || !loops.contains(counters[c].lives_in, lies_in(f, other))).then_some(c)
    };
    for b in &cfg.rpo {
        for i in &f.blocks[*b].insts {
            if let Some(c) = counter_of(f, &f.insts[*i].op).filter(|c| loops.contains(counters[*c].lives_in, *b)) {
                tied.insert(f.insts[*i].first, c);
            }
        }
    }
    let mut found: Vec<(usize, Option<(Block, InstId)>)> = vec![];
    for b in &cfg.rpo {
        let is_after = |v: Value| tied.get(&v).copied().filter(|c| !loops.contains(counters[*c].lives_in, *b));
        for i in &f.blocks[*b].insts {
            let op = &f.insts[*i].op;
            let through = match *op {
                Inst::Load(_, p, ..) => Some(p),
                Inst::Store(v, p, ..) if v != p => Some(p),
                Inst::Addr { base, index, .. } if index != base => counter_of(f, op).map(|c| if params.get(&base) == Some(&c) { base } else { index }),
                _ => None,
            };
            f.operands(op, |v| {
                if let Some(c) = is_after(v) {
                    let direct = matches!(op, Inst::Addr { .. });
                    let fits = through == Some(v) && direct == params.contains_key(&v) && cfg.dominates(counters[c].made_in, *b);
                    found.push((c, fits.then_some((*b, *i))));
                }
            });
        }
        f.term_operands(&f.blocks[*b].term, |v| {
            if let Some(c) = is_after(v) {
                found.push((c, None));
            }
        });
    }
    for (c, user) in found {
        match user {
            Some(user) => counters[c].users.push(user),
            None => counters[c].stays = true,
        }
    }
    let mut changed = false;
    for c in counters.iter().filter(|c| !c.stays) {
        let onward = |f: &Function, op: Inst| {
            let Inst::Addr { base, index, scale, disp } = op else { return None };
            let is_base = params.get(&base).is_some_and(|k| counters[*k].next == c.next);
            let back = if is_base { c.step } else { c.step.checked_mul(scale as i32)? };
            let disp = disp.checked_sub(back)?;
            let next = c.next;
            (!is_base || f.ty(next) == f.ty(base)).then_some(if is_base { Inst::Addr { base: next, index, scale, disp } } else { Inst::Addr { base, index: next, scale, disp } })
        };
        let source = |f: &Function, i: InstId| match f.insts[i].op {
            Inst::Load(_, p, ..) | Inst::Store(_, p, ..) => f.def_inst(p),
            op => Some(op),
        };
        if c.users.is_empty() || !c.users.iter().all(|u| source(f, u.1).and_then(|op| onward(f, op)).is_some()) {
            continue;
        }
        changed = true;
        for &(b, i) in &c.users {
            let moved = source(f, i).and_then(|op| onward(f, op)).expect("every user was looked at");
            if matches!(f.insts[i].op, Inst::Addr { .. }) {
                f.insts[i].op = moved;
                continue;
            }
            let a = f.make_inst(moved, &[Type::PTR], Span::NONE);
            let v = f.insts[a].first;
            match &mut f.insts[i].op {
                Inst::Load(_, p, ..) | Inst::Store(_, p, ..) => *p = v,
                _ => unreachable!(),
            }
            let at = f.blocks[b].insts.iter().position(|x| *x == i).expect("a user lies in its block");
            f.blocks[b].insts.insert(at, a);
        }
    }
    changed
}

fn count_to_zero(f: &mut Function) -> Change {
    let entry = f.blocks[Function::ENTRY].insts.iter().take_while(|i| !matches!(f.insts[**i].op, Inst::Cmp(..))).filter(|i| matches!(f.insts[**i].op, Inst::Iconst(_, 0)));
    let mut zeros: Vec<(Type, Value)> = entry.map(|i| (f.ty(f.insts[*i].first), f.insts[*i].first)).collect();
    let present = zeros.len();
    let mut changed = false;
    for b in f.blocks.ids() {
        let mut steps: Vec<(Value, i64, Value)> = vec![];
        for at in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[at];
            match f.insts[i].op {
                Inst::Bin(BinOp::Add, x, k) if !f.ty(x).is_vector() => {
                    if let Some(k) = f.as_iconst(k) {
                        steps.push((x, k, f.insts[i].first));
                    }
                }
                Inst::Cmp(cc @ (Cc::Eq | Cc::Ne), x, c) if !f.ty(x).is_vector() => {
                    let Some(c) = f.as_iconst(c) else { continue };
                    let ty = f.ty(x);
                    let gone = |k: i64| c.wrapping_add(k) as u64 & fold::mask(ty.scalar_bits()) == 0;
                    let Some(step) = steps.iter().find(|s| s.0 == x && c != 0 && gone(s.1)).map(|s| s.2) else { continue };
                    let zero = match zeros.iter().find(|z| z.0 == ty) {
                        Some(z) => z.1,
                        None => {
                            let z = f.make_inst(Inst::Iconst(ty, 0), &[ty], Span::NONE);
                            zeros.push((ty, f.insts[z].first));
                            f.insts[z].first
                        }
                    };
                    f.insts[i].op = Inst::Cmp(cc, step, zero);
                    changed = true;
                }
                _ => {}
            }
        }
    }
    let leaves = zeros[present..].iter().map(|z| match f.values[z.1].def {
        Def::Inst(i, _) => i,
        Def::Param(..) => unreachable!(),
    });
    let leaves: Vec<InstId> = leaves.collect();
    f.blocks[Function::ENTRY].insts.splice(0..0, leaves);
    if changed { Change::Marks } else { Change::None }
}
