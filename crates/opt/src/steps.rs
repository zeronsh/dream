use crate::fold;
use crate::pm::{Body, Change, Pass};
use dream_base::Span;
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::*;

pub const REUSE_STEPS: Pass = Pass { name: "reuse-steps", run };

const MOST_PRODUCTS: usize = 16;

fn run(body: &mut Body) -> Change {
    let (cfg, loops) = (body.cfg(), body.loops());
    let after = go_on_from_the_next(&mut body.f, &cfg, &loops);
    let once = !body.f.attrs.narrow && multiply_once(&mut body.f, &cfg, &loops);
    let counted = count_to_zero(&mut body.f);
    if after || once { Change::Insts } else { counted }
}

fn multiply_once(f: &mut Function, cfg: &Cfg, loops: &Loops) -> bool {
    struct Product {
        index: Value,
        scale: u32,
        at: Block,
        users: Vec<InstId>,
    }
    let is_long = |scale: u32| !scale.is_power_of_two() && ![3, 5, 9].iter().any(|m| scale % m == 0 && matches!(scale / m, 1 | 2 | 4 | 8));
    let mut found: Vec<Product> = vec![];
    for &b in &cfg.rpo {
        for i in &f.blocks[b].insts {
            let Inst::Addr { index, scale, .. } = f.insts[*i].op else { continue };
            if index.is_none() || !is_long(scale) {
                continue;
            }
            match found.iter_mut().rev().take(MOST_PRODUCTS).find(|p| p.index == index && p.scale == scale && loops.of[p.at] == loops.of[b] && cfg.dominates(p.at, b)) {
                Some(p) => p.users.push(*i),
                None => found.push(Product { index, scale, at: b, users: vec![*i] }),
            }
        }
    }
    found.retain(|p| p.users.len() > 1);
    for p in &found {
        let (ty, span) = (f.ty(p.index), f.spans[p.users[0]]);
        let by = f.make_inst(Inst::Iconst(ty, p.scale as i64), &[ty], span);
        let whole = f.make_inst(Inst::Bin(BinOp::Mul, p.index, f.insts[by].first), &[ty], span);
        let at = f.blocks[p.at].insts.iter().position(|i| *i == p.users[0]).expect("the first user lies in its block");
        f.blocks[p.at].insts.splice(at..at, [by, whole]);
        for i in &p.users {
            let Inst::Addr { base, disp, .. } = f.insts[*i].op else { unreachable!() };
            f.insts[*i].op = Inst::Addr { base, index: f.insts[whole].first, scale: 1, disp };
        }
    }
    !found.is_empty()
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
    let mut counters: Vec<Counter> = vec![];
    let mut held: Vec<Value> = vec![];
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
            if let Some(step) = step {
                held.push(*p);
                counters.push(Counter { lives_in: l, next: *next, made_in: Block::NONE, step, users: vec![], stays: false });
            }
        }
    }
    if counters.is_empty() {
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
    for c in &mut counters {
        c.made_in = lies_in(f, c.next);
        c.stays = !loops.contains(c.lives_in, c.made_in);
    }
    const FREE: u32 = u32::MAX;
    let mut tied = vec![FREE; f.values.len()];
    held.iter().enumerate().for_each(|(k, p)| tied[p.0 as usize] = k as u32);
    let tie = |tied: &[u32], v: Value| tied.get(v.0 as usize).copied().filter(|k| *k != FREE).map(|k| k as usize);
    let counter_of = |f: &Function, tied: &[u32], op: &Inst| {
        let Inst::Addr { base, index, .. } = *op else { return None };
        let of = |v: Value| tie(tied, v).filter(|_| matches!(f.values[v].def, Def::Param(..)));
        let (c, other) = match (of(base), of(index)) {
            (Some(c), None) => (c, index),
            (None, Some(c)) => (c, base),
            _ => return None,
        };
        (other.is_none() || !loops.contains(counters[c].lives_in, lies_in(f, other))).then_some(c)
    };
    for b in &cfg.rpo {
        for i in &f.blocks[*b].insts {
            if let Some(c) = counter_of(f, &tied, &f.insts[*i].op).filter(|c| loops.contains(counters[*c].lives_in, *b)) {
                tied[f.insts[*i].first.0 as usize] = c as u32;
            }
        }
    }
    let mut found: Vec<(usize, Option<(Block, InstId)>)> = vec![];
    for b in &cfg.rpo {
        let is_after = |v: Value| tie(&tied, v).filter(|c| !loops.contains(counters[*c].lives_in, *b));
        for i in &f.blocks[*b].insts {
            let op = &f.insts[*i].op;
            let through = match *op {
                Inst::Load(_, p, ..) => Some(p),
                Inst::Store(v, p, ..) if v != p => Some(p),
                Inst::Addr { base, index, .. } if index != base => counter_of(f, &tied, op).map(|c| if held[c] == base { base } else { index }),
                _ => None,
            };
            f.operands(op, |v| {
                if let Some(c) = is_after(v) {
                    let direct = matches!(op, Inst::Addr { .. });
                    let fits = through == Some(v) && direct == matches!(f.values[v].def, Def::Param(..)) && cfg.dominates(counters[c].made_in, *b);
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
    for (p, c) in held.iter().zip(&counters).filter(|c| !c.1.stays) {
        let onward = |f: &Function, op: Inst| {
            let Inst::Addr { base, index, scale, disp } = op else { return None };
            let is_base = base == *p;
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
            let a = f.make_inst(moved, &[f.pointer()], Span::NONE);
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
