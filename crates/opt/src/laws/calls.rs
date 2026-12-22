use super::check::agree;
use super::split::call;
use super::{Op, quiet};
use crate::loops::edit::*;
use crate::pm::Body;
use dream_base::{FxHashMap, IndexVec};
use dream_ir::cfg::{LoopId, Loops};
use dream_ir::*;

struct Calls {
    home: IndexVec<Value, Block>,
    uses: FxHashMap<Value, u32>,
    map: Subst,
    seen: FxHashMap<(FuncId, Vec<Value>), Vec<(Block, Vec<Value>)>>,
}

enum New {
    Values(Vec<Value>),
    Paired { alone: Vec<Value>, pair_first: bool, pair: [Vec<Value>; 2] },
}

pub fn rewrite(body: &mut Body) -> bool {
    let (cfg, loops) = (body.cfg(), body.loops());
    let cx = body.cx;
    let f = &mut body.f;
    let mut c = Calls { home: IndexVec::from_elem(Block::NONE, f.values.len()), uses: FxHashMap::default(), map: Subst::default(), seen: FxHashMap::default() };
    for &b in &cfg.rpo {
        f.blocks[b].params.iter().for_each(|p| c.home[*p] = b);
        for i in &f.blocks[b].insts {
            f.insts[*i].results().for_each(|r| c.home[r] = b);
            f.operands(&f.insts[*i].op, |v| *c.uses.entry(v).or_default() += 1);
        }
        f.term_operands(&f.blocks[b].term, |v| *c.uses.entry(v).or_default() += 1);
    }
    let mut changed = false;
    for &b in &cfg.rpo {
        let mut k = 0;
        while k < f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            k += 1;
            f.map_operands(i, |v| get(&c.map, v));
            let Inst::Call(callee @ Callee::Func(g), args) = f.insts[i].op else { continue };
            if !quiet(cx.summary(g)) {
                continue;
            }
            let args = f.vals[args].to_vec();
            let results: Vec<Value> = f.insts[i].results().collect();
            let op = Op::of(cx, callee);
            let symmetric = op.is_some_and(|o| o.may(Laws::COMMUTATIVE));
            let mut key = args.clone();
            if symmetric && args[..results.len()] > args[results.len()..] {
                key.rotate_left(results.len());
            }
            let earlier = c.seen.get(&(g, key.clone())).and_then(|all| all.iter().find(|e| cfg.dominates(e.0, b))).map(|e| e.1.clone());
            let new = earlier.map(New::Values).or_else(|| undone(f, cx.m, g, &args, cx.summary(g).fails.some())).or_else(|| simpler(f, &c, &loops, b, &op?, &args));
            let Some(new) = new else {
                c.seen.entry((g, key)).or_default().push((b, results));
                continue;
            };
            changed = true;
            let mut e = Emit::new(f, f.spans[i]);
            let values = match new {
                New::Values(v) => v,
                New::Paired { alone, pair_first, pair: [p, q] } => {
                    let op = op.expect("only lawful calls are paired");
                    let pair = call(&mut e, &op, &p, &q);
                    if pair_first { call(&mut e, &op, &pair, &alone) } else { call(&mut e, &op, &alone, &pair) }
                }
            };
            if cx.opts.check_laws {
                agree(&mut e, &results, &values);
            } else {
                e.f.insts[i] = InstNode { op: Inst::Nop, first: Value::NONE, count: 0 };
            }
            let made = e.out;
            c.home.resize(f.values.len(), b);
            k += made.len();
            f.blocks[b].insts.splice(k - made.len()..k - made.len(), made);
            c.map.extend(results.into_iter().zip(values));
        }
        f.map_term_operands(b, |v| get(&c.map, v));
    }
    if changed {
        resolve_map(&mut c.map);
        replace_uses(f, cfg.rpo.iter().copied(), &c.map);
    }
    changed
}

fn undone(f: &Function, m: &Module, g: FuncId, args: &[Value], traps: bool) -> Option<New> {
    let laws = m.decls[g].attrs.laws;
    if !laws.usable(Laws::UNDOES, traps) {
        return None;
    }
    let Def::Inst(i, 0) = f.values[*args.first()?].def else { return None };
    let Inst::Call(Callee::Func(inner), given) = f.insts[i].op else { return None };
    (m.decls[inner].attrs.laws.name == laws.undoes && f.insts[i].results().eq(args.iter().copied())).then(|| New::Values(f.vals[given].to_vec()))
}

fn is_unit(f: &Function, op: &Op, vs: &[Value]) -> bool {
    vs.iter().zip(op.laws.identity).all(|(v, x)| match f.def_inst(*v) {
        Some(Inst::Iconst(ty, c)) => c == wrap(ty, *x),
        Some(Inst::Fconst(_, c)) => c == *x as u64,
        _ => false,
    })
}

fn simpler(f: &Function, c: &Calls, loops: &Loops, b: Block, op: &Op, args: &[Value]) -> Option<New> {
    let (x, y) = args.split_at(op.n);
    if op.may(Laws::LEFT_IDENTITY) && is_unit(f, op, x) {
        return Some(New::Values(y.to_vec()));
    }
    if op.may(Laws::RIGHT_IDENTITY) && is_unit(f, op, y) || op.may(Laws::IDEMPOTENT) && x == y {
        return Some(New::Values(x.to_vec()));
    }
    if !op.may(Laws::ASSOCIATIVE) {
        return None;
    }
    let inner = |vs: &[Value]| {
        let Def::Inst(i, 0) = f.values[vs[0]].def else { return None };
        let Inst::Call(Callee::Func(g), given) = f.insts[i].op else { return None };
        let whole = g == op.g && f.insts[i].results().eq(vs.iter().copied());
        whole.then(|| (f.vals[given][..op.n].to_vec(), f.vals[given][op.n..].to_vec()))
    };
    let symmetric = op.may(Laws::COMMUTATIVE);
    for (whole, other, first) in [(x, y, true), (y, x, false)] {
        let Some((p, q)) = inner(whole) else { continue };
        if op.may(Laws::IDEMPOTENT) && (if first { q == other } else { p == other } || symmetric && (p == other || q == other)) {
            return Some(New::Values(whole.to_vec()));
        }
        if whole.iter().any(|v| c.uses.get(v) != Some(&1)) {
            continue;
        }
        let l = loops.of[b];
        let settled = |vs: &[Value]| vs.iter().all(|v| matches!(f.def_inst(*v), Some(Inst::Iconst(..) | Inst::Fconst(..)))) || l.is_some() && vs.iter().all(|v| is_outside(loops, l, c.home[*v]));
        let (sp, sq, so) = (settled(&p), settled(&q), settled(other));
        if !so || sp && sq {
            continue;
        }
        let other = other.to_vec();
        let paired = |alone: Vec<Value>, pair_first: bool, pair: [Vec<Value>; 2]| Some(New::Paired { alone, pair_first, pair });
        match (first, sp, sq) {
            (true, false, true) => return paired(p, false, [q, other]),
            (false, true, false) => return paired(q, true, [other, p]),
            (true, true, false) if symmetric => return paired(q, false, [p, other]),
            (false, false, true) if symmetric => return paired(p, false, [other, q]),
            _ => {}
        }
    }
    None
}

fn is_outside(loops: &Loops, l: LoopId, home: Block) -> bool {
    home.is_some() && !loops.contains(l, home)
}
