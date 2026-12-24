use dream_base::{FxHashMap, FxHashSet};
use dream_ir::build::Builder;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::*;

const LONGEST_STEP: u32 = 1 << 12;
const FARTHEST: i64 = 1 << 40;
const HIGHEST_START: i64 = 1 << 16;
const ABOVE: usize = 4;

struct Walk {
    before: Block,
    at: usize,
    counter: Value,
    next: InstId,
    cmp: InstId,
    again: bool,
    limit: Value,
    start: i64,
    sure: bool,
    places: Vec<InstId>,
    base: Value,
    scale: u32,
}

pub fn through_records(f: &Function) -> Option<Function> {
    let far = |op: &Inst| matches!(*op, Inst::Addr { index, scale, .. } if index.is_some() && !scale.is_power_of_two() && scale < LONGEST_STEP);
    if !f.blocks.iter().any(|b| b.insts.iter().any(|i| far(&f.insts[*i].op))) {
        return None;
    }
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let mut found: FxHashMap<Value, Walk> = FxHashMap::default();
    for l in loops.loops.iter() {
        if let Some(w) = walk(f, &cfg, l.header, &l.latches) {
            found.insert(w.counter, w);
        }
    }
    if found.is_empty() {
        return None;
    }
    let mut home: FxHashMap<Value, Block> = FxHashMap::default();
    for (b, d) in f.blocks.iter_enumerated() {
        d.params.iter().for_each(|v| _ = home.insert(*v, b));
        d.insts.iter().for_each(|i| f.insts[*i].results().for_each(|v| _ = home.insert(v, b)));
    }
    let nexts: FxHashMap<Value, Value> = found.values().map(|w| (f.insts[w.next].first, w.counter)).collect();
    let mut out: FxHashSet<Value> = FxHashSet::default();
    for (b, d) in f.blocks.iter_enumerated() {
        for &i in &d.insts {
            let op = f.insts[i].op;
            f.operands(&op, |v| {
                if let Some(w) = found.get_mut(&v) {
                    if i == w.next {
                        return;
                    }
                    match op {
                        Inst::Addr { base, index, scale, .. } if index == v && base != v && (w.places.is_empty() || (w.base, w.scale) == (base, scale)) => {
                            (w.base, w.scale) = (base, scale);
                            w.places.push(i);
                        }
                        _ => _ = out.insert(v),
                    }
                }
                if let Some(counter) = nexts.get(&v)
                    && i != found[counter].cmp
                {
                    out.insert(*counter);
                }
            });
        }
        let latch_of = |v: Value| nexts.get(&v).filter(|c| cfg.preds[home[c]].contains(&b) && found[c].before != b);
        let mut handed = 0;
        f.term_operands(&d.term, |v| {
            if found.contains_key(&v) {
                out.insert(v);
            }
            if let Some(c) = nexts.get(&v) {
                handed += 1;
                if handed > 1 || latch_of(v).is_none() {
                    out.insert(*c);
                }
            }
        });
    }
    let mut f = f.clone();
    let mut changed = false;
    let mut counters: Vec<Value> = found.keys().copied().collect();
    counters.sort_unstable();
    for c in counters {
        let w = &found[&c];
        let header = home[&c];
        let l = loops.of[header];
        let within = |v: Value| loops.contains(l, home[&v]);
        let latch = cfg.preds[header].iter().copied().find(|p| *p != w.before).unwrap();
        let each_turn = |i: &InstId| cfg.dominates(home[&f.insts[*i].first], latch);
        let fine = !out.contains(&c) && w.places.iter().any(each_turn);
        if !fine || w.scale.is_power_of_two() || w.scale >= LONGEST_STEP || within(w.base) || f.as_iconst(w.limit).is_none() && within(w.limit) {
            continue;
        }
        if f.as_iconst(w.limit).is_some_and(|k| k <= w.start || k > FARTHEST) {
            continue;
        }
        rewrite(&mut f, w);
        changed = true;
    }
    changed.then_some(f)
}

fn walk(f: &Function, cfg: &Cfg, header: Block, latches: &[Block]) -> Option<Walk> {
    let &[latch] = latches else { return None };
    let &[p, q] = &cfg.preds[header][..] else { return None };
    let before = if p == latch { q } else { p };
    if before == latch || header == Function::ENTRY {
        return None;
    }
    let Term::Jump(entry) = f.blocks[before].term else { return None };
    let Term::Br { cond, then, els, .. } = f.blocks[latch].term else { return None };
    if (then.block == header) == (els.block == header) {
        return None;
    }
    let again = then.block == header;
    let back = if again { then } else { els };
    let Def::Inst(cmp, _) = f.values[cond].def else { return None };
    let Inst::Cmp(cc, x, y) = f.insts[cmp].op else { return None };
    let cc = if again { cc } else { cc.negate() };
    let (cc, x, y) = if matches!(cc, Cc::Ugt) { (Cc::Ult, y, x) } else { (cc, x, y) };
    if !matches!(cc, Cc::Ult | Cc::Ne) {
        return None;
    }
    let step = |v: Value| -> Option<(InstId, usize)> {
        let Def::Inst(next, _) = f.values[v].def else { return None };
        let Inst::Bin(BinOp::Add, counter, by) = f.insts[next].op else { return None };
        let at = f.blocks[header].params.iter().position(|p| *p == counter)?;
        (f.ty(v) == Type::I64 && f.as_iconst(by) == Some(1) && f.vals[back.args][at] == v).then_some((next, at))
    };
    let (next, at, limit) = match (step(x), step(y)) {
        (Some((next, at)), None) => (next, at, y),
        (None, Some((next, at))) if cc == Cc::Ne => (next, at, x),
        _ => return None,
    };
    let start = f.as_iconst(f.vals[entry.args][at]).filter(|k| (0..HIGHEST_START).contains(k))?;
    let sure = cc == Cc::Ne || f.as_iconst(limit).is_some() || start == 0 && is_not_zero(f, cfg, limit, before);
    Some(Walk { before, at, counter: f.blocks[header].params[at], next, cmp, again, limit, start, sure, places: vec![], base: Value::NONE, scale: 1 })
}

fn is_not_zero(f: &Function, cfg: &Cfg, v: Value, mut b: Block) -> bool {
    for _ in 0..ABOVE {
        let &[p] = &cfg.preds[b][..] else { return false };
        if let Term::Br { cond, then, els, .. } = f.blocks[p].term
            && then.block != els.block
            && let Some(Inst::Cmp(cc, x, y)) = f.def_inst(cond)
        {
            let cc = if then.block == b { cc } else { cc.negate() };
            let zero = |v: Value| f.as_iconst(v) == Some(0);
            if x == v && zero(y) && matches!(cc, Cc::Ne | Cc::Ugt) || y == v && (zero(x) && cc == Cc::Ne || cc == Cc::Ult) || x == v && cc == Cc::Ugt {
                return true;
            }
        }
        b = p;
    }
    false
}

fn rewrite(f: &mut Function, w: &Walk) {
    let term = std::mem::replace(&mut f.blocks[w.before].term, Term::None);
    let Term::Jump(to) = term else { unreachable!() };
    let mut e = Builder::at(f, w.before);
    let (scale, twos) = (w.scale, w.scale.trailing_zeros() as i64);
    let first = e.addr(w.base, Value::NONE, 1, (w.start * scale as i64) as i32);
    let end = match e.f.as_iconst(w.limit) {
        Some(k) => {
            let all = e.i64(k * scale as i64);
            e.addr(w.base, all, 1, 0)
        }
        None => {
            let limit = if w.sure {
                w.limit
            } else {
                let once = e.i64(w.start + 1);
                e.bin(BinOp::UMax, w.limit, once)
            };
            let end = e.addr(w.base, limit, scale, 0);
            if twos == 0 {
                end
            } else {
                let by = e.i64(64 - twos);
                let beyond = e.bin(BinOp::LShr, limit, by);
                e.addr(end, beyond, 1, 0)
            }
        }
    };
    e.f.vals[to.args][w.at] = first;
    f.blocks[w.before].term = term;
    let next = f.insts[w.next].first;
    for v in [w.counter, next] {
        f.values[v].ty = Type::PTR;
    }
    f.insts[w.next].op = Inst::Addr { base: w.counter, index: Value::NONE, scale: 1, disp: scale as i32 };
    for i in &w.places {
        let Inst::Addr { disp, .. } = f.insts[*i].op else { unreachable!() };
        f.insts[*i].op = Inst::Addr { base: w.counter, index: Value::NONE, scale: 1, disp };
    }
    f.insts[w.cmp].op = Inst::Cmp(if w.again { Cc::Ne } else { Cc::Eq }, next, end);
}
