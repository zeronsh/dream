use crate::tree::settle_edges;
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::{Cfg, Loop, Loops};
use dream_ir::{BinOp, Block, Cc, Def, Function, Hint, Inst, Target, Term, Value};

struct Count {
    head: Block,
    pre: Block,
    latch: Block,
    again: Target,
    first: Target,
    cc: Cc,
    which: usize,
    limit: Value,
    out: Target,
    leaves: Vec<Value>,
    read_after: Vec<(Value, usize)>,
    after: Vec<Block>,
}

fn is_the_sum_with(f: &Function, sum: Value, init: Value) -> Option<Value> {
    match f.def_inst(sum)? {
        Inst::Bin(BinOp::Add, a, b) if a == init => Some(b),
        Inst::Bin(BinOp::Add, a, b) if b == init => Some(a),
        _ => None,
    }
}

pub fn holds_at_first(f: &Function, cfg: &Cfg, pre: Block, cc: Cc, init: Value, limit: Value) -> bool {
    let same = |x: Value, y: Value| x == y || f.as_iconst(x).is_some() && f.as_iconst(x) == f.as_iconst(y);
    if let (Some(a), Some(b)) = (f.as_iconst(init), f.as_iconst(limit)) {
        return if matches!(cc, Cc::Ult | Cc::Ule | Cc::Ugt | Cc::Uge) { cc.holds(a as u32 as i64, b as u32 as i64) } else { cc.holds(a, b) };
    }
    let more = matches!(cc, Cc::Ult | Cc::Ne).then(|| is_the_sum_with(f, limit, init)).flatten();
    let (mut is_more, mut is_whole) = (false, cc == Cc::Ne);
    let mut b = pre;
    while b != Function::ENTRY {
        if let [from] = cfg.preds[b][..]
            && let Term::Br { cond, then, els, .. } = f.blocks[from].term
            && then.block != els.block
            && let Some(Inst::Cmp(own, x, y)) = f.def_inst(cond)
        {
            let own = if then.block == b { own } else { own.negate() };
            if let Some(more) = more {
                is_more |= own == Cc::Ne && (x == more && f.as_iconst(y) == Some(0) || y == more && f.as_iconst(x) == Some(0));
                is_whole |= own == Cc::Uge && x == limit && (y == init || y == more) || own == Cc::Ule && y == limit && (x == init || x == more);
                if is_more && is_whole {
                    return true;
                }
            }
            let is_same = own == cc && same(x, init) && same(y, limit) || own.swap() == cc && same(y, init) && same(x, limit);
            let zero = f.as_iconst(init) == Some(0) && cc == Cc::Ult;
            let is_some = own == Cc::Ne && (x == limit && f.as_iconst(y) == Some(0) || y == limit && f.as_iconst(x) == Some(0));
            if is_same || zero && is_some {
                return true;
            }
        }
        b = cfg.idom[b];
    }
    false
}

fn count(f: &Function, cfg: &Cfg, l: &Loop) -> Option<Count> {
    let head = l.header;
    let [a, b] = cfg.preds[head][..] else { return None };
    let (pre, latch) = if l.blocks.contains(&a) { (b, a) } else { (a, b) };
    if l.blocks.contains(&pre) || !l.blocks.contains(&latch) {
        return None;
    }
    let Term::Jump(first) = f.blocks[pre].term else { return None };
    let through = |t: Target| match f.blocks[t.block].term {
        Term::Jump(to) if t.args.is_empty() && f.blocks[t.block].insts.is_empty() && cfg.preds[t.block].len() == 1 => to,
        _ => t,
    };
    let latch = if let (Term::Jump(_), [from]) = (f.blocks[latch].term, &cfg.preds[latch][..]) { *from } else { latch };
    if !l.blocks.contains(&latch) {
        return None;
    }
    let Term::Br { cond, then, els, .. } = f.blocks[latch].term else { return None };
    let (then, els) = (through(then), through(els));
    let (again, out, stays) = if then.block == head { (then, els, true) } else { (els, then, false) };
    if again.block != head || out.block == head || l.blocks.contains(&out.block) {
        return None;
    }
    let inside: FxHashSet<Value> = l.blocks.iter().flat_map(|b| f.blocks[*b].params.iter().copied().chain(f.blocks[*b].insts.iter().flat_map(|i| f.insts[*i].results()))).collect();
    let is_inside = |v: Value| inside.contains(&v);
    let Some(Inst::Cmp(cc, x, y)) = f.def_inst(cond) else { return None };
    let cc = if stays { cc } else { cc.negate() };
    let next = f.vals[again.args].to_vec();
    let of = |v: Value| next.iter().position(|n| *n == v);
    let (cc, which, limit) = match (of(x), of(y)) {
        (Some(k), None) => (cc, k, y),
        (None, Some(k)) => (cc.swap(), k, x),
        _ => return None,
    };
    let params = &f.blocks[head].params;
    let Some(Inst::Bin(BinOp::Add | BinOp::Shl, i, by)) = f.def_inst(next[which]) else { return None };
    if i != params[which] || f.as_iconst(by).is_none() || is_inside(limit) && f.as_iconst(limit).is_none() {
        return None;
    }
    let leaves = f.vals[out.args].iter().map(|v| match of(*v) {
        Some(k) => Some(params[k]),
        None => (!is_inside(*v)).then_some(*v),
    }).collect::<Option<Vec<_>>>()?;
    let mut is_read = false;
    let mut read_after = vec![];
    let mut ways_out = 0;
    l.blocks.iter().for_each(|b| f.successors(*b, |t| ways_out += !l.blocks.contains(&t.block) as u32));
    let mut after = vec![out.block];
    let mut k = 0;
    while k < after.len() {
        f.successors(after[k], |t| {
            if !after.contains(&t.block) {
                after.push(t.block);
            }
        });
        k += 1;
    }
    after.retain(|b| !l.blocks.contains(b));
    for &b in &after {
        let mut look = |v: Value| match of(v) {
            _ if f.as_iconst(v).is_some() || !is_inside(v) => {}
            Some(k) if ways_out == 1 => read_after.push((v, k)),
            _ => is_read = true,
        };
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut look));
        f.term_operands(&f.blocks[b].term, &mut look);
    }
    (!is_read && holds_at_first(f, cfg, pre, cc, f.vals[first.args][which], limit)).then_some(Count { head, pre, latch, again, first, cc, which, limit, out, leaves, read_after, after })
}

fn asks_first(f: &mut Function, c: &Count) {
    let top = f.add_block();
    let old = std::mem::take(&mut f.blocks[c.head].params);
    let new: Vec<Value> = old.iter().map(|p| f.add_param(top, f.ty(*p))).collect();
    let now: FxHashMap<Value, Value> = old.iter().copied().zip(new.iter().copied()).collect();
    let at = |v: Value| now.get(&v).copied().unwrap_or(v);
    let limit = match f.def_inst(c.limit) {
        Some(op @ Inst::Iconst(..)) => {
            let i = f.make_inst(op, &[f.ty(c.limit)], dream_base::Span::NONE);
            f.blocks[top].insts.push(i);
            f.insts[i].first
        }
        _ => c.limit,
    };
    let cond = f.make_inst(Inst::Cmp(c.cc, new[c.which], limit), &[dream_ir::Type::B1], dream_base::Span::NONE);
    f.blocks[top].insts.push(cond);
    let cond = f.insts[cond].first;
    for (p, args) in [(c.pre, c.first.args), (c.latch, c.again.args)] {
        f.blocks[p].term = Term::Jump(Target { block: top, args });
    }
    let last = |v: Value| c.read_after.iter().find(|r| r.0 == v).map_or(v, |r| new[r.1]);
    for &b in c.after.iter().filter(|_| !c.read_after.is_empty()) {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, last);
        }
        f.map_term_operands(b, last);
    }
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, at);
        }
        f.map_term_operands(b, at);
    }
    let leaves: Vec<Value> = c.leaves.iter().map(|v| at(*v)).collect();
    let args = f.vals.extend(leaves);
    f.blocks[top].term = Term::Br { cond, then: Target { block: c.head, args: Default::default() }, els: Target { block: c.out.block, args }, hint: Hint::None };
}

fn without_same_params(f: &mut Function) {
    loop {
        let cfg = Cfg::compute(f);
        let found = cfg.rpo[1..].iter().find_map(|&b| {
            (0..f.blocks[b].params.len()).find_map(|k| {
                let own = f.blocks[b].params[k];
                let mut only = None;
                let mut is_same = true;
                for &p in &cfg.preds[b] {
                    f.successors(p, |t| {
                        if t.block == b && f.vals[t.args][k] != own {
                            is_same &= only.is_none_or(|o| o == f.vals[t.args][k]);
                            only = Some(f.vals[t.args][k]);
                        }
                    });
                }
                only.filter(|_| is_same).map(|v| (b, k, own, v))
            })
        });
        let Some((b, k, own, v)) = found else { return };
        f.blocks[b].params.remove(k);
        for (at, p) in f.blocks[b].params.clone().into_iter().enumerate() {
            f.values[p].def = Def::Param(b, at as u32);
        }
        let without = |f: &mut Function, t: &mut Target| {
            if t.block == b {
                let left: Vec<Value> = f.vals[t.args].iter().enumerate().filter(|x| x.0 != k).map(|x| *x.1).collect();
                t.args = f.vals.extend(left);
            }
        };
        for p in cfg.rpo.iter().copied() {
            let mut term = f.blocks[p].term;
            match &mut term {
                Term::Jump(t) => without(f, t),
                Term::Br { then, els, .. } => {
                    without(f, then);
                    without(f, els);
                }
                _ => {}
            }
            f.blocks[p].term = term;
            for i in f.blocks[p].insts.clone() {
                f.map_operands(i, |x| if x == own { v } else { x });
            }
            f.map_term_operands(p, |x| if x == own { v } else { x });
        }
    }
}

pub fn ask_at_the_top(f: &mut Function) {
    let mut done: Vec<Block> = vec![];
    loop {
        let cfg = Cfg::compute(f);
        let loops = Loops::compute(f, &cfg);
        let Some(l) = loops.loops.iter().find(|l| !done.contains(&l.header)) else { break };
        done.push(l.header);
        if let Some(c) = count(f, &cfg, l) {
            done.push(c.head);
            asks_first(f, &c);
            done.push(Block(f.blocks.len() as u32 - 1));
        }
    }
    without_same_params(f);
    settle_edges(f);
    f.compact();
}
