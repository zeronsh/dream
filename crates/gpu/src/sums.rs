use crate::shader::writes;
use dream_base::FxHashSet;
use dream_ir::cfg::Cfg;
use dream_ir::{BinOp, Block, Cc, Def, Function, Hint, Inst, InstId, Target, Term, Type, UnOp, Value};

const LEAST: usize = 3;

struct Chain {
    first: Value,
    added: Vec<Value>,
    sums: Vec<Value>,
}

pub fn leaves(f: &Function, cond: Value) -> Vec<Value> {
    let (mut open, mut out) = (vec![cond], vec![]);
    while let Some(v) = open.pop() {
        match f.def_inst(v) {
            Some(Inst::Bin(BinOp::Or, a, b)) if f.ty(v) == Type::B1 => open.extend([a, b]),
            _ => out.push(v),
        }
    }
    out
}

pub fn sum_past_the_end(f: &Function, asked: Value) -> Option<(Value, Value, Value)> {
    let (sum, part) = match f.def_inst(asked)? {
        Inst::Cmp(Cc::Ult, s, p) => (s, p),
        Inst::Cmp(Cc::Ugt, p, s) => (s, p),
        _ => return None,
    };
    match f.def_inst(sum)? {
        Inst::Bin(BinOp::Add, a, b) if f.ty(sum) == Type::I32 && (part == a || part == b) => Some((sum, part, if part == a { b } else { a })),
        _ => None,
    }
}

fn chains(f: &Function, asked: &[(Value, Value, Value)]) -> Vec<Chain> {
    let mut out: Vec<Chain> = vec![];
    for &(sum, a, b) in asked {
        if asked.iter().any(|s| s.0 == a || s.0 == b) {
            continue;
        }
        let mut c = Chain { first: a, added: vec![b], sums: vec![sum] };
        loop {
            let last = *c.sums.last().unwrap();
            let next: Vec<_> = asked.iter().filter(|s| (s.1 == last) != (s.2 == last)).collect();
            let [n] = next[..] else { break };
            c.added.push(if n.1 == last { n.2 } else { n.1 });
            c.sums.push(n.0);
        }
        if c.sums.len() >= LEAST && out.iter().all(|o| !o.sums.iter().any(|s| c.sums.contains(s))) && c.sums.iter().all(|s| f.ty(*s) == Type::I32) {
            out.push(c);
        }
    }
    out
}

pub fn ask_once_for_a_sum(f: &mut Function, stays_at_the_end: bool) {
    for b in f.blocks.ids().collect::<Vec<_>>() {
        let Term::Br { cond, then, els, hint } = f.blocks[b].term else { continue };
        if !f.blocks[then.block].cold || !then.args.is_empty() || then.block == els.block {
            continue;
        }
        let all = leaves(f, cond);
        let asked: Vec<_> = all.iter().filter_map(|v| sum_past_the_end(f, *v).map(|s| (*v, s))).collect();
        let is_here = |v: Value| matches!(f.values[v].def, Def::Inst(i, _) if f.blocks[b].insts.contains(&i));
        let mut sums: Vec<_> = asked.iter().filter(|a| is_here(a.0) && is_here(a.1.0)).map(|a| a.1).collect();
        sums.sort_by_key(|s| s.0);
        sums.dedup();
        let found = chains(f, &sums);
        if found.is_empty() {
            continue;
        }
        if Cfg::compute(f).preds[then.block].len() != 1 {
            continue;
        }
        let is_known = |v: &Value| asked.iter().any(|a| a.0 == *v && found.iter().any(|c| c.sums.contains(&a.1.0)));
        let mut left: Vec<Value> = all.iter().copied().filter(|v| !is_known(v)).collect();
        let again = f.add_block();
        f.blocks[again].cold = true;
        let exact = repeated(f, again, cond);
        let old = f.blocks[b].insts.clone();
        let add = |f: &mut Function, op: Inst, ty: Type| {
            let i = f.make_inst(op, &[ty], dream_base::Span::NONE);
            f.blocks[b].insts.push(i);
            f.insts[i].first
        };
        let mut now: Vec<(Value, Value)> = vec![];
        for c in &found {
            if stays_at_the_end {
                let mut sum = c.first;
                for x in &c.added {
                    let room = add(f, Inst::Un(UnOp::Not, sum), Type::I32);
                    let part = add(f, Inst::Bin(BinOp::UMin, *x, room), Type::I32);
                    sum = add(f, Inst::Bin(BinOp::Add, sum, part), Type::I32);
                }
                let last = add(f, Inst::Iconst(Type::I32, u32::MAX as i64), Type::I32);
                left.push(add(f, Inst::Cmp(Cc::Eq, sum, last), Type::B1));
                now.push((*c.sums.last().unwrap(), sum));
            } else {
                let any = c.added.iter().fold(c.first, |any, x| add(f, Inst::Bin(BinOp::Or, any, *x), Type::I32));
                let bits = 32 - (c.added.len() as u32 + 1).next_power_of_two().trailing_zeros();
                let most = add(f, Inst::Iconst(Type::I32, 1 << bits), Type::I32);
                left.push(add(f, Inst::Cmp(Cc::Uge, any, most), Type::B1));
            }
        }
        let quick = left.into_iter().reduce(|a, c| add(f, Inst::Bin(BinOp::Or, a, c), Type::B1)).unwrap();
        f.blocks[again].term = Term::Br { cond: exact, then, els, hint };
        f.blocks[b].term = Term::Br { cond: quick, then: Target { block: again, args: Default::default() }, els, hint: Hint::Unlikely };
        if now.is_empty() {
            continue;
        }
        let same = |v: Value| now.iter().find(|n| n.0 == v).map_or(v, |n| n.1);
        for to in f.blocks.ids().filter(|x| *x != again).collect::<Vec<_>>() {
            for i in f.blocks[to].insts.clone() {
                let is_asked = asked.iter().any(|a| f.insts[i].results().any(|v| v == a.0));
                if !is_asked {
                    f.map_operands(i, same);
                }
            }
            f.map_term_operands(to, same);
        }
        settle_order(f, b, &old);
    }
    sweep(f);
}

fn repeated(f: &mut Function, to: Block, v: Value) -> Value {
    let op = match f.def_inst(v) {
        Some(Inst::Bin(BinOp::Or, x, y)) if f.ty(v) == Type::B1 => {
            let (x, y) = (repeated(f, to, x), repeated(f, to, y));
            Inst::Bin(BinOp::Or, x, y)
        }
        Some(op @ Inst::Cmp(..)) => op,
        _ => return v,
    };
    let i = f.make_inst(op, &[Type::B1], dream_base::Span::NONE);
    f.blocks[to].insts.push(i);
    f.insts[i].first
}

pub fn settle_order(f: &mut Function, b: Block, old: &[InstId]) {
    let all = std::mem::take(&mut f.blocks[b].insts);
    let made: Vec<InstId> = all.iter().copied().filter(|i| !old.contains(i)).collect();
    let mut is_done: FxHashSet<InstId> = FxHashSet::default();
    let mut out = vec![];
    let of = |f: &Function, v: Value| if let Def::Inst(i, _) = f.values[v].def { Some(i) } else { None };
    fn put(f: &Function, i: InstId, made: &[InstId], is_done: &mut FxHashSet<InstId>, out: &mut Vec<InstId>, of: &dyn Fn(&Function, Value) -> Option<InstId>) {
        if !is_done.insert(i) {
            return;
        }
        let mut from = vec![];
        f.operands(&f.insts[i].op, |v| from.push(v));
        for i in from.into_iter().filter_map(|v| of(f, v)).filter(|i| made.contains(i)) {
            put(f, i, made, is_done, out, of);
        }
        out.push(i);
    }
    all.iter().for_each(|i| put(f, *i, &made, &mut is_done, &mut out, &of));
    f.blocks[b].insts = out;
}

pub fn sweep(f: &mut Function) {
    let mut is_needed = vec![false; f.values.len()];
    let mut open: Vec<Value> = vec![];
    for b in f.blocks.iter() {
        b.insts.iter().filter(|i| writes(&f.insts[**i].op)).for_each(|i| f.operands(&f.insts[*i].op, |v| open.push(v)));
        f.term_operands(&b.term, |v| open.push(v));
    }
    while let Some(v) = open.pop() {
        if std::mem::replace(&mut is_needed[v.0 as usize], true) {
            continue;
        }
        if let Def::Inst(i, _) = f.values[v].def {
            f.operands(&f.insts[i].op, |v| open.push(v));
        }
    }
    for b in f.blocks.ids().collect::<Vec<_>>() {
        let insts = std::mem::take(&mut f.blocks[b].insts);
        f.blocks[b].insts = insts.into_iter().filter(|i| writes(&f.insts[*i].op) || f.insts[*i].results().any(|v| is_needed[v.0 as usize])).collect();
    }
}
