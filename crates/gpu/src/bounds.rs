use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, Builder, Cc, Function, Inst, InstId, Target, Term, Type, Value};

#[derive(Clone, Copy, PartialEq)]
enum Bound {
    Low,
    High(u32),
    Both(u32),
}

fn bound(f: &Function, v: Value, is_outside: bool) -> Option<(Value, Bound)> {
    let Some(Inst::Cmp(cc, x, k)) = f.def_inst(v) else { return None };
    if f.ty(x) != Type::I32 {
        return None;
    }
    let k = f.as_iconst(k)? as i32;
    let most = |k: i32| (k >= 0).then_some(Bound::High(k as u32));
    let cc = if is_outside { cc } else { cc.negate() };
    Some((
        x,
        match cc {
            Cc::Slt if k == 0 => Bound::Low,
            Cc::Sle if k == -1 => Bound::Low,
            Cc::Sgt => most(k)?,
            Cc::Sge if k > 0 => most(k - 1)?,
            Cc::Ugt if k >= 0 => Bound::Both(k as u32),
            Cc::Uge if k > 0 => Bound::Both(k as u32 - 1),
            _ => return None,
        },
    ))
}

fn leaves(f: &Function, op: BinOp, v: Value, out: &mut Vec<Value>) {
    match f.def_inst(v) {
        Some(Inst::Bin(o, a, b)) if o == op => {
            leaves(f, op, a, out);
            leaves(f, op, b, out);
        }
        _ => out.push(v),
    }
}

fn joined(f: &mut Function, root: InstId, block: Block, op: BinOp) -> bool {
    let is_outside = op == BinOp::Or;
    let mut all = vec![];
    leaves(f, op, f.insts[root].first, &mut all);
    let found: Vec<(Value, Bound)> = all.iter().filter_map(|v| bound(f, *v, is_outside)).collect();
    let mut both: Vec<(Value, u32)> = vec![];
    for (x, b) in &found {
        let most = match b {
            Bound::Both(k) => *k,
            Bound::High(k) if found.iter().any(|(y, b)| y == x && !matches!(b, Bound::High(_))) => *k,
            _ => continue,
        };
        match both.iter_mut().find(|o| o.0 == *x) {
            Some(o) => o.1 = o.1.min(most),
            None => both.push((*x, most)),
        }
    }
    let mut groups: Vec<(u32, Vec<Value>)> = vec![];
    for (x, k) in both.iter().copied() {
        match groups.iter_mut().find(|g| g.0 == k && (k + 1).is_power_of_two()) {
            Some(g) => g.1.push(x),
            None => groups.push((k, vec![x])),
        }
    }
    let kept: Vec<Value> = all.iter().copied().filter(|v| bound(f, *v, is_outside).is_none_or(|(x, _)| !both.iter().any(|o| o.0 == x))).collect();
    if kept.len() + groups.len() >= all.len() {
        return false;
    }
    let at = f.blocks[block].insts.iter().position(|i| *i == root).unwrap();
    let behind = f.blocks[block].insts.split_off(at);
    let term = std::mem::replace(&mut f.blocks[block].term, Term::None);
    let mut b = Builder::at(f, block);
    let mut now = kept;
    for (k, xs) in groups {
        let x = xs.into_iter().reduce(|x, y| b.bin(BinOp::Or, x, y)).unwrap();
        let k = b.iconst(Type::I32, k as i64);
        now.push(b.cmp(if is_outside { Cc::Ugt } else { Cc::Ule }, x, k));
    }
    let last = now.pop().unwrap();
    let one = now.into_iter().rev().fold(last, |a, v| b.bin(op, v, a));
    f.insts[root].op = f.def_inst(one).unwrap();
    f.blocks[block].insts.extend(behind);
    f.blocks[block].term = term;
    true
}

pub fn ask_once(f: &mut Function) {
    let mut inner = vec![false; f.values.len()];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::Bin(op, a, b) = f.insts[*i].op {
            let same = |v: Value| matches!(f.def_inst(v), Some(Inst::Bin(o, ..)) if o == op);
            [a, b].into_iter().filter(|v| same(*v)).for_each(|v| inner[v.0 as usize] = true);
        }
    }
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for i in f.blocks[b].insts.clone() {
            if let Inst::Bin(op @ (BinOp::Or | BinOp::And), x, _) = f.insts[i].op
                && f.ty(x) == Type::B1
                && !inner[f.insts[i].first.0 as usize]
            {
                joined(f, i, b, op);
            }
        }
    }
}

pub fn asks_the_same_values(f: &Function, first: Value, next: Block) -> bool {
    let Term::Br { cond: then, .. } = f.blocks[next].term else { return false };
    let values = |v: Value| {
        let mut out = vec![];
        for op in [BinOp::Or, BinOp::And] {
            let mut all = vec![];
            leaves(f, op, v, &mut all);
            let own: Vec<Option<Value>> = all.iter().map(|v| [true, false].into_iter().find_map(|side| bound(f, *v, side)).map(|b| b.0)).collect();
            if own.iter().all(|x| x.is_some()) {
                out = own.into_iter().flatten().collect();
            }
        }
        out
    };
    let (own, next) = (values(first), values(then));
    !next.is_empty() && next.iter().all(|x| own.contains(x))
}

fn terms(f: &Function, uses: &[u32], v: Value, out: &mut Vec<Value>) {
    for x in match f.def_inst(v) {
        Some(Inst::Bin(BinOp::Add, a, b)) => [a, b],
        _ => return out.push(v),
    } {
        if uses[x.0 as usize] == 1 && matches!(f.def_inst(x), Some(Inst::Bin(BinOp::Add, ..))) { terms(f, uses, x, out) } else { out.push(x) }
    }
}

pub fn add_before_loops(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    if loops.loops.is_empty() {
        return;
    }
    let mut uses = vec![0u32; f.values.len()];
    let mut inner = vec![false; f.values.len()];
    let mut home = vec![Block::NONE; f.values.len()];
    for &b in &cfg.rpo {
        f.blocks[b].params.iter().for_each(|v| home[v.0 as usize] = b);
        for i in &f.blocks[b].insts {
            f.insts[*i].results().for_each(|v| home[v.0 as usize] = b);
            f.operands(&f.insts[*i].op, |v| uses[v.0 as usize] += 1);
        }
        f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize] += 1);
    }
    for i in cfg.rpo.iter().flat_map(|b| &f.blocks[*b].insts) {
        if let Inst::Bin(BinOp::Add, a, b) = f.insts[*i].op {
            [a, b].into_iter().filter(|v| uses[v.0 as usize] == 1).for_each(|v| inner[v.0 as usize] = true);
        }
    }
    for &b in &cfg.rpo {
        let Some(l) = loops.of[b].some() else { continue };
        let before = cfg.idom[loops.loops[l].header];
        for i in f.blocks[b].insts.clone() {
            let v = f.insts[i].first;
            if !matches!(f.insts[i].op, Inst::Bin(BinOp::Add, x, _) if f.ty(x) == Type::I32) || inner[v.0 as usize] {
                continue;
            }
            let mut all = vec![];
            terms(f, &uses, v, &mut all);
            let is_out = |v: &Value| home.get(v.0 as usize).is_some_and(|h| h.is_some() && !loops.contains(l, *h)) || f.as_iconst(*v).is_some();
            let (out, own): (Vec<Value>, Vec<Value>) = all.into_iter().partition(is_out);
            if own.is_empty() || out.len() < 2 || out.iter().all(|v| f.as_iconst(*v).is_some()) {
                continue;
            }
            let term = std::mem::replace(&mut f.blocks[before].term, Term::None);
            let mut to = Builder::at(f, before);
            let out: Vec<Value> = out
                .into_iter()
                .map(|v| match to.f.as_iconst(v) {
                    Some(k) => to.iconst(Type::I32, k),
                    None => v,
                })
                .collect();
            let sum = out.into_iter().reduce(|a, b| to.bin(BinOp::Add, a, b)).unwrap();
            f.blocks[before].term = term;
            let mut at = f.blocks[b].insts.iter().position(|x| *x == i).unwrap();
            let mut left = sum;
            for x in &own[1..] {
                let made = f.make_inst(Inst::Bin(BinOp::Add, *x, left), &[Type::I32], f.spans[i]);
                f.blocks[b].insts.insert(at, made);
                left = f.insts[made].first;
                at += 1;
            }
            f.insts[i].op = Inst::Bin(BinOp::Add, own[0], left);
        }
    }
}

fn way_out_of_a_loop(f: &Function) -> Option<(Block, Target, Vec<Block>)> {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    cfg.rpo.iter().filter(|b| **b != Function::ENTRY).find_map(|&b| {
        let Term::Jump(on) = f.blocks[b].term else { return None };
        let leaves = |p: &Block| loops.of[*p].is_some() && !loops.contains(loops.of[*p], b);
        let is_empty = f.blocks[b].params.is_empty() && f.blocks[b].insts.iter().all(|i| f.insts[*i].op.is_const());
        let is_met = || cfg.preds[on.block].iter().any(|p| *p != b && (leaves(p) || cfg.preds[*p].iter().any(leaves)));
        let turns = cfg.preds[b].iter().all(|p| matches!(f.blocks[*p].term, Term::Jump(_) | Term::Br { .. }));
        (is_empty && on.block != b && turns && cfg.preds[b].iter().any(leaves) && is_met()).then(|| (b, on, cfg.preds[b].to_vec()))
    })
}

pub fn leave_loops_straight(f: &mut Function) {
    while let Some((b, on, before)) = way_out_of_a_loop(f) {
        let consts = std::mem::take(&mut f.blocks[b].insts);
        f.blocks[Function::ENTRY].insts.splice(0..0, consts);
        for p in before {
            if let Term::Jump(t) = &mut f.blocks[p].term
                && t.block == b
            {
                *t = on;
            }
            if let Term::Br { then, els, .. } = &mut f.blocks[p].term {
                [then, els].into_iter().filter(|t| t.block == b).for_each(|t| *t = on);
            }
        }
        f.blocks[b].term = Term::Unreachable;
    }
}
