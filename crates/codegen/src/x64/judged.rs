use super::expand::{converts, registers};
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::build::Builder;
use dream_ir::*;

pub fn judge_after_the_loop(f: &Function, wide: bool) -> Option<(Function, Vec<Block>)> {
    if f.attrs.is_small() || f.attrs.cold {
        return None;
    }
    let work: Vec<Loop> = f.blocks.ids().filter_map(|b| loop_of(f, b, wide)).collect();
    if work.is_empty() {
        return None;
    }
    let mut new = f.clone();
    let done = work.iter().map(|l| l.block).collect();
    work.into_iter().for_each(|l| judge(&mut new, l));
    Some((new, done))
}

struct Loop {
    block: Block,
    before: Block,
    begins: Vec<Value>,
    leaves: Target,
    casts: Vec<InstId>,
}

fn loop_of(f: &Function, b: Block, wide: bool) -> Option<Loop> {
    let data = &f.blocks[b];
    let Term::Br { cond, then, els, .. } = data.term else { return None };
    let leaves = match (then.block == b, els.block == b) {
        (true, false) => els,
        (false, true) => then,
        _ => return None,
    };
    let casts: Vec<InstId> = data.insts.iter().copied().filter(|i| converts(f, *i, wide).is_some()).collect();
    if data.cold || casts.is_empty() || casts.iter().any(|i| converts(f, *i, wide) != converts(f, casts[0], wide)) || casts.iter().map(|i| registers(f, *i, wide)).sum::<u32>() < 2 {
        return None;
    }
    let (mut stores, mut loads) = (vec![], vec![]);
    let mut spoiled: FxHashSet<Value> = casts.iter().map(|i| f.insts[*i].first).collect();
    let mut steers: Vec<Value> = vec![cond];
    for &i in &data.insts {
        let op = &f.insts[i].op;
        match *op {
            Inst::Load(_, p, _, m) if !m.has(Mem::VOLATILE) => {
                loads.push(m);
                steers.push(p);
            }
            Inst::Store(_, p, _, m) if !m.has(Mem::VOLATILE) => {
                stores.push(m);
                steers.push(p);
            }
            _ if op.is_pure() && !op.may_ub() => {}
            _ => return None,
        }
    }
    let apart = |s: &Mem, l: &Mem| l.has(Mem::INVARIANT) || f.alias_disjoint(s.alias, l.alias, 1);
    if stores.iter().any(|s| loads.iter().any(|l| !apart(s, l))) {
        return None;
    }
    let again = if then.block == b { then } else { els };
    loop {
        let known = spoiled.len();
        for &i in &data.insts {
            let mut reached = false;
            f.operands(&f.insts[i].op, |v| reached |= spoiled.contains(&v));
            if reached {
                spoiled.extend(f.insts[i].results());
            }
        }
        for (v, p) in f.vals[again.args].iter().zip(&data.params) {
            if spoiled.contains(v) {
                spoiled.insert(*p);
            }
        }
        if spoiled.len() == known {
            break;
        }
    }
    if steers.iter().any(|v| spoiled.contains(v)) {
        return None;
    }
    let mut ways = vec![];
    for before in f.blocks.ids().filter(|p| *p != b) {
        f.successors(before, |t| {
            if t.block == b {
                ways.push((before, t.args));
            }
        });
    }
    let [(before, args)] = ways[..] else { return None };
    matches!(f.blocks[before].term, Term::Jump(_) | Term::Br { .. }).then(|| Loop { block: b, before, begins: f.vals[args].to_vec(), leaves, casts })
}

fn hand_over(f: &mut Function, from: Block, to: Block, more: Value) {
    let longer = |f: &mut Function, t: Target| {
        if t.block != to {
            return t;
        }
        let args = [&f.vals[t.args], &[more][..]].concat();
        Target { args: f.vals.extend(args), ..t }
    };
    let term = match f.blocks[from].term {
        Term::Jump(t) => Term::Jump(longer(f, t)),
        Term::Br { cond, then, els, hint } => Term::Br { cond, then: longer(f, then), els: longer(f, els), hint },
        _ => unreachable!(),
    };
    f.blocks[from].term = term;
}

fn copied(f: &mut Function, b: Block) -> (Block, FxHashMap<Value, Value>) {
    let new = f.add_block();
    let mut of: FxHashMap<Value, Value> = FxHashMap::default();
    for p in f.blocks[b].params.clone() {
        let q = f.add_param(new, f.ty(p));
        of.insert(p, q);
    }
    for i in f.blocks[b].insts.clone() {
        let (op, span) = (f.insts[i].op, f.spans[i]);
        let types: Vec<Type> = f.insts[i].results().map(|v| f.ty(v)).collect();
        let j = f.make_inst(op, &types, span);
        f.map_operands(j, |v| of.get(&v).copied().unwrap_or(v));
        of.extend(f.insts[i].results().zip(f.insts[j].results()).collect::<Vec<_>>());
        f.blocks[new].insts.push(j);
    }
    let Term::Br { cond, then, els, hint } = f.blocks[b].term else { unreachable!() };
    let there = |f: &mut Function, t: Target| {
        let args: Vec<Value> = f.vals[t.args].iter().map(|v| of.get(v).copied().unwrap_or(*v)).collect();
        Target { block: if t.block == b { new } else { t.block }, args: f.vals.extend(args) }
    };
    let (then, els) = (there(f, then), there(f, els));
    f.blocks[new].term = Term::Br { cond: of.get(&cond).copied().unwrap_or(cond), then, els, hint };
    f.blocks[new].term_span = f.blocks[b].term_span;
    f.blocks[new].cold = true;
    (new, of)
}

fn judge(f: &mut Function, l: Loop) {
    let Loop { block: b, before, begins, leaves, casts } = l;
    let here: Vec<Value> = f.blocks[b].params.iter().copied().chain(f.blocks[b].insts.iter().flat_map(|i| f.insts[*i].results())).collect();
    let (careful, of) = copied(f, b);
    let (judged, out) = (f.add_block(), f.add_block());

    let mut shown: Vec<Value> = vec![];
    let inside: FxHashSet<Value> = here.iter().copied().collect();
    let mut note = |v: Value| {
        if inside.contains(&v) && !shown.contains(&v) {
            shown.push(v);
        }
    };
    f.vals[leaves.args].iter().for_each(|v| note(*v));
    for (_, d) in f.blocks.iter_enumerated().filter(|(o, _)| ![b, careful].contains(o)) {
        d.insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut note));
        f.term_operands(&d.term, &mut note);
    }
    let merged: FxHashMap<Value, Value> = shown.iter().map(|v| (*v, f.add_param(out, f.ty(*v)))).collect();
    let now = |v: Value| merged.get(&v).copied().unwrap_or(v);
    for o in f.blocks.ids().filter(|o| ![b, careful].contains(o)).collect::<Vec<_>>() {
        for i in f.blocks[o].insts.clone() {
            f.map_operands(i, now);
        }
        f.map_term_operands(o, now);
    }
    let args: Vec<Value> = f.vals[leaves.args].iter().map(|v| now(*v)).collect();
    Builder::at(f, out).jump(leaves.block, &args);
    let span = f.blocks[b].term_span;
    for (from, given) in [(b, vec![]), (careful, shown.iter().map(|v| of[v]).collect::<Vec<_>>())] {
        let to = Target { block: if from == b { judged } else { out }, args: f.vals.extend(given) };
        let Term::Br { then, els, .. } = &mut f.blocks[from].term else { unreachable!() };
        if then.block == from { *els = to } else { *then = to }
    }
    f.blocks[out].term_span = span;
    f.blocks[judged].term_span = span;

    let to = f.ty(f.insts[casts[0]].first);
    let least = f.add_param(b, to);
    let end = std::mem::replace(&mut f.blocks[before].term, Term::None);
    let zero = Builder::at(f, before).vconst(to, &vec![0; to.bytes() as usize]);
    f.blocks[before].term = end;
    hand_over(f, before, b, zero);
    let next = convert(f, b, &casts, least);
    hand_over(f, b, b, next);
    let mut x = Builder::at(f, judged);
    let worst = x.vconst(to, &i32::MIN.to_le_bytes().repeat(to.lanes() as usize));
    let hit = x.cmp(Cc::Eq, next, worst);
    let bits = x.un(UnOp::MoveMask, hit);
    let none = x.iconst(x.f.ty(bits), 0);
    let hit = x.cmp(Cc::Ne, bits, none);
    x.br(hit, careful, &begins, out, &shown);
    if let Term::Br { hint, .. } = &mut f.blocks[judged].term {
        *hint = Hint::Unlikely;
    }
}

fn convert(f: &mut Function, b: Block, casts: &[InstId], least: Value) -> Value {
    let term = std::mem::replace(&mut f.blocks[b].term, Term::None);
    let all = std::mem::take(&mut f.blocks[b].insts);
    let mut x = Builder::at(f, b);
    let to = x.f.ty(x.f.insts[casts[0]].first);
    let mut raw = vec![least];
    for i in all {
        if casts.contains(&i) {
            let Inst::Cast(o, _, v) = x.f.insts[i].op else { unreachable!() };
            let from = x.f.ty(v);
            let double = from.scalar() == Type::F64;
            let limit = x.vconst(from, &if double { 2147483648f64.to_le_bytes().repeat(from.lanes() as usize) } else { 2147483648f32.to_le_bytes().repeat(from.lanes() as usize) });
            let worst = x.vconst(to, &i32::MIN.to_le_bytes().repeat(to.lanes() as usize));
            let fits = x.ins(Inst::Fcmp(Fcc::Lt, v, limit));
            let fits = if double { x.cast(CastOp::Trunc, to, fits) } else { fits };
            let whole = x.cast(o, to, v);
            x.f.insts[i].op = Inst::Select(fits, whole, worst);
            raw.push(x.f.insts[i].first);
        }
        x.f.blocks[b].insts.push(i);
    }
    while raw.len() > 2 {
        let rest = raw.split_off(1);
        raw.extend(rest.chunks(2).map(|c| if c.len() == 2 { x.bin(BinOp::SMin, c[0], c[1]) } else { c[0] }).collect::<Vec<_>>());
    }
    let next = x.bin(BinOp::SMin, raw[0], raw[1]);
    f.blocks[b].term = term;
    next
}
