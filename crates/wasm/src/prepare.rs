use crate::lanes::expand_vectors;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, Builder, CastOp, Cc, Def, Function, Hint, Inst, InstId, Target, Term, Type, Value};
use crate::select::LARGEST_FREE_OFFSET;
use std::borrow::Cow;
use std::collections::HashMap;

const LARGEST_VECTOR: u32 = 16;
const FEWEST_TABLE_CASES: usize = 4;
const TABLE_SPREAD: i128 = 4;

pub fn unknown_to_engines(f: &Function) -> Option<String> {
    f.blocks.iter().flat_map(|b| &b.insts).find_map(|i| match f.insts[*i].op {
        Inst::Digest(op, ..) => Some(format!("`{op}`")),
        Inst::Sha(o, ..) => Some(format!("`sha.{o}`")),
        _ => None,
    })
}

pub fn prepare(f: &Function) -> Function {
    let mut f = Cow::Borrowed(f);
    let mut part = Type::MAX_BYTES / 2;
    while f.has_wider_or_masked(LARGEST_VECTOR) {
        f = Cow::Owned(f.halved_to(part, true, &|_| false));
        part = (part / 2).max(LARGEST_VECTOR);
    }
    let mut f = f.into_owned();
    f.compact();
    expand_vectors(&mut f);
    lower_switches(&mut f);
    settle_edges(&mut f);
    while let Some(entries) = loop_with_several_entries(&f) {
        enter_at_one_place(&mut f, &entries);
    }
    fold_addresses(&mut f);
    count_from_the_lowest(&mut f);
    remove_dead(&mut f);
    f.compact();
    f
}

fn lower_switches(f: &mut Function) {
    for b in f.blocks.ids() {
        let Term::Switch { val, cases, default } = f.blocks[b].term else { continue };
        let ty = f.ty(val);
        let above = 64 - ty.scalar_bits();
        let mut list: Vec<(i64, Target)> = f.cases[cases].iter().map(|(k, t)| (k << above >> above, *t)).collect();
        list.sort_by_key(|c| c.0);
        list.dedup_by_key(|c| c.0);
        let span = f.blocks[b].term_span;
        f.blocks[b].term = Term::None;
        let mut x = Builder::at(f, b);
        x.span = span;
        let (val, wide) = match ty {
            Type::I64 => (val, true),
            Type::I32 => (val, false),
            _ => (x.cast(CastOp::Sext, Type::I32, val), false),
        };
        let groups = groups(&list);
        choose(&mut x, val, wide, &list, &groups, default);
    }
}

fn groups(list: &[(i64, Target)]) -> Vec<(usize, usize)> {
    let mut groups = vec![];
    let mut from = 0;
    while from < list.len() {
        let dense = |to: usize| (list[to].0 as i128 - list[from].0 as i128) < TABLE_SPREAD * (to - from + 1) as i128;
        let to = (from + FEWEST_TABLE_CASES - 1..list.len()).rev().take(4096).find(|to| dense(*to)).unwrap_or(from);
        groups.push((from, to + 1));
        from = to + 1;
    }
    groups
}

fn copied(x: &mut Builder, t: Target) -> Target {
    let args = x.f.vals[t.args].to_vec();
    x.target(t.block, &args)
}

fn choose(x: &mut Builder, val: Value, wide: bool, list: &[(i64, Target)], groups: &[(usize, usize)], default: Target) {
    let ty = if wide { Type::I64 } else { Type::I32 };
    match groups {
        [] => {
            let default = copied(x, default);
            x.term(Term::Jump(default));
        }
        [(from, to)] if to - from == 1 => {
            let key = x.iconst(ty, list[*from].0);
            let cond = x.cmp(Cc::Eq, val, key);
            let (then, els) = (copied(x, list[*from].1), copied(x, default));
            x.term(Term::Br { cond, then, els, hint: Hint::None });
        }
        [(from, to)] => {
            let cases = &list[*from..*to];
            let (low, high) = (cases[0].0, cases[cases.len() - 1].0);
            let count = high.wrapping_sub(low) as u64 + 1;
            let mut at = val;
            if low != 0 {
                let low = x.iconst(ty, low);
                at = x.bin(BinOp::Sub, val, low);
            }
            if wide {
                let count = x.i64(count as i64);
                let inside = x.cmp(Cc::Ult, at, count);
                let next = x.block();
                let (then, els) = (x.target(next, &[]), copied(x, default));
                x.term(Term::Br { cond: inside, then, els, hint: Hint::None });
                x.switch_to(next);
                at = x.cast(CastOp::Trunc, Type::I32, at);
            }
            let cases: Vec<_> = cases.iter().map(|(k, t)| (k.wrapping_sub(low), copied(x, *t))).collect();
            let default = copied(x, default);
            let cases = x.f.cases.extend(cases);
            x.term(Term::Switch { val: at, cases, default });
        }
        _ => {
            let (below, above) = groups.split_at(groups.len() / 2);
            let first = x.iconst(ty, list[above[0].0].0);
            let less = x.cmp(Cc::Slt, val, first);
            let (a, b) = (x.block(), x.block());
            x.br(less, a, &[], b, &[]);
            x.switch_to(a);
            choose(x, val, wide, list, below, default);
            x.switch_to(b);
            choose(x, val, wide, list, above, default);
        }
    }
}

fn block_that_jumps(f: &mut Function, to: Target, leading: &[Type], like: Block) -> Target {
    let b = f.add_block();
    let mut args: Vec<Value> = leading.iter().map(|ty| f.add_param(b, *ty)).collect();
    args.extend_from_slice(&f.vals[to.args].to_vec());
    let args = f.vals.extend(args);
    f.blocks[b].term = Term::Jump(Target { block: to.block, args });
    f.blocks[b].term_span = f.blocks[like].term_span;
    f.blocks[b].cold = f.blocks[to.block].cold;
    Target { block: b, args: Default::default() }
}

fn settle_edges(f: &mut Function) {
    let mut entered = vec![0u32; f.blocks.len()];
    for b in f.blocks.ids() {
        f.successors(b, |t| entered[t.block.0 as usize] += 1);
    }
    for b in f.blocks.ids() {
        let leading = match f.blocks[b].term {
            Term::Jump(_) => continue,
            Term::Invoke { .. } => true,
            _ => false,
        };
        let mut targets = vec![];
        f.successors(b, |t| targets.push(t));
        for t in &mut targets {
            let params = f.blocks[t.block].params.len();
            if t.args.is_empty() && (!leading || params == 0 || entered[t.block.0 as usize] == 1) {
                continue;
            }
            let lead: Vec<Type> = f.blocks[t.block].params[..params - t.args.len()].iter().map(|v| f.ty(*v)).collect();
            *t = block_that_jumps(f, *t, &lead, b);
        }
        let mut targets = targets.into_iter();
        f.map_targets(b, |_| targets.next().unwrap());
    }
}

fn loop_with_several_entries(f: &Function) -> Option<Vec<Block>> {
    let cfg = Cfg::compute(f);
    if !cfg.has_loops_with_several_entries() {
        return None;
    }
    let mut work = vec![cfg.rpo.clone()];
    while let Some(blocks) = work.pop() {
        for cycle in cycles(f, &blocks) {
            let mut inside = vec![false; f.blocks.len()];
            cycle.iter().for_each(|b| inside[b.0 as usize] = true);
            let entries: Vec<Block> = cycle.iter().copied().filter(|b| *b == Function::ENTRY || cfg.preds[*b].iter().any(|p| !inside[p.0 as usize])).collect();
            if entries.len() > 1 {
                return Some(entries);
            }
            let rest: Vec<Block> = cycle.into_iter().filter(|b| *b != entries[0]).collect();
            if !rest.is_empty() {
                work.push(rest);
            }
        }
    }
    None
}

fn cycles(f: &Function, blocks: &[Block]) -> Vec<Vec<Block>> {
    const UNSEEN: u32 = u32::MAX;
    let n = f.blocks.len();
    let mut within = vec![false; n];
    blocks.iter().for_each(|b| within[b.0 as usize] = true);
    let next: Vec<Vec<Block>> = f
        .blocks
        .ids()
        .map(|b| {
            let mut to = vec![];
            if within[b.0 as usize] {
                f.successors(b, |t| to.push(t.block));
                to.retain(|t| within[t.0 as usize]);
            }
            to
        })
        .collect();
    let (mut number, mut low, mut open) = (vec![UNSEEN; n], vec![0u32; n], vec![false; n]);
    let (mut count, mut stack, mut found) = (0, vec![], vec![]);
    for &root in blocks {
        if number[root.0 as usize] != UNSEEN {
            continue;
        }
        let mut path: Vec<(Block, usize)> = vec![(root, 0)];
        while let Some((b, k)) = path.last_mut() {
            let i = b.0 as usize;
            if *k == 0 {
                (number[i], low[i], open[i]) = (count, count, true);
                count += 1;
                stack.push(*b);
            }
            if let Some(&t) = next[i].get(*k) {
                *k += 1;
                let j = t.0 as usize;
                if number[j] == UNSEEN {
                    path.push((t, 0));
                } else if open[j] {
                    low[i] = low[i].min(number[j]);
                }
                continue;
            }
            let b = *b;
            path.pop();
            if let Some((p, _)) = path.last() {
                let p = p.0 as usize;
                low[p] = low[p].min(low[i]);
            }
            if low[i] == number[i] {
                let mut cycle = vec![];
                loop {
                    let x = stack.pop().unwrap();
                    open[x.0 as usize] = false;
                    cycle.push(x);
                    if x == b {
                        break;
                    }
                }
                if cycle.len() > 1 || next[i].contains(&b) {
                    found.push(cycle);
                }
            }
        }
    }
    found
}

fn enter_at_one_place(f: &mut Function, entries: &[Block]) {
    let gate = f.add_block();
    let label = f.add_param(gate, Type::I32);
    let mut places = vec![];
    for e in entries {
        let types: Vec<Type> = f.blocks[*e].params.iter().map(|v| f.ty(*v)).collect();
        let from = f.blocks[gate].params.len();
        types.iter().for_each(|ty| _ = f.add_param(gate, *ty));
        places.push(from..f.blocks[gate].params.len());
    }
    let types: Vec<Type> = f.blocks[gate].params.iter().map(|v| f.ty(*v)).collect();
    for b in f.blocks.ids().filter(|b| *b != gate).collect::<Vec<_>>() {
        let direct = matches!(f.blocks[b].term, Term::Jump(_));
        let leading = matches!(f.blocks[b].term, Term::Invoke { .. });
        let mut targets = vec![];
        f.successors(b, |t| targets.push(t));
        for t in &mut targets {
            let Some(k) = entries.iter().position(|e| *e == t.block) else { continue };
            let mut from = b;
            if !direct {
                let lead: Vec<Type> = if leading { types[places[k].clone()].to_vec() } else { vec![] };
                *t = block_that_jumps(f, *t, &lead, b);
                from = t.block;
            }
            let Term::Jump(old) = f.blocks[from].term else { unreachable!() };
            let given = f.vals[old.args].to_vec();
            let (term, span) = (std::mem::replace(&mut f.blocks[from].term, Term::None), f.blocks[from].term_span);
            debug_assert!(matches!(term, Term::Jump(_)));
            let mut x = Builder::at(f, from);
            x.span = span;
            let mut args = vec![x.iconst(Type::I32, k as i64)];
            for (at, ty) in types.iter().enumerate().skip(1) {
                args.push(if places[k].contains(&at) { given[at - places[k].start] } else { zero(&mut x, *ty) });
            }
            x.jump(gate, &args);
            if direct {
                let Term::Jump(new) = f.blocks[from].term else { unreachable!() };
                *t = new;
            }
        }
        let mut targets = targets.into_iter();
        f.map_targets(b, |_| targets.next().unwrap());
    }
    let params = f.blocks[gate].params.clone();
    let targets: Vec<(i64, Target)> = entries
        .iter()
        .zip(&places)
        .enumerate()
        .map(|(k, (e, place))| {
            let args = f.vals.extend(params[place.clone()].iter().copied());
            let to = Target { block: *e, args };
            (k as i64, if args.is_empty() { to } else { block_that_jumps(f, to, &[], gate) })
        })
        .collect();
    let default = targets[0].1;
    let cases = f.cases.extend(targets.into_iter().skip(1));
    f.blocks[gate].term = Term::Switch { val: label, cases, default };
}

pub fn zero(x: &mut Builder, ty: Type) -> Value {
    if ty.is_vector() {
        x.vconst(ty, &vec![0; ty.bytes() as usize])
    } else if ty.is_float() {
        x.ins(Inst::Fconst(ty, 0))
    } else if ty.is_ptr() {
        let none = x.i64(0);
        x.cast(CastOp::IntToPtr, ty, none)
    } else {
        x.iconst(ty, 0)
    }
}

#[derive(Clone, Copy)]
struct Index {
    value: Value,
    scale: i64,
    disp: i64,
}

fn peeled(f: &Function, mut x: Index) -> Index {
    while let Some(op) = f.def_inst(x.value) {
        let next = match op {
            Inst::Iconst(_, c) => return Index { value: Value::NONE, scale: 1, disp: x.disp.wrapping_add(c.wrapping_mul(x.scale)) },
            Inst::Bin(BinOp::Add, a, b) if f.as_iconst(b).is_some() && f.ty(a).scalar_bits() >= 32 => Index { value: a, disp: x.disp.wrapping_add(f.as_iconst(b).unwrap().wrapping_mul(x.scale)), ..x },
            Inst::Bin(BinOp::Sub, a, b) if f.as_iconst(b).is_some() && f.ty(a).scalar_bits() >= 32 => Index { value: a, disp: x.disp.wrapping_sub(f.as_iconst(b).unwrap().wrapping_mul(x.scale)), ..x },
            Inst::Bin(BinOp::Shl, a, b) if f.ty(a).scalar_bits() >= 32 && f.as_iconst(b).is_some_and(|k| (0..8).contains(&k) && x.scale << k <= 1 << 20) => Index { value: a, scale: x.scale << f.as_iconst(b).unwrap(), ..x },
            Inst::Cast(CastOp::Zext | CastOp::Sext, _, a) if f.ty(a) == Type::I32 && hides_a_constant(f, a) => Index { value: a, ..x },
            _ => return x,
        };
        x = next;
    }
    x
}

fn hides_a_constant(f: &Function, v: Value) -> bool {
    match f.def_inst(v) {
        Some(Inst::Iconst(..)) => true,
        Some(Inst::Bin(BinOp::Add | BinOp::Sub | BinOp::Shl, _, b)) => f.as_iconst(b).is_some(),
        _ => false,
    }
}

fn fold_addresses(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let near = |v: i64| (v as i32 as i64 == v).then_some(v as i32);
    for b in cfg.rpo {
        let mut k = 0;
        while let Some(&i) = f.blocks[b].insts.get(k) {
            k += 1;
            match f.insts[i].op {
                Inst::Addr { base, index, scale, disp } => {
                    let from = Index { value: index, scale: scale as i64, disp: disp as i64 };
                    let mut to = if index.is_some() { peeled(f, from) } else { from };
                    let mut base = base;
                    if let Some(Inst::Addr { base: b2, index: i2, disp: d2, .. }) = f.def_inst(base)
                        && i2.is_none()
                    {
                        base = b2;
                        to.disp = to.disp.wrapping_add(d2 as i64);
                    }
                    if to.value.is_some()
                        && let Some(extended @ Inst::Cast(CastOp::Zext | CastOp::Sext, ty, a)) = f.def_inst(to.value)
                        && f.ty(a) == Type::I32
                    {
                        let own = f.make_inst(extended, &[ty], f.spans[i]);
                        f.blocks[b].insts.insert(k - 1, own);
                        to.value = f.insts[own].first;
                        k += 1;
                    }
                    let disp = to.disp as i32;
                    let whole = |old: i32| near(old as i64 + disp as i64);
                    f.insts[i].op = match f.def_inst(base) {
                        Some(Inst::SlotAddr(s, o)) if to.value.is_none() && whole(o).is_some() => Inst::SlotAddr(s, whole(o).unwrap()),
                        Some(Inst::GlobalAddr(g, o)) if to.value.is_none() && whole(o).is_some() => Inst::GlobalAddr(g, whole(o).unwrap()),
                        _ => Inst::Addr { base, index: to.value, scale: if to.value.is_none() { 1 } else { to.scale as u32 }, disp },
                    };
                }
                Inst::Load(ty, p, o, m) => {
                    if let Some((p, o)) = nearer(f, p, o) {
                        f.insts[i].op = Inst::Load(ty, p, o, m);
                    }
                }
                Inst::Store(v, p, o, m) => {
                    if let Some((p, o)) = nearer(f, p, o) {
                        f.insts[i].op = Inst::Store(v, p, o, m);
                    }
                }
                _ => {}
            }
        }
    }
}

fn offset_of(op: &mut Inst) -> Option<(Value, &mut i32)> {
    match op {
        Inst::Load(_, p, o, _) | Inst::Store(_, p, o, _) => Some((*p, o)),
        _ => None,
    }
}

fn count_from_the_lowest(f: &mut Function) {
    #[derive(Clone, Copy)]
    struct Uses {
        low: i32,
        high: i32,
        negative: u32,
        elsewhere: bool,
    }
    const NONE: Uses = Uses { low: i32::MAX, high: i32::MIN, negative: 0, elsewhere: false };
    let fits = |u: &Uses| u.negative > 0 && (u.high as i64 - u.low as i64) <= LARGEST_FREE_OFFSET;
    let mut uses = vec![NONE; f.values.len()];
    let look = |uses: &mut Vec<Uses>, op: &mut Inst| {
        if let Some((p, o)) = offset_of(op) {
            let u = &mut uses[p.0 as usize];
            u.negative += (*o < 0) as u32;
            (u.low, u.high) = (u.low.min(*o), u.high.max(*o));
        }
    };
    for b in f.blocks.ids() {
        for &i in &f.blocks[b].insts {
            let mut op = f.insts[i].op;
            look(&mut uses, &mut op);
            let as_address = offset_of(&mut op).map(|a| a.0);
            let mut skipped = false;
            f.operands(&op, |v| {
                if as_address != Some(v) || std::mem::replace(&mut skipped, true) {
                    uses[v.0 as usize].elsewhere = true;
                }
            });
        }
        f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize].elsewhere = true);
    }
    if !uses.iter().any(|u| u.negative > 0) {
        return;
    }
    let mut moved = vec![0i32; f.values.len()];
    for b in f.blocks.ids() {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            let first = f.insts[i].first;
            if let Inst::Addr { disp, .. } = &mut f.insts[i].op
                && let u = uses[first.0 as usize]
                && !u.elsewhere
                && fits(&u)
                && let Some(to) = disp.checked_add(u.low)
            {
                *disp = to;
                moved[first.0 as usize] = u.low;
            }
        }
    }
    for b in f.blocks.ids() {
        let mut touched = vec![];
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            if let Some((p, o)) = offset_of(&mut f.insts[i].op) {
                *o -= moved[p.0 as usize];
                uses[p.0 as usize] = NONE;
                if *o < 0 {
                    touched.push(p);
                }
            }
        }
        if touched.len() < 2 {
            continue;
        }
        for &i in &f.blocks[b].insts {
            let mut op = f.insts[i].op;
            look(&mut uses, &mut op);
        }
        let mut from: HashMap<Value, Value> = HashMap::new();
        let insts = std::mem::take(&mut f.blocks[b].insts);
        let mut out = Vec::with_capacity(insts.len());
        for i in insts {
            let mut op = f.insts[i].op;
            if let Some((p, o)) = offset_of(&mut op)
                && let u = uses[p.0 as usize]
                && u.negative > 1
                && fits(&u)
                && !f.def_inst(p).is_some_and(|d| matches!(d, Inst::SlotAddr(..) | Inst::GlobalAddr(..)))
            {
                *o -= u.low;
                let at = *from.entry(p).or_insert_with(|| {
                    let ty = f.ty(p);
                    let q = f.make_inst(Inst::Addr { base: p, index: Value::NONE, scale: 1, disp: u.low }, &[ty], f.spans[i]);
                    out.push(q);
                    f.insts[q].first
                });
                match &mut op {
                    Inst::Load(_, p, ..) | Inst::Store(_, p, ..) => *p = at,
                    _ => unreachable!(),
                }
                f.insts[i].op = op;
            }
            out.push(i);
        }
        f.blocks[b].insts = out;
    }
}

fn nearer(f: &Function, p: Value, o: i32) -> Option<(Value, i32)> {
    match f.def_inst(p)? {
        Inst::Addr { base, index, disp, .. } if index.is_none() => Some((base, o.checked_add(disp)?)),
        _ => None,
    }
}

fn remove_dead(f: &mut Function) {
    let mut live = vec![false; f.values.len()];
    let mut work: Vec<Value> = vec![];
    let mut kept = vec![false; f.insts.len()];
    let mut jumps: Vec<Vec<Block>> = vec![vec![]; f.blocks.len()];
    let mut needed = vec![];
    for b in f.blocks.ids() {
        for &i in &f.blocks[b].insts {
            let op = f.insts[i].op;
            if matches!(op, Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_) | Inst::Pause | Inst::Fence(_)) || !op.has_effect() {
                continue;
            }
            kept[i.0 as usize] = true;
            f.operands(&op, |v| needed.push(v));
        }
        match f.blocks[b].term {
            Term::Jump(t) => jumps[t.block.0 as usize].push(b),
            ref t => f.term_operands(t, |v| needed.push(v)),
        }
    }
    let entry = f.blocks[Function::ENTRY].params.clone();
    needed.extend(entry);
    let mut mark = |v: Value, work: &mut Vec<Value>| {
        if !std::mem::replace(&mut live[v.0 as usize], true) {
            work.push(v);
        }
    };
    needed.into_iter().for_each(|v| mark(v, &mut work));
    while let Some(v) = work.pop() {
        match f.values[v].def {
            Def::Inst(i, _) => {
                if !std::mem::replace(&mut kept[i.0 as usize], true) {
                    f.operands(&f.insts[i].op, |v| mark(v, &mut work));
                }
            }
            Def::Param(b, k) => {
                for p in &jumps[b.0 as usize] {
                    let Term::Jump(t) = f.blocks[*p].term else { unreachable!() };
                    mark(f.vals[t.args][k as usize], &mut work);
                }
            }
        }
    }
    for b in f.blocks.ids() {
        f.blocks[b].insts.retain(|i: &InstId| kept[i.0 as usize]);
    }
    for b in f.blocks.ids() {
        if jumps[b.0 as usize].is_empty() || f.blocks[b].params.iter().all(|p| live[p.0 as usize]) {
            continue;
        }
        let stays: Vec<bool> = f.blocks[b].params.iter().map(|p| live[p.0 as usize]).collect();
        for p in &jumps[b.0 as usize] {
            let Term::Jump(t) = f.blocks[*p].term else { unreachable!() };
            let args: Vec<Value> = f.vals[t.args].iter().zip(&stays).filter(|a| *a.1).map(|a| *a.0).collect();
            let args = f.vals.extend(args);
            f.blocks[*p].term = Term::Jump(Target { args, ..t });
        }
        let mut params = std::mem::take(&mut f.blocks[b].params);
        params.retain(|p| live[p.0 as usize]);
        for (k, p) in params.iter().enumerate() {
            f.values[*p].def = Def::Param(b, k as u32);
        }
        f.blocks[b].params = params;
    }
}

pub fn loops(f: &Function) -> (Cfg, Loops) {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    (cfg, loops)
}
