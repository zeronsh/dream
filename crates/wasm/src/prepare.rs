use crate::lanes::expand_vectors;
use dream_cpu::Feature;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::entries::{block_that_jumps, enter_loops_at_one_place};
use dream_ir::{BinOp, Block, Builder, CastOp, Cc, Def, Function, Hint, Inst, InstId, Target, Term, Type, Value};
use crate::pairs::join_products;
use crate::module::Options;
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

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

pub fn prepare(f: &Function, options: &Options) -> Function {
    let mut f = Cow::Borrowed(f);
    let mut part = Type::MAX_BYTES / 2;
    while f.has_wider_or_masked(LARGEST_VECTOR) {
        f = Cow::Owned(f.halved_to(part, true, &|_, _| false));
        part = (part / 2).max(LARGEST_VECTOR);
    }
    let mut f = f.into_owned();
    f.compact();
    expand_vectors(&mut f, options.features.has(Feature::RelaxedSimd));
    lower_switches(&mut f);
    settle_edges(&mut f);
    enter_loops_at_one_place(&mut f);
    fold_addresses(&mut f);
    count_from_the_lowest(&mut f, options.first_address() as i64);
    join_products(&mut f, options.features.has(Feature::RelaxedSimd));
    remove_dead(&mut f);
    extend_where_it_is_loaded(&mut f);
    f.compact();
    f
}

pub fn extends_a_load(f: &Function, op: &Inst) -> Option<Value> {
    let from = match *op {
        Inst::Cast(CastOp::Zext | CastOp::Sext, to, a) if to.is_vector() => (f.ty(a).bytes() == 8 && to.scalar_bytes() == 2 * f.ty(a).scalar_bytes()).then_some(a)?,
        Inst::Cast(CastOp::Sext, _, a) => a,
        Inst::Cast(CastOp::Zext, Type::I64, a) => a,
        Inst::Splat(_, a) => a,
        _ => return None,
    };
    (f.ty(from).scalar() != Type::B1 && matches!(f.def_inst(from), Some(Inst::Load(..)))).then_some(from)
}

fn extend_where_it_is_loaded(f: &mut Function) {
    let mut uses = vec![0u32; f.values.len()];
    for b in f.blocks.iter() {
        for &i in &b.insts {
            f.operands(&f.insts[i].op, |v| uses[v.0 as usize] += 1);
        }
        f.term_operands(&b.term, |v| uses[v.0 as usize] += 1);
    }
    let joins = |f: &Function, i: InstId| {
        let from = extends_a_load(f, &f.insts[i].op)?;
        let Def::Inst(load, _) = f.values[from].def else { return None };
        (uses[from.0 as usize] == 1).then_some(load)
    };
    for b in f.blocks.ids() {
        let insts = &f.blocks[b].insts;
        let mut behind: HashMap<InstId, InstId> = insts.iter().filter_map(|i| Some((joins(f, *i)?, *i))).collect();
        if behind.is_empty() {
            continue;
        }
        let here: HashSet<InstId> = insts.iter().copied().collect();
        behind.retain(|load, _| here.contains(load));
        let moved: HashSet<InstId> = behind.values().copied().collect();
        let insts = std::mem::take(&mut f.blocks[b].insts);
        f.blocks[b].insts = insts.into_iter().filter(|i| !moved.contains(i)).flat_map(|i| [Some(i), behind.get(&i).copied()]).flatten().collect();
    }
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

fn count_from_the_lowest(f: &mut Function, largest_free_offset: i64) {
    #[derive(Clone, Copy)]
    struct Uses {
        low: i32,
        high: i32,
        negative: u32,
        elsewhere: bool,
    }
    const NONE: Uses = Uses { low: i32::MAX, high: i32::MIN, negative: 0, elsewhere: false };
    let fits = |u: &Uses| u.negative > 0 && (u.high as i64 - u.low as i64) <= largest_free_offset;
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
