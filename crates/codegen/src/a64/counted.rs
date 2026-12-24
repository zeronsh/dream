use dream_base::{FxHashMap, Span};
use dream_ir::build::Builder;
use dream_ir::*;

const MOST_PLACES: usize = 8;
const LONGEST_STEP: u64 = 1 << 12;
const FARTHEST: u64 = 1 << 48;
const LONGEST_MOVE: i32 = 1 << 8;

struct Counted {
    block: Block,
    before: Block,
    at: usize,
    counter: Value,
    next: Value,
    end: Value,
    cmp: InstId,
    places: Vec<(Value, u32)>,
    fine: bool,
    ends_by_count: bool,
    is_direct: bool,
}

pub fn up_to_zero(f: &Function) -> Option<Function> {
    let mut found: Vec<Counted> = f.blocks.ids().filter_map(|b| counted(f, b)).collect();
    if found.is_empty() {
        return None;
    }
    look_around(f, &mut found);
    found.retain(|c| c.fine && c.places.len() <= MOST_PLACES);
    if found.is_empty() {
        return None;
    }
    let ends: FxHashMap<Value, (Block, Value)> = found.iter().map(|c| (c.next, (c.block, c.end))).collect();
    let last = |v: Value| std::iter::successors(Some(v), |v| ends.get(v).map(|e| e.1)).last().unwrap();
    let mut f = f.clone();
    for b in f.blocks.ids().collect::<Vec<_>>() {
        let outside = |v: Value| if ends.get(&v).is_some_and(|e| e.0 != b) { last(v) } else { v };
        for k in 0..f.blocks[b].insts.len() {
            f.map_operands(f.blocks[b].insts[k], outside);
        }
        f.map_term_operands(b, outside);
    }
    for c in &found {
        rewrite(&mut f, c, last(c.end));
    }
    Some(f)
}

fn defined_in(f: &Function, block: Block, v: Value) -> bool {
    match f.values[v].def {
        Def::Param(b, _) => b == block,
        Def::Inst(i, _) => f.blocks[block].insts.contains(&i),
    }
}
fn counted(f: &Function, block: Block) -> Option<Counted> {
    let Term::Br { cond, then, els, .. } = f.blocks[block].term else { return None };
    let (again, wanted) = match (then.block == block, els.block == block) {
        (true, false) => (then, Cc::Ne),
        (false, true) => (els, Cc::Eq),
        _ => return None,
    };
    let Def::Inst(cmp, _) = f.values[cond].def else { return None };
    let Inst::Cmp(k, x, y) = f.insts[cmp].op else { return None };
    if k != wanted || !defined_in(f, block, cond) {
        return None;
    }
    [(x, y), (y, x)].into_iter().find_map(|(next, end)| {
        let Some(Inst::Bin(BinOp::Add, counter, by)) = f.def_inst(next) else { return None };
        let at = f.blocks[block].params.iter().position(|p| *p == counter)?;
        let steps = f.ty(next) == Type::I64 && f.vals[again.args][at] == next && f.as_iconst(by).is_some_and(|k| k != 0);
        (steps && defined_in(f, block, next) && !defined_in(f, block, end) && f.as_iconst(end) != Some(0)).then(|| Counted { block, before: Block::NONE, at, counter, next, end, cmp, places: vec![], fine: true, ends_by_count: ends_by_count(f, block, counter), is_direct: is_direct(f, block, counter) })
    })
}

fn walks_with(f: &Function, p: Value, counter: Value) -> Option<u32> {
    match f.def_inst(p)? {
        Inst::Addr { index, scale, .. } if index == counter => Some(scale),
        _ => None,
    }
}
fn ends_by_count(f: &Function, block: Block, counter: Value) -> bool {
    let ops = || f.blocks[block].insts.iter().map(|i| &f.insts[*i].op);
    let leaves = |op: &Inst| op.may_trap() || matches!(op, Inst::Call(..) | Inst::Syscall(_) | Inst::Privileged(..) | Inst::SwitchStack { .. });
    ops().any(|op| matches!(op, Inst::Load(_, p, ..) | Inst::Store(_, p, ..) if walks_with(f, *p, counter).is_some())) && !ops().any(leaves)
}
fn is_direct(f: &Function, block: Block, counter: Value) -> bool {
    f.blocks[block].insts.iter().all(|i| match f.insts[*i].op {
        Inst::Load(ty, p, ..) => walks_with(f, p, counter).is_none_or(|scale| scale == ty.bytes()),
        Inst::Store(v, p, ..) => walks_with(f, p, counter).is_none_or(|scale| scale == f.ty(v).bytes()),
        _ => true,
    })
}
fn no_farther(e: &mut Builder, start: Value, end: Value, step: i64, unit: u32) -> Value {
    let (low, high) = if step > 0 { (start, end) } else { (end, start) };
    let distance = e.bin(BinOp::Sub, high, low);
    let most = 1i64 << (63 - unit.trailing_zeros());
    let limit = e.i64(most);
    let near = e.cmp(Cc::Ult, distance, limit);
    let far = e.i64(if step > 0 { most } else { -most });
    let far = e.bin(BinOp::Add, start, far);
    e.ins(Inst::Select(near, end, far))
}

fn look_around(f: &Function, found: &mut [Counted]) {
    let of: FxHashMap<Value, usize> = found.iter().enumerate().flat_map(|(k, c)| [(c.counter, k), (c.next, k)]).collect();
    let at: FxHashMap<Block, usize> = found.iter().enumerate().map(|(k, c)| (c.block, k)).collect();
    let mut entered = vec![0u32; found.len()];
    for (b, d) in f.blocks.iter_enumerated() {
        for i in &d.insts {
            let node = &f.insts[*i];
            if let Inst::Addr { base, index, scale, .. } = node.op
                && let Some(&k) = of.get(&index)
                && found[k].counter == index
                && found[k].block == b
                && !of.contains_key(&base)
            {
                let c = &mut found[k];
                if !c.places.contains(&(base, scale)) {
                    c.fine &= !defined_in(f, b, base);
                    c.places.push((base, scale));
                }
                continue;
            }
            f.operands(&node.op, |v| {
                if let Some(&k) = of.get(&v) {
                    let c = &mut found[k];
                    c.fine &= if v == c.counter { node.first == c.next } else { b != c.block || *i == c.cmp };
                }
            });
        }
        f.term_operands(&d.term, |v| {
            if let Some(&k) = of.get(&v) {
                found[k].fine &= v != found[k].counter;
            }
        });
        f.successors(b, |t| {
            let Some(&k) = at.get(&t.block) else { return };
            entered[k] += 1;
            let c = &mut found[k];
            if b == c.block {
                c.fine &= f.vals[t.args].iter().filter(|v| **v == c.next).count() == 1;
            } else {
                c.before = b;
            }
        });
    }
    for (c, n) in found.iter_mut().zip(entered) {
        c.fine &= n == 2 && c.before.is_some() && c.block != Function::ENTRY && matches!(f.blocks[c.before].term, Term::Jump(_));
    }
}

fn rewrite(f: &mut Function, c: &Counted, end: Value) {
    let Term::Br { then, els, .. } = f.blocks[c.block].term else { unreachable!() };
    let out = if then.block == c.block { els } else { then };
    f.vals[out.args].iter_mut().filter(|v| **v == c.next).for_each(|v| *v = end);
    let term = std::mem::replace(&mut f.blocks[c.before].term, Term::None);
    let Term::Jump(to) = term else { unreachable!() };
    let mut e = Builder::at(f, c.before);
    let start = e.f.vals[to.args][c.at];
    let step = match e.f.def_inst(c.next) {
        Some(Inst::Bin(_, _, by)) => e.f.as_iconst(by).unwrap(),
        _ => unreachable!(),
    };
    let unit = c.places.iter().map(|p| p.1).min().filter(|unit| unit.is_power_of_two() && c.places.iter().all(|p| p.1 % unit == 0)).unwrap_or(1);
    let unit = if step.unsigned_abs() < LONGEST_STEP { unit } else { 1 };
    let (unit, end) = match (e.f.as_iconst(start), e.f.as_iconst(end)) {
        (Some(x), Some(y)) if y.wrapping_sub(x).unsigned_abs() < FARTHEST => (unit, end),
        _ if unit == 1 || c.ends_by_count => (unit, end),
        _ if c.is_direct => (1, end),
        _ => (unit, no_farther(&mut e, start, end, step, unit)),
    };
    let from = match (e.f.as_iconst(start), e.f.as_iconst(end)) {
        (Some(x), Some(y)) => e.i64(x.wrapping_sub(y)),
        _ => e.bin(BinOp::Sub, start, end),
    };
    let walks: Vec<Option<Walk>> = c.places.iter().map(|place| walk(&mut e, c, *place, start, step)).collect();
    let ends: Vec<Value> = c.places.iter().zip(&walks).map(|((base, scale), w)| if w.is_some() { Value::NONE } else { e.addr(*base, end, *scale, 0) }).collect();
    let zero = e.i64(0);
    let from = if unit > 1 { times(&mut e, from, unit as i64) } else { from };
    let step = e.i64(step * unit as i64);
    e.f.vals[to.args][c.at] = from;
    let Def::Inst(next, _) = e.f.values[c.next].def else { unreachable!() };
    e.f.insts[next].op = Inst::Bin(BinOp::Add, c.counter, step);
    for k in 0..f.blocks[c.block].insts.len() {
        let i = f.blocks[c.block].insts[k];
        if let Inst::Addr { base, index, scale, .. } = &mut f.insts[i].op
            && *index == c.counter
        {
            let k = c.places.iter().position(|p| *p == (*base, *scale)).unwrap();
            if let Some(w) = &walks[k] {
                f.insts[i].op = Inst::Addr { base: w.pointer, index: Value::NONE, scale: 1, disp: w.back };
                continue;
            }
            *base = ends[k];
            *scale /= unit;
        }
    }
    for w in walks.iter().flatten() {
        let at = f.blocks[c.block].insts.iter().position(|i| *i == c.cmp).unwrap();
        f.blocks[c.block].insts.insert(at, w.step);
    }
    let Inst::Cmp(k, ..) = f.insts[c.cmp].op else { unreachable!() };
    f.insts[c.cmp].op = Inst::Cmp(k, c.next, zero);
    let Term::Jump(mut to) = term else { unreachable!() };
    let started: Vec<Value> = f.vals[to.args].iter().copied().chain(walks.iter().flatten().map(|w| w.start)).collect();
    to.args = f.vals.extend(started);
    f.blocks[c.before].term = Term::Jump(to);
    let Term::Br { mut then, mut els, cond, hint } = f.blocks[c.block].term else { unreachable!() };
    let again = if then.block == c.block { &mut then } else { &mut els };
    let moved: Vec<Value> = f.vals[again.args].iter().copied().chain(walks.iter().flatten().map(|w| f.insts[w.step].first)).collect();
    again.args = f.vals.extend(moved);
    f.blocks[c.block].term = Term::Br { cond, then, els, hint };
}

struct Walk {
    start: Value,
    pointer: Value,
    step: InstId,
    back: i32,
}

fn walk(e: &mut Builder, c: &Counted, (base, scale): (Value, u32), start: Value, step: i64) -> Option<Walk> {
    let f = &mut *e.f;
    let mut places: Vec<Value> = vec![];
    let mut touched: Vec<(i32, u32)> = vec![];
    for &i in &f.blocks[c.block].insts {
        match f.insts[i].op {
            Inst::Addr { base: b, index, scale: s, disp: 0 } if index == c.counter && (b, s) == (base, scale) => {
                places.push(f.insts[i].first);
                continue;
            }
            Inst::Load(ty, p, off, _) if places.contains(&p) => {
                touched.push((off, ty.bytes()));
                continue;
            }
            Inst::Store(v, p, off, _) if places.contains(&p) && !places.contains(&v) => {
                touched.push((off, f.ty(v).bytes()));
                continue;
            }
            Inst::Addr { index, base: b, scale: s, .. } if index == c.counter && (b, s) == (base, scale) => return None,
            _ => {}
        }
        let mut other = false;
        f.operands(&f.insts[i].op, |v| other |= places.contains(&v));
        if other {
            return None;
        }
    }
    let by = i32::try_from(step.checked_mul(scale as i64)?).ok().filter(|by| (1..=LONGEST_MOVE).contains(by))?;
    let &(last, size) = touched.last()?;
    if touched.iter().all(|t| t.0 == last) {
        return None;
    }
    let neighbor = touched.iter().rfind(|t| t.0 != last && t.1 == size).filter(|t| size >= 4 && t.0.abs_diff(last) == size);
    let last = neighbor.map_or(last, |t| t.0.min(last));
    let back = last.checked_neg()?;
    let pointer = f.add_param(c.block, Type::PTR);
    let node = f.make_inst(Inst::Addr { base: pointer, index: Value::NONE, scale: 1, disp: by }, &[Type::PTR], Span::NONE);
    Some(Walk { start: e.addr(base, start, scale, last), pointer, step: node, back })
}
fn times(e: &mut Builder, x: Value, by: i64) -> Value {
    if let Some(k) = e.f.as_iconst(x) {
        return e.i64(k.wrapping_mul(by));
    }
    let by = e.i64(by.trailing_zeros() as i64);
    e.bin(BinOp::Shl, x, by)
}
