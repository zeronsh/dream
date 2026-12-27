use super::checks::{Safe, check_holds, stays_exact};
use super::edit::*;
use super::fits::{Most, all_fit, bounds_of, checked_word};
use super::known::Known;
use super::poly::{Fac, FacKind};
use super::scev::*;
use crate::clone::Cloner;
use dream_base::{BitSet, FxHashSet};
use dream_ir::cfg::LoopId;
use dream_ir::*;
use std::rc::Rc;

const MAX_SIZE: usize = 200;
const MAX_BLOCKS: usize = 32;
const MAX_SYMBOLS: usize = 4;
const LIMIT: i128 = 1 << 31;
const FLOAT_LIMIT: i128 = 1 << 24;
const LENGTH_BITS: u32 = 62;

struct World {
    l: LoopId,
    small: Vec<Value>,
    lengths: Vec<Value>,
    limit: i128,
    bounds: Vec<Most>,
    fitting: Vec<InstId>,
}

pub fn run(f: &mut Function, k: &mut Known) -> bool {
    let n = k.nest(f);
    let mut worlds = vec![];
    let mut taken = BitSet::new(n.loops.loops.len());
    let nesting = n.loops.with_loops_inside();
    for l in n.loops.loops.ids() {
        let parent = n.loops.loops[l].parent;
        if parent.is_some() && taken.contains(parent.0 as usize) {
            taken.insert(l.0 as usize);
            continue;
        }
        if parent.is_some() && !nesting.contains(l.0 as usize) && !f.counts_in_words() {
            continue;
        }
        if let Some(w) = world(f, &n, l) {
            worlds.push(w);
            taken.insert(l.0 as usize);
        }
    }
    for w in &worlds {
        enter(f, &n, w);
    }
    if worlds.is_empty() {
        return false;
    }
    k.blocks();
    super::canon::run(f, k);
    true
}

fn world(f: &Function, n: &Nest, top: LoopId) -> Option<World> {
    let shape = n.shape[top].as_ref()?;
    let blocks = &n.loops.loops[top].blocks;
    if blocks.len() > MAX_BLOCKS || n.cold.contains(shape.header.0 as usize) || n.is_larger(f, top, MAX_SIZE) {
        return None;
    }
    let mut checked: Vec<(LoopId, InstId)> = vec![];
    let mut lengths: Vec<Value> = vec![];
    let mut indices: Vec<Value> = vec![];
    let mut words: Vec<(LoopId, InstId, Value)> = vec![];
    let mut others: Vec<(LoopId, Block, Value)> = vec![];
    let mut limit = LIMIT;
    for &b in blocks {
        let l = n.loops.of[b];
        n.shape[l].as_ref()?;
        if matches!(f.blocks[b].term, Term::Invoke { .. }) {
            return None;
        }
        for &i in &f.blocks[b].insts {
            match f.insts[i].op {
                Inst::Ck(_, a, _) if f.ty(a) == Type::I64 => checked.push((l, i)),
                op @ Inst::Check(c, _) => {
                    match checked_word(f, op) {
                        Some(x) => words.push((l, i, x)),
                        None => others.push((l, b, c)),
                    }
                    if let Some(Inst::Cmp(Cc::Ult | Cc::Ule | Cc::Ugt | Cc::Uge, a, b)) = f.def_inst(c) {
                        indices.extend([a, b].iter().filter(|v| f.ty(**v) == Type::I64 && n.defined_in(top, **v)));
                        lengths.extend([a, b].iter().filter(|v| f.ty(**v) == Type::I64 && f.as_iconst(**v).is_none() && !n.defined_in(top, **v)));
                    }
                }
                Inst::Cast(CastOp::UiToFp | CastOp::SiToFp, _, a) if f.ty(a) == Type::I64 => limit = FLOAT_LIMIT,
                Inst::Call(..) | Inst::Syscall(_) | Inst::Privileged(..) | Inst::SwitchStack { .. } => return None,
                _ => {}
            }
        }
    }
    if let Some(w) = fitting(f, n, top, limit, words, &others) {
        return checked.is_empty().then_some(w);
    }
    let rows = grids(f, n, top, &indices);
    if checked.is_empty() && rows.is_empty() {
        return None;
    }
    let survey = |small: Option<Small>| {
        let mut s = Scev::new(f, n);
        s.small = small;
        let mut last = LoopId::NONE;
        let mut trip = None;
        let safe: Vec<Safe> = checked
            .iter()
            .map(|&(l, i)| {
                if l != last {
                    s.focus(l);
                    let latch = n.shape[l].as_ref().unwrap().latch;
                    trip = s.exit_trip(l, latch);
                    last = l;
                }
                let Inst::Ck(op, a, b) = f.insts[i].op else { unreachable!() };
                stays_exact(&mut s, l, a, b, op, trip.as_ref())
            })
            .collect();
        let far = 1i128 << LENGTH_BITS;
        let near = rows.iter().all(|v| s.range(*v, false).1 < far);
        (safe, near, s.small.map_or(vec![], |x| x.used))
    };
    let (plain, near, _) = survey(None);
    let nested = blocks.iter().any(|b| n.loops.of[*b] != top);
    let open = |x: &Safe| matches!(x, Safe::Unknown) || nested && !matches!(x, Safe::Always);
    let checks = plain.iter().any(open);
    if near && !checks {
        return None;
    }
    let (within, near, small) = survey(Some(Small { among: symbols(f, n, top), limit, used: vec![] }));
    let settled = (near || checks) && !within.iter().any(open);
    if !settled || small.is_empty() || small.len() > MAX_SYMBOLS {
        return None;
    }
    lengths.sort();
    lengths.dedup();
    lengths.retain(|v| !small.contains(v));
    Some(World { l: top, small, lengths, limit, bounds: vec![], fitting: vec![] })
}

fn fitting(f: &Function, n: &Nest, top: LoopId, limit: i128, mut words: Vec<(LoopId, InstId, Value)>, others: &[(LoopId, Block, Value)]) -> Option<World> {
    if !f.counts_in_words() || words.is_empty() {
        return None;
    }
    let latch = |l: LoopId| n.shape[l].as_ref().unwrap().latch;
    let holds = |s: &mut Scev, l: LoopId, c: Value| {
        s.focus(l);
        let trip = s.exit_trip(l, latch(l));
        (check_holds(s, l, c, true, trip.as_ref()), trip.is_some())
    };
    let mut s = Scev::new(f, n);
    words.retain(|&(l, i, _)| match f.insts[i].op {
        Inst::Check(c, _) => !matches!(holds(&mut s, l, c).0, Safe::Always),
        _ => false,
    });
    if words.is_empty() {
        return None;
    }
    s.focus_nest(top);
    let steady = |s: &mut Scev, v: Value| s.poly(v).all_factors(|x| matches!(x.kind(), FacKind::Iter(_)) || x.value().is_some_and(|v| !n.defined_in(top, v)));
    let regular = others.iter().all(|&(l, b, c)| match f.def_inst(c) {
        Some(Inst::Cmp(_, x, y)) => n.cfg.dominates(b, latch(l)) && steady(&mut s, x) && steady(&mut s, y),
        _ => false,
    });
    if !regular {
        return None;
    }
    s = Scev::new(f, n);
    s.small = Some(Small { among: symbols(f, n, top), limit, used: vec![] });
    others.iter().for_each(|o| _ = holds(&mut s, o.0, o.2));
    let bounds = bounds_of(&mut s, top, words.iter().map(|w| w.2))?;
    let small = s.small.map_or(vec![], |x| x.used);
    (small.len() <= MAX_SYMBOLS).then(|| World { l: top, small, lengths: vec![], limit, bounds, fitting: words.iter().map(|w| w.1).collect() })
}

fn symbols(f: &Function, n: &Nest, top: LoopId) -> Rc<FxHashSet<Value>> {
    let mut among = FxHashSet::default();
    for &b in &n.loops.loops[top].blocks {
        let mut note = |v: Value| {
            if f.ty(v) == Type::I64 && f.as_iconst(v).is_none() && !n.defined_in(top, v) {
                among.insert(v);
            }
        };
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut note));
        f.successors(b, |t| f.vals[t.args].iter().for_each(|v| note(*v)));
        if let Term::Br { cond, .. } = f.blocks[b].term
            && let Some(Inst::Cmp(_, x, y)) = f.def_inst(cond)
        {
            note(x);
            note(y);
        }
    }
    let shape = n.shape[top].as_ref().unwrap();
    among.extend(edge_args(f, shape.pre, shape.header).iter().copied().filter(|v| f.ty(*v) == Type::I64 && f.as_iconst(*v).is_none()));
    Rc::new(among)
}

fn grids(f: &Function, n: &Nest, top: LoopId, indices: &[Value]) -> Vec<Value> {
    let mut s = Scev::new(f, n);
    let row = Fac::new(FacKind::Iter(top));
    let fixed = |x: Fac| matches!(x.kind(), FacKind::Val(v) if !n.defined_in(top, v));
    let far = |s: &mut Scev, v: Value| {
        let p = s.poly(v);
        if n.loops.of[n.home[v]] == top { p.terms().iter().any(|m| m.b == Fac::ONE && m.k > 1 && fixed(m.a)) } else { p.terms().iter().any(|m| m.b != Fac::ONE && (m.a == row || m.b == row)) }
    };
    indices.iter().copied().filter(|v| far(&mut s, *v)).collect()
}

pub fn in_versions(f: &mut Function, n: &Nest, l: LoopId, fits: &[Value]) -> Vec<Vec<Block>> {
    let shape = n.shape[l].clone().unwrap();
    let span = f.blocks[shape.latch].term_span;
    let entry = edge_args(f, shape.pre, shape.header).to_vec();
    let blocks = &n.loops.loops[l].blocks;
    let mut asks = shape.pre;
    let mut all = vec![];
    for fits in fits {
        let mut twin = Cloner::default();
        twin.region(f, blocks);
        let (fast, other) = (f.add_block(), f.add_block());
        let args = f.vals.extend(entry.iter().copied());
        f.blocks[fast].term = Term::Jump(Target { block: twin.block(shape.header), args });
        f.blocks[fast].term_span = span;
        let to = |block| Target { block, args: dream_base::List::EMPTY };
        f.blocks[asks].term = Term::Br { cond: *fits, then: to(fast), els: to(other), hint: Hint::None };
        f.blocks[asks].term_span = span;
        all.push(blocks.iter().map(|b| twin.block(*b)).collect());
        asks = other;
    }
    let args = f.vals.extend(entry.iter().copied());
    f.blocks[asks].term = Term::Jump(Target { block: shape.header, args });
    f.blocks[asks].term_span = span;
    all
}

pub fn in_two_versions(f: &mut Function, n: &Nest, l: LoopId, fits: Value) -> Block {
    let shape = n.shape[l].clone().unwrap();
    let span = f.blocks[shape.latch].term_span;
    let entry = edge_args(f, shape.pre, shape.header).to_vec();
    let mut twin = Cloner::default();
    twin.region(f, &n.loops.loops[l].blocks);
    let slow = f.add_block();
    let fast = f.add_block();
    f.blocks[slow].cold = true;
    for (b, header) in [(slow, twin.block(shape.header)), (fast, shape.header)] {
        let args = f.vals.extend(entry.iter().copied());
        f.blocks[b].term = Term::Jump(Target { block: header, args });
        f.blocks[b].term_span = span;
    }
    let to = |block| Target { block, args: dream_base::List::EMPTY };
    f.blocks[shape.pre].term = Term::Br { cond: fits, then: to(fast), els: to(slow), hint: Hint::Likely };
    fast
}

fn believe(f: &mut Function, w: &World) {
    for i in &w.fitting {
        if let Inst::Check(c, _) = f.insts[*i].op {
            f.insts[*i].op = Inst::Assume(c);
        }
    }
}

fn enter(f: &mut Function, n: &Nest, w: &World) {
    if w.small.is_empty() && w.lengths.is_empty() && w.bounds.iter().all(|m| matches!(m, Most::Number(_))) {
        return believe(f, w);
    }
    let shape = n.shape[w.l].clone().unwrap();
    let span = f.blocks[shape.latch].term_span;
    let mut e = Emit::new(f, span);
    let mut fits = None;
    for (v, top) in w.small.iter().map(|v| (*v, w.limit as i64)).chain(w.lengths.iter().map(|v| (*v, 1i64 << LENGTH_BITS))) {
        let top = e.iconst(Type::I64, top);
        let c = e.cmp(Cc::Ult, v, top);
        fits = Some(fits.map_or(c, |x| e.and(x, c)));
    }
    if let Some(c) = all_fit(&mut e, &w.bounds) {
        fits = Some(fits.map_or(c, |x| e.and(x, c)));
    }
    e.append_to(shape.pre);
    let fast = in_two_versions(f, n, w.l, fits.unwrap());
    let mut e = Emit::new(f, span);
    let mut known = Subst::default();
    for (v, mask) in w.small.iter().map(|v| (*v, w.limit as i64 - 1)).chain(w.lengths.iter().map(|v| (*v, (1i64 << LENGTH_BITS) - 1))) {
        let masked = e.bini(BinOp::And, v, mask);
        let same = e.cmp(Cc::Eq, masked, v);
        e.ins(Inst::Assume(same));
        known.insert(v, masked);
    }
    for (b, ptr, count, size) in n.valid_with(w.small.iter().chain(&w.lengths)) {
        if let Some(count) = known.get(&count)
            && n.cfg.dominates(b, shape.pre)
        {
            e.ins(Inst::Valid(ptr, *count, size));
        }
    }
    for &b in &n.loops.loops[w.l].blocks {
        let Term::Br { cond, .. } = e.f.blocks[b].term else { continue };
        let Some(Inst::Cmp(cc, x, y)) = e.f.def_inst(cond) else { continue };
        if known.contains_key(&cond) || !(known.contains_key(&x) || known.contains_key(&y)) || n.defined_in(w.l, cond) {
            continue;
        }
        let same = e.cmp(cc, get(&known, x), get(&known, y));
        known.insert(cond, same);
    }
    e.append_to(fast);
    f.map_term_operands(fast, |v| get(&known, v));
    replace_uses(f, n.loops.loops[w.l].blocks.clone(), &known);
    believe(f, w);
}
