use super::checks::{Safe, stays_exact};
use super::edit::*;
use super::known::Known;
use super::poly::{Fac, FacKind};
use super::scev::*;
use crate::clone::Cloner;
use dream_base::FxHashSet;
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
}

pub fn run(f: &mut Function, k: &mut Known) -> bool {
    let n = k.nest(f);
    let mut worlds = vec![];
    let mut taken: Vec<LoopId> = vec![];
    for l in n.loops.loops.ids() {
        let parent = n.loops.loops[l].parent;
        let nested = n.loops.loops.iter().any(|x| x.parent == l);
        if parent.is_some() && (taken.iter().any(|t| n.within(l, *t)) || !nested) {
            continue;
        }
        if let Some(w) = world(f, &n, l) {
            worlds.push(w);
            taken.push(l);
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
    let size: usize = blocks.iter().map(|b| f.blocks[*b].insts.len()).sum();
    if size > MAX_SIZE || blocks.len() > MAX_BLOCKS || n.cold.contains(shape.header.0 as usize) {
        return None;
    }
    let mut checked: Vec<(LoopId, InstId)> = vec![];
    let mut lengths: Vec<Value> = vec![];
    let mut indices: Vec<Value> = vec![];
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
                Inst::Check(c, _) => {
                    if let Some(Inst::Cmp(Cc::Ult | Cc::Ule | Cc::Ugt | Cc::Uge, a, b)) = f.def_inst(c) {
                        indices.extend([a, b].iter().filter(|v| f.ty(**v) == Type::I64 && n.defined_in(top, **v)));
                        lengths.extend([a, b].iter().filter(|v| f.ty(**v) == Type::I64 && f.as_iconst(**v).is_none() && !n.defined_in(top, **v)));
                    }
                }
                Inst::Cast(CastOp::UiToFp | CastOp::SiToFp, _, a) if f.ty(a) == Type::I64 => limit = FLOAT_LIMIT,
                Inst::Call(..) | Inst::Syscall(_) | Inst::SwitchStack { .. } => return None,
                _ => {}
            }
        }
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
    Some(World { l: top, small, lengths, limit })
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

fn enter(f: &mut Function, n: &Nest, w: &World) {
    let shape = n.shape[w.l].clone().unwrap();
    let span = f.blocks[shape.latch].term_span;
    let entry = edge_args(f, shape.pre, shape.header).to_vec();
    let mut e = Emit::new(f, span);
    let mut fits = None;
    for (v, top) in w.small.iter().map(|v| (*v, w.limit as i64)).chain(w.lengths.iter().map(|v| (*v, 1i64 << LENGTH_BITS))) {
        let top = e.iconst(Type::I64, top);
        let c = e.cmp(Cc::Ult, v, top);
        fits = Some(fits.map_or(c, |x| e.and(x, c)));
    }
    e.append_to(shape.pre);
    let mut twin = Cloner::default();
    twin.region(f, &n.loops.loops[w.l].blocks);
    let slow = f.add_block();
    let fast = f.add_block();
    let mut e = Emit::new(f, span);
    let mut known = Subst::default();
    for (v, mask) in w.small.iter().map(|v| (*v, w.limit as i64 - 1)).chain(w.lengths.iter().map(|v| (*v, (1i64 << LENGTH_BITS) - 1))) {
        let masked = e.bini(BinOp::And, v, mask);
        let same = e.cmp(Cc::Eq, masked, v);
        e.ins(Inst::Assume(same));
        known.insert(v, masked);
    }
    for &(b, ptr, count, size) in &n.valid {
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
    let args = f.vals.extend(entry.iter().copied());
    f.blocks[slow].term = Term::Jump(Target { block: twin.block(shape.header), args });
    f.blocks[slow].cold = true;
    let args = f.vals.extend(entry.iter().map(|v| get(&known, *v)));
    f.blocks[fast].term = Term::Jump(Target { block: shape.header, args });
    for b in [slow, fast] {
        f.blocks[b].term_span = span;
    }
    let to = |block| Target { block, args: dream_base::List::EMPTY };
    f.blocks[shape.pre].term = Term::Br { cond: fits.unwrap(), then: to(fast), els: to(slow), hint: Hint::Likely };
    replace_uses(f, n.loops.loops[w.l].blocks.clone(), &known);
}
