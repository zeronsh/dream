use super::alias::*;
use super::edit::*;
use super::known::Known;
use super::poly::Poly;
use super::scev::*;
use dream_base::FxHashSet;
use dream_ir::cfg::LoopId;
use dream_ir::*;

const FARTHEST: i64 = 3;
const MOST_CARRIED: usize = 4;
const MOST_ACCESSES: usize = 32;

struct Touch {
    inst: InstId,
    at: usize,
    loc: Loc,
    write: bool,
    whole: Option<(Type, Value, i32, Mem)>,
}

struct Carried {
    load: InstId,
    stored: Value,
    ty: Type,
    first: Vec<Poly>,
    mem: Vec<Mem>,
}

pub fn run(f: &mut Function, k: &mut Known, m: &Module, skip: &FxHashSet<Block>) -> bool {
    let n = k.nest(f);
    let mut work: Vec<(LoopId, Vec<Carried>)> = vec![];
    {
        let mut alias = Alias::new(f, &n, m);
        let mut s = Scev::new(f, &n);
        for l in n.loops.loops.ids() {
            let Some(shape) = n.shape[l].as_ref().filter(|x| x.innermost && !skip.contains(&x.header) && !n.cold.contains(x.header.0 as usize)) else { continue };
            s.focus(l);
            alias.depth = n.loops.loops[l].depth;
            let found = carried(&mut s, &alias, l, shape);
            if !found.is_empty() {
                work.push((l, found));
            }
        }
    }
    for (l, found) in &work {
        let shape = n.shape[*l].as_ref().unwrap();
        let mut with = Subst::default();
        for c in found {
            carry(f, shape, c, &mut with);
        }
        resolve_map(&mut with);
        replace_uses(f, n.cfg.rpo.clone(), &with);
    }
    if !work.is_empty() {
        k.insts();
    }
    !work.is_empty()
}

fn carried(s: &mut Scev, alias: &Alias, l: LoopId, shape: &LoopShape) -> Vec<Carried> {
    let (f, n) = (s.f, s.n);
    let bits = f.pointer().scalar_bits();
    let every_turn = |b: Block| n.cfg.dominates(b, shape.latch);
    let mut touches: Vec<Touch> = vec![];
    let mut sure = true;
    let mut certain: FxHashSet<InstId> = FxHashSet::default();
    let mut blocks = n.loops.loops[l].blocks.clone();
    blocks.sort_by_key(|b| n.cfg.order[*b]);
    for b in blocks {
        if matches!(f.blocks[b].term, Term::Invoke { .. }) {
            return vec![];
        }
        sure &= every_turn(b) && shape.exits.iter().all(|(x, _)| n.cfg.dominates(b, *x));
        for &i in &f.blocks[b].insts {
            let op = f.insts[i].op;
            let access = match effect_of(f, &op) {
                Effect::None => {
                    sure &= !op.has_effect() || matches!(op, Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_));
                    continue;
                }
                Effect::Opaque => return vec![],
                Effect::Access(a) => a,
            };
            let whole = match op {
                Inst::Load(ty, p, off, m) if every_turn(b) => Some((ty, p, off, m)),
                Inst::Store(v, p, off, m) if every_turn(b) => Some((f.ty(v), p, off, m)),
                _ => None,
            };
            if sure {
                certain.insert(i);
            }
            for a in access.iter().flatten() {
                touches.push(Touch { inst: i, at: touches.len(), loc: alias.loc(s, a), write: a.write, whole });
            }
            if touches.len() > MOST_ACCESSES {
                return vec![];
            }
        }
    }
    let trip = shape.exits.iter().filter_map(|(b, _)| s.exit_trip(l, *b)?.known).min();
    let mut out: Vec<Carried> = vec![];
    let mut params = 0;
    for load in touches.iter().filter(|t| !t.write) {
        let Some((ty, ..)) = load.whole.filter(|w| w.0.scalar() != Type::B1 && !w.3.has(Mem::NONTEMPORAL)) else { continue };
        let Some((start, step)) = load.loc.addr.split_iter(l).filter(|(start, _)| n.invariant(l, start)) else { continue };
        let Some(step) = step.wrapped(bits).as_const().filter(|k| *k != 0) else { continue };
        let size = ty.bytes() as i64;
        let source = touches.iter().filter(|t| t.write && t.whole.is_some_and(|w| w.0 == ty)).find_map(|t| {
            let d = t.loc.addr.distance_from(&load.loc.addr, bits)?;
            (1..=FARTHEST).find(|k| step.checked_mul(*k) == Some(d)).map(|k| (t, k))
        });
        let Some((store, far)) = source else { continue };
        if params + far as usize > MOST_CARRIED || step.unsigned_abs() < size as u64 {
            continue;
        }
        let untouched = touches.iter().filter(|t| t.write && t.at != store.at).all(|t| {
            if alias.never_overlap(f, &t.loc, &load.loc) {
                return true;
            }
            let Some(d) = t.loc.addr.distance_from(&store.loc.addr, bits) else { return false };
            let Some(other) = t.loc.size else { return false };
            (0..=far).all(|k| {
                let x = (d as i128 + step as i128 * k as i128).rem_euclid(1 << bits);
                x >= size as i128 && x + other as i128 <= 1 << bits
            })
        });
        if !untouched {
            continue;
        }
        let first: Vec<Poly> = (0..far).map(|k| start.plus(step.wrapping_mul(k))).collect();
        let readable = first.iter().enumerate().all(|(k, p)| {
            let mem = load.whole.unwrap().3;
            certain.contains(&load.inst) && (k == 0 || sure && trip.is_some_and(|t| t > k as u64))
                || k == 0 && mem.has(Mem::DEREF)
                || alias.dereferenceable(f, &Loc { addr: *p, ..load.loc })
                || s.mapped(l, p, p, None, ty.bytes()).is_some()
        });
        if !readable {
            continue;
        }
        let Inst::Store(stored, ..) = f.insts[store.inst].op else { unreachable!() };
        let mem = (0..far as usize).map(|k| if k == 0 && certain.contains(&load.inst) && !load.whole.unwrap().3.has(Mem::AHEAD) { super::licm::unclaimed(load.whole.unwrap().3) } else { super::licm::speculative(load.whole.unwrap().3) }).collect();
        params += far as usize;
        out.push(Carried { load: load.inst, stored, ty, first, mem });
    }
    out
}

fn carry(f: &mut Function, shape: &LoopShape, c: &Carried, with: &mut Subst) {
    let span = f.spans[c.load];
    let mut e = Emit::new(f, span);
    let starts: Vec<Value> = c
        .first
        .iter()
        .zip(&c.mem)
        .map(|(p, mem)| {
            let p = emit_ptr(&mut e, p);
            e.ins(Inst::Load(c.ty, p, 0, *mem))
        })
        .collect();
    e.append_to(shape.pre);
    let params: Vec<Value> = starts.iter().map(|_| f.add_param(shape.header, c.ty)).collect();
    let mut again = params[1..].to_vec();
    again.push(c.stored);
    push_args(f, shape.pre, shape.header, &starts);
    push_args(f, shape.latch, shape.header, &again);
    let old = f.insts[c.load].first;
    f.insts[c.load] = InstNode { op: Inst::Nop, first: Value::NONE, count: 0 };
    with.insert(old, params[0]);
}
