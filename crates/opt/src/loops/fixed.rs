use super::checks::{Safe, check_holds, stays_exact};
use super::edit::*;
use super::known::Known;
use super::poly::Poly;
use super::scev::*;
use super::small::in_two_versions;
use dream_ir::cfg::LoopId;
use dream_ir::*;

const MOST_SIZE: usize = 200;
const MOST_BLOCKS: usize = 24;
const MOST_CONDITIONS: usize = 3;
const FEWEST_TURNS: u64 = 8;
const FURTHEST: i64 = 1 << 31;

struct Place {
    at: Value,
    shift: Value,
    limit: Value,
    beyond: i64,
}

struct Work {
    l: LoopId,
    turns: Poly,
    places: Vec<(Place, Poly, Poly)>,
    checks: Vec<InstId>,
}

pub fn run(f: &mut Function, k: &mut Known) -> bool {
    let n = k.nest(f);
    let work: Vec<Work> = {
        let mut s = Scev::new(f, &n);
        n.loops.loops.ids().filter_map(|l| candidate(&mut s, l)).collect()
    };
    if work.is_empty() {
        return false;
    }
    for w in &work {
        enter(f, &n, w);
    }
    k.blocks();
    super::canon::run(f, k);
    true
}

fn place_of(s: &Scev, l: LoopId, c: Value) -> Option<Place> {
    let f = s.f;
    let (x, limit) = match f.def_inst(c)? {
        Inst::Cmp(Cc::Ult, x, y) => (x, y),
        Inst::Cmp(Cc::Ugt, x, y) => (y, x),
        _ => return None,
    };
    if s.n.defined_in(l, limit) || f.ty(limit) != Type::I64 {
        return None;
    }
    let (x, beyond) = match f.def_inst(x)? {
        Inst::Bin(BinOp::Add, y, c) => (y, f.as_iconst(c).filter(|c| (0..FURTHEST).contains(c))?),
        _ => (x, 0),
    };
    let Inst::Bin(BinOp::LShr, at, shift) = f.def_inst(x)? else { return None };
    f.as_iconst(shift).filter(|k| (1..64).contains(k))?;
    Some(Place { at, shift, limit, beyond })
}

fn candidate(s: &mut Scev, l: LoopId) -> Option<Work> {
    let (f, n) = (s.f, s.n);
    let shape = n.shape[l].as_ref().filter(|x| x.innermost && !n.cold.contains(x.header.0 as usize))?;
    let blocks = &n.loops.loops[l].blocks;
    let size: usize = blocks.iter().map(|b| f.blocks[*b].insts.len()).sum();
    let insts = || blocks.iter().flat_map(|b| &f.blocks[*b].insts).copied();
    if size > MOST_SIZE || blocks.len() > MOST_BLOCKS || !insts().any(|i| matches!(f.insts[i].op, Inst::Check(c, _) if place_of(s, l, c).is_some())) {
        return None;
    }
    if blocks.iter().any(|b| matches!(f.blocks[*b].term, Term::Invoke { .. })) {
        return None;
    }
    s.focus(l);
    let trip = shape.exits.iter().find_map(|e| s.exit_trip(l, e.0))?;
    let turns = match trip.known {
        Some(k) if k < FEWEST_TURNS => return None,
        Some(k) => Poly::konst((k - 1) as i64),
        None if trip.den == 1 && trip.clamp.is_none() => trip.num.plus(-1),
        None => return None,
    };
    let (mut places, mut checks): (Vec<(Place, Poly, Poly)>, Vec<InstId>) = (vec![], vec![]);
    for i in insts() {
        let safe = match f.insts[i].op {
            Inst::Check(c, _) => match check_holds(s, l, c, true, Some(&trip)) {
                Safe::Unknown => {
                    let place = place_of(s, l, c)?;
                    let (start, step) = s.poly(place.at).split_iter(l)?;
                    if !n.invariant(l, &start) || !n.invariant(l, &step) || step.as_const().is_some_and(|d| d <= 0) {
                        return None;
                    }
                    match places.iter_mut().find(|p| p.0.at == place.at && p.0.shift == place.shift && p.0.limit == place.limit) {
                        Some(p) => p.0.beyond = p.0.beyond.max(place.beyond),
                        None => places.push((place, start, step)),
                    }
                    checks.push(i);
                    continue;
                }
                safe => safe,
            },
            Inst::Ck(op, x, y) => stays_exact(s, l, x, y, op, Some(&trip)),
            _ => continue,
        };
        if !matches!(safe, Safe::Always) && safe.limit().is_none() {
            return None;
        }
    }
    (!checks.is_empty() && places.len() <= MOST_CONDITIONS).then_some(Work { l, turns, places, checks })
}

fn enter(f: &mut Function, n: &Nest, w: &Work) {
    let shape = n.shape[w.l].as_ref().unwrap();
    let span = f.blocks[shape.latch].term_span;
    let mut e = Emit::new(f, span);
    let turns = emit_int(&mut e, &w.turns);
    let mut fits: Option<Value> = None;
    for (place, start, step) in &w.places {
        let (start, step) = (emit_int(&mut e, start), emit_int(&mut e, step));
        let far = e.bin(BinOp::UMulHi, turns, step);
        let reach = e.bin(BinOp::Mul, turns, step);
        let last = e.bin(BinOp::Add, start, reach);
        let zero = e.iconst(Type::I64, 0);
        let near = e.cmp(Cc::Eq, far, zero);
        let grows = e.cmp(Cc::Uge, last, start);
        let shift = e.f.as_iconst(place.shift).unwrap();
        let highest = e.bini(BinOp::LShr, last, shift);
        let highest = e.bini(BinOp::Add, highest, place.beyond);
        let within = e.cmp(Cc::Ult, highest, place.limit);
        for c in [near, grows, within] {
            fits = Some(fits.map_or(c, |x| e.and(x, c)));
        }
    }
    e.append_to(shape.pre);
    in_two_versions(f, n, w.l, fits.unwrap());
    for i in &w.checks {
        f.insts[*i].op = Inst::Nop;
    }
}
