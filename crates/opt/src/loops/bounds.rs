use super::alias::{Effect, effect_of};
use super::checks::*;
use super::edit::*;
use super::known::Known;
use super::licm::{finite, tells_alike};
use super::poly::Poly;
use super::scev::*;
use super::unroll::{factor, few_turns, follow, replicate, weight};
use crate::clone::Cloner;
use dream_base::{FxHashSet, Span};
use dream_ir::cfg::LoopId;
use dream_ir::*;

const SPLIT_SIZE: usize = 150;
const SEARCH_SIZE: usize = 10;
const SPLIT_BLOCKS: usize = 24;
const MOST_PRODUCTS: usize = 2;
const MOST_IN_TURN: u64 = 4;
const IN_TURN_SIZE: usize = 160;
const MOST_STEP: u64 = 1 << 32;

struct Item {
    inst: InstId,
    code: TrapCode,
    must: bool,
    safe: Safe,
}

impl Item {
    fn is_limited(&self, exits: usize) -> bool {
        self.safe.limit().is_some() || matches!(self.safe, Safe::Climbing(_)) || self.is_asked_once(exits)
    }
    fn is_asked_once(&self, exits: usize) -> bool {
        exits == 1 && matches!(self.safe, Safe::Iff(.., None))
    }
}

struct Survey {
    shape: LoopShape,
    items: Vec<Item>,
    trip: Option<(Block, Trip)>,
    barrier: bool,
    shown: bool,
    resumed: Option<(usize, Cc, Value)>,
}

fn survey(s: &mut Scev, l: LoopId) -> Option<Survey> {
    let shape = s.n.shape[l].clone()?;
    let f = s.f;
    let mut trip: Option<(Block, Trip)> = None;
    for &(b, _) in &shape.exits {
        if let Some(t) = s.exit_trip(l, b)
            && trip.as_ref().is_none_or(|c| c.0 != shape.latch)
        {
            trip = Some((b, t));
        }
    }
    let mut v = Survey { shape: shape.clone(), items: vec![], trip, barrier: false, shown: false, resumed: s.resumption(l) };
    let mut inner: Vec<LoopId> = vec![];
    for &b in &s.n.loops.loops[l].blocks.clone() {
        let own = s.n.loops.of[b];
        if own != l && !inner.contains(&own) {
            inner.push(own);
            v.barrier |= !finite(f, s.n, own);
        }
        let must = own == l && s.n.cfg.dominates(b, shape.latch);
        for &i in &f.blocks[b].insts {
            let op = f.insts[i].op;
            let trip = trip.as_ref().map(|t| &t.1);
            let (code, safe) = match op {
                Inst::Check(c, code) => (code, check_holds(s, l, c, true, trip)),
                Inst::Ck(o, x, y) => (TrapCode::Overflow, stays_exact(s, l, x, y, o, trip)),
                Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_) => continue,
                Inst::Store(..) | Inst::MaskStore(..) | Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MemSet(..) => {
                    v.barrier |= matches!(effect_of(f, &op), Effect::Opaque);
                    v.shown |= s.n.callees.traps_return && !writes_its_own(f, &op);
                    continue;
                }
                op => {
                    v.barrier |= op.has_effect();
                    continue;
                }
            };
            v.items.push(Item { inst: i, code, must, safe });
        }
        v.barrier |= matches!(f.blocks[b].term, Term::Invoke { .. });
    }
    Some(v)
}

fn writes_its_own(f: &Function, op: &Inst) -> bool {
    let (Inst::Store(_, mut p, ..) | Inst::MaskStore(_, _, mut p, ..) | Inst::MemCopy(mut p, ..) | Inst::MemMove(mut p, ..) | Inst::MemSet(mut p, ..)) = *op else { return !op.writes_mem() };
    while let Some(Inst::Addr { base, .. }) = f.def_inst(p) {
        p = base;
    }
    matches!(f.def_inst(p), Some(Inst::SlotAddr(..)))
}

fn unchecked(f: &mut Function, i: InstId) {
    f.insts[i].op = match f.insts[i].op {
        Inst::Ck(o, a, b) => Inst::Bin(o.wrapping(), a, b),
        _ => Inst::Nop,
    };
}

fn has_checks(f: &Function, blocks: &[Block]) -> bool {
    blocks.iter().any(|b| f.blocks[*b].insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Check(..) | Inst::Ck(..))))
}

pub fn hoist(f: &mut Function, k: &mut Known) -> bool {
    let mut n = k.take(f);
    let mut changed = false;
    for l in n.loops.loops.ids().rev() {
        if !has_checks(f, &n.loops.loops[l].blocks) {
            continue;
        }
        let Some(v) = ({
            let mut s = Scev::new(f, &n);
            s.focus(l);
            survey(&mut s, l)
        }) else {
            continue;
        };
        for x in v.items.iter().filter(|x| matches!(x.safe, Safe::Always)) {
            unchecked(f, x.inst);
            changed = true;
        }
        let open: Vec<&Item> = v.items.iter().filter(|x| !matches!(x.safe, Safe::Always)).collect();
        let trip = v.trip.as_ref().map(|t| &t.1);
        let liftable = |x: &Item| x.must && (matches!(x.safe, Safe::Iff(..) | Safe::Both(..)) || matches!(x.safe, Safe::First(_)) && trip.is_some());
        let Some(first) = open.first() else { continue };
        let single = v.shape.exits.len() == 1 && v.shape.exits[0].0 == v.shape.latch;
        if v.barrier || v.shown || !single || open.iter().any(|x| !tells_alike((x.code, f.spans[x.inst]), (first.code, f.spans[first.inst]))) || !open.iter().any(|x| liftable(x)) {
            continue;
        }
        let pre = v.shape.pre;
        for x in soonest_first(open.into_iter().filter(|x| liftable(x))) {
            let first_new = f.values.len();
            let span = f.spans[x.inst];
            let conds = conditions(f, pre, &x.safe, trip, span);
            for c in conds {
                if f.as_iconst(c) == Some(1) {
                    continue;
                }
                let i = f.make_inst(Inst::Check(c, x.code), &[], span);
                f.blocks[pre].insts.push(i);
                n.facts.push((pre, c));
            }
            n.facts_moved();
            n.home.resize(f.values.len(), Block::NONE);
            for k in first_new..f.values.len() {
                n.home[Value(k as u32)] = pre;
            }
            unchecked(f, x.inst);
            changed = true;
        }
    }
    if changed {
        k.insts();
    } else {
        k.give(n);
    }
    changed
}

fn soonest_first<'v>(items: impl Iterator<Item = &'v Item>) -> Vec<&'v Item> {
    let mut sorted: Vec<&Item> = vec![];
    for x in items {
        let sooner = |y: &&Item| {
            let (Some(x), Some(y)) = (x.safe.limit(), y.safe.limit()) else { return false };
            x.den == y.den && x.num.sub(&y.num).and_then(|d| d.as_const()).is_some_and(|d| d < 0)
        };
        let after = sorted.iter().rposition(|y| !sooner(y)).map_or(0, |i| i + 1);
        sorted.insert(after, x);
    }
    sorted
}

fn conditions(f: &mut Function, pre: Block, safe: &Safe, trip: Option<&Trip>, span: Span) -> Vec<Value> {
    let mut e = Emit::new(f, span);
    let mut list: Vec<(Cc, Poly, Poly)> = vec![];
    let mut out = vec![];
    match (safe, trip) {
        (Safe::Iff(cc, a, b, _), _) => list.push((*cc, *a, *b)),
        (Safe::Both(c, _), _) => list.extend(c),
        (Safe::First(t), Some(trip)) if trip.den == 1 && t.den == 1 && trip.clamp.is_none() => {
            let room = match t.clamp {
                Some(c) => {
                    list.push(c);
                    t.num
                }
                None => t.num.plus(-1),
            };
            list.push((Cc::Ult, trip.num.plus(-1), room));
        }
        (Safe::First(Trip { num, den, clamp: Some(starts), known: None }), Some(trip)) if trip.den == *den && trip.clamp.is_none() && trip.known.is_none() => {
            let end = emit_int(&mut e, &trip.num.plus(-1));
            let last = if den.is_power_of_two() {
                e.bini(BinOp::And, end, (*den as i64).wrapping_neg())
            } else {
                let turns = e.bini(BinOp::UDiv, end, *den as i64);
                e.bini(BinOp::Mul, turns, *den as i64)
            };
            let room = emit_int(&mut e, &num.plus(-1));
            out.push(e.cmp(Cc::Ule, last, room));
            list.push(*starts);
        }
        (Safe::First(t), Some(trip)) => {
            let last = emit_trip(&mut e, trip);
            let last = e.bini(BinOp::Add, last, -1);
            let room = emit_trip(&mut e, t);
            let room = e.bini(BinOp::Add, room, -1);
            out.push(e.cmp(Cc::Ult, last, room));
        }
        _ => unreachable!(),
    }
    for (cc, a, b) in list {
        let (x, y) = (emit_int(&mut e, &a), emit_int(&mut e, &b));
        out.push(e.cmp(cc, x, y));
    }
    e.append_to(pre);
    out
}

pub fn split(f: &mut Function, known: &mut Known, skip: &mut FxHashSet<Block>, cpu: &dream_cpu::Cpu) -> bool {
    let n = known.nest(f);
    let mut work: Vec<(LoopId, Survey, usize, Vec<Product>, Vec<InTurn>)> = vec![];
    {
        let mut s = Scev::new(f, &n);
        for l in n.loops.loops.ids() {
            let Some(shape) = &n.shape[l] else { continue };
            let lp = &n.loops.loops[l];
            if !shape.innermost || skip.contains(&shape.header) || n.cold.contains(shape.header.0 as usize) || lp.blocks.len() > SPLIT_BLOCKS || n.is_larger(f, l, SPLIT_SIZE) {
                continue;
            }
            s.focus(l);
            let Some(v) = survey(&mut s, l) else { continue };
            let limited = || v.items.iter().filter(|x| x.is_limited(shape.exits.len()));
            let costly = shape.exits.len() == 1 || limited().any(|x| x.code != TrapCode::Overflow);
            let gain = if costly { limited().count() } else { 0 };
            let Some((_, trip)) = &v.trip else { continue };
            let searches = shape.exits.len() > 1 && n.is_larger(f, l, SEARCH_SIZE);
            let copies = if v.items.len() == gain && !v.barrier && !searches { factor(f, &n, l, &v.items.iter().map(|x| x.inst).collect::<Vec<_>>(), cpu) } else { 1 };
            let (copies, in_turn) = if copies == 1 && !v.barrier { taken_in_turn(&mut s, l) } else { (copies, vec![]) };
            if gain == 0 && (copies == 1 || few_turns(f, &n, &mut s, l).is_some()) || trip.known.is_some_and(|k| k < 8.max(3 * copies as u64)) {
                continue;
            }
            work.push((l, v, copies, products(&mut s, l), in_turn));
        }
    }
    for (l, v, copies, products, in_turn) in &work {
        let header = split_loop(f, &n, *l, v, *copies, products, in_turn);
        skip.insert(v.shape.header);
        skip.remove(&header);
    }
    if !work.is_empty() {
        known.blocks();
    }
    !work.is_empty()
}

struct InTurn {
    inst: InstId,
    of: Value,
    mask: u64,
    first: u64,
    step: u64,
}

impl InTurn {
    fn told(&self, copies: u64) -> u64 {
        (copies << self.step.trailing_zeros()) - 1
    }
}

fn taken_in_turn(s: &mut Scev, l: LoopId) -> (usize, Vec<InTurn>) {
    let (f, n) = (s.f, s.n);
    let insts: Vec<InstId> = n.loops.loops[l].blocks.iter().flat_map(|b| f.blocks[*b].insts.iter().copied()).collect();
    let mut found = vec![];
    for &inst in &insts {
        let (of, mask) = match f.insts[inst].op {
            Inst::Bin(BinOp::And, of, k) => (of, f.as_iconst(k).unwrap_or(0) as u64),
            Inst::Cast(CastOp::Trunc, Type::B1, of) => (of, 1),
            _ => continue,
        };
        if mask == 0 {
            continue;
        }
        let counted = s.poly(of).split_iter(l).and_then(|(first, step)| first.as_const().zip(step.as_const()));
        let Some((first, step)) = counted.filter(|c| (1..=MOST_STEP).contains(&c.1.unsigned_abs())) else { continue };
        let x = InTurn { inst, of, mask, first: first as u64, step: step as u64 };
        if mask & x.told(MOST_IN_TURN) >> x.step.trailing_zeros() << x.step.trailing_zeros() != 0 {
            found.push(x);
        }
    }
    let is_compared = |x: &InTurn| {
        let v = f.insts[x.inst].first;
        let asks = |i: &InstId| matches!(f.insts[*i].op, Inst::Cmp(Cc::Eq | Cc::Ne, a, b) if a == v && f.as_iconst(b).is_some());
        insts.iter().any(asks)
    };
    found.retain(|x| x.mask <= x.told(MOST_IN_TURN) || is_compared(x));
    let copies = if found.iter().all(|x| x.mask <= x.told(2)) { 2 } else { MOST_IN_TURN as usize };
    let size: usize = insts.iter().map(|i| weight(f, n.claims(f), *i)).sum();
    if found.is_empty() || size * copies > IN_TURN_SIZE { (1, vec![]) } else { (copies, found) }
}

fn answer_in_turn(f: &mut Function, blocks: &[Block], made: Value, x: &InTurn, of: Value, now: u64, copies: u64) {
    let place = blocks.iter().find_map(|b| f.blocks[*b].insts.iter().position(|i| f.insts[*i].first == made).map(|at| (*b, at)));
    let (b, at) = place.expect("each copy has what the first one has");
    let i = f.blocks[b].insts[at];
    let (ty, span) = (f.ty(made), f.spans[i]);
    let low = wrap(ty, (now & x.mask & x.told(copies)) as i64);
    let above = x.mask & !x.told(copies);
    if above == 0 {
        f.insts[i].op = Inst::Iconst(ty, low);
        return;
    }
    let mut e = Emit::new(f, span);
    let high = e.bini(BinOp::And, of, above as i64);
    let low = e.iconst(ty, low);
    let new = e.out;
    f.insts[i].op = Inst::Bin(BinOp::Or, high, low);
    f.blocks[b].insts.splice(at..at, new);
}

struct Product {
    inst: InstId,
    start: Poly,
    step: Poly,
}

fn products(s: &mut Scev, l: LoopId) -> Vec<Product> {
    let (f, n) = (s.f, s.n);
    let all = n.loops.loops[l].blocks.iter().flat_map(|b| &f.blocks[*b].insts);
    let long = all.filter(|i| matches!(f.insts[**i].op, Inst::Bin(BinOp::Mul, ..)) && f.ty(f.insts[**i].first) == Type::I64);
    let growing = long.filter_map(|&inst| {
        let (start, step) = s.poly(f.insts[inst].first).split_iter(l)?;
        (step.as_const().is_none() && n.invariant(l, &start) && n.invariant(l, &step)).then_some(Product { inst, start, step })
    });
    growing.take(MOST_PRODUCTS).collect()
}

fn split_loop(f: &mut Function, n: &Nest, l: LoopId, v: &Survey, copies: usize, products: &[Product], in_turn: &[InTurn]) -> Block {
    let sh = &v.shape;
    let h = sh.header;
    let span = f.blocks[sh.latch].term_span;
    let (counted, trip) = v.trip.as_ref().unwrap();
    let entry = edge_args(f, sh.pre, h).to_vec();
    let mut e = Emit::new(f, span);
    let whole = emit_trip(&mut e, trip);
    let at_latch = *counted == sh.latch;
    let mut count = if at_latch { whole } else { e.bini(BinOp::Add, whole, -1) };
    for t in v.items.iter().filter_map(|x| x.safe.limit()) {
        let room = emit_trip(&mut e, &t);
        let room = e.bini(BinOp::Add, room, -1);
        count = e.bin(BinOp::UMin, count, room);
    }
    let few = e.iconst(Type::I64, 4.max(copies as i64));
    let mut ok = e.cmp(Cc::Uge, count, few);
    let mut asked = vec![];
    for x in v.items.iter().filter(|x| x.is_asked_once(sh.exits.len())) {
        if let Safe::Iff(cc, a, b, _) = x.safe
            && !asked.contains(&(cc, a, b))
        {
            asked.push((cc, a, b));
            let [a, b] = [a, b].map(|p| emit_int(&mut e, &p));
            let holds = e.cmp(cc, a, b);
            ok = e.and(ok, holds);
        }
    }
    ok = reaches(&mut e, v.items.iter().filter_map(|x| if let Safe::Climbing(c) = &x.safe { Some(c) } else { None }), ok);
    if copies > 1 {
        count = e.bini(BinOp::And, count, -(copies as i64));
    }
    let climbing: Vec<[Value; 2]> = products.iter().map(|p| [&p.start, &p.step].map(|x| emit_int(&mut e, x))).collect();
    e.append_to(sh.pre);
    let mut cl = Cloner::default();
    cl.region(f, &n.loops.loops[l].blocks);
    for x in v.items.iter().filter(|x| x.is_limited(sh.exits.len())) {
        let twin = f.blocks[cl.block(home_of(f, n, l, x.inst))].insts.clone();
        let at = f.blocks[home_of(f, n, l, x.inst)].insts.iter().position(|i| *i == x.inst).unwrap();
        unchecked(f, twin[at]);
    }
    let (ch, latch) = (cl.block(h), cl.block(sh.latch));
    if !at_latch && let Term::Br { then, els, .. } = f.blocks[cl.block(*counted)].term {
        let stays = cl.blocks.values().any(|b| *b == then.block);
        f.blocks[cl.block(*counted)].term = Term::Jump(if stays { then } else { els });
    }
    let latch = if at_latch || matches!(f.blocks[latch].term, Term::Jump(_)) {
        latch
    } else {
        let args = edge_args(f, latch, ch).to_vec();
        let b = f.add_block();
        let back = Target { block: ch, args: f.vals.extend(args) };
        f.blocks[b].term = Term::Jump(back);
        for_targets(f, latch, |t, _| {
            if t.block == ch {
                *t = Target { block: b, args: dream_base::List::EMPTY };
            }
        });
        b
    };
    let mut again = edge_args(f, latch, ch).to_vec();
    let mut first = entry.clone();
    let steps = |f: &Function, k: usize| match f.def_inst(again[k]) {
        Some(Inst::Bin(o @ (BinOp::Add | BinOp::Sub), p, d)) if p == f.blocks[ch].params[k] && f.ty(p) == Type::I64 && matches!(f.as_iconst(d), Some(1 | -1)) => Some((o == BinOp::Add) == (f.as_iconst(d) == Some(1))),
        _ => None,
    };
    let reused = (0..again.len()).find_map(|k| steps(f, k).map(|up| (k, up)));
    let back = again.clone();
    let (next, end) = match reused {
        Some((k, up)) => (again[k], append(f, sh.pre, Inst::Bin(if up { BinOp::Add } else { BinOp::Sub }, entry[k], count), span)),
        None => {
            let zero = append(f, sh.pre, Inst::Iconst(Type::I64, 0), span);
            let k = f.add_param(ch, Type::I64);
            let one = append(f, latch, Inst::Iconst(Type::I64, 1), span);
            let next = append(f, latch, Inst::Bin(BinOp::Add, k, one), span);
            again.push(next);
            first.push(zero);
            (next, count)
        }
    };
    let mut sums = Subst::default();
    for (p, [start, step]) in products.iter().zip(climbing) {
        let sum = f.add_param(ch, Type::I64);
        again.push(append(f, latch, Inst::Bin(BinOp::Add, sum, step), span));
        first.push(start);
        sums.insert(cl.vals.get(f.insts[p.inst].first), sum);
    }
    let more = append(f, latch, Inst::Cmp(Cc::Ne, next, end), span);
    let middle = f.add_block();
    let rest = f.add_block();
    let tys: Vec<Type> = f.blocks[h].params.iter().map(|p| f.ty(*p)).collect();
    let params: Vec<Value> = tys.iter().map(|t| f.add_param(rest, *t)).collect();
    assume_resumed(f, rest, v.resumed, span);
    let exit = at_latch.then(|| sh.exits.iter().find(|x| x.0 == sh.latch).unwrap().1);
    let outs = exit.map(|x| edge_args(f, latch, x).to_vec());
    let mut carried = back.clone();
    if let Some((k, up)) = reused
        && let Some(first) = f.as_iconst(entry[k])
        && let Some(by) = f.as_iconst(count)
    {
        carried[k] = append(f, sh.pre, Inst::Iconst(Type::I64, if up { first.wrapping_add(by) } else { first.wrapping_sub(by) }), span);
    }
    carried.extend(outs.iter().flatten());
    let arrived: Vec<Value> = carried.iter().map(|v| f.add_param(middle, f.ty(*v))).collect();
    let outs = outs.map(|_| arrived[back.len()..].to_vec());
    let mut e = Emit::new(f, span);
    let (t, m) = (e.target(ch, &again), e.target(middle, &carried));
    let to_rest = e.target(rest, &arrived[..back.len()]);
    let into = e.target(h, &params);
    let (go, stay) = (e.target(ch, &first), e.target(rest, &entry));
    let done = exit.zip(outs).map(|(x, a)| e.target(x, &a));
    f.blocks[latch].term = Term::Br { cond: more, then: t, els: m, hint: Hint::Likely };
    f.blocks[rest].term = Term::Jump(into);
    f.blocks[sh.pre].term = likely(f, ok, go, stay);
    f.blocks[middle].term = match done {
        Some(done) => {
            let all = append(f, middle, Inst::Cmp(Cc::Eq, count, whole), span);
            likely(f, all, done, to_rest)
        }
        None => Term::Jump(to_rest),
    };
    for b in [rest, middle, latch] {
        f.blocks[b].term_span = span;
    }
    for p in products {
        let (product, home) = (cl.vals.get(f.insts[p.inst].first), cl.block(home_of(f, n, l, p.inst)));
        let own = std::mem::take(&mut f.blocks[home].insts);
        f.blocks[home].insts = own.into_iter().filter(|i| f.insts[*i].first != product).collect();
    }
    replace_uses(f, n.loops.loops[l].blocks.iter().map(|b| cl.block(*b)).chain([latch]), &sums);
    if copies > 1 {
        let mut blocks: Vec<Block> = n.loops.loops[l].blocks.iter().map(|b| cl.block(*b)).collect();
        if !blocks.contains(&latch) {
            blocks.push(latch);
        }
        let made = replicate(f, &blocks, ch, latch, copies, n.loops.loops[l].depth);
        let latches: Vec<Block> = std::iter::once(latch).chain(made.iter().map(|c| c.block(latch))).collect();
        for b in &latches[..copies - 1] {
            follow(f, *b, |t| t != middle);
        }
        for x in in_turn {
            let v = cl.vals.get(f.insts[x.inst].first);
            for turn in 0..copies {
                let of_turn = |v: Value| if turn == 0 { v } else { made[turn - 1].vals.get(v) };
                let own: Vec<Block> = blocks.iter().map(|b| if turn == 0 { *b } else { made[turn - 1].block(*b) }).collect();
                let now = x.first.wrapping_add(x.step.wrapping_mul(turn as u64));
                answer_in_turn(f, &own, of_turn(v), x, of_turn(cl.vals.get(x.of)), now, copies as u64);
            }
        }
    }
    ch
}

fn likely(f: &Function, cond: Value, then: Target, els: Target) -> Term {
    match const_cond(f, cond) {
        Some(true) => Term::Jump(then),
        Some(false) => Term::Jump(els),
        None => Term::Br { cond, then, els, hint: Hint::Likely },
    }
}

fn reaches<'c>(e: &mut Emit, climbs: impl Iterator<Item = &'c Climb>, mut ok: Value) -> Value {
    let mut asked: Vec<&Climb> = vec![];
    for c in climbs {
        let alike = || asked.iter().filter(|x| (x.step, x.turns) == (c.step, c.turns));
        let is_small = alike().next().is_some();
        let rises = alike().any(|x| (x.from, x.start) == (c.from, c.start));
        let ends = c.end.is_none() || alike().any(|x| (x.start, x.end) == (c.start, c.end));
        asked.push(c);
        let [step, turns] = [&c.step, &c.turns].map(|p| emit_int(e, p));
        if !is_small {
            let all = if c.turns.as_const().is_some() { step } else { e.bin(BinOp::Or, step, turns) };
            let most = e.iconst(Type::I64, CLIMB);
            let small = e.cmp(Cc::Ult, all, most);
            ok = e.and(ok, small);
        }
        if rises && ends {
            continue;
        }
        let start = emit_int(e, &c.start);
        let far = e.bin(BinOp::Mul, step, turns);
        let last = e.bin(BinOp::Add, start, far);
        if !rises {
            let from = emit_int(e, &c.from);
            let rises = e.cmp(Cc::Ule, from, last);
            ok = e.and(ok, rises);
        }
        if let Some((cc, end)) = c.end.filter(|_| !ends) {
            let end = emit_int(e, &end);
            let inside = e.cmp(cc, last, end);
            ok = e.and(ok, inside);
        }
    }
    ok
}

fn home_of(f: &Function, n: &Nest, l: LoopId, i: InstId) -> Block {
    *n.loops.loops[l].blocks.iter().find(|b| f.blocks[**b].insts.contains(&i)).unwrap()
}
