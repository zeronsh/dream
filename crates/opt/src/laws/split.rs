use super::Op;
use super::find::{Reduction, Site, args_of};
use crate::clone::Cloner;
use crate::loops::edit::*;
use crate::loops::licm::speculative;
use crate::loops::poly::Poly;
use crate::loops::scev::{Nest, Scev, edge_args, emit_poly, emit_trip};
use crate::loops::unroll::forget_local;
use dream_base::Span;
use dream_ir::*;

pub const CHAINS: i64 = 4;
const LEFT_LANES: u32 = 4;
const FILLED_AT_ONCE: u32 = 32;
const FEWEST_ROUNDS: i64 = 2;
const LANE_ALIGN: u8 = 5;

pub fn call(e: &mut Emit, op: &Op, x: &[Value], y: &[Value]) -> Vec<Value> {
    let types: Vec<Type> = x.iter().map(|v| e.f.ty(*v)).collect();
    let args: Vec<Value> = x.iter().chain(y).copied().collect();
    let args = e.list(&args);
    let i = e.f.make_inst(Inst::Call(Callee::Func(op.g), args), &types, e.span);
    e.out.push(i);
    e.f.insts[i].results().collect()
}

fn identity(e: &mut Emit, r: &Reduction, types: &[Type]) -> Option<Vec<Value>> {
    r.has_unit().then(|| types.iter().zip(r.op.laws.identity).map(|(t, x)| constant(e, *t, *x)).collect())
}

fn constant(e: &mut Emit, ty: Type, x: i64) -> Value {
    match ty {
        Type::F32 | Type::F64 => e.ins(Inst::Fconst(ty, x as u64)),
        _ => e.iconst(ty, x),
    }
}

fn types_of(f: &Function, vs: &[Value]) -> Vec<Type> {
    vs.iter().map(|v| f.ty(*v)).collect()
}

fn block_like(f: &mut Function, vs: &[Value]) -> (Block, Vec<Value>) {
    let b = f.add_block();
    let params = types_of(f, vs).into_iter().map(|t| f.add_param(b, t)).collect();
    (b, params)
}

struct Bounds {
    entry: Vec<Value>,
    rounds: Value,
    first: Block,
    rest: Block,
}

fn bounds(f: &mut Function, site: &Site, apart: i64) -> Bounds {
    let (h, pre, latch) = (site.shape.header, site.shape.pre, site.shape.latch);
    let span = f.blocks[latch].term_span;
    let entry = edge_args(f, pre, h).to_vec();
    let mut e = Emit::new(f, span);
    let whole = emit_trip(&mut e, &site.trip);
    let but_one = e.bini(BinOp::Add, whole, -1);
    let rounds = e.bini(BinOp::LShr, but_one, apart.trailing_zeros() as i64);
    let fewest = e.iconst(Type::I64, FEWEST_ROUNDS);
    let enough = e.cmp(Cc::Uge, rounds, fewest);
    e.append_to(pre);
    let first = f.add_block();
    let (rest, params) = block_like(f, &entry);
    let mut e = Emit::new(f, span);
    let (then, els, on) = (e.target(first, &[]), e.target(rest, &entry), e.target(h, &params));
    f.blocks[pre].term = Term::Br { cond: enough, then, els, hint: Hint::Likely };
    f.blocks[rest].term = Term::Jump(on);
    for b in [first, rest] {
        f.blocks[b].term_span = span;
    }
    Bounds { entry, rounds, first, rest }
}

fn copy(f: &mut Function, site: &Site) -> Cloner {
    let mut c = Cloner::default();
    c.region(f, &site.blocks);
    let blocks: Vec<Block> = site.blocks.iter().map(|b| c.block(*b)).collect();
    forget_local(f, &blocks, site.depth);
    if site.fails().some() {
        blocks.iter().for_each(|b| run_ahead(f, *b));
    }
    c
}

fn run_ahead(f: &mut Function, b: Block) {
    for i in f.blocks[b].insts.clone() {
        match &mut f.insts[i].op {
            Inst::Load(.., m) => *m = speculative(*m),
            op @ (Inst::Assume(_) | Inst::Valid(..)) => *op = Inst::Nop,
            _ => {}
        }
    }
}

fn first_call_gives_its_argument(f: &mut Function, site: &Site, c: &Cloner, which: usize) {
    let r = &site.reds[which];
    let (b, i, left) = r.calls[0];
    let at = f.blocks[b].insts.iter().position(|x| *x == i).unwrap();
    let (nb, args) = (c.block(b), args_of(f, i));
    let twin = f.blocks[nb].insts[at];
    let (x, y) = f.vals[args].split_at(r.op.n);
    let given: Vec<Value> = if left { y } else { x }.iter().map(|v| c.vals.get(*v)).collect();
    let map: Subst = f.insts[twin].results().zip(given).collect();
    f.insts[twin] = InstNode { op: Inst::Nop, first: Value::NONE, count: 0 };
    let blocks: Vec<Block> = site.blocks.iter().map(|b| c.block(*b)).collect();
    replace_uses(f, blocks, &map);
}

pub fn lanes(f: &mut Function, site: &Site, k: u32) -> Vec<Vec<Slot>> {
    let (h, latch) = (site.shape.header, site.shape.latch);
    let span = f.blocks[latch].term_span;
    let at = bounds(f, site, k as i64);
    let others = site.others(f);
    let types: Vec<Vec<Type>> = site.reds.iter().map(|r| r.at.iter().map(|p| f.ty(at.entry[*p])).collect()).collect();
    let slots: Vec<Vec<Slot>> = types.iter().map(|ts| ts.iter().map(|t| f.slots.push(SlotData { size: k * t.bytes(), align_log2: LANE_ALIGN, lent: false })).collect()).collect();
    let mut e = Emit::new(f, span);
    let known: Vec<Option<Vec<Value>>> = site.reds.iter().zip(&types).map(|(r, ts)| identity(&mut e, r, ts)).collect();
    e.append_to(at.first);
    let peel = known.iter().any(|x| x.is_none());
    let mut carried: Vec<Value> = others.iter().map(|p| at.entry[*p]).collect();
    let mut from = at.first;
    let turn = |f: &mut Function, peeled: bool, from: Block, carried: &[Value]| {
        let c = copy(f, site);
        let (ch, cl) = (c.block(h), c.block(latch));
        for w in (0..site.reds.len()).filter(|w| peeled && known[*w].is_none()) {
            first_call_gives_its_argument(f, site, &c, w);
        }
        let j = f.add_param(ch, Type::I64);
        let mut map = Subst::default();
        let mut e = Emit::new(f, span);
        for (w, r) in site.reds.iter().enumerate() {
            for (n, p) in r.at.iter().enumerate() {
                let old = e.f.blocks[ch].params[*p];
                let new = match (&known[w], peeled) {
                    (Some(id), true) => id[n],
                    (None, true) => constant(&mut e, types[w][n], 0),
                    _ => load(&mut e, slots[w][n], types[w][n], j, 0),
                };
                map.insert(old, new);
            }
        }
        let made = e.out;
        let blocks: Vec<Block> = site.blocks.iter().map(|b| c.block(*b)).collect();
        replace_uses(f, blocks, &map);
        f.blocks[ch].insts.splice(0..0, made);
        let next = edge_args(f, cl, ch).to_vec();
        let mut e = Emit::new(f, span);
        for (w, r) in site.reds.iter().enumerate() {
            for (n, p) in r.at.iter().enumerate() {
                store(&mut e, next[*p], slots[w][n], types[w][n], j, 0);
            }
        }
        let up = e.bini(BinOp::Add, j, 1);
        let end = e.iconst(Type::I64, k as i64);
        let more = e.cmp(Cc::Ult, up, end);
        e.append_to(cl);
        let stepped: Vec<Value> = others.iter().map(|p| next[*p]).collect();
        let (after, arrived) = block_like(f, &stepped);
        let full = |given: &[Value], j: Value| -> Vec<Value> {
            let mut all = at.entry.clone();
            others.iter().zip(given).for_each(|(p, v)| all[*p] = *v);
            all.push(j);
            all
        };
        let mut e = Emit::new(f, span);
        let zero = e.iconst(Type::I64, 0);
        let into = full(carried, zero);
        let again = full(&stepped, up);
        let (into, again, out) = (e.target(ch, &into), e.target(ch, &again), e.target(after, &stepped));
        e.append_to(from);
        f.blocks[from].term = Term::Jump(into);
        f.blocks[cl].term = Term::Br { cond: more, then: again, els: out, hint: Hint::Likely };
        let dead: Vec<bool> = (0..=at.entry.len()).map(|p| site.reds.iter().any(|r| r.at.contains(&p))).collect();
        remove_params(f, ch, &[from, cl], &dead);
        for b in [from, after] {
            f.blocks[b].term_span = span;
        }
        (after, arrived)
    };
    if peel {
        (from, carried) = turn(f, true, from, &carried);
    } else {
        fill(f, from, &slots, &types, &known, k, span);
    }
    let mut start = carried.clone();
    let mut e = Emit::new(f, span);
    start.push(e.iconst(Type::I64, peel as i64));
    e.append_to(from);
    let (outer, params) = block_like(f, &start);
    let into = f.vals.extend(start);
    f.blocks[from].term = Term::Jump(Target { block: outer, args: into });
    let (t, others_now) = params.split_last().unwrap();
    let (end, stepped) = turn(f, false, outer, others_now);
    let mut e = Emit::new(f, span);
    let up = e.bini(BinOp::Add, *t, 1);
    let more = e.cmp(Cc::Ult, up, at.rounds);
    e.append_to(end);
    let (done, arrived) = block_like(f, &stepped);
    let mut again = stepped.clone();
    again.push(up);
    let mut e = Emit::new(f, span);
    let (then, els) = (e.target(outer, &again), e.target(done, &stepped));
    f.blocks[end].term = Term::Br { cond: more, then, els, hint: Hint::Likely };
    let mut full = at.entry.clone();
    others.iter().zip(&arrived).for_each(|(p, v)| full[*p] = *v);
    let mut last = done;
    for (w, r) in site.reds.iter().enumerate() {
        let begin: Vec<Value> = r.at.iter().map(|p| at.entry[*p]).collect();
        let whole;
        (last, whole) = gather(f, last, &r.op, &slots[w], &types[w], k, &begin, span);
        r.at.iter().zip(whole).for_each(|(p, v)| full[*p] = v);
    }
    leave(f, last, at.rest, &full, span);
    slots
}

fn leave(f: &mut Function, from: Block, rest: Block, args: &[Value], span: Span) {
    let args = f.vals.extend(args.iter().copied());
    f.blocks[from].term = Term::Jump(Target { block: rest, args });
    f.blocks[from].term_span = span;
}

fn place(e: &mut Emit, s: Slot, ty: Type, index: Value, ahead: u32) -> (Value, i32) {
    let base = e.ins(Inst::SlotAddr(s, 0));
    (e.ins(Inst::Addr { base, index, scale: ty.bytes(), disp: 0 }), (ahead * ty.bytes()) as i32)
}
fn load(e: &mut Emit, s: Slot, ty: Type, index: Value, ahead: u32) -> Value {
    let (p, off) = place(e, s, ty, index, ahead);
    e.ins(Inst::Load(ty, p, off, Mem::natural(ty)))
}
fn store(e: &mut Emit, v: Value, s: Slot, ty: Type, index: Value, ahead: u32) {
    let (p, off) = place(e, s, ty, index, ahead);
    let i = e.f.make_inst(Inst::Store(v, p, off, Mem::natural(ty)), &[], e.span);
    e.out.push(i);
}

fn fill(f: &mut Function, b: Block, slots: &[Vec<Slot>], types: &[Vec<Type>], known: &[Option<Vec<Value>>], k: u32, span: Span) {
    let mut e = Emit::new(f, span);
    for ((slots, types), known) in slots.iter().zip(types).zip(known) {
        for ((s, t), v) in slots.iter().zip(types).zip(known.as_ref().expect("a reduction without identity is peeled")) {
            let wide = t.vec(FILLED_AT_ONCE.min(k * t.bytes()) / t.bytes());
            let all = e.ins(Inst::Splat(wide, *v));
            let base = e.ins(Inst::SlotAddr(*s, 0));
            for at in (0..k * t.bytes()).step_by(wide.bytes() as usize) {
                let i = e.f.make_inst(Inst::Store(all, base, at as i32, Mem::natural(*t)), &[], span);
                e.out.push(i);
            }
        }
    }
    e.append_to(b);
}

#[allow(clippy::too_many_arguments)]
fn gather(f: &mut Function, mut from: Block, op: &Op, slots: &[Slot], types: &[Type], k: u32, begin: &[Value], span: Span) -> (Block, Vec<Value>) {
    let mut width = k;
    while width > LEFT_LANES {
        width /= 2;
        let (b, after) = (f.add_block(), f.add_block());
        let j = f.add_param(b, Type::I64);
        let mut e = Emit::new(f, span);
        let zero = e.iconst(Type::I64, 0);
        let into = e.target(b, &[zero]);
        e.append_to(from);
        f.blocks[from].term = Term::Jump(into);
        let mut e = Emit::new(f, span);
        let side = |e: &mut Emit, ahead: u32| -> Vec<Value> { slots.iter().zip(types).map(|(s, t)| load(e, *s, *t, j, ahead)).collect() };
        let (x, y) = (side(&mut e, 0), side(&mut e, width));
        let r = call(&mut e, op, &x, &y);
        slots.iter().zip(types).zip(r).for_each(|((s, t), v)| store(&mut e, v, *s, *t, j, 0));
        let up = e.bini(BinOp::Add, j, 1);
        let end = e.iconst(Type::I64, width as i64);
        let more = e.cmp(Cc::Ult, up, end);
        let (again, out) = (e.target(b, &[up]), e.target(after, &[]));
        e.append_to(b);
        f.blocks[b].term = Term::Br { cond: more, then: again, els: out, hint: Hint::None };
        for b in [from, b] {
            f.blocks[b].term_span = span;
        }
        from = after;
    }
    let mut e = Emit::new(f, span);
    let zero = e.iconst(Type::I64, 0);
    let mut left: Vec<Vec<Value>> = (0..width).map(|a| slots.iter().zip(types).map(|(s, t)| load(&mut e, *s, *t, zero, a)).collect()).collect();
    while left.len() > 1 {
        left = left.chunks(2).map(|p| call(&mut e, op, &p[0], &p[1])).collect();
    }
    let whole = call(&mut e, op, begin, &left[0]);
    e.append_to(from);
    (from, whole)
}

pub fn steps(f: &Function, n: &Nest, site: &Site) -> Option<Vec<Poly>> {
    let mut s = Scev::new(f, n);
    s.focus(site.l);
    let step = |p: &usize| {
        let v = f.blocks[site.shape.header].params[*p];
        if f.ty(v).is_float() || f.ty(v).is_vector() {
            return None;
        }
        let whole = s.poly(v);
        let (rest, step) = whole.split_iter(site.l)?;
        (n.invariant(site.l, &rest) && n.invariant(site.l, &step)).then_some(step)
    };
    site.others(f).iter().map(step).collect()
}

fn ahead(e: &mut Emit, v: Value, step: Value, turns: Value) -> Value {
    let by = e.bin(BinOp::Mul, step, turns);
    let ty = e.f.ty(v);
    if ty.is_ptr() {
        return e.ins(Inst::Addr { base: v, index: by, scale: 1, disp: 0 });
    }
    let by = e.cast(CastOp::Trunc, ty, by);
    e.bin(BinOp::Add, v, by)
}

pub fn chains(f: &mut Function, site: &Site, steps: &[Poly]) {
    let (h, latch) = (site.shape.header, site.shape.latch);
    let span = f.blocks[latch].term_span;
    let at = bounds(f, site, CHAINS);
    let others = site.others(f);
    let mut e = Emit::new(f, span);
    let steps: Vec<Value> = steps.iter().map(|p| emit_poly(&mut e, p)).collect();
    let mut now: Vec<Vec<Value>> = vec![at.entry.clone()];
    let mut peel = false;
    for c in 1..CHAINS {
        let turns = e.bini(BinOp::Mul, at.rounds, c);
        let mut mine = at.entry.clone();
        for (p, s) in others.iter().zip(&steps) {
            mine[*p] = ahead(&mut e, at.entry[*p], *s, turns);
        }
        for r in &site.reds {
            let types: Vec<Type> = r.at.iter().map(|p| e.f.ty(at.entry[*p])).collect();
            let first = identity(&mut e, r, &types);
            peel |= first.is_none();
            let first = first.unwrap_or_else(|| types.iter().map(|t| constant(&mut e, *t, 0)).collect());
            r.at.iter().zip(first).for_each(|(p, v)| mine[*p] = v);
        }
        now.push(mine);
    }
    e.append_to(at.first);
    let turn = |f: &mut Function, peeled: bool, mut from: Block, now: &[Vec<Value>]| -> (Block, Vec<Vec<Value>>) {
        let mut next = vec![];
        for (k, args) in now.iter().enumerate() {
            let c = copy(f, site);
            for w in (0..site.reds.len()).filter(|w| peeled && k > 0 && !site.reds[*w].has_unit()) {
                first_call_gives_its_argument(f, site, &c, w);
            }
            let (ch, cl) = (c.block(h), c.block(latch));
            next.push(edge_args(f, cl, ch).to_vec());
            leave(f, from, ch, args, span);
            from = f.add_block();
            leave(f, cl, from, &[], span);
        }
        (from, next)
    };
    let mut from = at.first;
    if peel {
        (from, now) = turn(f, true, from, &now);
    }
    let mut start: Vec<Value> = now.concat();
    let mut e = Emit::new(f, span);
    start.push(e.iconst(Type::I64, peel as i64));
    e.append_to(from);
    let (outer, params) = block_like(f, &start);
    leave(f, from, outer, &start, span);
    let (t, inside) = params.split_last().unwrap();
    let inside: Vec<Vec<Value>> = inside.chunks(at.entry.len().max(1)).map(|c| c.to_vec()).collect();
    let (end, next) = turn(f, false, outer, &inside);
    let mut e = Emit::new(f, span);
    let up = e.bini(BinOp::Add, *t, 1);
    let more = e.cmp(Cc::Ult, up, at.rounds);
    e.append_to(end);
    let done = f.add_block();
    let mut again = next.concat();
    again.push(up);
    let mut e = Emit::new(f, span);
    let (then, els) = (e.target(outer, &again), e.target(done, &[]));
    f.blocks[end].term = Term::Br { cond: more, then, els, hint: Hint::Likely };
    f.blocks[end].term_span = span;
    let mut full = next[CHAINS as usize - 1].clone();
    let mut e = Emit::new(f, span);
    for r in &site.reds {
        let of = |c: &Vec<Value>| -> Vec<Value> { r.at.iter().map(|p| c[*p]).collect() };
        let mut whole = of(&next[0]);
        for c in &next[1..] {
            whole = call(&mut e, &r.op, &whole, &of(c));
        }
        r.at.iter().zip(whole).for_each(|(p, v)| full[*p] = v);
    }
    e.append_to(done);
    leave(f, done, at.rest, &full, span);
}
