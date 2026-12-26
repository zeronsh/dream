use super::cost;
use crate::loops::alias::*;
use crate::loops::edit::*;
use crate::loops::poly::{FacKind, Poly};
use crate::loops::scev::*;
use dream_base::FxHashMap;
use dream_cpu::Cpu;
use dream_ir::cfg::LoopId;
use dream_ir::*;
use std::cmp::Ordering;

const MAX_SIZE: usize = 128;
const MOST_REGIONS: usize = 40;
const FEWEST_BLOCKS: u64 = 2;

macro_rules! no {
    ($($t:tt)*) => {{
        if std::env::var_os("DREAM_VEC_DEBUG").is_some() { eprintln!("not appended by blocks: {}", format!($($t)*)); }
        return None;
    }};
}

#[derive(Clone, Copy, PartialEq)]
struct Region {
    from: Poly,
    size: i64,
}

struct Column {
    base: Poly,
    value: Value,
    mem: Mem,
}

enum Grows {
    When(Value),
    By(Value),
}

pub(super) struct Append {
    shape: LoopShape,
    trip: Trip,
    steps: Vec<Option<i64>>,
    at: usize,
    grows: Grows,
    columns: Vec<Column>,
    loads: FxHashMap<Value, (Poly, Mem)>,
    linear: FxHashMap<Value, (Poly, i64)>,
    limits: Vec<Value>,
    apart: Vec<(Region, Region)>,
    resumed: Option<(usize, Cc, Value)>,
    lanes: u32,
}

struct Survey<'a, 'b> {
    s: &'b mut Scev<'a>,
    l: LoopId,
    loads: FxHashMap<Value, (Poly, Mem)>,
    linear: FxHashMap<Value, (Poly, i64)>,
    sound: FxHashMap<Value, bool>,
    widest: u32,
    narrowest: u32,
}

fn has_lanes(op: &Inst, ty: Type) -> bool {
    let word = ty.bytes() >= 4;
    match op {
        Inst::Bin(o, ..) if ty == Type::B1 => matches!(o, BinOp::And | BinOp::Or | BinOp::Xor),
        Inst::Bin(o, ..) => match o {
            BinOp::FAdd | BinOp::FSub | BinOp::FMul | BinOp::FDiv | BinOp::FMin | BinOp::FMax => true,
            BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or | BinOp::Xor => true,
            BinOp::SMin | BinOp::SMax | BinOp::UMin | BinOp::UMax => word,
            BinOp::Mul => ty == Type::I32,
            _ => false,
        },
        Inst::Un(o, _) => matches!(o, UnOp::FNeg | UnOp::FAbs | UnOp::FSqrt | UnOp::Not),
        Inst::Cmp(..) | Inst::Fcmp(..) | Inst::Select(..) => true,
        _ => false,
    }
}

impl Survey<'_, '_> {
    fn lanes(&mut self, v: Value, depth: u32) -> bool {
        if let Some(known) = self.sound.get(&v) {
            return *known;
        }
        let fine = self.find_lanes(v, depth);
        self.sound.insert(v, fine);
        fine
    }
    fn find_lanes(&mut self, v: Value, depth: u32) -> bool {
        let f = self.s.f;
        let ty = f.ty(v);
        if ty.is_vector() || ty.is_ptr() || depth == 0 {
            return false;
        }
        if ty != Type::B1 {
            self.widest = self.widest.max(ty.bytes());
            self.narrowest = self.narrowest.min(ty.bytes());
        }
        if !self.s.n.defined_in(self.l, v) {
            return ty != Type::B1;
        }
        if self.loads.contains_key(&v) {
            return true;
        }
        if matches!(ty, Type::I32 | Type::I64) {
            let p = self.s.poly(v);
            let linear = p.split_iter(self.l).filter(|(r, _)| self.s.n.invariant(self.l, r));
            if let Some((base, step)) = linear.and_then(|(r, d)| Some((r, d.as_const()?))) {
                self.linear.insert(v, (base, step));
                return true;
            }
        }
        let Some(op) = f.def_inst(v) else { return false };
        let mut all = has_lanes(&op, ty);
        let mut parts = vec![];
        f.operands(&op, |x| parts.push(x));
        for x in parts {
            all = all && self.lanes(x, depth - 1);
        }
        all
    }
}

pub(super) fn survey(s: &mut Scev, alias: &Alias, l: LoopId, cpu: &Cpu) -> Option<Append> {
    let (f, n) = (s.f, s.n);
    if f.attrs.narrow || !cost::has_masks(cpu) || cpu.arch != dream_cpu::Arch::X64 {
        return None;
    }
    let shape = n.shape[l].clone()?;
    let h = shape.header;
    if shape.latch != h || n.cold.contains(h.0 as usize) || f.blocks[h].insts.len() > MAX_SIZE {
        return None;
    }
    if !f.blocks[h].insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Store(..))) {
        return None;
    }
    let params = &f.blocks[h].params;
    let steps: Vec<Option<i64>> = params
        .iter()
        .map(|p| s.poly(*p).split_iter(l).filter(|(r, _)| (f.ty(*p).is_ptr() || f.ty(*p).is_int()) && n.invariant(l, r)).and_then(|x| x.1.as_const()))
        .collect();
    let mut other = (0..params.len()).filter(|k| steps[*k].is_none());
    let (Some(at), None) = (other.next(), other.next()) else { return None };
    let count = params[at];
    let next = edge_args(f, h, h)[at];
    let Some(Inst::Bin(BinOp::Add, x, y)) = f.def_inst(next).filter(|_| f.ty(count) == Type::I64) else { return None };
    let by = if x == count { y } else { x };
    if x != count && y != count {
        return None;
    }
    let Some(Inst::Cast(CastOp::Zext, _, by)) = f.def_inst(by) else { return None };
    let start = edge_args(f, shape.pre, h)[at];
    s.focus(l);
    let Some(trip) = s.exit_trip(l, h) else { no!("{h} is not countable") };
    let mut limits = vec![];
    let mut reads: Vec<(usize, Poly, Loc, i64)> = vec![];
    let mut writes: Vec<(usize, Poly, Loc, i64)> = vec![];
    let mut columns = vec![];
    let mut loads = FxHashMap::default();
    for (k, &i) in f.blocks[h].insts.iter().enumerate() {
        let op = f.insts[i].op;
        let (mem, stored) = match op {
            Inst::Load(_, _, _, m) => (m, None),
            Inst::Store(v, _, _, m) => (m, Some(v)),
            Inst::Check(c, _) => match f.def_inst(c) {
                Some(Inst::Cmp(Cc::Ult, a, b)) if a == count && !n.defined_in(l, b) => {
                    if !limits.contains(&b) {
                        limits.push(b);
                    }
                    continue;
                }
                _ => no!("{op:?}"),
            },
            Inst::Assume(_) | Inst::Valid(..) | Inst::Nop => continue,
            _ if !op.has_effect() && !op.reads_mem() && !op.may_trap() => continue,
            _ => no!("{op:?}"),
        };
        let ty = stored.map_or_else(|| f.ty(f.insts[i].first), |v| f.ty(v));
        if mem.has(Mem::VOLATILE | Mem::NONTEMPORAL | Mem::AHEAD) || ty.is_vector() || ty.is_ptr() || ty == Type::B1 {
            no!("{op:?}");
        }
        let Effect::Access([Some(a), None]) = effect_of(f, &op) else { no!("{op:?}") };
        let loc = alias.loc(s, &a);
        let size = ty.bytes() as i64;
        if let Some(value) = stored {
            let moves = Poly::atom(FacKind::Val(count)).scale(size);
            let Some(base) = loc.addr.sub(&moves).filter(|b| n.invariant(l, b)) else { no!("the address of {i}") };
            if size < 4 {
                no!("{i} stores {size} bytes");
            }
            columns.push(Column { base, value, mem });
            let first = base.add(&s.poly(start).scale(size))?;
            writes.push((k, first, loc, size));
        } else {
            let Some((base, step)) = loc.addr.split_iter(l) else { no!("the address of {i}") };
            if step.as_const() != Some(size) || !n.invariant(l, &base) {
                no!("the steps of {i}");
            }
            loads.insert(f.insts[i].first, (base, mem));
            reads.push((k, base, loc, size));
        }
    }
    let mut apart: Vec<(Region, Region)> = vec![];
    let mut keep_apart = |a: Region, b: Region| {
        if !apart.contains(&(a, b)) && !apart.contains(&(b, a)) {
            apart.push((a, b));
        }
    };
    for (j, (k, to, loc, size)) in writes.iter().enumerate() {
        let own = Region { from: *to, size: *size };
        for (i, from, other, bytes) in &reads {
            if alias.never_writes(f, loc, other) {
                continue;
            }
            let behind = from.sub(to).and_then(|d| d.as_const()).is_some_and(|d| bytes == size && d >= 0 && (i < k || d >= *size));
            if !behind {
                keep_apart(own, Region { from: *from, size: *bytes });
            }
        }
        for (_, to, other, bytes) in &writes[..j] {
            if !alias.never_overlap(f, loc, other) {
                keep_apart(own, Region { from: *to, size: *bytes });
            }
        }
    }
    if apart.len() > MOST_REGIONS || apart.iter().any(|(a, b)| a.from.sub(&b.from).and_then(|d| d.as_const()).is_some()) {
        no!("{} places may overlap", apart.len());
    }
    let mut look = Survey { s, l, loads, linear: FxHashMap::default(), sound: FxHashMap::default(), widest: 4, narrowest: 8 };
    let grows = if f.ty(by) == Type::B1 {
        Grows::When(by)
    } else if look.loads.contains_key(&by) {
        Grows::By(by)
    } else {
        no!("{count} grows by {by}")
    };
    for v in columns.iter().map(|c| c.value).chain([by]) {
        if !look.lanes(v, 16) {
            no!("{v} has no vector form");
        }
    }
    let Survey { s, loads, linear, widest, narrowest, .. } = look;
    let whole = cost::widths_of(cpu).max()?;
    let lanes = whole / widest;
    if lanes < 8 || lanes * narrowest < 16 || trip.known.is_some_and(|k| k <= FEWEST_BLOCKS * lanes as u64) {
        return None;
    }
    let resumed = s.resumption(l);
    Some(Append { shape, trip, steps, at, grows, columns, loads, linear, limits, apart, resumed, lanes })
}

struct Maker<'a, 'b> {
    e: Emit<'a>,
    t: &'b Append,
    before: Vec<InstId>,
    bases: Vec<(Poly, Value)>,
    done: FxHashMap<Value, Value>,
    turn: Value,
}

impl Maker<'_, '_> {
    fn ahead<T>(&mut self, g: impl FnOnce(&mut Emit) -> T) -> T {
        let own = std::mem::replace(&mut self.e.out, std::mem::take(&mut self.before));
        let r = g(&mut self.e);
        self.before = std::mem::replace(&mut self.e.out, own);
        r
    }
    fn place(&mut self, base: Poly, index: Value, scale: u32) -> Value {
        let known = self.bases.iter().find(|b| b.0 == base).map(|b| b.1);
        let from = known.unwrap_or_else(|| {
            let v = self.ahead(|e| emit_ptr(e, &base));
            self.bases.push((base, v));
            v
        });
        self.e.ins(Inst::Addr { base: from, index, scale, disp: 0 })
    }
    fn splat(&mut self, ty: Type, x: i64) -> Value {
        let bytes = x.to_le_bytes()[..ty.bytes() as usize].repeat(self.t.lanes as usize);
        let wide = ty.vec(self.t.lanes);
        self.ahead(|e| e.vconst(wide, bytes))
    }
    fn value(&mut self, v: Value) -> Value {
        if let Some(x) = self.done.get(&v) {
            return *x;
        }
        let ty = self.e.f.ty(v);
        let wide = ty.vec(self.t.lanes);
        let x = if let Some((base, mem)) = self.t.loads.get(&v).copied() {
            let p = self.place(base, self.turn, ty.bytes());
            self.e.ins(Inst::Load(wide, p, 0, mem))
        } else if let Some((base, step)) = self.t.linear.get(&v).copied() {
            let first = self.ahead(|e| emit_int(e, &base));
            let by = self.e.bini(BinOp::Mul, self.turn, step);
            let now = self.e.bin(BinOp::Add, first, by);
            let now = self.e.cast(CastOp::Trunc, ty, now);
            let all = self.e.ins(Inst::Splat(wide, now));
            let each = (0..self.t.lanes as i64).flat_map(|k| (k.wrapping_mul(step)).to_le_bytes()[..ty.bytes() as usize].to_vec()).collect();
            let each = self.ahead(|e| e.vconst(wide, each));
            self.e.ins(Inst::Bin(BinOp::Add, all, each))
        } else {
            match self.e.f.def_inst(v).filter(|_| self.inside(v)) {
                None => self.ahead(|e| e.ins(Inst::Splat(wide, v))),
                Some(op) => {
                    let mut parts = vec![];
                    self.e.f.operands(&op, |x| parts.push(x));
                    let truths = parts.iter().rev().take(2).all(|x| self.e.f.ty(*x) == Type::B1);
                    let mut p: Vec<Value> = parts.into_iter().map(|x| self.value(x)).collect();
                    if let (true, [.., like, last]) = (truths, &mut p[..]) {
                        *last = self.fitted(*last, *like);
                    }
                    if let Inst::Select(..) = op {
                        p[0] = self.fitted(p[0], p[1]);
                    }
                    self.e.ins(match op {
                        Inst::Bin(o, ..) => Inst::Bin(o, p[0], p[1]),
                        Inst::Un(o, _) => Inst::Un(o, p[0]),
                        Inst::Cmp(c, ..) => Inst::Cmp(c, p[0], p[1]),
                        Inst::Fcmp(c, ..) => Inst::Fcmp(c, p[0], p[1]),
                        Inst::Select(..) => Inst::Select(p[0], p[1], p[2]),
                        _ => unreachable!(),
                    })
                }
            }
        };
        self.done.insert(v, x);
        x
    }
    fn fitted(&mut self, truth: Value, like: Value) -> Value {
        let (from, to) = (self.e.f.ty(truth), self.e.f.ty(like).mask());
        match from.scalar_bytes().cmp(&to.scalar_bytes()) {
            Ordering::Less => self.e.ins(Inst::Cast(CastOp::Sext, to, truth)),
            Ordering::Equal => truth,
            Ordering::Greater => self.e.ins(Inst::Cast(CastOp::Trunc, to, truth)),
        }
    }
    fn inside(&self, v: Value) -> bool {
        let f = &self.e.f;
        matches!(f.values[v].def, Def::Inst(i, _) if f.blocks[self.t.shape.header].insts.contains(&i))
    }
}

pub(super) struct Appended {
    pub header: Block,
    pub vector: Block,
}

pub(super) fn build(f: &mut Function, t: &Append) -> Appended {
    let h = t.shape.header;
    let span = f.blocks[h].term_span;
    let lanes = t.lanes as i64;
    let entry = edge_args(f, t.shape.pre, h).to_vec();
    let tys: Vec<Type> = f.blocks[h].params.iter().map(|p| f.ty(*p)).collect();
    let [guard, body, fill, leave, rest] = [0; 5].map(|_| f.add_block());
    for b in [guard, body, fill, leave, rest] {
        f.blocks[b].term_span = span;
    }
    let params: Vec<Value> = tys.iter().map(|t| f.add_param(rest, *t)).collect();
    let [turn, count, left, kept] = [body, body, leave, leave].map(|b| f.add_param(b, Type::I64));

    let mut e = Emit::new(f, span);
    let into = e.target(h, &params);
    let trip = emit_trip(&mut e, &t.trip);
    let few = e.iconst(Type::I64, FEWEST_BLOCKS as i64 * lanes);
    let mut enough = e.cmp(Cc::Ugt, trip, few);
    let start = entry[t.at];
    for limit in &t.limits {
        let least = e.iconst(Type::I64, lanes);
        let wide = e.cmp(Cc::Uge, *limit, least);
        enough = e.and(enough, wide);
    }
    let (go, skip) = (e.target(guard, &[]), e.target(rest, &entry));
    e.append_to(t.shape.pre);
    f.blocks[rest].term = Term::Jump(into);
    f.blocks[t.shape.pre].term = Term::Br { cond: enough, then: go, els: skip, hint: Hint::None };

    let mut e = Emit::new(f, span);
    let zero = e.iconst(Type::I64, 0);
    let last = e.bini(BinOp::Add, trip, -lanes);
    let rooms: Vec<Value> = t.limits.iter().map(|l| e.bini(BinOp::Add, *l, -lanes)).collect();
    let mut fine = e.iconst(Type::B1, 1);
    for room in &rooms {
        let fits = e.cmp(Cc::Ule, start, *room);
        fine = e.and(fine, fits);
    }
    let mut ends: Vec<(Region, (Value, Value))> = vec![];
    for r in t.apart.iter().flat_map(|(a, b)| [a, b]) {
        if !ends.iter().any(|x| x.0 == *r) {
            let low = emit_int(&mut e, &r.from);
            let bytes = e.bini(BinOp::Mul, trip, r.size);
            let high = e.bin(BinOp::Add, low, bytes);
            ends.push((*r, (low, high)));
        }
    }
    let of = |r: &Region| ends.iter().find(|x| x.0 == *r).unwrap().1;
    for (a, b) in &t.apart {
        let ok = emit_apart(&mut e, of(a), of(b));
        fine = e.and(fine, ok);
    }
    e.append_to(guard);

    let e = Emit::new(f, span);
    let mut m = Maker { e, t, before: vec![], bases: vec![], done: FxHashMap::default(), turn };
    let mut first = None;
    let alive = match t.grows {
        Grows::When(c) => m.value(c),
        Grows::By(v) => {
            let x = m.value(v);
            let ty = m.e.f.ty(v);
            let (none, one) = (m.splat(ty, 0), m.splat(ty, 1));
            let more = m.e.ins(Inst::Cmp(Cc::Ugt, x, one));
            let set = m.e.ins(Inst::Un(UnOp::MoveMask, more));
            let zero = m.e.iconst(m.e.f.ty(set), 0);
            let odd = m.e.cmp(Cc::Ne, set, zero);
            first = Some((std::mem::take(&mut m.e.out), odd));
            m.e.ins(Inst::Cmp(Cc::Ne, x, none))
        }
    };
    let values: Vec<Value> = t.columns.iter().map(|c| m.value(c.value)).collect();
    let set = m.e.ins(Inst::Un(UnOp::MoveMask, alive));
    let many = m.e.ins(Inst::Un(UnOp::Popcnt, set));
    let many = m.e.cast(CastOp::Zext, Type::I64, many);
    let word = if t.lanes >= 16 { Type::I32 } else { Type::I64 };
    let order: Vec<u8> = (0..lanes).flat_map(|k| k.to_le_bytes()[..word.bytes() as usize].to_vec()).collect();
    let order = m.ahead(|e| e.vconst(word.vec(t.lanes), order));
    let part = m.e.cast(CastOp::Trunc, word, many);
    let part = m.e.ins(Inst::Splat(word.vec(t.lanes), part));
    let filled = m.e.ins(Inst::Cmp(Cc::Ult, order, part));
    let mut pack = |x: &Value| {
        let alive = m.fitted(alive, *x);
        m.e.ins(Inst::Digest(DigestOp::PackLanes, *x, alive))
    };
    let packed: Vec<Value> = values.iter().map(&mut pack).collect();
    for (c, x) in t.columns.iter().zip(packed) {
        let size = m.e.f.ty(c.value).bytes();
        let p = m.place(c.base, count, size);
        let mem = Mem { flags: c.mem.flags & !Mem::HEADER, ..c.mem };
        let filled = m.fitted(filled, x);
        let i = m.e.f.make_inst(Inst::MaskStore(x, filled, p, 0, mem), &[], span);
        m.e.out.push(i);
    }
    let Maker { mut e, before, .. } = m;
    let next = e.bini(BinOp::Add, turn, lanes);
    let end = e.bin(BinOp::Add, count, many);
    let mut more = e.cmp(Cc::Ult, next, last);
    for room in &rooms {
        let fits = e.cmp(Cc::Ule, end, *room);
        more = e.and(more, fits);
    }
    let (again, out) = (e.target(body, &[next, end]), e.target(leave, &[next, end]));
    let (enter, stay) = (e.target(body, &[zero, start]), e.target(rest, &entry));
    let (on, off) = (e.target(fill, &[]), e.target(leave, &[turn, count]));
    e.append_to(fill);
    f.blocks[fill].term = Term::Br { cond: more, then: again, els: out, hint: Hint::None };
    f.blocks[guard].insts.extend(before);
    f.blocks[guard].term = Term::Br { cond: fine, then: enter, els: stay, hint: Hint::None };
    match first {
        Some((insts, odd)) => {
            f.blocks[body].insts = insts;
            f.blocks[body].term = Term::Br { cond: odd, then: off, els: on, hint: Hint::Unlikely };
        }
        None => f.blocks[body].term = Term::Jump(on),
    }

    let mut e = Emit::new(f, span);
    let resumed: Vec<Value> = entry
        .iter()
        .zip(&t.steps)
        .zip(&tys)
        .map(|((v, d), ty)| {
            let Some(d) = d else { return kept };
            let by = e.bini(BinOp::Mul, left, *d);
            if ty.is_ptr() {
                return e.ins(Inst::Addr { base: *v, index: by, scale: 1, disp: 0 });
            }
            let by = e.cast(CastOp::Trunc, *ty, by);
            e.bin(BinOp::Add, *v, by)
        })
        .collect();
    let to = e.target(rest, &resumed);
    e.append_to(leave);
    f.blocks[leave].term = Term::Jump(to);
    assume_resumed(f, rest, t.resumed, span);
    Appended { header: h, vector: body }
}
