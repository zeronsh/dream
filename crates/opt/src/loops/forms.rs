use super::alias::*;
use super::edit::*;
use super::known::Known;
use super::poly::{FacKind, Poly};
use super::scev::*;
use dream_ir::cfg::LoopId;
use dream_ir::*;

const ROUNDS: usize = 3;

enum Count {
    Trip(Trip),
    Ones(Value, bool),
}

enum Out {
    Same(Value),
    Last(Type, Poly, Poly),
    Sum { ty: Type, start: Value, first: Poly, step: Poly, whole: bool },
}

enum Bulk {
    Set { to: Poly, byte: Value, ty: Type },
    Copy { to: Poly, from: Poly, disjoint: bool },
}

struct Form {
    l: LoopId,
    exit: Block,
    count: Count,
    outs: Vec<Out>,
    bulk: Option<(Bulk, u32, bool, u8)>,
}

pub fn run(f: &mut Function, k: &mut Known, m: &Module) -> bool {
    let mut changed = false;
    for _ in 0..ROUNDS {
        changed |= super::canon::simplify(f, k);
        let n = k.nest(f);
        let mut forms = vec![];
        {
            let mut alias = Alias::new(f, &n, m);
            let mut s = Scev::new(f, &n);
            for l in n.loops.loops.ids() {
                if n.shape[l].as_ref().is_some_and(|x| x.innermost) {
                    s.focus(l);
                    alias.depth = n.loops.loops[l].depth;
                    forms.extend(recognize(&mut s, &alias, l));
                }
            }
        }
        if forms.is_empty() {
            break;
        }
        for x in &forms {
            replace(f, &n, x);
        }
        k.blocks();
        super::canon::run(f, k);
        changed = true;
    }
    changed
}

fn ones_left(s: &mut Scev, l: LoopId, shape: &LoopShape) -> Option<Count> {
    let f = s.f;
    let Term::Br { cond, then, .. } = f.blocks[shape.latch].term else { return None };
    let Some(Inst::Cmp(cc, next, zero)) = f.def_inst(cond) else { return None };
    if f.as_iconst(zero) != Some(0) || !f.ty(next).is_int() || cc != if then.block == shape.header { Cc::Ne } else { Cc::Eq } {
        return None;
    }
    let Some(Inst::Bin(BinOp::And, a, b)) = f.def_inst(next) else { return None };
    let k = edge_args(f, shape.latch, shape.header).iter().position(|v| *v == next)?;
    let p = f.blocks[shape.header].params[k];
    let less = if a == p { b } else { a };
    let lowered = matches!(f.def_inst(less), Some(Inst::Bin(BinOp::Add, x, c)) if x == p && f.as_iconst(c) == Some(-1)) || matches!(f.def_inst(less), Some(Inst::Bin(BinOp::Sub, x, c)) if x == p && f.as_iconst(c) == Some(1));
    if !lowered || a != p && b != p || f.ty(p).scalar_bits() < 32 {
        return None;
    }
    let start = edge_args(f, shape.pre, shape.header)[k];
    let (x, zero) = (s.ext(start, false), Poly::konst(0));
    let sure = s.prove(l, Cc::Ne, &x, &zero);
    Some(Count::Ones(start, sure))
}

fn output(s: &mut Scev, l: LoopId, shape: &LoopShape, v: Value) -> Option<Out> {
    let f = s.f;
    if !s.n.defined_in(l, v) {
        return Some(Out::Same(v));
    }
    let ty = f.ty(v);
    if !ty.is_int() && !ty.is_ptr() || ty.is_vector() || ty == Type::B1 {
        return None;
    }
    let p = s.poly(v);
    if let Some((a, d)) = p.split_iter(l)
        && s.n.invariant(l, &a)
        && s.n.invariant(l, &d)
    {
        return Some(Out::Last(ty, a, d));
    }
    if !ty.is_int() {
        return None;
    }
    let next = edge_args(f, shape.latch, shape.header).to_vec();
    let params = &f.blocks[shape.header].params;
    let k = params.iter().position(|x| *x == v).or_else(|| next.iter().position(|x| *x == v))?;
    let step = s.poly(next[k]).sub(&Poly::atom(FacKind::Val(params[k])))?;
    let (first, step) = step.split_iter(l)?;
    if !s.n.invariant(l, &first) || !s.n.invariant(l, &step) {
        return None;
    }
    let start = edge_args(f, shape.pre, shape.header)[k];
    Some(Out::Sum { ty, start, first, step, whole: v == next[k] })
}

fn repeated_byte(f: &Function, v: Value) -> Option<Option<u8>> {
    let ty = f.ty(v);
    let same = |b: &[u8]| b.iter().all(|x| *x == b[0]).then_some(b[0]);
    let n = ty.bytes() as usize;
    match f.def_inst(v) {
        Some(Inst::Iconst(_, c)) if ty == Type::B1 => Some(Some(c as u8 & 1)),
        Some(Inst::Iconst(_, c)) => same(&c.to_le_bytes()[..n]).map(Some),
        Some(Inst::Fconst(_, c)) => same(&c.to_le_bytes()[..n]).map(Some),
        _ => (ty == Type::I8).then_some(None),
    }
}

fn bulk(s: &mut Scev, alias: &Alias, l: LoopId, store: InstId) -> Option<(Bulk, u32, bool, u8)> {
    let f = s.f;
    let op = f.insts[store].op;
    let Inst::Store(v, _, _, mem) = op else { return None };
    let Effect::Access([Some(dst), _]) = effect_of(f, &op) else { return None };
    if mem.has(Mem::NONTEMPORAL) {
        return None;
    }
    let size = f.ty(v).bytes();
    let to = alias.loc(s, &dst);
    let (a, d) = to.addr.split_iter(l)?;
    let down = d.as_const()? < 0;
    if d.as_const()?.unsigned_abs() != size as u64 || !s.n.invariant(l, &a) {
        return None;
    }
    if !s.n.defined_in(l, v) {
        let known = repeated_byte(f, v)?;
        return (known.is_some() || f.ty(v) == Type::I8).then_some((Bulk::Set { to: a, byte: v, ty: f.ty(v) }, size, down, mem.align_log2));
    }
    let load = f.def_inst(v)?;
    let Inst::Load(_, _, _, from_mem) = load else { return None };
    if from_mem.has(Mem::AHEAD) {
        return None;
    }
    let Effect::Access([Some(src), _]) = effect_of(f, &load) else { return None };
    let from = alias.loc(s, &src);
    let (b, e) = from.addr.split_iter(l)?;
    if e != d || !s.n.invariant(l, &b) {
        return None;
    }
    let disjoint = alias.never_overlap(f, &from, &to);
    let behind = b.distance_from(&a, f.pointer().scalar_bits()).is_some_and(|x| if down { x < 0 } else { x > 0 });
    (disjoint || behind).then_some((Bulk::Copy { to: a, from: b, disjoint }, size, down, mem.align_log2.min(from_mem.align_log2)))
}

fn recognize(s: &mut Scev, alias: &Alias, l: LoopId) -> Option<Form> {
    let f = s.f;
    let shape = s.n.shape[l].clone()?;
    let [(at, exit)] = shape.exits[..] else { return None };
    if at != shape.latch {
        return None;
    }
    let mut store = None;
    let mut fetches = false;
    for &b in &s.n.loops.loops[l].blocks {
        for &i in &f.blocks[b].insts {
            match f.insts[i].op {
                Inst::Store(..) if store.is_none() && s.n.cfg.dominates(b, shape.latch) => store = Some(i),
                Inst::Load(_, _, _, m) if !m.has(Mem::VOLATILE) => {}
                Inst::Assume(_) | Inst::Valid(..) => {}
                Inst::Prefetch(_) => fetches = true,
                op if op.has_effect() => return None,
                _ => {}
            }
        }
        if !matches!(f.blocks[b].term, Term::Jump(_) | Term::Br { .. } | Term::Switch { .. }) {
            return None;
        }
    }
    if fetches && store.is_none() {
        return None;
    }
    let count = match s.exit_trip(l, at) {
        Some(t) => Count::Trip(t),
        None => ones_left(s, l, &shape)?,
    };
    let outs = edge_args(f, at, exit).to_vec().into_iter().map(|v| output(s, l, &shape, v)).collect::<Option<Vec<Out>>>()?;
    let bulk = match store {
        Some(i) => Some(bulk(s, alias, l, i)?),
        None => None,
    };
    Some(Form { l, exit, count, outs, bulk })
}

fn replace(f: &mut Function, n: &Nest, x: &Form) {
    let shape = n.shape[x.l].clone().unwrap();
    let span = f.blocks[shape.latch].term_span;
    let byte = match &x.bulk {
        Some((Bulk::Set { byte, .. }, ..)) => repeated_byte(f, *byte).flatten(),
        _ => None,
    };
    let mut e = Emit::new(f, span);
    let trip = match &x.count {
        Count::Trip(t) => emit_trip(&mut e, t),
        Count::Ones(v, sure) => {
            let k = e.ins(Inst::Un(UnOp::Popcnt, *v));
            let k = e.cast(CastOp::Zext, Type::I64, k);
            let one = e.iconst(Type::I64, 1);
            if *sure { k } else { e.bin(BinOp::UMax, k, one) }
        }
    };
    if let Some((bulk, size, down, align)) = &x.bulk {
        let bytes = e.bini(BinOp::Mul, trip, *size as i64);
        let turns = match &x.count {
            Count::Trip(t) if t.den == 1 && t.clamp.is_none() => Some(t.num),
            _ => None,
        };
        let lowest = |e: &mut Emit, p: &Poly| {
            if !*down {
                return emit_ptr(e, p);
            }
            let size = *size as i64;
            if let Some(first) = turns.and_then(|n| p.add_scaled(&n, -size)).filter(|q| q.terms().len() <= p.terms().len()) {
                return emit_ptr(e, &first.plus(size));
            }
            let base = emit_ptr(e, p);
            let back = e.bini(BinOp::Mul, bytes, -1);
            e.ins(Inst::Addr { base, index: back, scale: 1, disp: size as i32 })
        };
        let op = match bulk {
            Bulk::Set { to, byte: v, ty } => {
                let to = lowest(&mut e, to);
                let b = match byte {
                    Some(b) => e.iconst(Type::I8, b as i8 as i64),
                    None => {
                        debug_assert!(*ty == Type::I8);
                        *v
                    }
                };
                Inst::MemSet(to, b, bytes, *align)
            }
            Bulk::Copy { to, from, disjoint } => {
                let (to, from) = (lowest(&mut e, to), lowest(&mut e, from));
                if *disjoint { Inst::MemCopy(to, from, bytes, *align) } else { Inst::MemMove(to, from, bytes, *align) }
            }
        };
        let i = e.f.make_inst(op, &[], span);
        e.out.push(i);
    }
    let mut args = vec![];
    for o in &x.outs {
        args.push(match o {
            Out::Same(v) => *v,
            Out::Last(ty, a, d) => {
                let last = e.bini(BinOp::Add, trip, -1);
                let d = emit_int(&mut e, d);
                let far = e.bin(BinOp::Mul, last, d);
                let a = emit_poly(&mut e, a);
                if e.f.ty(a).is_ptr() {
                    let p = e.ins(Inst::Addr { base: a, index: far, scale: 1, disp: 0 });
                    if ty.is_ptr() {
                        p
                    } else {
                        let p = e.cast(CastOp::PtrToInt, Type::I64, p);
                        fitted(&mut e, p, *ty)
                    }
                } else {
                    let r = e.bin(BinOp::Add, a, far);
                    fitted(&mut e, r, *ty)
                }
            }
            Out::Sum { ty, start, first, step, whole } => {
                let n = if *whole { trip } else { e.bini(BinOp::Add, trip, -1) };
                let flat = emit_int(&mut e, first);
                let flat = e.bin(BinOp::Mul, n, flat);
                let total = if step.as_const() == Some(0) {
                    flat
                } else {
                    let before = e.bini(BinOp::Add, n, -1);
                    let odd = e.bini(BinOp::Or, before, 1);
                    let even = e.bini(BinOp::LShr, n, 1);
                    let pairs = e.bin(BinOp::Mul, even, odd);
                    let d = emit_int(&mut e, step);
                    let grown = e.bin(BinOp::Mul, pairs, d);
                    e.bin(BinOp::Add, flat, grown)
                };
                let total = fitted(&mut e, total, *ty);
                e.bin(BinOp::Add, *start, total)
            }
        });
    }
    let out = e.target(x.exit, &args);
    e.append_to(shape.pre);
    f.blocks[shape.pre].term = Term::Jump(out);
}

fn fitted(e: &mut Emit, v: Value, ty: Type) -> Value {
    if ty.is_ptr() {
        e.cast(CastOp::IntToPtr, ty, v)
    } else if ty.scalar_bits() < 64 {
        e.cast(CastOp::Trunc, ty, v)
    } else {
        v
    }
}
