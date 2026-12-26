use crate::places::{Places, Root};
use crate::words::{Pair, Part, Words};
use dream_base::{FxHashMap, IndexVec, Span};
use dream_ir::cfg::reverse_postorder;
use dream_ir::entries::enter_loops_at_one_place;
use dream_ir::{
    BinOp, Block, Builder, Callee, CastOp, Cc, FuncAttrs, FuncId, Function, Inst, InstId, Mem, Module, Order, Param, RmwOp, Sig, Term, TrapCode, Type, UnOp, Value,
};
use dream_opt::facts::{Fact, transfer};

pub const TROUBLE: &str = "gpu.trouble";
pub const PUT: [&str; 3] = ["gpu.put8", "gpu.put16", "gpu.put32"];
const RELAXED: Order = Order::Relaxed;
const FEWEST_HALVED: usize = 6;
const COPIED_AT_ONCE: i64 = 64;
pub const MOST_TERMS: usize = 3;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub message: String,
    pub span: Span,
}

type Answer<T> = Result<T, Refusal>;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Trouble {
    pub code: TrapCode,
    pub span: Span,
}

#[derive(Clone, Default)]
struct Form {
    terms: Vec<(Value, u32)>,
    disp: i64,
}

const LEVELS_ASKED: usize = 5;

fn fact(f: &Function, v: Value, levels: usize) -> Fact {
    match f.def_inst(v) {
        Some(op) if levels > 0 => transfer(f, &op, f.ty(v), |x| fact(f, x, levels - 1)),
        _ => Fact::top(f.ty(v)),
    }
}

impl Form {
    fn fits(self) -> Option<Form> {
        (self.terms.len() <= MOST_TERMS && i32::try_from(self.disp * 4).is_ok() && self.terms.iter().all(|t| t.1 < 1 << 28)).then_some(self)
    }
}

#[derive(Clone, Copy)]
enum Spot {
    Word(Value),
    Formed(i64),
}

struct Legal<'a> {
    m: &'a Module,
    old: &'a Function,
    places: Places,
    lanes: IndexVec<Value, Vec<Part>>,
    forms: IndexVec<Value, Option<Form>>,
    blocks: IndexVec<Block, Block>,
    s: Words<'a>,
    calls: &'a mut Module,
    troubles: &'a mut Vec<Trouble>,
    fails: FxHashMap<Trouble, Block>,
    puts_bytes: bool,
    split: Vec<Root>,
    span: Span,
}

#[derive(Clone, Copy)]
enum Access {
    Load,
    Store(Value),
}

pub fn legal(m: &Module, id: FuncId, puts_bytes: bool, troubles: &mut Vec<Trouble>) -> Answer<Module> {
    let f = m.bodies[id].as_ref().expect("a shader has a body");
    let mut f = f.clone();
    if f.has_wider_or_masked(Type::MAX_BYTES) {
        f = f.halved_to(Type::MAX_BYTES, true, &|_| false);
    }
    enter_loops_at_one_place(&mut f);
    f.compact();
    let places = Places::find(&f);
    let split = split(&f, &places);
    let mut out = Module { narrow: true, globals: m.globals.clone(), ..Module::default() };
    out.globals.ids().for_each(|g| out.globals[g].relocs.clear());
    let mut sig = Sig { params: vec![], rets: vec![], errs: None, conv: f.sig.conv };
    for p in &f.sig.params {
        for ty in kinds(p.ty).map_err(|message| Refusal { message, span: Span::NONE })? {
            sig.params.push(if p.ty.is_ptr() { Param { ty, flags: p.flags & (Param::NOALIAS | Param::READONLY | Param::NONNULL), ..*p } } else { Param::new(ty) });
        }
    }
    for ty in &f.sig.rets {
        sig.rets.extend(kinds(*ty).map_err(|message| Refusal { message, span: Span::NONE })?);
    }
    let own = out.declare(m.decls[id].name.clone(), sig.clone(), FuncAttrs::default());
    let mut new = Function { sig, attrs: FuncAttrs { narrow: true, ..FuncAttrs::default() }, slots: f.slots.clone(), ..Function::default() };
    for s in new.slots.iter_mut() {
        (s.size, s.align_log2) = (s.size.next_multiple_of(4), s.align_log2.max(2));
    }
    let blocks: IndexVec<Block, Block> = IndexVec::from_raw(f.blocks.ids().map(|_| new.add_block()).collect());
    f.blocks.ids().for_each(|b| new.blocks[blocks[b]].cold = f.blocks[b].cold);
    let mut l = Legal {
        m,
        old: &f,
        places,
        lanes: IndexVec::from_elem(vec![], f.values.len()),
        forms: IndexVec::from_elem(None, f.values.len()),
        blocks,
        s: Words { b: Builder::at(&mut new, Function::ENTRY) },
        calls: &mut out,
        troubles,
        fails: FxHashMap::default(),
        puts_bytes,
        split,
        span: Span::NONE,
    };
    l.run()?;
    new.compact();
    out.define(own, new);
    Ok(out)
}

fn split(f: &Function, places: &Places) -> Vec<Root> {
    let mut all = vec![];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::Store(_, p, ..) | Inst::MaskStore(_, p, ..) | Inst::MemCopy(p, ..) | Inst::MemMove(p, ..) | Inst::MemSet(p, ..) = f.insts[*i].op {
            all.extend(places.of[p].roots.iter().filter(|r| matches!(r, Root::Param(k) if f.sig.params[*k as usize].align_log2 < 2)).copied());
        }
    }
    all
}

fn kinds(ty: Type) -> Result<Vec<Type>, String> {
    let one: &[Type] = match ty.scalar() {
        Type::B1 => &[Type::B1],
        Type::I8 | Type::I16 | Type::I32 => &[Type::I32],
        Type::I64 => &[Type::I32, Type::I32],
        Type::F32 => &[Type::F32],
        Type::F64 => return Err("calculates with `f64`, which graphics cards do not have".into()),
        _ => &[Type::PTR32],
    };
    Ok((0..ty.lanes()).flat_map(|_| one).copied().collect())
}

impl Legal<'_> {
    fn refuse<T>(&self, message: impl Into<String>) -> Answer<T> {
        Err(Refusal { message: message.into(), span: self.span })
    }
    fn of(&self, v: Value) -> &[Part] {
        &self.lanes[v]
    }
    fn one(&self, v: Value) -> Part {
        self.lanes[v][0]
    }
    fn low(&self, v: Value) -> Value {
        self.lanes[v][0].lo
    }
    fn set(&mut self, v: Value, lanes: Vec<Part>) {
        debug_assert!(lanes.iter().all(|p| p.ty.is_ptr() || p.ty == self.old.ty(v).scalar() && (p.ty == Type::I64) == p.hi.is_some()), "{:?} of type {} became {lanes:?}", self.old.def_inst(v), self.old.ty(v));
        self.lanes[v] = lanes;
    }
    fn set_one(&mut self, v: Value, ty: Type, lo: Value) {
        self.lanes[v] = vec![Part { ty, lo, hi: Value::NONE }];
    }

    fn run(&mut self) -> Answer<()> {
        let rpo = reverse_postorder(self.old);
        for &b in &rpo {
            self.parameters(b)?;
        }
        for &b in &rpo {
            self.s.b.switch_to(self.blocks[b]);
            for i in &self.old.blocks[b].insts {
                self.span = self.old.spans[*i];
                self.s.b.span = self.span;
                self.inst(*i)?;
            }
            self.span = self.old.blocks[b].term_span;
            self.s.b.span = self.span;
            self.end(b)?;
        }
        Ok(())
    }

    fn parameters(&mut self, b: Block) -> Answer<()> {
        let to = self.blocks[b];
        let entry = b == Function::ENTRY;
        for &v in &self.old.blocks[b].params {
            let ty = self.old.ty(v);
            if ty.is_ptr() {
                if entry {
                    self.s.b.f.add_param(to, Type::PTR32);
                    let zero = self.s.b.f.make_inst(Inst::Iconst(Type::I32, 0), &[Type::I32], Span::NONE);
                    self.s.b.f.blocks[to].insts.push(zero);
                    let lo = self.s.b.f.insts[zero].first;
                    self.set_one(v, ty, lo);
                    self.forms[v] = Some(Form::default());
                    continue;
                }
                let lo = self.s.b.f.add_param(to, Type::I32);
                let hi = if self.places.of[v].roots.len() > 1 { self.s.b.f.add_param(to, Type::I32) } else { Value::NONE };
                self.set(v, vec![Part { ty, lo, hi }]);
                continue;
            }
            let all = kinds(ty).or_else(|e| self.refuse(e))?;
            let values: Vec<Value> = all.iter().map(|ty| self.s.b.f.add_param(to, *ty)).collect();
            self.set(v, parts(ty, &values));
        }
        Ok(())
    }

    fn arguments(&mut self, t: dream_ir::Target) -> Vec<Value> {
        let old = self.old;
        let mut args = vec![];
        for (p, a) in old.blocks[t.block].params.iter().zip(&old.vals[t.args]) {
            if old.ty(*p).is_ptr() {
                let moved = self.place_as(*a, *p);
                args.push(moved.lo);
                if moved.hi.is_some() {
                    args.push(moved.hi);
                }
                continue;
            }
            for part in self.of(*a) {
                args.push(part.lo);
                if part.hi.is_some() {
                    args.push(part.hi);
                }
            }
        }
        args
    }
    fn place_as(&mut self, from: Value, to: Value) -> Part {
        let ty = self.old.ty(to);
        let (a, p) = (self.places.of[from].clone(), self.places.of[to].clone());
        let own = self.one(from);
        let lo = if p.in_bytes && !a.in_bytes { self.s.with(BinOp::Shl, own.lo, 2) } else { own.lo };
        if p.roots.len() < 2 {
            return Part { ty, lo, hi: Value::NONE };
        }
        let at = |r: &Root| p.roots.binary_search(r).unwrap() as i64;
        let hi = match &a.roots[..] {
            [] => self.s.int(0),
            [r] => self.s.int(at(r)),
            all if all == &p.roots[..] => own.hi,
            all => {
                let mut which = self.s.int(at(&all[0]));
                for (k, r) in all.iter().enumerate().skip(1) {
                    let here = self.s.is(Cc::Eq, own.hi, k as i64);
                    let there = self.s.int(at(r));
                    which = self.s.select(here, there, which);
                }
                which
            }
        };
        Part { ty, lo, hi }
    }

    fn target(&mut self, t: dream_ir::Target) -> dream_ir::Target {
        let args = self.arguments(t);
        let to = self.blocks[t.block];
        self.s.b.target(to, &args)
    }

    fn end(&mut self, b: Block) -> Answer<()> {
        let old = self.old;
        match old.blocks[b].term {
            Term::Jump(t) => {
                let t = self.target(t);
                self.s.b.term(Term::Jump(t));
            }
            Term::Br { cond, then, els, hint } => {
                let cond = self.low(cond);
                let (then, els) = (self.target(then), self.target(els));
                self.s.b.term(Term::Br { cond, then, els, hint });
            }
            Term::Switch { val, cases, default } => {
                let mut cases: Vec<_> = old.cases[cases].to_vec();
                let above = 64 - old.ty(val).scalar_bits();
                cases.iter_mut().for_each(|c| c.0 = c.0 << above >> above);
                cases.sort_by_key(|c| c.0);
                cases.dedup_by_key(|c| c.0);
                let mut val = self.one(val);
                if val.ty.scalar_bits() < 32 && val.ty != Type::B1 {
                    val.lo = self.s.signed(val.ty, val.lo);
                    val.ty = Type::I32;
                }
                self.choose(val, &cases, default);
            }
            Term::Ret(l) => {
                let mut all = vec![];
                for v in &old.vals[l] {
                    if old.ty(*v).is_ptr() {
                        return self.refuse("returns an address");
                    }
                    all.extend(self.of(*v).iter().flat_map(|p| [p.lo, p.hi]).filter(|v| v.is_some()));
                }
                self.s.b.ret(&all);
            }
            Term::Trap(code) => {
                let to = self.failing(code);
                self.s.b.jump(to, &[]);
            }
            Term::Unreachable => self.s.b.term(Term::Unreachable),
            Term::Fail(_) => return self.refuse("fails with an error, and nobody on a graphics card would hear of it"),
            Term::Invoke { callee, .. } | Term::TailCall(callee, _) => return self.refuse(self.called(callee)),
            Term::None => unreachable!(),
        }
        Ok(())
    }
    fn called(&self, c: Callee) -> String {
        match c {
            Callee::Func(f) => format!("calls `{}`, which is not one of the functions that become part of it", self.m.decls[f].name),
            Callee::Indirect(..) => "calls a function that is known only when the program runs".into(),
        }
    }
    fn choose(&mut self, val: Part, cases: &[(i64, dream_ir::Target)], default: dream_ir::Target) {
        let key = |s: &mut Self, k: i64| match val.ty {
            Type::I64 => Part { ty: Type::I64, lo: s.s.int(k as i32 as i64), hi: s.s.int(k >> 32) },
            ty => Part { ty, lo: s.s.b.iconst(ty, k), hi: Value::NONE },
        };
        if cases.len() >= FEWEST_HALVED {
            let half = cases.len() / 2;
            let first = key(self, cases[half].0);
            let less = self.s.compare(Cc::Slt, val, first);
            let (below, above) = (self.s.b.block(), self.s.b.block());
            self.s.b.br(less, below, &[], above, &[]);
            self.s.b.switch_to(below);
            self.choose(val, &cases[..half], default);
            self.s.b.switch_to(above);
            return self.choose(val, &cases[half..], default);
        }
        for (k, t) in cases {
            let own = key(self, *k);
            let same = self.s.compare(Cc::Eq, val, own);
            let then = self.target(*t);
            let next = self.s.b.block();
            let els = self.s.b.target(next, &[]);
            self.s.b.term(Term::Br { cond: same, then, els, hint: dream_ir::Hint::None });
            self.s.b.switch_to(next);
        }
        let t = self.target(default);
        self.s.b.term(Term::Jump(t));
    }

    fn failing(&mut self, code: TrapCode) -> Block {
        let t = Trouble { code, span: self.span };
        if let Some(b) = self.fails.get(&t) {
            return *b;
        }
        let k = self.troubles.iter().position(|x| *x == t).unwrap_or_else(|| {
            self.troubles.push(t);
            self.troubles.len() - 1
        });
        let (here, to) = (self.s.b.cur, self.s.b.block());
        self.s.b.switch_to(to);
        self.s.b.f.blocks[to].cold = true;
        let which = self.s.int(k as i64 + 1);
        let tell = declared(self.calls, TROUBLE, &[Type::I32], &[], false);
        self.s.b.call(Callee::Func(tell), &[], &[which]);
        let rets = self.s.b.f.sig.rets.clone();
        let nothing: Vec<Value> = rets.iter().map(|ty| if *ty == Type::F32 { self.s.b.f32(0.0) } else { self.s.b.iconst(*ty, 0) }).collect();
        self.s.b.ret(&nothing);
        self.s.b.switch_to(here);
        self.fails.insert(t, to);
        to
    }
    fn stop_if(&mut self, bad: Value, code: TrapCode) {
        let to = self.failing(code);
        let next = self.s.b.block();
        self.s.b.br(bad, to, &[], next, &[]);
        self.s.b.switch_to(next);
    }

    fn inst(&mut self, i: InstId) -> Answer<()> {
        use Inst::*;
        let node = self.old.insts[i];
        let (op, r) = (node.op, node.first);
        let ty = if r.is_some() { self.old.ty(r) } else { Type::B1 };
        if node.results().any(|v| self.old.ty(v).scalar() == Type::F64) {
            return self.refuse("calculates with `f64`, which graphics cards do not have");
        }
        let scalar = ty.scalar();
        match op {
            Assume(_) | Valid(..) | Prefetch(_) | Pause | Nop => {}
            Iconst(ty, k) if ty.is_ptr() => return self.refuse(format!("makes the address {k} up")),
            Iconst(ty, k) => {
                let p = self.constant(ty, k as u64);
                self.set(r, vec![p]);
            }
            Fconst(ty, k) => {
                let p = self.constant(ty, k);
                self.set(r, vec![p]);
            }
            Vconst(ty, c) => {
                let bytes = self.old.consts[c].clone();
                let size = ty.scalar_bytes() as usize;
                let all = bytes
                    .chunks(size)
                    .map(|b| {
                        let mut word = [0; 8];
                        word[..size].copy_from_slice(b);
                        self.constant(ty.scalar(), u64::from_le_bytes(word))
                    })
                    .collect();
                self.set(r, all);
            }
            GlobalAddr(g, o) => {
                let global = &self.m.globals[g];
                if global.writable {
                    return self.refuse(format!("uses `{}`, which programs change while they run", global.name));
                }
                if !global.relocs.is_empty() {
                    return self.refuse(format!("uses `{}`, which holds addresses of memory a graphics card does not see", global.name));
                }
                self.address(r, None, o);
            }
            SlotAddr(_, o) => self.address(r, None, o),
            Addr { base, index, scale, disp } => self.address(r, Some((base, index, scale)), disp),
            FuncAddr(_) => return self.refuse("takes the address of a function"),
            ThreadPtr => return self.refuse("asks for something that belongs to a thread"),
            Privileged(..) => return self.refuse("asks the processor for something that a program without a system may do"),
            Select(c, a, b) if ty.is_ptr() => {
                let c = self.low(c);
                let (a, b) = (self.place_as(a, r), self.place_as(b, r));
                let p = self.s.select_part(c, a, b);
                self.set(r, vec![p]);
            }
            BlackBox(a) if ty.is_ptr() => {
                let p = self.place_as(a, r);
                self.set(r, vec![p]);
            }
            Cmp(cc, a, b) if self.old.ty(a).is_ptr() => {
                let both = self.compared(cc, a, b)?;
                self.set_one(r, Type::B1, both);
            }
            Cast(CastOp::IntToPtr, ..) => {
                if self.places.lost[r] {
                    return self.refuse("makes an address out of a number");
                }
                let zero = self.s.int(0);
                self.set_one(r, ty, zero);
            }
            Cast(CastOp::PtrToInt, ..) => return self.refuse("turns an address into a number"),
            Bin(o, a, b) => self.each(r, &[a, b], |s, p| s.binary(o, p[0], p[1])),
            Un(UnOp::MoveMask, a) => {
                let lanes = self.of(a).to_vec();
                let zero = self.s.int(0);
                let mut words = [zero; 2];
                for (k, l) in lanes.iter().enumerate() {
                    let top = match l.ty.scalar_bits() {
                        64 => self.s.with(BinOp::LShr, l.hi, 31),
                        1 => self.s.count(l.lo),
                        n => {
                            let bits = if l.ty == Type::F32 { self.s.bits(l.lo) } else { l.lo };
                            let down = self.s.with(BinOp::LShr, bits, n as i64 - 1);
                            self.s.with(BinOp::And, down, 1)
                        }
                    };
                    let moved = self.s.with(BinOp::Shl, top, k as i64 % 32);
                    words[k / 32] = self.s.or(words[k / 32], moved);
                }
                let hi = if ty == Type::I64 { words[1] } else { Value::NONE };
                self.set(r, vec![Part { ty, lo: words[0], hi }]);
            }
            Un(o, a) => self.each(r, &[a], |s, p| s.unary(o, p[0])),
            Fma(a, b, c) => self.each(r, &[a, b, c], |s, p| Part { ty: Type::F32, lo: s.b.ins(Inst::Fma(p[0].lo, p[1].lo, p[2].lo)), hi: Value::NONE }),
            Cast(CastOp::Bitcast, to, a) => {
                if to.is_ptr() || self.old.ty(a).is_ptr() {
                    return self.refuse("turns an address into a number");
                }
                let words = self.packed(a);
                let all = self.unpacked(to, &words);
                self.set(r, all);
            }
            Cast(CastOp::SiToFp | CastOp::UiToFp, Type::F32, a) if self.old.ty(a) == Type::I64 && fact(self.old, a, LEVELS_ASKED).umax <= u32::MAX as u64 => {
                self.each(r, &[a], |s, p| Part { ty: Type::F32, lo: s.b.cast(CastOp::UiToFp, Type::F32, p[0].lo), hi: Value::NONE });
            }
            Cast(o, _, a) => {
                if self.old.ty(a).scalar() == Type::F64 {
                    return self.refuse("calculates with `f64`, which graphics cards do not have");
                }
                self.each(r, &[a], |s, p| s.convert(o, scalar, p[0]));
            }
            Cmp(cc, a, b) => self.masks(r, a, b, |s, x, y| s.compare(cc, x, y)),
            Fcmp(cc, a, b) => self.masks(r, a, b, |s, x, y| s.compare_floats(cc, x.lo, y.lo)),
            Select(c, a, b) if self.old.ty(c) == Type::B1 => {
                let c = self.low(c);
                self.each(r, &[a, b], |s, p| s.select_part(c, p[0], p[1]));
            }
            Select(c, a, b) => self.each(r, &[c, a, b], |s, p| {
                let on = if p[0].ty == Type::B1 {
                    p[0].lo
                } else {
                    let lane = s.plain(p[0].ty, p[0].lo);
                    s.is(Cc::Ne, lane, 0)
                };
                s.select_part(on, p[1], p[2])
            }),
            Ck(o, a, b) => {
                let (v, bad) = self.s.checked(o, self.one(a), self.one(b));
                self.set(r, vec![v]);
                self.stop_if(bad, TrapCode::Overflow);
            }
            Ovf(o, a, b) => {
                let (v, bad) = self.s.checked(o, self.one(a), self.one(b));
                self.set(r, vec![v]);
                self.set_one(Value(r.0 + 1), Type::B1, bad);
            }
            MulWide(signed, a, b) => {
                let (a, b) = (self.pair(a), self.pair(b));
                let (low, high) = self.s.long_product_of(signed, a, b);
                self.set_pair(r, low);
                self.set_pair(Value(r.0 + 1), high);
            }
            Carry(subtracts, a, b, c) => {
                let (a, b, c) = (self.pair(a), self.pair(b), self.low(c));
                let c = self.s.count(c);
                let zero = self.s.int(0);
                let (r1, r2, x, y);
                if subtracts {
                    x = self.s.cmp64(Cc::Ult, a, b);
                    r1 = self.s.sub64(a, b);
                    y = self.s.cmp64(Cc::Ult, r1, (c, zero));
                    r2 = self.s.sub64(r1, (c, zero));
                } else {
                    r1 = self.s.add64(a, b).0;
                    x = self.s.cmp64(Cc::Ult, r1, a);
                    r2 = self.s.add64(r1, (c, zero)).0;
                    y = self.s.cmp64(Cc::Ult, r2, r1);
                }
                let out = self.s.or(x, y);
                self.set_pair(r, r2);
                self.set_one(Value(r.0 + 1), Type::B1, out);
            }
            Check(c, code) => {
                let c = self.low(c);
                let bad = self.s.not(c);
                self.stop_if(bad, code);
            }
            BlackBox(a) => {
                let all = self.of(a).to_vec();
                self.set(r, all);
            }
            Splat(ty, a) => {
                let p = self.one(a);
                self.set(r, vec![p; ty.lanes() as usize]);
            }
            Extract(a, k) => {
                let p = self.of(a)[k as usize];
                self.set(r, vec![p]);
            }
            Insert(a, x, k) => {
                let mut all = self.of(a).to_vec();
                all[k as usize] = self.one(x);
                self.set(r, all);
            }
            Shuffle(a, b, c) => {
                let both: Vec<Part> = self.of(a).iter().chain(self.of(b)).copied().collect();
                let all = self.old.consts[c].iter().map(|k| both[*k as usize]).collect();
                self.set(r, all);
            }
            Reduce(o, a) => {
                let mut all = self.of(a).to_vec();
                while all.len() > 1 {
                    let half = all.len() / 2;
                    all = (0..half).map(|k| self.s.binary(o.bin(), all[k], all[k + half])).collect();
                }
                self.set(r, all);
            }
            Load(ty, p, o, m) => {
                if ty.is_ptr() {
                    return self.refuse("reads an address out of memory");
                }
                let all = self.load(ty, p, o, m)?;
                self.set(r, all);
            }
            Store(v, p, o, m) => {
                if self.old.ty(v).is_ptr() {
                    return self.refuse("keeps an address in memory");
                }
                self.store(v, p, o, m)?;
            }
            MemCopy(d, s, n, _) | MemMove(d, s, n, _) => self.copy(d, s, n, matches!(op, MemMove(..)))?,
            MemSet(d, v, n, _) => self.fill(d, v, n)?,
            MemEq(a, b, n) => self.compare_bytes(r, a, b, n, true)?,
            MemCmp(a, b, n) => self.compare_bytes(r, a, b, n, false)?,
            AtomicLoad(ty, p, _) => {
                self.is_atomic(ty)?;
                let at = self.word_at(p);
                let v = self.at_place(p, at, &[Type::I32], |s, root, r| vec![if r.is_own() { s.b.load(Type::I32, root, 0) } else { s.b.ins(Inst::AtomicLoad(Type::I32, root, RELAXED)) }])?;
                self.set_one(r, ty, v[0]);
            }
            AtomicStore(v, p, _) => {
                self.is_atomic(self.old.ty(v))?;
                let (at, v) = (self.word_at(p), self.low(v));
                self.at_place(p, at, &[], |s, root, r| {
                    if r.is_own() {
                        s.b.store(v, root, 0);
                    } else {
                        s.b.emit(Inst::AtomicStore(v, root, RELAXED));
                    }
                    vec![]
                })?;
            }
            AtomicRmw(o, p, v, _) => {
                self.is_atomic(ty)?;
                let (at, v) = (self.word_at(p), self.low(v));
                let old = self.at_place(p, at, &[Type::I32], |s, root, r| {
                    if !r.is_own() {
                        return vec![s.b.ins(Inst::AtomicRmw(o, root, v, RELAXED))];
                    }
                    let old = s.b.load(Type::I32, root, 0);
                    let new = match o {
                        RmwOp::Add => s.add(old, v),
                        RmwOp::Sub => s.sub(old, v),
                        RmwOp::And => s.and(old, v),
                        RmwOp::Or => s.or(old, v),
                        RmwOp::Xor => s.xor(old, v),
                        RmwOp::Xchg => v,
                    };
                    s.b.store(new, root, 0);
                    vec![old]
                })?;
                self.set_one(r, ty, old[0]);
            }
            CmpXchg(p, e, x, _) => {
                self.is_atomic(ty)?;
                let (at, e, x) = (self.word_at(p), self.low(e), self.low(x));
                let old = self.at_place(p, at, &[Type::I32, Type::B1], |s, root, r| {
                    if !r.is_own() {
                        let (v, hit) = s.b.ins2(Inst::CmpXchg(root, e, x, RELAXED));
                        return vec![v, hit];
                    }
                    let old = s.b.load(Type::I32, root, 0);
                    let hit = s.cmp(Cc::Eq, old, e);
                    let new = s.select(hit, x, old);
                    s.b.store(new, root, 0);
                    vec![old, hit]
                })?;
                self.set_one(r, ty, old[0]);
                self.set_one(Value(r.0 + 1), Type::B1, old[1]);
            }
            Call(Callee::Func(g), args) if self.m.decls[g].name.starts_with("gpu.") => {
                let d = &self.m.decls[g];
                let mut all = vec![];
                for v in &self.old.vals[args] {
                    if self.old.ty(*v).is_ptr() {
                        match self.places.of[*v].roots[..] {
                            [Root::Param(k)] => {
                                let at = self.parameter(k);
                                all.push(at);
                            }
                            _ => return self.refuse("chooses between two pictures while it runs"),
                        }
                        continue;
                    }
                    all.extend(self.of(*v).iter().flat_map(|p| [p.lo, p.hi]).filter(|v| v.is_some()));
                }
                let (tys, rets): (Vec<Type>, Vec<Type>) = (all.iter().map(|v| self.s.b.f.ty(*v)).collect(), d.sig.rets.iter().flat_map(|ty| kinds(*ty).unwrap()).collect());
                let g = declared(self.calls, &d.name, &tys, &rets, d.attrs.pure_);
                let values = self.s.b.call(Callee::Func(g), &rets, &all);
                let mut at = 0;
                for v in node.results() {
                    let ty = self.old.ty(v);
                    let n = kinds(ty).unwrap().len();
                    self.set(v, parts(ty, &values[at..at + n]));
                    at += n;
                }
            }
            Call(c, _) => return self.refuse(self.called(c)),
            Fence(_) => return self.refuse("orders memory between threads"),
            Syscall(_) => return self.refuse("asks the operating system"),
            CycleCount => return self.refuse("reads the clock of the processor"),
            SwitchStack { .. } => return self.refuse("changes stacks"),
            ShuffleBytes(..) | Digest(..) | Sha(..) => return self.refuse("uses an instruction that only processors have"),
            MaskLoad(..) | MaskStore(..) => return self.refuse("reads or writes some lanes of a vector"),
        }
        Ok(())
    }

    fn is_atomic(&self, ty: Type) -> Answer<()> {
        if ty == Type::I32 { Ok(()) } else { self.refuse("shares a number that is not 32 bits wide") }
    }
    fn pair(&self, v: Value) -> Pair {
        (self.one(v).lo, self.one(v).hi)
    }
    fn set_pair(&mut self, v: Value, p: Pair) {
        self.set(v, vec![Part { ty: Type::I64, lo: p.0, hi: p.1 }]);
    }
    fn constant(&mut self, ty: Type, k: u64) -> Part {
        let lo = match ty {
            Type::F32 => self.s.b.ins(Inst::Fconst(ty, k as u32 as u64)),
            Type::B1 => self.s.b.iconst(ty, k as i64),
            _ => self.s.int(k as i64),
        };
        let hi = if ty == Type::I64 { self.s.int((k >> 32) as i64) } else { Value::NONE };
        Part { ty, lo, hi }
    }
    fn each(&mut self, r: Value, from: &[Value], mut f: impl FnMut(&mut Words, &[Part]) -> Part) {
        let n = self.old.ty(r).lanes() as usize;
        let all = (0..n)
            .map(|k| {
                let p: Vec<Part> = from.iter().map(|v| self.of(*v)[k]).collect();
                f(&mut self.s, &p)
            })
            .collect();
        self.set(r, all);
    }
    fn masks(&mut self, r: Value, a: Value, b: Value, mut f: impl FnMut(&mut Words, Part, Part) -> Value) {
        let ty = self.old.ty(r);
        self.each(r, &[a, b], |s, p| {
            let bit = f(s, p[0], p[1]);
            if ty == Type::B1 || ty.scalar() == Type::B1 {
                return Part { ty: Type::B1, lo: bit, hi: Value::NONE };
            }
            let lo = s.b.cast(CastOp::Sext, Type::I32, bit);
            Part { ty: ty.scalar(), lo, hi: if ty.scalar() == Type::I64 { lo } else { Value::NONE } }
        });
    }

    fn packed(&mut self, v: Value) -> Vec<Value> {
        let lanes = self.of(v).to_vec();
        self.packed_parts(&lanes)
    }
    fn packed_parts(&mut self, lanes: &[Part]) -> Vec<Value> {
        let ty = lanes[0].ty;
        match ty.scalar_bits() {
            64 => lanes.iter().flat_map(|p| [p.lo, p.hi]).collect(),
            32 if ty == Type::F32 => lanes.iter().map(|p| self.s.bits(p.lo)).collect(),
            32 => lanes.iter().map(|p| p.lo).collect(),
            n => lanes
                .chunks(32 / n as usize)
                .map(|some| {
                    let mut word = if some.len() == 1 { some[0].lo } else { self.s.plain(ty, some[0].lo) };
                    for (k, p) in some.iter().enumerate().skip(1) {
                        let clean = if (k as u32 + 1) * n == 32 { p.lo } else { self.s.plain(ty, p.lo) };
                        let up = self.s.with(BinOp::Shl, clean, k as i64 * n as i64);
                        word = self.s.or(word, up);
                    }
                    word
                })
                .collect(),
        }
    }
    fn unpacked(&mut self, to: Type, words: &[Value]) -> Vec<Part> {
        let ty = to.scalar();
        let n = ty.scalar_bits();
        (0..to.lanes() as usize)
            .map(|k| match n {
                64 => Part { ty, lo: words[2 * k], hi: words[2 * k + 1] },
                32 if ty == Type::F32 => Part { ty, lo: self.s.b.cast(CastOp::Bitcast, Type::F32, words[k]), hi: Value::NONE },
                32 => Part { ty, lo: words[k], hi: Value::NONE },
                _ => {
                    let per = 32 / n as usize;
                    let down = (k % per) as i64 * n as i64;
                    let word = words[k / per];
                    Part { ty, lo: if down == 0 { word } else { self.s.with(BinOp::LShr, word, down) }, hi: Value::NONE }
                }
            })
            .collect()
    }

    fn address(&mut self, r: Value, from: Option<(Value, Value, u32)>, disp: i32) {
        let ty = self.old.ty(r);
        let in_bytes = self.places.of[r].in_bytes;
        let unit = |k: i64| if in_bytes { k } else { k / 4 };
        let Some((base, index, scale)) = from else {
            let lo = self.s.int(unit(disp as i64));
            self.forms[r] = (disp % 4 == 0).then_some(Form { terms: vec![], disp: disp as i64 / 4 });
            return self.set_one(r, ty, lo);
        };
        self.forms[r] = self.formed(base, index, scale, disp);
        let mut own = self.place_as(base, r);
        if index.is_some() {
            let k = self.low(index);
            let step = if in_bytes || scale % 4 == 0 {
                self.s.with(BinOp::Mul, k, unit(scale as i64))
            } else {
                let (index, zero, scale) = (self.pair(index), self.s.int(0), self.s.int(scale as i64));
                let whole = self.s.mul64(index, (scale, zero));
                self.s.shift_pair(BinOp::LShr, whole, 2).0
            };
            own.lo = self.s.add(own.lo, step);
        }
        if disp != 0 {
            own.lo = self.s.with(BinOp::Add, own.lo, unit(disp as i64));
        }
        self.set(r, vec![Part { ty, ..own }]);
    }
    fn formed(&mut self, base: Value, index: Value, scale: u32, disp: i32) -> Option<Form> {
        let mut form = self.forms[base].clone()?;
        if disp % 4 != 0 {
            return None;
        }
        form.disp += disp as i64 / 4;
        if index.is_some() {
            if scale % 4 != 0 {
                return None;
            }
            let k = self.low(index);
            match form.terms.iter().position(|t| t.1 == scale / 4) {
                Some(at) => form.terms[at].0 = self.s.add(form.terms[at].0, k),
                None => form.terms.push((k, scale / 4)),
            }
        }
        form.fits()
    }
    fn compared(&mut self, cc: Cc, a: Value, b: Value) -> Answer<Value> {
        let (p, q) = (self.places.of[a].clone(), self.places.of[b].clone());
        if p.roots.len() != 1 || p.roots != q.roots {
            return self.refuse("compares addresses of different things");
        }
        let bytes = |s: &mut Self, v: Value, in_bytes: bool| {
            let at = s.low(v);
            if in_bytes || !p.in_bytes && !q.in_bytes { at } else { s.s.with(BinOp::Shl, at, 2) }
        };
        let (x, y) = (bytes(self, a, p.in_bytes), bytes(self, b, q.in_bytes));
        Ok(self.s.cmp(cc, x, y))
    }

    fn parameter(&self, k: u32) -> Value {
        let mut at = 0;
        for v in &self.old.blocks[Function::ENTRY].params[..k as usize] {
            let ty = self.old.ty(*v);
            at += if ty.is_ptr() { 1 } else { kinds(ty).unwrap().len() };
        }
        self.s.b.f.blocks[Function::ENTRY].params[at]
    }
    fn root(&mut self, r: Root) -> Value {
        match r {
            Root::Param(k) => self.parameter(k),
            Root::Slot(s) => self.s.b.ins(Inst::SlotAddr(s, 0)),
            Root::Global(g) => self.s.b.ins(Inst::GlobalAddr(g, 0)),
            Root::Room(v) => v,
        }
    }
    fn at_place(&mut self, p: Value, spot: Spot, gives: &[Type], mut f: impl FnMut(&mut Words, Value, Root) -> Vec<Value>) -> Answer<Vec<Value>> {
        if self.places.lost[p] {
            return self.refuse("reaches memory through an address that comes out of memory");
        }
        let roots = self.places.of[p].roots.clone();
        if roots.is_empty() {
            self.s.b.term(Term::Unreachable);
            let next = self.s.b.block();
            self.s.b.switch_to(next);
            return Ok(gives.iter().map(|ty| if *ty == Type::F32 { self.s.b.f32(0.0) } else { self.s.b.iconst(*ty, 0) }).collect());
        }
        let which = self.one(p).hi;
        let end = (roots.len() > 1).then(|| {
            let b = self.s.b.block();
            (b, gives.iter().map(|ty| self.s.b.f.add_param(b, *ty)).collect::<Vec<_>>())
        });
        for (k, r) in roots.iter().enumerate() {
            let mut next = Block::NONE;
            if k + 1 < roots.len() {
                let here = self.s.is(Cc::Eq, which, k as i64);
                let own = self.s.b.block();
                next = self.s.b.block();
                self.s.b.br(here, own, &[], next, &[]);
                self.s.b.switch_to(own);
            }
            let root = self.root(*r);
            let at = self.spotted(p, root, spot);
            let values = f(&mut self.s, at, *r);
            let Some((end, _)) = &end else { return Ok(values) };
            self.s.b.jump(*end, &values);
            if next.is_some() {
                self.s.b.switch_to(next);
            }
        }
        let (end, values) = end.unwrap();
        self.s.b.switch_to(end);
        Ok(values)
    }
    fn spotted(&mut self, p: Value, root: Value, spot: Spot) -> Value {
        let (terms, disp) = match spot {
            Spot::Word(w) => (vec![(w, 1)], 0),
            Spot::Formed(disp) => (self.forms[p].as_ref().unwrap().terms.clone(), disp),
        };
        let mut at = root;
        for (k, (x, scale)) in terms.iter().enumerate() {
            let index = self.s.b.cast(CastOp::Zext, Type::I64, *x);
            at = self.s.b.addr(at, index, scale * 4, if k + 1 == terms.len() { disp as i32 * 4 } else { 0 });
        }
        if terms.is_empty() { self.s.b.addr(root, Value::NONE, 1, disp as i32 * 4) } else { at }
    }
    fn word(&mut self, p: Value, at: Spot, ty: Type, what: Access) -> Answer<Value> {
        let m = Mem::align(4);
        let gives = [ty];
        let split = if self.puts_bytes { vec![] } else { self.split.clone() };
        let r = self.at_place(p, at, if let Access::Load = what { &gives } else { &[] }, |s, root, r| match what {
            Access::Load if split.contains(&r) => {
                let v = s.b.ins(Inst::AtomicLoad(Type::I32, root, RELAXED));
                vec![if ty == Type::F32 { s.b.cast(CastOp::Bitcast, ty, v) } else { v }]
            }
            Access::Store(v) if split.contains(&r) => {
                let v = if s.b.f.ty(v) == Type::F32 { s.b.cast(CastOp::Bitcast, Type::I32, v) } else { v };
                s.b.emit(Inst::AtomicStore(v, root, RELAXED));
                vec![]
            }
            Access::Load => vec![s.b.ins(Inst::Load(ty, root, 0, m))],
            Access::Store(v) => {
                s.b.emit(Inst::Store(v, root, 0, m));
                vec![]
            }
        })?;
        Ok(r.first().copied().unwrap_or(Value::NONE))
    }
    fn word_at(&mut self, p: Value) -> Spot {
        if let Some(form) = &self.forms[p] {
            return Spot::Formed(form.disp);
        }
        let at = self.low(p);
        Spot::Word(if self.places.of[p].in_bytes { self.s.with(BinOp::LShr, at, 2) } else { at })
    }
    fn byte_at(&mut self, p: Value, o: i64) -> Value {
        let at = self.low(p);
        let at = if self.places.of[p].in_bytes { at } else { self.s.with(BinOp::Shl, at, 2) };
        if o == 0 { at } else { self.s.with(BinOp::Add, at, o) }
    }
    fn places_of_words(&mut self, p: Value, o: i64, aligned: bool) -> Option<Box<dyn Fn(&mut Words, i64) -> Spot>> {
        if let Some(form) = &self.forms[p]
            && o % 4 == 0
            && i32::try_from((form.disp + o / 4) * 4 + 1024).is_ok()
        {
            let at = form.disp + o / 4;
            return Some(Box::new(move |_, k| Spot::Formed(at + k)));
        }
        if !self.places.of[p].in_bytes && o % 4 == 0 {
            let at = self.low(p);
            return Some(Box::new(move |s, k| Spot::Word(if o / 4 + k == 0 { at } else { s.with(BinOp::Add, at, o / 4 + k) })));
        }
        if aligned {
            let at = self.byte_at(p, o);
            let at = self.s.with(BinOp::LShr, at, 2);
            return Some(Box::new(move |s, k| Spot::Word(if k == 0 { at } else { s.with(BinOp::Add, at, k) })));
        }
        None
    }

    fn part_from(&mut self, p: Value, at: Value, bits: u32, aligned: bool) -> Answer<Value> {
        let index = self.s.with(BinOp::LShr, at, 2);
        let low = self.word(p, Spot::Word(index), Type::I32, Access::Load)?;
        let sh = self.s.with(BinOp::And, at, 3);
        let sh = self.s.with(BinOp::Shl, sh, 3);
        let first = self.s.bin(BinOp::LShr, low, sh);
        if aligned || bits == 8 {
            return Ok(first);
        }
        let last = self.s.with(BinOp::Add, at, bits as i64 / 8 - 1);
        let index = self.s.with(BinOp::LShr, last, 2);
        let high = self.word(p, Spot::Word(index), Type::I32, Access::Load)?;
        let high = self.s.with(BinOp::Shl, high, 1);
        let rest = self.s.with(BinOp::Xor, sh, 31);
        let high = self.s.bin(BinOp::Shl, high, rest);
        Ok(self.s.or(first, high))
    }
    fn part_to(&mut self, p: Value, at: Value, v: Value, bits: u32, aligned: bool) -> Answer<()> {
        if self.puts_bytes && !self.places.lost[p] && matches!(self.places.of[p].roots[..], [Root::Param(_)]) {
            let root = self.root(self.places.of[p].roots[0]);
            let of = |v: Value| self.s.b.f.ty(v);
            let g = declared(self.calls, PUT[bits as usize / 16], &[of(root), Type::I32, Type::I32], &[], false);
            self.s.b.call(Callee::Func(g), &[], &[root, at, v]);
            return Ok(());
        }
        let mask = if bits == 32 { -1 } else { (1i64 << bits) - 1 };
        let v = self.s.with(BinOp::And, v, mask);
        let index = self.s.with(BinOp::LShr, at, 2);
        let sh = self.s.with(BinOp::And, at, 3);
        let sh = self.s.with(BinOp::Shl, sh, 3);
        let mask = self.s.int(mask);
        let own = self.s.bin(BinOp::Shl, mask, sh);
        let put = self.s.bin(BinOp::Shl, v, sh);
        self.merge(p, index, own, put)?;
        if aligned || bits == 8 {
            return Ok(());
        }
        let last = self.s.with(BinOp::Add, at, bits as i64 / 8 - 1);
        let index = self.s.with(BinOp::LShr, last, 2);
        let rest = self.s.with(BinOp::Xor, sh, 31);
        let down = |s: &mut Self, x: Value| {
            let half = s.s.with(BinOp::LShr, x, 1);
            s.s.bin(BinOp::LShr, half, rest)
        };
        let (own, put) = (down(self, mask), down(self, v));
        self.merge(p, index, own, put)
    }
    fn merge(&mut self, p: Value, index: Value, own: Value, put: Value) -> Answer<()> {
        let split = self.split.clone();
        self.at_place(p, Spot::Word(index), &[], |s, root, r| {
            if split.contains(&r) {
                let old = s.b.ins(Inst::AtomicLoad(Type::I32, root, RELAXED));
                let other = s.xor(old, put);
                let turned = s.and(other, own);
                s.b.ins(Inst::AtomicRmw(RmwOp::Xor, root, turned, RELAXED));
                return vec![];
            }
            let old = s.b.load(Type::I32, root, 0);
            let kept = s.bin(BinOp::AndNot, old, own);
            let new = s.or(kept, put);
            s.b.store(new, root, 0);
            vec![]
        })?;
        Ok(())
    }

    fn load(&mut self, ty: Type, p: Value, o: i32, m: Mem) -> Answer<Vec<Part>> {
        let bytes = if ty.scalar() == Type::B1 { ty.lanes() } else { ty.bytes() };
        if bytes % 4 == 0
            && ty.scalar() != Type::B1
            && let Some(at) = self.places_of_words(p, o as i64, m.align_log2 >= 2)
        {
            if ty.scalar() == Type::F32 {
                return (0..ty.lanes() as i64)
                    .map(|k| {
                        let index = at(&mut self.s, k);
                        Ok(Part { ty: Type::F32, lo: self.word(p, index, Type::F32, Access::Load)?, hi: Value::NONE })
                    })
                    .collect();
            }
            let words = (0..bytes as i64 / 4)
                .map(|k| {
                    let index = at(&mut self.s, k);
                    self.word(p, index, Type::I32, Access::Load)
                })
                .collect::<Answer<Vec<_>>>()?;
            return Ok(self.unpacked(ty, &words));
        }
        let one = ty.scalar();
        let bits = if one == Type::B1 { 8 } else { one.scalar_bits() };
        let near = m.align_log2 as u32 >= bits.trailing_zeros() - 3;
        let mut all = vec![];
        for k in 0..ty.lanes() as i64 {
            let at = self.byte_at(p, o as i64 + k * bits as i64 / 8);
            all.push(if bits == 64 {
                let lo = self.part_from(p, at, 32, false)?;
                let at = self.s.with(BinOp::Add, at, 4);
                Part { ty: one, lo, hi: self.part_from(p, at, 32, false)? }
            } else {
                let lo = self.part_from(p, at, bits, near)?;
                let lo = match one {
                    Type::F32 => self.s.b.cast(CastOp::Bitcast, one, lo),
                    Type::B1 => {
                        let bit = self.s.with(BinOp::And, lo, 1);
                        self.s.is(Cc::Ne, bit, 0)
                    }
                    _ => lo,
                };
                Part { ty: one, lo, hi: Value::NONE }
            });
        }
        Ok(all)
    }
    fn store(&mut self, v: Value, p: Value, o: i32, m: Mem) -> Answer<()> {
        let ty = self.old.ty(v);
        let lanes = self.of(v).to_vec();
        if ty.scalar() != Type::B1
            && ty.bytes() % 4 == 0
            && let Some(at) = self.places_of_words(p, o as i64, m.align_log2 >= 2)
        {
            let words = if ty.scalar() == Type::F32 { lanes.iter().map(|l| l.lo).collect() } else { self.packed_parts(&lanes) };
            for (k, w) in words.into_iter().enumerate() {
                let index = at(&mut self.s, k as i64);
                self.word(p, index, self.s.b.f.ty(w), Access::Store(w))?;
            }
            return Ok(());
        }
        let one = ty.scalar();
        let bits = if one == Type::B1 { 8 } else { one.scalar_bits() };
        let near = m.align_log2 as u32 >= bits.trailing_zeros() - 3;
        for (k, l) in lanes.iter().enumerate() {
            let at = self.byte_at(p, o as i64 + k as i64 * bits as i64 / 8);
            match one {
                Type::I64 => {
                    self.part_to(p, at, l.lo, 32, false)?;
                    let at = self.s.with(BinOp::Add, at, 4);
                    self.part_to(p, at, l.hi, 32, false)?;
                }
                Type::F32 => {
                    let v = self.s.bits(l.lo);
                    self.part_to(p, at, v, 32, near)?;
                }
                Type::B1 => {
                    let v = self.s.count(l.lo);
                    self.part_to(p, at, v, 8, true)?;
                }
                _ => self.part_to(p, at, l.lo, bits, near)?,
            }
        }
        Ok(())
    }

    fn counted(&mut self, n: Value, mut f: impl FnMut(&mut Self, Value) -> Answer<()>) -> Answer<()> {
        let (head, p) = self.s.join(1);
        let (body, end) = (self.s.b.block(), self.s.b.block());
        let zero = self.s.int(0);
        self.s.b.jump(head, &[zero]);
        self.s.b.switch_to(head);
        let more = self.s.cmp(Cc::Ult, p[0], n);
        self.s.b.br(more, body, &[], end, &[]);
        self.s.b.switch_to(body);
        f(self, p[0])?;
        let next = self.s.with(BinOp::Add, p[0], 1);
        self.s.b.jump(head, &[next]);
        self.s.b.switch_to(end);
        Ok(())
    }
    fn copy(&mut self, d: Value, s: Value, n: Value, overlaps: bool) -> Answer<()> {
        let in_words = !self.places.of[d].in_bytes && !self.places.of[s].in_bytes;
        let size = self.old.as_iconst(n);
        let count = self.low(n);
        let near = overlaps && self.places.of[d].roots.iter().any(|r| self.places.of[s].roots.contains(r));
        if in_words
            && let Some(size) = size
            && size % 4 == 0
        {
            let (to, from) = (self.low(d), self.low(s));
            if size <= COPIED_AT_ONCE {
                let mut words = vec![];
                let (from, to) = (self.places_of_words(s, 0, true).unwrap(), self.places_of_words(d, 0, true).unwrap());
                for k in 0..size / 4 {
                    let at = from(&mut self.s, k);
                    words.push(self.word(s, at, Type::I32, Access::Load)?);
                }
                for (k, w) in words.into_iter().enumerate() {
                    let at = to(&mut self.s, k as i64);
                    self.word(d, at, Type::I32, Access::Store(w))?;
                }
                return Ok(());
            }
            let count = self.s.int(size / 4);
            let back = near.then(|| self.s.cmp(Cc::Ugt, to, from));
            return self.counted(count, |x, k| {
                let k = x.turned(k, count, back);
                let at = x.s.add(from, k);
                let w = x.word(s, Spot::Word(at), Type::I32, Access::Load)?;
                let at = x.s.add(to, k);
                x.word(d, Spot::Word(at), Type::I32, Access::Store(w)).map(|_| ())
            });
        }
        let (to, from) = (self.byte_at(d, 0), self.byte_at(s, 0));
        let back = near.then(|| self.s.cmp(Cc::Ugt, to, from));
        self.counted(count, |x, k| {
            let k = x.turned(k, count, back);
            let at = x.s.add(from, k);
            let v = x.part_from(s, at, 8, true)?;
            let at = x.s.add(to, k);
            x.part_to(d, at, v, 8, true)
        })
    }
    fn turned(&mut self, k: Value, count: Value, back: Option<Value>) -> Value {
        let Some(back) = back else { return k };
        let last = self.s.with(BinOp::Sub, count, 1);
        let other = self.s.sub(last, k);
        self.s.select(back, other, k)
    }
    fn fill(&mut self, d: Value, v: Value, n: Value) -> Answer<()> {
        let v = self.low(v);
        if !self.places.of[d].in_bytes
            && let Some(size) = self.old.as_iconst(n)
            && size % 4 == 0
        {
            let byte = self.s.with(BinOp::And, v, 255);
            let word = self.s.with(BinOp::Mul, byte, 0x0101_0101);
            let to = self.low(d);
            if size <= COPIED_AT_ONCE {
                let to = self.places_of_words(d, 0, true).unwrap();
                for k in 0..size / 4 {
                    let at = to(&mut self.s, k);
                    self.word(d, at, Type::I32, Access::Store(word))?;
                }
                return Ok(());
            }
            let count = self.s.int(size / 4);
            return self.counted(count, |x, k| {
                let at = x.s.add(to, k);
                x.word(d, Spot::Word(at), Type::I32, Access::Store(word)).map(|_| ())
            });
        }
        let to = self.byte_at(d, 0);
        let count = self.low(n);
        self.counted(count, |x, k| {
            let at = x.s.add(to, k);
            x.part_to(d, at, v, 8, true)
        })
    }
    fn compare_bytes(&mut self, r: Value, a: Value, b: Value, n: Value, only_same: bool) -> Answer<()> {
        let (x, y) = (self.byte_at(a, 0), self.byte_at(b, 0));
        let count = self.low(n);
        let (end, answer) = self.s.join(1);
        let zero = self.s.int(0);
        self.counted(count, |s, k| {
            let at = s.s.add(x, k);
            let p = s.part_from(a, at, 8, true)?;
            let at = s.s.add(y, k);
            let q = s.part_from(b, at, 8, true)?;
            let (p, q) = (s.s.with(BinOp::And, p, 255), s.s.with(BinOp::And, q, 255));
            let same = s.s.cmp(Cc::Eq, p, q);
            let less = s.s.cmp(Cc::Ult, p, q);
            let (minus, one) = (s.s.int(-1), s.s.int(1));
            let order = s.s.select(less, minus, one);
            let next = s.s.b.block();
            s.s.b.br(same, next, &[], end, &[order]);
            s.s.b.switch_to(next);
            Ok(())
        })?;
        self.s.b.jump(end, &[zero]);
        self.s.b.switch_to(end);
        if only_same {
            let same = self.s.is(Cc::Eq, answer[0], 0);
            self.set_one(r, Type::B1, same);
        } else {
            self.set_one(r, Type::I32, answer[0]);
        }
        Ok(())
    }
}

fn parts(ty: Type, values: &[Value]) -> Vec<Part> {
    let one = ty.scalar();
    if one == Type::I64 {
        return values.chunks(2).map(|p| Part { ty: one, lo: p[0], hi: p[1] }).collect();
    }
    values.iter().map(|v| Part { ty: one, lo: *v, hi: Value::NONE }).collect()
}

pub fn declared(m: &mut Module, name: &str, params: &[Type], rets: &[Type], pure_: bool) -> FuncId {
    m.find(name).unwrap_or_else(|| {
        let sig = Sig { params: params.iter().map(|ty| Param::new(*ty)).collect(), rets: rets.to_vec(), ..Sig::default() };
        m.declare(name, sig, FuncAttrs { pure_, cold: name == TROUBLE, ..FuncAttrs::default() })
    })
}

