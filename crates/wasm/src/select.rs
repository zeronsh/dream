use crate::code::{Code, Fun, Num, Op, Var};
use crate::helpers::Helper;
use crate::module::Options;
use crate::op::*;
use crate::prepare::extends_a_load;
use crate::shape::Shape;
use dream_base::{IndexVec, List, Span};
use dream_cpu::Feature;
use dream_ir::{BinOp, Block, Callee, Def, Function, Hint, Inst, InstId, Mem, Module, Sig, Slot, Term, TrapCode, Type, Value};

const DEEPEST_TREE: u32 = 256;
pub const STACK_ALIGN: u32 = 16;
const LARGEST_FRAME_OF_AN_ENTRY: u32 = 1 << 12;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Place {
    Local,
    Stack,
    Tee,
    Again,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    Free,
    Guarded,
    Reads,
    Traps,
    Writes,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Follows {
    Yes,
    No,
}

#[derive(Clone, Debug)]
pub enum End {
    Jump(Block),
    Branch(Block, Block, Follows),
    Table(Vec<Block>, Block),
    Leave,
}

#[derive(Clone, Debug)]
pub struct Piece {
    pub ops: Vec<Op>,
    pub end: End,
}

#[derive(Clone, Debug, Default)]
pub struct Body {
    pub pieces: IndexVec<Block, Option<Piece>>,
    pub vars: Vec<Num>,
    pub params: usize,
    pub vectors: Vec<[u8; 16]>,
    pub frame: u32,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Role {
    Entry,
    Plain,
    Helper,
}

#[derive(Clone, Copy)]
pub enum Held {
    Var(Var),
    Again(Value),
}

pub struct Select<'a> {
    pub m: &'a Module,
    pub f: &'a Function,
    pub trace: bool,
    pub small: bool,
    pub is_brief: bool,
    pub largest_free_offset: i64,
    pub relaxed: bool,
    pub wide: bool,
    pub role: Role,
    pub refused: Option<String>,
    pub body: Body,
    pub ops: Vec<Op>,
    pub span: Span,
    uses: IndexVec<Value, u32>,
    left: IndexVec<Value, u32>,
    place: IndexVec<Value, Place>,
    var: IndexVec<Value, Var>,
    slots: IndexVec<Slot, u32>,
    failed: IndexVec<Block, Vec<(Value, (Num, u8))>>,
    pub frame: Option<Var>,
    before: Option<Var>,
    moves_stack: bool,
}

pub fn select(m: &Module, f: &Function, options: &Options, role: Role) -> Result<Body, String> {
    let mut uses = IndexVec::from_elem(0, f.values.len());
    for b in f.blocks.iter() {
        for &i in &b.insts {
            f.operands(&f.insts[i].op, |v| uses[v] += 1);
        }
        f.term_operands(&b.term, |v| uses[v] += 1);
    }
    let n = f.values.len();
    let mut s = Select {
        m,
        f,
        trace: options.map.is_some(),
        small: options.small,
        is_brief: false,
        largest_free_offset: options.first_address() as i64,
        relaxed: options.features.has(Feature::RelaxedSimd),
        wide: options.features.has(Feature::WideArithmetic),
        role,
        refused: None,
        body: Body { pieces: IndexVec::from_raw(vec![None; f.blocks.len()]), ..Body::default() },
        ops: vec![],
        span: Span::NONE,
        uses,
        left: IndexVec::from_elem(0, n),
        place: IndexVec::from_elem(Place::Local, n),
        var: IndexVec::from_elem(Var(u32::MAX), n),
        slots: IndexVec::new(),
        failed: IndexVec::from_elem(vec![], f.blocks.len()),
        frame: None,
        moves_stack: false,
        before: None,
    };
    for &p in &f.blocks[Function::ENTRY].params {
        s.var_of(p);
    }
    s.body.params = s.body.vars.len();
    if role == Role::Entry && options.starts_with_a_check {
        s.check_that_it_fuses();
    }
    s.enter();
    let loops = (options.small || f.attrs.is_small()).then(|| crate::prepare::loops(f).1);
    for b in dream_ir::cfg::reverse_postorder(f) {
        s.is_brief = loops.as_ref().is_some_and(|l| l.depth(b) == 0);
        s.block(b);
    }
    match s.refused {
        Some(why) => Err(why),
        None => Ok(s.body),
    }
}

pub fn is_again(op: &Inst) -> bool {
    matches!(op, Inst::Iconst(..) | Inst::Fconst(..) | Inst::Vconst(..) | Inst::GlobalAddr(..) | Inst::SlotAddr(..) | Inst::FuncAddr(_) | Inst::ThreadPtr)
}

fn order_of(op: &Inst) -> Order {
    match op {
        Inst::Load(.., m) if m.has(Mem::VOLATILE) => Order::Writes,
        Inst::Check(..) | Inst::Ck(..) => Order::Traps,
        Inst::Load(.., m) if m.has(Mem::INVARIANT) => Order::Guarded,
        Inst::Load(..) | Inst::MemEq(..) | Inst::MemCmp(..) => Order::Reads,
        Inst::Bin(op, ..) if op.is_div() => Order::Guarded,
        _ if op.has_effect() => Order::Writes,
        _ => Order::Free,
    }
}

impl<'a> Select<'a> {
    pub fn refuse(&mut self, why: impl Into<String>) {
        self.refused.get_or_insert(why.into());
        self.put(unreachable_);
    }
    pub fn ty(&self, v: Value) -> Type {
        self.f.ty(v)
    }
    pub fn temp(&mut self, num: Num) -> Var {
        self.body.vars.push(num);
        Var(self.body.vars.len() as u32 - 1)
    }
    pub fn var_of(&mut self, v: Value) -> Var {
        if self.var[v].0 == u32::MAX {
            self.var[v] = self.temp(Num::of(self.f.ty(v)));
        }
        self.var[v]
    }
    pub fn op(&mut self, op: Op) {
        self.ops.push(op);
    }
    pub fn put(&mut self, code: Code) {
        self.ops.push(Op::Plain(code));
    }
    pub fn i32(&mut self, v: i32) {
        self.ops.push(Op::I32(v));
    }
    pub fn i64(&mut self, v: i64) {
        self.ops.push(Op::I64(v));
    }
    pub fn get(&mut self, v: Var) {
        self.ops.push(Op::Get(v));
    }
    pub fn set(&mut self, v: Var) {
        self.ops.push(Op::Set(v));
    }
    pub fn keep(&mut self, num: Num) -> Var {
        let v = self.temp(num);
        self.ops.push(Op::Tee(v));
        v
    }
    pub fn stash(&mut self, num: Num) -> Var {
        let v = self.temp(num);
        self.ops.push(Op::Set(v));
        v
    }
    pub fn helper(&mut self, h: Helper) {
        self.ops.push(Op::Call(Fun::Helper(h as u8)));
    }
    pub fn is_again_here(&self, v: Value) -> bool {
        self.place[v] == Place::Again
    }
    pub fn is_inline(&self, v: Value) -> bool {
        self.place[v] == Place::Stack
    }
    pub fn inlined(&self, v: Value) -> Option<Inst> {
        if self.is_inline(v) { self.f.def_inst(v) } else { None }
    }

    fn check_that_it_fuses(&mut self) {
        let near_one = 1.0 + f64::EPSILON;
        for x in [near_one, near_one, -near_one * near_one] {
            self.op(Op::F64(x.to_bits()));
            self.put(f64x2_splat);
        }
        self.put(f64x2_relaxed_madd);
        self.op(Op::Lane(f64x2_extract_lane, 0));
        self.op(Op::F64(0));
        self.put(f64_eq);
        self.op(Op::TrapIf(TrapCode::Unfit, Span::NONE));
    }
    fn enter(&mut self) {
        let mut size = 0u32;
        let mut align = STACK_ALIGN;
        let mut uses = vec![0u64; self.f.slots.len()];
        for b in self.f.blocks.iter() {
            for i in &b.insts {
                if let Inst::SlotAddr(s, _) = self.f.insts[*i].op {
                    uses[s.0 as usize] += 1;
                }
            }
        }
        let mut order: Vec<(Slot, u64)> = self.f.slots.iter().enumerate().map(|(k, s)| (Slot(k as u32), (uses[k] << 32) / s.size.max(1) as u64)).collect();
        order.sort_by_key(|s| std::cmp::Reverse(s.1));
        self.slots = IndexVec::from_elem(0, self.f.slots.len());
        for (k, _) in order {
            let s = &self.f.slots[k];
            align = align.max(1 << s.align_log2);
            size = size.next_multiple_of(1 << s.align_log2);
            self.slots[k] = size;
            size += s.size;
        }
        if self.f.slots.is_empty() {
            return;
        }
        let size = size.next_multiple_of(STACK_ALIGN);
        let whole = size.saturating_add(align - STACK_ALIGN);
        self.body.frame = whole;
        if self.role != Role::Entry || size > LARGEST_FRAME_OF_AN_ENTRY {
            self.op(Op::GetStack);
            self.op(Op::StackLimit);
            self.put(i32_sub);
            self.i32(whole as i32);
            self.put(i32_lt_u);
            let place = self.f.spans.iter().copied().find(|s| !s.is_none()).unwrap_or(Span::NONE);
            self.op(Op::TrapIf(TrapCode::StackOverflow, place));
        }
        self.op(Op::GetStack);
        if align > STACK_ALIGN {
            self.before = Some(self.keep(Num::I32));
        }
        self.i32(size as i32);
        self.put(i32_sub);
        if align > STACK_ALIGN {
            self.i32(-(align as i32));
            self.put(i32_and);
        }
        let frame = self.keep(Num::I32);
        self.frame = Some(frame);
        self.moves_stack = self.f.blocks.iter().any(|b| matches!(b.term, Term::Invoke { .. } | Term::TailCall(..)) || b.insts.iter().any(|i| matches!(self.f.insts[*i].op, Inst::Call(..))));
        self.op(if self.moves_stack { Op::SetStack } else { Op::Plain(drop) });
    }
    fn leave(&mut self) {
        let Some(frame) = self.frame.filter(|_| self.moves_stack) else { return };
        match self.before {
            Some(before) => self.get(before),
            None => {
                self.get(frame);
                self.i32(self.body.frame as i32);
                self.put(i32_add);
            }
        }
        self.op(Op::SetStack);
    }
    pub fn slot(&self, s: Slot, o: i32) -> i64 {
        self.slots[s] as i64 + o as i64
    }

    fn block(&mut self, b: Block) {
        let f = self.f;
        let insts = &f.blocks[b].insts;
        let roots = self.arrange(b, insts);
        for (v, (num, n)) in std::mem::take(&mut self.failed[b]) {
            self.op(Op::GetHidden(num, n));
            let x = self.var_of(v);
            self.set(x);
        }
        for i in roots {
            self.mark(f.spans[i]);
            self.root(i);
        }
        self.mark(f.blocks[b].term_span);
        let end = self.finish(&f.blocks[b].term);
        let ops = std::mem::take(&mut self.ops);
        self.body.pieces[b] = Some(Piece { ops, end });
    }
    fn mark(&mut self, span: Span) {
        self.span = span;
        if self.trace && !span.is_none() {
            self.op(Op::At(span));
        }
    }

    fn arrange(&mut self, b: Block, insts: &[InstId]) -> Vec<InstId> {
        let f = self.f;
        let mut a = Arrange { s: self, writes: vec![], traps: vec![], reads: vec![], guarded: vec![], placed: vec![false; insts.len()], insts };
        a.start(&f.blocks[b].term);
        a.operands_of_term(&f.blocks[b].term);
        let mut roots = vec![];
        for k in (0..insts.len()).rev() {
            if a.placed[k] {
                continue;
            }
            a.placed[k] = true;
            if is_again(&f.insts[insts[k]].op) {
                a.s.place[f.insts[insts[k]].first] = Place::Again;
                continue;
            }
            roots.push(insts[k]);
            a.operands(&f.insts[insts[k]].op, 0);
        }
        roots.reverse();
        roots
    }

    pub fn emit(&mut self, v: Value) {
        match self.place[v] {
            Place::Local => {
                let x = self.var_of(v);
                self.get(x);
            }
            Place::Stack => self.make(v),
            Place::Tee => {
                self.make(v);
                self.place[v] = Place::Local;
                let x = self.var_of(v);
                self.op(Op::Tee(x));
            }
            Place::Again => match self.f.def_inst(v).unwrap() {
                Inst::Iconst(Type::I64, c) => self.i64(c),
                Inst::Iconst(_, c) => self.i32(c as i32),
                Inst::Fconst(Type::F32, c) => self.op(Op::F32(c as u32)),
                Inst::Fconst(_, c) => self.op(Op::F64(c)),
                Inst::Vconst(_, c) => {
                    let mut bytes = [0; 16];
                    let given = &self.f.consts[c];
                    bytes[..given.len()].copy_from_slice(given);
                    self.vector(bytes);
                }
                Inst::GlobalAddr(g, o) => self.op(Op::Global(g, o)),
                Inst::FuncAddr(g) => self.op(Op::Func(g)),
                Inst::ThreadPtr => self.op(Op::ThreadBlock),
                Inst::SlotAddr(s, o) => {
                    let at = self.slot(s, o);
                    self.get(self.frame.unwrap());
                    if at != 0 {
                        self.i32(at as i32);
                        self.put(i32_add);
                    }
                }
                _ => unreachable!(),
            },
        }
    }
    pub fn vector(&mut self, bytes: [u8; 16]) {
        self.body.vectors.push(bytes);
        self.op(Op::V128(self.body.vectors.len() as u32 - 1));
    }
    pub fn shuffle(&mut self, lanes: [u8; 16]) {
        self.body.vectors.push(lanes);
        self.op(Op::Shuffle(self.body.vectors.len() as u32 - 1));
    }
    pub fn hold(&mut self, v: Value) -> Held {
        let place = self.place[v];
        self.emit(v);
        match place {
            Place::Again => Held::Again(v),
            Place::Stack => Held::Var(self.keep(Num::of(self.ty(v)))),
            _ => Held::Var(self.var_of(v)),
        }
    }
    pub fn held(&mut self, h: Held) {
        match h {
            Held::Var(x) => self.get(x),
            Held::Again(v) => self.emit(v),
        }
    }
    fn make(&mut self, v: Value) {
        let Def::Inst(i, 0) = self.f.values[v].def else { unreachable!() };
        let span = self.span;
        self.mark(self.f.spans[i]);
        self.value(v, &self.f.insts[i].op);
        self.mark(span);
    }

    fn root(&mut self, i: InstId) {
        let n = self.f.insts[i];
        match n.count {
            0 => self.effect(&n.op),
            1 => {
                self.value(n.first, &n.op);
                if self.uses[n.first] == 0 {
                    self.put(drop);
                } else {
                    let x = self.var_of(n.first);
                    self.set(x);
                }
            }
            _ => self.several(&n.op, n.results().collect()),
        }
    }
    pub fn result(&mut self, v: Value) {
        if self.uses[v] == 0 {
            self.put(drop);
        } else {
            let x = self.var_of(v);
            self.set(x);
        }
    }

    pub fn call(&mut self, callee: Callee, args: List<Value>) {
        let f = self.f;
        for v in &f.vals[args] {
            self.emit(*v);
        }
        match callee {
            Callee::Func(g) => self.call_direct(g),
            Callee::Indirect(p, s) => {
                self.emit(p);
                self.op(Op::CallIndirect(s));
            }
        }
    }
    fn call_direct(&mut self, g: dream_ir::FuncId) {
        match dream_obj::extern_of(&self.m.decls[g].name) {
            Some((name, Some("wasm"))) => match name {
                "memory.size" => self.op(Op::MemorySize),
                "memory.grow" => self.op(Op::MemoryGrow),
                "stack.get" => self.op(Op::GetStack),
                "stack.set" => self.op(Op::SetStack),
                _ => self.refuse(format!("the engine has no instruction `{name}`")),
            },
            _ => self.op(Op::Call(Fun::Module(g))),
        }
    }

    fn results(&mut self, list: List<Value>, places: &[u32], shape: &Shape, sig: &Sig, flag: i32) {
        let f = self.f;
        let list = &f.vals[list];
        if sig.errs.is_none() {
            for v in list {
                self.emit(*v);
            }
            return;
        }
        for (k, num) in shape.types.iter().enumerate() {
            match places.iter().position(|p| *p as usize == k) {
                Some(at) => self.emit(list[at]),
                None => self.nothing(*num),
            }
        }
        if flag != 0 {
            let aside = |p: u32| (p as usize).checked_sub(shape.types.len()).map(|k| shape.aside[k]);
            list.iter().zip(places).filter(|(_, p)| aside(**p).is_some()).for_each(|(v, _)| self.emit(*v));
            shape.aside.iter().rev().for_each(|(num, n)| self.op(Op::SetHidden(*num, *n)));
        }
        self.i32(flag);
    }
    pub fn nothing(&mut self, num: Num) {
        match num {
            Num::I32 => self.i32(0),
            Num::I64 => self.i64(0),
            Num::F32 => self.op(Op::F32(0)),
            Num::F64 => self.op(Op::F64(0)),
            Num::V128 => self.vector([0; 16]),
        }
    }

    fn finish(&mut self, t: &Term) -> End {
        let f = self.f;
        match *t {
            Term::None => unreachable!("a block without an end"),
            Term::Jump(t) => {
                let args = &f.vals[t.args];
                let params = &f.blocks[t.block].params;
                for v in args {
                    self.emit(*v);
                }
                for p in params.iter().rev() {
                    let x = self.var_of(*p);
                    self.set(x);
                }
                End::Jump(t.block)
            }
            Term::Br { cond, then, els, hint } => {
                self.emit(cond);
                let seldom = |t: Block| f.blocks[t].cold || matches!(f.blocks[t].term, Term::Trap(_) | Term::Unreachable | Term::Fail(_));
                let yes = match hint {
                    Hint::Likely => true,
                    Hint::Unlikely => false,
                    Hint::None => !seldom(then.block) || seldom(els.block),
                };
                End::Branch(then.block, els.block, if yes { Follows::Yes } else { Follows::No })
            }
            Term::Switch { val, cases, default } => {
                self.emit(val);
                let cases = &f.cases[cases];
                let last = cases.last().map_or(0, |c| c.0) as usize;
                let mut table = vec![default.block; last + 1];
                cases.iter().for_each(|(k, t)| table[*k as usize] = t.block);
                End::Table(table, default.block)
            }
            Term::Ret(l) => {
                let shape = Shape::of(&f.sig);
                self.results(l, &shape.rets, &shape, &f.sig, 0);
                self.leave();
                self.put(return_);
                End::Leave
            }
            Term::Fail(l) => {
                let shape = Shape::of(&f.sig);
                self.results(l, &shape.errs, &shape, &f.sig, 1);
                self.leave();
                self.put(return_);
                End::Leave
            }
            Term::Invoke { callee, args, ok, err } => {
                self.call(callee, args);
                let shape = Shape::of(self.m.callee_sig(callee));
                let (oks, errs) = (f.blocks[ok.block].params.clone(), f.blocks[err.block].params.clone());
                let flag = if shape.types.is_empty() { None } else { Some(self.stash(Num::I32)) };
                for (k, num) in shape.types.iter().enumerate().rev() {
                    let wanted = |places: &[u32], params: &[Value]| places.iter().position(|p| *p as usize == k).map(|at| params[at]).filter(|v| self.uses[*v] > 0);
                    let (a, b) = (wanted(&shape.rets, &oks), wanted(&shape.errs, &errs));
                    if a.is_none() && b.is_none() {
                        self.put(drop);
                        continue;
                    }
                    let x = self.stash(*num);
                    for v in [a, b].into_iter().flatten() {
                        self.var[v] = x;
                    }
                }
                for (p, v) in shape.errs.iter().zip(&errs).filter(|(_, v)| self.uses[**v] > 0) {
                    if let Some(k) = (*p as usize).checked_sub(shape.types.len()) {
                        self.failed[err.block].push((*v, shape.aside[k]));
                    }
                }
                if let Some(flag) = flag {
                    self.get(flag);
                }
                End::Branch(err.block, ok.block, Follows::No)
            }
            Term::TailCall(callee, args) => {
                for v in &f.vals[args] {
                    self.emit(*v);
                }
                match callee {
                    Callee::Func(g) => {
                        self.leave();
                        self.op(Op::ReturnCall(Fun::Module(g)));
                    }
                    Callee::Indirect(p, s) => {
                        self.emit(p);
                        self.leave();
                        self.op(Op::ReturnCallIndirect(s));
                    }
                }
                End::Leave
            }
            Term::Trap(code) => {
                self.op(Op::Trap(code, self.span));
                End::Leave
            }
            Term::Unreachable => {
                self.put(unreachable_);
                End::Leave
            }
        }
    }
}

struct Arrange<'s, 'a> {
    s: &'s mut Select<'a>,
    insts: &'s [InstId],
    writes: Vec<u32>,
    traps: Vec<u32>,
    reads: Vec<u32>,
    guarded: Vec<u32>,
    placed: Vec<bool>,
}

impl Arrange<'_, '_> {
    fn start(&mut self, end: &Term) {
        let f = self.s.f;
        for (k, &i) in self.insts.iter().enumerate() {
            let op = &f.insts[i].op;
            match order_of(op) {
                Order::Free => {}
                Order::Writes => self.writes.push(k as u32),
                Order::Traps => self.traps.push(k as u32),
                Order::Reads => self.reads.push(k as u32),
                Order::Guarded => self.guarded.push(k as u32),
            }
            f.operands(op, |v| self.s.left[v] += 1);
        }
        f.term_operands(end, |v| self.s.left[v] += 1);
    }
    fn position(&self, i: InstId) -> Option<usize> {
        let k = i.0.wrapping_sub(self.insts.first()?.0) as usize;
        debug_assert!(self.insts.get(k).is_none_or(|j| *j == i));
        (k < self.insts.len()).then_some(k)
    }
    fn operands(&mut self, op: &Inst, depth: u32) {
        let f = self.s.f;
        let mut list = vec![];
        match *op {
            Inst::Store(v, p, ..) | Inst::AtomicStore(v, p, _) => list.extend([p, v]),
            Inst::Select(c, a, b) => list.extend([a, b, c]),
            Inst::Bin(BinOp::FMin | BinOp::FMax, a, b) if f.ty(a).is_vector() => list.extend([b, a]),
            Inst::Call(Callee::Indirect(p, _), args) => {
                list.extend_from_slice(&f.vals[args]);
                list.push(p);
            }
            _ => f.operands(op, |v| list.push(v)),
        }
        self.visit(&list, depth);
    }
    fn operands_of_term(&mut self, t: &Term) {
        let f = self.s.f;
        let mut list = vec![];
        match *t {
            Term::Invoke { callee, args, .. } | Term::TailCall(callee, args) => {
                list.extend_from_slice(&f.vals[args]);
                if let Callee::Indirect(p, _) = callee {
                    list.push(p);
                }
            }
            Term::Ret(l) | Term::Fail(l) if f.sig.errs.is_some() => {
                let shape = Shape::of(&f.sig);
                let places = if matches!(t, Term::Ret(_)) { &shape.rets } else { &shape.errs };
                let mut order: Vec<usize> = (0..places.len()).collect();
                order.sort_by_key(|k| places[*k]);
                list.extend(order.into_iter().map(|k| f.vals[l][k]));
            }
            _ => f.term_operands(t, |v| list.push(v)),
        }
        self.visit(&list, 0);
    }
    fn visit(&mut self, list: &[Value], depth: u32) {
        for v in list.iter().rev() {
            self.operand(*v, depth);
        }
    }
    fn operand(&mut self, v: Value, depth: u32) {
        let f = self.s.f;
        self.s.left[v] -= 1;
        let Def::Inst(i, _) = f.values[v].def else { return };
        let n = f.insts[i];
        if is_again(&n.op) {
            self.s.place[v] = Place::Again;
            return;
        }
        let Some(k) = self.position(i) else { return };
        if self.s.left[v] != 0 || n.count != 1 || depth > DEEPEST_TREE || !self.can_move(k, order_of(&n.op)) || self.leaves_its_load(&n.op) {
            return;
        }
        self.placed[k] = true;
        self.s.place[v] = if self.s.uses[v] == 1 { Place::Stack } else { Place::Tee };
        self.operands(&n.op, depth + 1);
    }
    fn leaves_its_load(&mut self, op: &Inst) -> bool {
        let f = self.s.f;
        let Some(from) = extends_a_load(f, op).filter(|v| self.s.left[*v] == 1) else { return false };
        let Def::Inst(i, _) = f.values[from].def else { return false };
        self.position(i).is_some_and(|k| !self.can_move(k, order_of(&f.insts[i].op)))
    }
    fn can_move(&mut self, k: usize, order: Order) -> bool {
        let placed = &self.placed;
        let last = |list: &mut Vec<u32>| {
            while list.last().is_some_and(|k| placed[*k as usize]) {
                list.pop();
            }
            list.last().copied().map_or(-1, |k| k as i64)
        };
        let k = k as i64;
        match order {
            Order::Free | Order::Guarded => true,
            Order::Reads => last(&mut self.writes) < k,
            Order::Writes | Order::Traps => [&mut self.writes, &mut self.traps, &mut self.reads, &mut self.guarded].into_iter().all(|list| last(list) <= k),
        }
    }
}
