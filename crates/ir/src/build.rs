//! Cursor-style construction of function bodies.

use crate::*;

pub struct Builder<'a> {
    pub f: &'a mut Function,
    pub cur: Block,
    /// Attached to every instruction emitted.
    pub span: Span,
}

impl<'a> Builder<'a> {
    /// Starts a body: creates the entry block and its parameters from `f.sig`.
    pub fn start(f: &'a mut Function) -> Builder<'a> {
        debug_assert!(f.blocks.is_empty());
        let b = f.add_block();
        for i in 0..f.sig.params.len() {
            let ty = f.sig.params[i].ty;
            f.add_param(b, ty);
        }
        Builder { f, cur: b, span: Span::NONE }
    }
    pub fn at(f: &'a mut Function, b: Block) -> Builder<'a> {
        Builder { f, cur: b, span: Span::NONE }
    }
    pub fn param(&self, i: usize) -> Value {
        self.f.blocks[Function::ENTRY].params[i]
    }
    pub fn block(&mut self) -> Block {
        self.f.add_block()
    }
    pub fn switch_to(&mut self, b: Block) {
        self.cur = b;
    }
    pub fn terminated(&self) -> bool {
        self.f.blocks[self.cur].term != Term::None
    }
    pub fn list(&mut self, v: &[Value]) -> List<Value> {
        self.f.vals.extend(v.iter().copied())
    }
    pub fn target(&mut self, b: Block, args: &[Value]) -> Target {
        Target { block: b, args: self.list(args) }
    }
    pub fn slot(&mut self, size: u32, align: u32) -> Slot {
        self.f.slots.push(SlotData { size, align_log2: align.trailing_zeros() as u8 })
    }
    pub fn vconst(&mut self, ty: Type, bytes: &[u8]) -> Value {
        debug_assert_eq!(bytes.len(), ty.bytes() as usize);
        let c = self.f.consts.push(bytes.into());
        self.ins(Inst::Vconst(ty, c))
    }

    /// Emits an instruction with statically known results; returns the id.
    pub fn emit(&mut self, op: Inst) -> InstId {
        let tys = self.f.result_types(&op).expect("use Builder::call for calls");
        let i = self.f.make_inst(op, tys.as_slice(), self.span);
        debug_assert!(!self.terminated(), "emitting into terminated {}", self.cur);
        self.f.blocks[self.cur].insts.push(i);
        i
    }
    /// Emits an instruction and returns its first result.
    #[inline]
    pub fn ins(&mut self, op: Inst) -> Value {
        let i = self.emit(op);
        self.f.insts[i].first
    }
    pub fn ins2(&mut self, op: Inst) -> (Value, Value) {
        let i = self.emit(op);
        let v = self.f.insts[i].first;
        (v, Value(v.0 + 1))
    }
    pub fn call(&mut self, callee: Callee, rets: &[Type], args: &[Value]) -> Vec<Value> {
        let l = self.list(args);
        let i = self.f.make_inst(Inst::Call(callee, l), rets, self.span);
        self.f.blocks[self.cur].insts.push(i);
        self.f.insts[i].results().collect()
    }

    pub fn iconst(&mut self, ty: Type, v: i64) -> Value {
        let v = match ty.scalar_bits() {
            1 => v & 1,
            64 => v,
            b => v << (64 - b) >> (64 - b),
        };
        self.ins(Inst::Iconst(ty, v))
    }
    pub fn i64(&mut self, v: i64) -> Value {
        self.iconst(Type::I64, v)
    }
    pub fn f64(&mut self, v: f64) -> Value {
        self.ins(Inst::Fconst(Type::F64, v.to_bits()))
    }
    pub fn f32(&mut self, v: f32) -> Value {
        self.ins(Inst::Fconst(Type::F32, v.to_bits() as u64))
    }
    pub fn bin(&mut self, op: BinOp, a: Value, b: Value) -> Value {
        self.ins(Inst::Bin(op, a, b))
    }
    pub fn un(&mut self, op: UnOp, a: Value) -> Value {
        self.ins(Inst::Un(op, a))
    }
    pub fn cmp(&mut self, cc: Cc, a: Value, b: Value) -> Value {
        self.ins(Inst::Cmp(cc, a, b))
    }
    pub fn cast(&mut self, op: CastOp, ty: Type, a: Value) -> Value {
        self.ins(Inst::Cast(op, ty, a))
    }
    pub fn load(&mut self, ty: Type, p: Value, off: i32) -> Value {
        self.ins(Inst::Load(ty, p, off, Mem::natural(ty)))
    }
    pub fn store(&mut self, v: Value, p: Value, off: i32) {
        let ty = self.f.ty(v);
        self.emit(Inst::Store(v, p, off, Mem::natural(ty)));
    }
    pub fn addr(&mut self, base: Value, index: Value, scale: u32, disp: i32) -> Value {
        self.ins(Inst::Addr { base, index, scale, disp })
    }

    pub fn term(&mut self, t: Term) {
        let b = &mut self.f.blocks[self.cur];
        debug_assert_eq!(b.term, Term::None, "{} terminated twice", self.cur);
        b.term = t;
        b.term_span = self.span;
    }
    pub fn jump(&mut self, b: Block, args: &[Value]) {
        let t = self.target(b, args);
        self.term(Term::Jump(t));
    }
    pub fn br(&mut self, cond: Value, then: Block, targs: &[Value], els: Block, eargs: &[Value]) {
        let then = self.target(then, targs);
        let els = self.target(els, eargs);
        self.term(Term::Br { cond, then, els, hint: Hint::None });
    }
    pub fn ret(&mut self, v: &[Value]) {
        let l = self.list(v);
        self.term(Term::Ret(l));
    }
    pub fn fail(&mut self, v: &[Value]) {
        let l = self.list(v);
        self.term(Term::Fail(l));
    }
}
