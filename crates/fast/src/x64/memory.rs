use crate::analyze::*;
use crate::machine::*;
use crate::x64::*;
use dream_ir::*;
use dream_obj::Height;
use dream_x64::*;
use dream_x64::Mem;

pub const HELPERS: usize = 4;
const MOVE: usize = 0;
const SET: usize = 1;
const EQUAL: usize = 2;
const COMPARE: usize = 3;
const HELPER_CLOBBERS: RegSet = RegSet::of(&[Reg::RAX, Reg::RCX, Reg::RDX, Reg::RSI, Reg::RDI]);
const INLINE_COPY: i64 = 128;
const WORD_COPY: i64 = 3;

impl Memory for Compiler64<'_> {
    fn store(&mut self, x: Value, p: Value, off: i32) {
        let ty = self.inf(x).ty;
        let i = *self.inf(x);
        if self.reg_of(x).is_none() {
            let sz = Sz::of(ty);
            let imm = match i.kind {
                Kind::Iconst if i.aux == i.aux as i32 as i64 => Some((sz, i.aux as i32)),
                Kind::Fconst if ty == Type::F32 => Some((Sz::D, i.aux as i32)),
                Kind::Fconst if i.aux == i.aux as i32 as i64 => Some((Sz::Q, i.aux as i32)),
                _ => None,
            };
            if let Some((sz, c)) = imm {
                let m = self.addr_of(p, off);
                self.a.mov_store_imm(sz, m, c);
                self.release(x);
                return self.release(p);
            }
        }
        let r = self.reg(x);
        let m = self.addr_of(p, off);
        if ty.is_gpr() {
            self.a.mov_store(Sz::of(ty), m, r);
        } else {
            self.store_vec(m, ty, r);
        }
        self.release(x);
        self.release(p);
    }
    fn atomic_store(&mut self, x: Value, p: Value, o: Order) {
        if o != Order::SeqCst {
            return self.store(x, p, 0);
        }
        let ty = self.inf(x).ty;
        if !ty.is_gpr() {
            self.store(x, p, 0);
            return self.a.mfence();
        }
        let m = self.addr_of(p, 0);
        let t = self.gpr_temp();
        match self.reg_of(x) {
            Some(r) => self.a.mov(Sz::Q, t, r),
            None => self.materialize(x, t),
        }
        self.a.xchg(Sz::of(ty), m, t);
        self.release(x);
        self.release(p);
    }
    fn atomic_rmw(&mut self, v: Value, op: RmwOp, p: Value, x: Value, _: Order) {
        let ty = self.inf(v).ty;
        assert!(ty.is_gpr(), "atomic {op} needs an integer or pointer in @{}", self.m.decls[self.id].name);
        let sz = Sz::of(ty);
        let op = if ty == Type::B1 && matches!(op, RmwOp::Add | RmwOp::Sub) { RmwOp::Xor } else { op };
        match op {
            RmwOp::Add | RmwOp::Sub | RmwOp::Xchg => {
                let m = self.addr_of(p, 0);
                let d = self.take(x, v);
                if op == RmwOp::Sub {
                    self.a.unary(Un1::Neg, sz.at_least_d(), d);
                }
                if op == RmwOp::Xchg {
                    self.a.xchg(sz, m, d);
                } else {
                    self.a.lock();
                    self.a.xadd(sz, m, d);
                }
                self.release(p);
                self.define(v, d);
            }
            RmwOp::SMin | RmwOp::SMax | RmwOp::UMin | RmwOp::UMax => unreachable!("written as a loop before"),
            RmwOp::And | RmwOp::Or | RmwOp::Xor => {
                let alu = match op {
                    RmwOp::And => Alu::And,
                    RmwOp::Or => Alu::Or,
                    _ => Alu::Xor,
                };
                if self.inf(v).uses == 0 {
                    let m = self.addr_of(p, 0);
                    let r = self.reg(x);
                    self.a.lock();
                    self.a.alu_mr(alu, sz, m, r);
                    self.release(x);
                    return self.release(p);
                }
                self.claim(Reg::RAX);
                let m = self.addr_of(p, 0);
                let r = self.reg(x);
                let t = self.gpr_temp();
                self.a.movzx(sz, Reg::RAX, m);
                let again = self.a.label();
                self.a.bind(again);
                self.a.mov(Sz::Q, t, Reg::RAX);
                self.a.alu(alu, sz.at_least_d(), t, r);
                self.a.lock();
                self.a.cmpxchg(sz, m, t);
                self.a.jcc(Cond::Ne, again);
                self.release(x);
                self.release(p);
                self.define(v, Reg::RAX);
            }
        }
    }
    fn cmpxchg(&mut self, v: Value, p: Value, e: Value, x: Value, _: Order, fused: bool) {
        let ty = self.inf(v).ty;
        assert!(ty.is_gpr(), "cmpxchg needs an integer or pointer in @{}", self.m.decls[self.id].name);
        self.into_fixed(e, Reg::RAX);
        let m = self.addr_of(p, 0);
        let r = self.reg(x);
        self.a.lock();
        self.a.cmpxchg(Sz::of(ty), m, r);
        self.release(e);
        self.release(x);
        self.release(p);
        self.define(v, Reg::RAX);
        self.lock(Reg::RAX);
        let flag = Value(v.0 + 1);
        let hit = Cnd::One(Cond::E);
        if fused {
            self.pending = Some((flag, hit));
        } else if self.inf(flag).uses != 0 {
            self.set_condition(flag, hit);
        }
    }
    fn mem_copy(&mut self, d: Value, s: Value, n: Value, overlaps: bool) {
        if let Some(n0) = self.iconst_of(n)
            && (0..=INLINE_COPY).contains(&n0)
            && (!overlaps || n0 <= 2 * self.chunk(n0.max(1)))
        {
            if n0 > 0 {
                let from = self.addr_of(s, 0);
                let to = self.addr_of(d, 0);
                if n0 <= WORD_COPY {
                    let size = self.chunk(n0);
                    let sz = Sz::of_bytes(size as u32);
                    let last = (n0 - size) as i32;
                    let t = self.gpr_temp();
                    self.a.movzx(sz, t, from);
                    if last != 0 {
                        let u = self.gpr_temp();
                        self.a.movzx(sz, u, from.offset(last));
                        self.a.mov_store(sz, to.offset(last), u);
                    }
                    self.a.mov_store(sz, to, t);
                } else if n0 <= 2 * self.chunk(n0) {
                    let size = self.chunk(n0);
                    self.load_chunk(V14, from, size);
                    if n0 != size {
                        self.load_chunk(V15, from.offset((n0 - size) as i32), size);
                    }
                    self.store_chunk(to, V14, size);
                    if n0 != size {
                        self.store_chunk(to.offset((n0 - size) as i32), V15, size);
                    }
                } else {
                    for (at, size) in self.chunks(n0) {
                        self.load_chunk(V15, from.offset(at as i32), size);
                        self.store_chunk(to.offset(at as i32), V15, size);
                    }
                }
            }
        } else {
            return self.call_helper(MOVE, [d, s, n], [Reg::RDI, Reg::RSI, Reg::RCX]);
        }
        self.release(d);
        self.release(s);
        self.release(n);
    }
    fn mem_set(&mut self, d: Value, b: Value, n: Value) {
        let small = self.iconst_of(n).filter(|n| (0..=INLINE_COPY).contains(n));
        if let Some(n0) = small {
            if n0 > 0 {
                let to = self.addr_of(d, 0);
                let byte = self.iconst_of(b);
                if let (Some(c), 1 | 2 | 4 | 8) = (byte, n0) {
                    let word = (c as u8 as u32 * 0x0101_0101) as i32;
                    if n0 == 8 && c != 0 {
                        self.a.mov_store_imm(Sz::D, to, word);
                        self.a.mov_store_imm(Sz::D, to.offset(4), word);
                    } else {
                        self.a.mov_store_imm(Sz::of_bytes(n0 as u32), to, word);
                    }
                } else {
                    if byte == Some(0) {
                        self.a.v3(vop::VXORPS, L::X, V15, V15, V15);
                    } else {
                        let r = self.reg(b);
                        self.a.v2(vop::VMOVD, L::X, V15, r);
                        self.a.v2(vop::VPBROADCASTB, widest(&self.a).0, V15, V15);
                    }
                    if n0 == 1 {
                        self.a.v_st_imm(vop::VPEXTRB_ST, L::X, to, V15, 0);
                    } else {
                        for (at, size) in self.chunks(n0) {
                            self.store_chunk(to.offset(at as i32), V15, size);
                        }
                    }
                }
            }
        } else {
            return self.call_helper(SET, [d, b, n], [Reg::RDI, Reg::RAX, Reg::RCX]);
        }
        self.release(d);
        self.release(b);
        self.release(n);
    }
    fn mem_eq(&mut self, v: Value, x: Value, y: Value, n: Value) {
        let small = self.iconst_of(n).filter(|n| (0..=64).contains(n));
        let Some(n0) = small else {
            self.call_helper(EQUAL, [x, y, n], [Reg::RDI, Reg::RSI, Reg::RCX]);
            return self.define(v, Reg::RAX);
        };
        if n0 == 0 {
            self.release(x);
            self.release(y);
            self.release(n);
            let d = self.result(v);
            return self.a.mov_imm(d, 1);
        }
        let p = self.addr_of(x, 0);
        let q = self.addr_of(y, 0);
        if n0 <= 16 {
            let size = if n0 >= 8 { 8 } else { self.chunk(n0) };
            let sz = Sz::of_bytes(size as u32);
            let t = self.gpr_temp();
            self.a.movzx(sz, t, p);
            if n0 == size {
                self.a.alu(Alu::Cmp, sz, t, q);
            } else {
                let at = (n0 - size) as i32;
                let u = self.gpr_temp();
                self.a.movzx(sz, u, p.offset(at));
                self.a.alu(Alu::Xor, sz, t, q);
                self.a.alu(Alu::Xor, sz, u, q.offset(at));
                self.a.alu(Alu::Or, sz.at_least_d(), t, u);
            }
        } else {
            let mut first = true;
            for (at, size) in self.chunks(n0) {
                let l = if size == 32 { L::Y } else { L::X };
                let r = if first { V14 } else { V15 };
                self.a.v2(vop::VMOVUPS, l, r, p.offset(at as i32));
                self.a.v3(vop::VPXOR, l, r, r, q.offset(at as i32));
                if !first {
                    self.a.v3(vop::VPOR, l, V14, V14, V15);
                }
                first = false;
            }
            self.a.v2(vop::VPTEST, if n0 >= 32 { widest(&self.a).0 } else { L::X }, V14, V14);
        }
        self.release(x);
        self.release(y);
        self.release(n);
        self.set_condition(v, Cnd::One(Cond::E));
    }
    fn mem_cmp(&mut self, v: Value, x: Value, y: Value, n: Value) {
        self.call_helper(COMPARE, [x, y, n], [Reg::RDI, Reg::RSI, Reg::RCX]);
        self.define(v, Reg::RAX);
    }
    fn folds_next(&self, v: Value, ty: Type, bd: &BlockData, k: usize) -> bool {
        let Some(&next) = bd.insts.get(k + 1) else { return false };
        let node = &self.f.insts[next];
        let constant = |x: Value| self.inf(x).kind.is_remat();
        match node.op {
            Inst::Bin(op, a, b) => {
                use BinOp::*;
                let placed = if b == v { a != v } else { a == v && op.commutative() && !constant(b) };
                placed && self.inf(node.first).uses != 0 && match ty {
                    Type::I32 | Type::I64 => matches!(op, Add | Sub | And | Or | Xor | Mul),
                    Type::F32 | Type::F64 => matches!(op, FAdd | FSub | FMul | FDiv),
                    _ => false,
                }
            }
            Inst::Cmp(_, a, b) => {
                if !ty.is_gpr() || ty == Type::B1 || (a == v) == (b == v) {
                    return false;
                }
                let c = node.first;
                let i = self.inf(c);
                i.uses != 0 && (!self.defers_condition(c) || self.consumed_next(c, bd, k + 1))
            }
            Inst::Cast(CastOp::Zext | CastOp::Sext, _, a) => a == v && ty.is_gpr() && ty != Type::B1 && self.inf(node.first).uses != 0,
            _ => false,
        }
    }
    #[inline]
    fn load(&mut self, v: Value, ty: Type, p: Value, off: i32) {
        let m = self.addr_of(p, off);
        self.release(p);
        let r = self.result(v);
        self.load_mem_to(r, ty, m);
    }
    fn atomic_load(&mut self, v: Value, ty: Type, p: Value, _: Order) {
        self.load(v, ty, p, 0);
    }
    fn fence(&mut self, o: Order) {
        if o == Order::SeqCst {
            self.a.mfence();
        }
    }
    fn pause(&mut self) {
        self.a.pause();
    }
    fn prefetch(&mut self, p: Value) {
        let m = self.addr_of(p, 0);
        self.a.prefetch(Prefetch::T0, m);
        self.release(p);
    }
}

impl Compiler64<'_> {

    fn chunk(&self, left: i64) -> i64 {
        1 << (63 - left.min(widest(&self.a).1 as i64).leading_zeros() as i64)
    }
    fn load_chunk(&mut self, r: Reg, m: Mem, size: i64) {
        self.load_vec(r, Type::I8.vec(size as u32), m);
    }
    fn store_chunk(&mut self, m: Mem, r: Reg, size: i64) {
        self.store_vec(m, Type::I8.vec(size as u32), r);
    }
    fn chunks(&self, n: i64) -> impl Iterator<Item = (i64, i64)> + use<> {
        let size = self.chunk(n);
        (0..(n + size - 1) / size).map(move |k| ((k * size).min(n - size), size))
    }
    fn helper(&mut self, k: usize) {
        let l = match self.own.helpers[k] {
            Some(l) => l,
            None => *self.own.helpers[k].insert(self.a.label()),
        };
        self.extra_stack = self.extra_stack.max(8);
        self.a.call_label(l);
    }
    fn call_helper(&mut self, k: usize, ops: [Value; 3], regs: [Reg; 3]) {
        for v in ops {
            if self.reg_of(v).is_none() && self.inf(v).kind == Kind::Addr {
                self.reg(v);
                self.unlock();
            }
        }
        self.fixed_args(&ops, &regs, HELPER_CLOBBERS.bits());
        self.helper(k);
        self.bury_args(&ops);
    }

    pub fn emit_helpers(&mut self) {
        for (k, emit) in EMITTERS.iter().enumerate() {
            if let Some(l) = self.own.helpers[k] {
                self.a.bind(l);
                self.a.height(Height::below(8));
                emit(&mut self.a);
            }
        }
        self.a.height(Height::BODY);
    }
}

const EMITTERS: [fn(&mut Asm); HELPERS] = [move_helper, set_helper, equal_helper, compare_helper];

pub fn helpers(before_avx: bool) -> Vec<Vec<u8>> {
    let code = |emit: &fn(&mut Asm)| {
        let mut a = Asm::new();
        a.before_avx = before_avx.then_some(V13);
        emit(&mut a);
        a.finish(false).bytes
    };
    EMITTERS.iter().map(code).collect()
}

const D: Reg = Reg::RDI;
const S: Reg = Reg::RSI;
const N: Reg = Reg::RCX;
const A: Reg = Reg::RAX;

fn at(b: Reg, d: i32) -> Mem {
    Mem::base(b, d)
}
fn end(b: Reg, d: i32) -> Mem {
    Mem::base_index(b, N, 1, d)
}

fn widest(a: &Asm) -> (L, i32) {
    if a.before_avx.is_some() { (L::X, 16) } else { (L::Y, 32) }
}

fn move_helper(a: &mut Asm) {
    let (l, w) = widest(a);
    let (big, s16, s8, s4, s2, s1, back, forth) = (a.label(), a.label(), a.label(), a.label(), a.label(), a.label(), a.label(), a.label());
    a.alu_imm(Alu::Cmp, Sz::Q, N, w);
    a.jcc(Cond::Ae, big);
    for (n, small) in [(16, s16), (8, s8), (4, s4), (2, s2), (1, s1)].into_iter().filter(|s| s.0 < w) {
        a.alu_imm(Alu::Cmp, Sz::D, N, n);
        a.jcc(Cond::Ae, small);
    }
    a.ret();
    for (n, small, load, store) in [(16, s16, vop::VMOVUPS, vop::VMOVUPS_ST), (8, s8, vop::VMOVSD, vop::VMOVSD_ST), (4, s4, vop::VMOVSS, vop::VMOVSS_ST)] {
        a.bind(small);
        a.v2(load, L::X, V14, at(S, 0));
        a.v2(load, L::X, V15, end(S, -n));
        a.v_st(store, L::X, at(D, 0), V14);
        a.v_st(store, L::X, end(D, -n), V15);
        a.ret();
    }
    a.bind(s2);
    a.movzx(Sz::W, A, at(S, 0));
    a.movzx(Sz::W, S, end(S, -2));
    a.mov_store(Sz::W, at(D, 0), A);
    a.mov_store(Sz::W, end(D, -2), S);
    a.ret();
    a.bind(s1);
    a.movzx(Sz::B, A, at(S, 0));
    a.mov_store(Sz::B, at(D, 0), A);
    a.ret();

    a.bind(big);
    a.mov(Sz::Q, A, D);
    a.alu(Alu::Sub, Sz::Q, A, S);
    a.alu(Alu::Cmp, Sz::Q, A, N);
    a.jcc(Cond::B, back);
    a.v2(vop::VMOVUPS, l, V14, end(S, -w));
    a.lea(Sz::Q, A, end(D, -w));
    a.lea(Sz::Q, S, end(S, -w));
    a.alu_imm(Alu::Sub, Sz::Q, N, w);
    a.unary(Un1::Neg, Sz::Q, N);
    a.bind(forth);
    a.v2(vop::VMOVUPS, l, V15, end(S, 0));
    a.v_st(vop::VMOVUPS_ST, l, end(A, 0), V15);
    a.alu_imm(Alu::Add, Sz::Q, N, w);
    a.jcc(Cond::S, forth);
    a.v_st(vop::VMOVUPS_ST, l, at(A, 0), V14);
    a.ret();

    a.bind(back);
    let down = a.label();
    a.v2(vop::VMOVUPS, l, V14, at(S, 0));
    a.bind(down);
    a.v2(vop::VMOVUPS, l, V15, end(S, -w));
    a.v_st(vop::VMOVUPS_ST, l, end(D, -w), V15);
    a.alu_imm(Alu::Sub, Sz::Q, N, w);
    a.alu_imm(Alu::Cmp, Sz::Q, N, w);
    a.jcc(Cond::Ae, down);
    a.v_st(vop::VMOVUPS_ST, l, at(D, 0), V14);
    a.ret();
}

fn set_helper(a: &mut Asm) {
    let (l, w) = widest(a);
    let (big, s16, s8, s4, s2, s1, up) = (a.label(), a.label(), a.label(), a.label(), a.label(), a.label(), a.label());
    a.v2(vop::VMOVD, L::X, V15, A);
    a.v2(vop::VPBROADCASTB, l, V15, V15);
    a.alu_imm(Alu::Cmp, Sz::Q, N, w);
    a.jcc(Cond::Ae, big);
    for (n, small) in [(16, s16), (8, s8), (4, s4), (2, s2), (1, s1)].into_iter().filter(|s| s.0 < w) {
        a.alu_imm(Alu::Cmp, Sz::D, N, n);
        a.jcc(Cond::Ae, small);
    }
    a.ret();
    for (n, small, store) in [(16, s16, vop::VMOVUPS_ST), (8, s8, vop::VMOVSD_ST), (4, s4, vop::VMOVSS_ST)] {
        a.bind(small);
        a.v_st(store, L::X, at(D, 0), V15);
        a.v_st(store, L::X, end(D, -n), V15);
        a.ret();
    }
    a.bind(s2);
    a.v_st_imm(vop::VPEXTRW_ST, L::X, at(D, 0), V15, 0);
    a.v_st_imm(vop::VPEXTRW_ST, L::X, end(D, -2), V15, 0);
    a.ret();
    a.bind(s1);
    a.mov_store(Sz::B, at(D, 0), A);
    a.ret();
    a.bind(big);
    a.lea(Sz::Q, A, end(D, -w));
    a.alu_imm(Alu::Sub, Sz::Q, N, w);
    a.unary(Un1::Neg, Sz::Q, N);
    a.bind(up);
    a.v_st(vop::VMOVUPS_ST, l, end(A, 0), V15);
    a.alu_imm(Alu::Add, Sz::Q, N, w);
    a.jcc(Cond::S, up);
    a.v_st(vop::VMOVUPS_ST, l, at(A, 0), V15);
    a.ret();
}

fn equal_helper(a: &mut Asm) {
    let (l, w) = widest(a);
    let (big, s16, s8, s4, bytes, no, yes, up, decide) =
        (a.label(), a.label(), a.label(), a.label(), a.label(), a.label(), a.label(), a.label(), a.label());
    a.alu_imm(Alu::Cmp, Sz::Q, N, w);
    a.jcc(Cond::Ae, big);
    for (n, small) in [(16, s16), (8, s8), (4, s4)].into_iter().filter(|s| s.0 < w) {
        a.alu_imm(Alu::Cmp, Sz::D, N, n);
        a.jcc(Cond::Ae, small);
    }
    a.bind(bytes);
    a.alu_imm(Alu::Sub, Sz::Q, N, 1);
    a.jcc(Cond::B, yes);
    a.movzx(Sz::B, A, end(D, 0));
    a.alu(Alu::Cmp, Sz::B, A, end(S, 0));
    a.jcc(Cond::E, bytes);
    a.bind(no);
    a.zero(A);
    a.ret();
    a.bind(yes);
    a.mov_imm(A, 1);
    a.ret();
    for (n, small, sz) in [(8, s8, Sz::Q), (4, s4, Sz::D)] {
        a.bind(small);
        a.mov(sz, A, at(D, 0));
        a.mov(sz, Reg::RDX, end(D, -n));
        a.alu(Alu::Xor, sz, A, at(S, 0));
        a.alu(Alu::Xor, sz, Reg::RDX, end(S, -n));
        a.alu(Alu::Or, sz, A, Reg::RDX);
        a.jmp(decide);
    }
    a.bind(s16);
    a.v2(vop::VMOVUPS, L::X, V14, at(D, 0));
    a.v2(vop::VMOVUPS, L::X, V15, end(D, -16));
    a.v3(vop::VPXOR, L::X, V14, V14, at(S, 0));
    a.v3(vop::VPXOR, L::X, V15, V15, end(S, -16));
    a.v3(vop::VPOR, L::X, V14, V14, V15);
    a.v2(vop::VPTEST, L::X, V14, V14);
    a.bind(decide);
    a.setcc(Cond::E, A);
    a.ret();
    a.bind(big);
    a.v2(vop::VMOVUPS, l, V14, end(D, -w));
    a.v3(vop::VPXOR, l, V14, V14, end(S, -w));
    a.v2(vop::VPTEST, l, V14, V14);
    a.jcc(Cond::Ne, no);
    a.lea(Sz::Q, D, end(D, -w));
    a.lea(Sz::Q, S, end(S, -w));
    a.alu_imm(Alu::Sub, Sz::Q, N, w);
    a.unary(Un1::Neg, Sz::Q, N);
    a.bind(up);
    a.v2(vop::VMOVUPS, l, V15, end(D, 0));
    a.v3(vop::VPXOR, l, V15, V15, end(S, 0));
    a.v2(vop::VPTEST, l, V15, V15);
    a.jcc(Cond::Ne, no);
    a.alu_imm(Alu::Add, Sz::Q, N, w);
    a.jcc(Cond::S, up);
    a.jmp(yes);
}

fn compare_helper(a: &mut Asm) {
    let (l, w) = widest(a);
    let (vector, words, bytes, next, done, differ, found) = (a.label(), a.label(), a.label(), a.label(), a.label(), a.label(), a.label());
    a.bind(vector);
    a.alu_imm(Alu::Cmp, Sz::Q, N, w);
    a.jcc(Cond::B, words);
    a.v2(vop::VMOVUPS, l, V15, at(D, 0));
    a.v3(vop::VPCMPEQB, l, V15, V15, at(S, 0));
    a.v2(vop::VPMOVMSKB, l, A, V15);
    if l == L::X {
        a.alu_imm(Alu::Xor, Sz::D, A, 0xffff);
    } else {
        a.unary(Un1::Not, Sz::D, A);
        a.test(Sz::D, A, A);
    }
    a.jcc(Cond::Ne, found);
    a.alu_imm(Alu::Add, Sz::Q, D, w);
    a.alu_imm(Alu::Add, Sz::Q, S, w);
    a.alu_imm(Alu::Sub, Sz::Q, N, w);
    a.jmp(vector);
    a.bind(words);
    a.alu_imm(Alu::Cmp, Sz::D, N, 8);
    a.jcc(Cond::B, bytes);
    for (r, from) in [(A, D), (Reg::RDX, S)] {
        if l == L::X {
            a.mov(Sz::Q, r, at(from, 0));
            a.bswap(Sz::Q, r);
        } else {
            a.movbe(Sz::Q, r, at(from, 0));
        }
    }
    a.alu(Alu::Cmp, Sz::Q, A, Reg::RDX);
    a.jcc(Cond::Ne, differ);
    a.alu_imm(Alu::Add, Sz::Q, D, 8);
    a.alu_imm(Alu::Add, Sz::Q, S, 8);
    a.alu_imm(Alu::Sub, Sz::D, N, 8);
    a.jmp(words);
    a.bind(bytes);
    a.test(Sz::D, N, N);
    a.jcc(Cond::E, done);
    a.bind(next);
    a.movzx(Sz::B, A, at(D, 0));
    a.alu(Alu::Cmp, Sz::B, A, at(S, 0));
    a.jcc(Cond::Ne, differ);
    a.inc(Sz::Q, D);
    a.inc(Sz::Q, S);
    a.dec(Sz::D, N);
    a.jcc(Cond::Ne, next);
    a.bind(done);
    a.zero(A);
    a.ret();
    a.bind(found);
    if l == L::X { a.bit_search(false, Sz::D, N, A) } else { a.tzcnt(Sz::D, N, A) }
    a.movzx(Sz::B, A, end(D, 0));
    a.alu(Alu::Cmp, Sz::B, A, end(S, 0));
    a.bind(differ);
    a.alu(Alu::Sbb, Sz::D, A, A);
    a.alu_imm(Alu::Or, Sz::D, A, 1);
    a.ret();
}
