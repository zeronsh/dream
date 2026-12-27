use crate::rv64::*;

const MOVE: usize = 0;
const SET: usize = 1;
const EQUAL: usize = 2;
const COMPARE: usize = 3;
const HELPER_CLOBBERS: u64 = 0xff << Reg::A0.0 | 7 << Reg::T0.0;
const INLINE_COPY: i64 = 64;
const INLINE_EQUAL: i64 = 32;

pub struct Parts {
    base: Reg,
    index: Option<(Reg, u32)>,
    disp: i64,
}
pub enum Spot {
    At(Reg, i32),
    Global(GlobalId, i64),
}

fn load_form(ty: Type) -> Load {
    match (ty.is_gpr(), ty.bytes()) {
        (true, 1) => LBU,
        (true, 2) => LHU,
        (true, 4) => LW,
        (true, _) => LD,
        (false, 4) => FLW,
        (false, _) => FLD,
    }
}
fn store_form(ty: Type) -> Store {
    match (ty.is_gpr(), ty.bytes()) {
        (true, 1) => SB,
        (true, 2) => SH,
        (true, 4) => SW,
        (true, _) => SD,
        (false, 4) => FSW,
        (false, _) => FSD,
    }
}
fn chunk_forms(size: i64) -> (Load, Store) {
    match size {
        1 => (LBU, SB),
        2 => (LHU, SH),
        4 => (LW, SW),
        _ => (LD, SD),
    }
}

impl Memory for CompilerRv<'_> {
    fn folds_next(&self, _: Value, _: Type, _: &BlockData, _: usize) -> bool {
        false
    }
    #[inline]
    fn load(&mut self, v: Value, ty: Type, p: Value, off: i32) {
        let m = self.access(p, off);
        self.release(p);
        let d = self.result(v);
        match m {
            Spot::At(b, off) => self.a.load(load_form(ty), d, b, off),
            Spot::Global(g, at) => self.a.load_from(load_form(ty), d, RelocTarget::Sym(Sym::Global(g)), at, T),
        }
    }
    #[inline]
    fn store(&mut self, x: Value, p: Value, off: i32) {
        let i = *self.inf(x);
        let zero = matches!(i.kind, Kind::Iconst | Kind::Fconst) && i.aux == 0 && self.reg_of(x).is_none();
        let r = if zero { ZERO } else { self.reg(x) };
        let ty = if zero { Type::int_of_bytes(i.ty.bytes()) } else { i.ty };
        match self.access(p, off) {
            Spot::At(b, off) => self.a.store(store_form(ty), r, b, off),
            Spot::Global(g, at) => self.a.store_to(store_form(ty), r, RelocTarget::Sym(Sym::Global(g)), at, T),
        }
        self.release(x);
        self.release(p);
    }
    fn mem_copy(&mut self, d: Value, s: Value, n: Value, overlaps: bool) {
        let small = self.iconst_of(n).filter(|n| (0..=INLINE_COPY).contains(n) && (!overlaps || *n <= 2 * chunk(*n)));
        let Some(n0) = small else { return self.call_helper(MOVE, [d, s, n]) };
        if n0 > 0 {
            let from = self.near(s, n0);
            let to = self.near(d, n0);
            let size = chunk(n0);
            let (load, store) = chunk_forms(size);
            let mut places = chunks(n0).peekable();
            while let Some(at) = places.next() {
                self.a.load(load, T, from.0, from.1 + at as i32);
                let next = places.next();
                if let Some(next) = next {
                    self.a.load(load, U, from.0, from.1 + next as i32);
                }
                self.a.store(store, T, to.0, to.1 + at as i32);
                if let Some(next) = next {
                    self.a.store(store, U, to.0, to.1 + next as i32);
                }
            }
        }
        self.release(d);
        self.release(s);
        self.release(n);
    }
    fn mem_set(&mut self, d: Value, b: Value, n: Value) {
        let small = self.iconst_of(n).filter(|n| (0..=INLINE_COPY).contains(n));
        let Some(n0) = small.filter(|_| self.iconst_of(b).is_some()) else { return self.call_helper(SET, [d, b, n]) };
        if n0 > 0 {
            let to = self.near(d, n0);
            let size = chunk(n0);
            let byte = self.iconst_of(b).unwrap() as u8;
            let r = self.constant(i64::from_le_bytes([byte; 8]), T);
            for at in chunks(n0) {
                self.a.store(chunk_forms(size).1, r, to.0, to.1 + at as i32);
            }
        }
        self.release(d);
        self.release(b);
        self.release(n);
    }
    fn mem_eq(&mut self, v: Value, x: Value, y: Value, n: Value) {
        let small = self.iconst_of(n).filter(|n| (0..=INLINE_EQUAL).contains(n));
        let Some(n0) = small else {
            self.call_helper(EQUAL, [x, y, n]);
            return self.define(v, Reg::A0);
        };
        let mut equal = Cnd::Const(true);
        if n0 > 0 {
            let p = self.near(x, n0);
            let q = self.near(y, n0);
            let load = chunk_forms(chunk(n0)).0;
            let all = if n0 > chunk(n0) { self.gpr_temp() } else { T };
            for at in chunks(n0) {
                self.a.load(load, T, p.0, p.1 + at as i32);
                self.a.load(load, U, q.0, q.1 + at as i32);
                let r = if at == 0 { all } else { T };
                self.a.rrr(XOR, r, T, U);
                if at != 0 {
                    self.a.rrr(OR, all, all, T);
                }
            }
            equal = Cnd::Is(BEQ, all, ZERO);
        }
        self.release(x);
        self.release(y);
        self.release(n);
        self.unlock();
        self.set_condition(v, equal);
    }
    fn mem_cmp(&mut self, v: Value, x: Value, y: Value, n: Value) {
        self.call_helper(COMPARE, [x, y, n]);
        self.define(v, Reg::A0);
    }
    fn atomic_load(&mut self, v: Value, ty: Type, p: Value, o: Order) {
        if o == Order::SeqCst {
            self.a.plain(FENCE_RW_RW);
        }
        self.load(v, ty, p, 0);
        if o != Order::Relaxed {
            self.a.plain(FENCE_R_RW);
        }
    }
    fn atomic_store(&mut self, x: Value, p: Value, o: Order) {
        if o != Order::Relaxed {
            self.a.plain(FENCE_RW_W);
        }
        self.store(x, p, 0);
        if o == Order::SeqCst {
            self.a.plain(FENCE_RW_RW);
        }
    }
    fn atomic_rmw(&mut self, v: Value, op: RmwOp, p: Value, x: Value, o: Order) {
        let ty = self.inf(v).ty;
        assert!(ty.is_gpr(), "atomic {op} needs an integer or pointer in @{}", self.m.decls[self.id].name);
        let op = if ty == Type::B1 && matches!(op, RmwOp::Add | RmwOp::Sub) { RmwOp::Xor } else { op };
        let (acquire, release) = sides(o);
        let b = self.exact_address(p);
        let mut r = self.reg(x);
        if ty.bytes() < 4 {
            return self.narrow_rmw(v, op, b, r, o, [p, x]);
        }
        let form = match op {
            RmwOp::Add | RmwOp::Sub => AMOADD_W,
            RmwOp::And => AMOAND_W,
            RmwOp::Or => AMOOR_W,
            RmwOp::Xor => AMOXOR_W,
            RmwOp::Xchg => AMOSWAP_W,
            RmwOp::SMin | RmwOp::SMax | RmwOp::UMin | RmwOp::UMax => unreachable!("written as a loop before"),
        };
        if op == RmwOp::Sub {
            self.a.rrr(SUB, T, ZERO, r);
            r = T;
        }
        let d = self.replace(v, x, p);
        self.a.amo(wide(form, ty).ordered(acquire, release), d, r, b);
    }
    fn cmpxchg(&mut self, v: Value, p: Value, e: Value, x: Value, o: Order, fused: bool) {
        let ty = self.inf(v).ty;
        assert!(ty.is_gpr(), "cmpxchg needs an integer or pointer in @{}", self.m.decls[self.id].name);
        let b = self.exact_address(p);
        let (r, want) = (self.reg(x), self.reg(e));
        let (again, done) = (self.a.label(), self.a.label());
        let old = self.alloc_for(v);
        let hit = if ty.bytes() >= 4 {
            let (take, put) = exclusive(ty, o);
            self.a.bind(again);
            self.a.amo(take, old, ZERO, b);
            self.a.branch(BNE, old, want, done);
            self.a.amo(put, T, r, b);
            self.a.branch(BNE, T, ZERO, again);
            self.a.bind(done);
            Cnd::Is(BEQ, old, want)
        } else {
            let (take, put) = exclusive(Type::I32, o);
            let [word, by, mask, new] = [(); 4].map(|()| self.gpr_temp());
            self.part_of_word(ty, b, word, by, mask);
            self.extend(T, want, ty, false);
            self.a.rrr(SLLW, U, T, by);
            self.extend(T, r, ty, false);
            self.a.rrr(SLLW, new, T, by);
            self.a.bind(again);
            self.a.amo(take, old, ZERO, word);
            self.a.rrr(AND, T, old, mask);
            self.a.branch(BNE, T, U, done);
            self.a.rrr(XOR, T, T, old);
            self.a.rrr(OR, T, T, new);
            self.a.amo(put, T, T, word);
            self.a.branch(BNE, T, ZERO, again);
            self.a.bind(done);
            self.a.rrr(AND, T, old, mask);
            self.a.rrr(SRLW, old, T, by);
            Cnd::Is(BEQ, T, U)
        };
        self.release(x);
        self.release(p);
        self.release(e);
        self.define(v, old);
        self.lock(old);
        let flag = Value(v.0 + 1);
        if fused {
            self.pending = Some((flag, hit));
        } else if self.inf(flag).uses != 0 {
            self.set_condition(flag, hit);
        }
    }
    fn fence(&mut self, o: Order) {
        match o {
            Order::Relaxed => {}
            Order::Acquire => self.a.plain(FENCE_R_RW),
            Order::Release => self.a.plain(FENCE_RW_W),
            Order::AcqRel => self.a.plain(FENCE_TSO),
            Order::SeqCst => self.a.plain(FENCE_RW_RW),
        }
    }
    fn pause(&mut self) {
        self.a.plain(PAUSE);
    }
    fn prefetch(&mut self, p: Value) {
        self.release(p);
    }
}

pub fn sides(o: Order) -> (bool, bool) {
    match o {
        Order::Relaxed => (false, false),
        Order::Acquire => (true, false),
        Order::Release => (false, true),
        Order::AcqRel | Order::SeqCst => (true, true),
    }
}
fn wide(form: Amo, ty: Type) -> Amo {
    if ty.bytes() == 8 { Amo(form.0 | 0x1000) } else { form }
}
fn exclusive(ty: Type, o: Order) -> (Amo, Amo) {
    let (acquire, release) = sides(o);
    (wide(LR_W, ty).ordered(acquire, o == Order::SeqCst), wide(SC_W, ty).ordered(false, release))
}
fn chunk(n: i64) -> i64 {
    1 << n.clamp(1, 8).ilog2()
}
fn chunks(n: i64) -> impl Iterator<Item = i64> {
    let size = chunk(n);
    (0..(n + size - 1) / size).map(move |k| (k * size).min(n - size))
}

impl CompilerRv<'_> {
    fn part_of_word(&mut self, ty: Type, b: Reg, word: Reg, by: Reg, mask: Reg) {
        self.a.shift(SLLIW, by, b, 3);
        self.a.rri(ANDI, word, b, -4);
        self.a.mov_imm(mask, (1 << (ty.bytes() * 8)) - 1);
        self.a.rrr(SLLW, mask, mask, by);
    }
    fn narrow_rmw(&mut self, v: Value, op: RmwOp, b: Reg, r: Reg, o: Order, used: [Value; 2]) {
        let ty = self.inf(v).ty;
        let (acquire, release) = sides(o);
        let [word, by, mask] = [(); 3].map(|()| self.gpr_temp());
        let old = self.alloc_for(v);
        self.part_of_word(ty, b, word, by, mask);
        self.a.rrr(SLLW, U, r, by);
        if matches!(op, RmwOp::And | RmwOp::Or | RmwOp::Xor) {
            self.a.rrr(AND, U, U, mask);
            let form = match op {
                RmwOp::And => {
                    self.a.rri(XORI, T, mask, -1);
                    self.a.rrr(OR, U, U, T);
                    AMOAND_W
                }
                RmwOp::Or => AMOOR_W,
                _ => AMOXOR_W,
            };
            self.a.amo(form.ordered(acquire, release), old, U, word);
        } else {
            let (take, put) = exclusive(Type::I32, o);
            let again = self.a.label();
            self.a.bind(again);
            self.a.amo(take, old, ZERO, word);
            let form = match op {
                RmwOp::Add => ADD,
                _ => SUB,
            };
            if op == RmwOp::Xchg { self.a.mov(T, U) } else { self.a.rrr(form, T, old, U) }
            self.a.rrr(XOR, T, T, old);
            self.a.rrr(AND, T, T, mask);
            self.a.rrr(XOR, T, T, old);
            self.a.amo(put, T, T, word);
            self.a.branch(BNE, T, ZERO, again);
        }
        self.a.rrr(SRLW, old, old, by);
        if ty == Type::B1 {
            self.a.rri(ANDI, old, old, 1);
        }
        used.into_iter().for_each(|v| self.release(v));
        self.define(v, old);
    }
    pub fn address_parts(&mut self, mut base: Value, index: Value, scale: u32, mut disp: i64) -> Parts {
        let mut by = None;
        if index.is_some() {
            match self.iconst_of(index) {
                Some(c) => disp = disp.wrapping_add(c.wrapping_mul(scale as i64)),
                None => by = Some((self.reg(index), scale)),
            }
        }
        while self.reg_of(base).is_none() && self.inf(base).kind == Kind::Addr {
            let Inst::Addr { base: below, index, scale, disp: more } = self.f.insts[InstId(self.inf(base).aux as u32)].op else { unreachable!() };
            let fixed = if index.is_none() { Some(0) } else { self.iconst_of(index) };
            let Some(c) = fixed else { break };
            disp = disp.wrapping_add(more as i64).wrapping_add(c.wrapping_mul(scale as i64));
            base = below;
        }
        let b = *self.inf(base);
        if by.is_none() && b.kind == Kind::SlotAddr && self.reg_of(base).is_none() {
            let at = self.slot_at[(b.aux >> 32) as usize] as i64 + b.aux as i32 as i64;
            return Parts { base: SP, index: None, disp: disp.wrapping_add(at) };
        }
        Parts { base: self.reg(base), index: by, disp }
    }
    pub fn finish_address(&mut self, d: Reg, p: Parts) {
        let Some((index, scale)) = p.index else { return self.a.add_far(d, p.base, p.disp, T) };
        self.add_index(d, p.base, index, scale);
        self.a.add_far(d, d, p.disp, T);
    }
    fn add_index(&mut self, d: Reg, base: Reg, index: Reg, scale: u32) {
        let mut by = index;
        if scale != 1 {
            if scale.is_power_of_two() {
                self.a.shift(SLLI, T, index, scale.trailing_zeros());
            } else {
                self.a.mov_imm(T, scale as i64);
                self.a.rrr(MUL, T, T, index);
            }
            by = T;
        }
        self.a.rrr(ADD, d, base, by);
    }
    pub fn compute_address(&mut self, v: Value, r: Reg) {
        let p = self.deferred_parts(v, 0);
        self.finish_address(r, p);
    }
    fn deferred_parts(&mut self, v: Value, off: i64) -> Parts {
        let Inst::Addr { base, index, scale, disp } = self.f.insts[InstId(self.inf(v).aux as u32)].op else { unreachable!() };
        self.address_parts(base, index, scale, disp as i64 + off)
    }
    fn base_of(&mut self, p: Value, off: i64) -> (Reg, i64) {
        if let Some(r) = self.reg_of(p) {
            self.lock(r);
            return (r, off);
        }
        let i = *self.inf(p);
        match i.kind {
            Kind::SlotAddr => (SP, self.slot_at[(i.aux >> 32) as usize] as i64 + i.aux as i32 as i64 + off),
            Kind::Addr => {
                let p = self.deferred_parts(p, off);
                let Some((index, scale)) = p.index else { return (p.base, p.disp) };
                let t = self.gpr_temp();
                self.add_index(t, p.base, index, scale);
                (t, p.disp)
            }
            _ => (self.reg(p), off),
        }
    }
    fn within(&mut self, base: Reg, off: i64, room: i64) -> (Reg, i32) {
        if imm::fits12(off) && imm::fits12(off + room - 1) {
            return (base, off as i32);
        }
        let t = self.gpr_temp();
        let low = (off << 52 >> 52) as i32;
        if imm::fits12(low as i64 + room - 1) && off != low as i64 && off == off as i32 as i64 && off - low as i64 == (off - low as i64) as i32 as i64 {
            self.a.lui(t, ((off - low as i64) >> 12) as i32);
            self.a.rrr(ADD, t, t, base);
            return (t, low);
        }
        self.a.add_far(t, base, off, T);
        (t, 0)
    }
    #[inline]
    fn access(&mut self, p: Value, off: i32) -> Spot {
        let i = *self.inf(p);
        let at = i.aux as i32 as i64 + off as i64;
        if i.kind == Kind::GlobalAddr && i.uses == 1 && self.reg_of(p).is_none() && is_close(at) {
            return Spot::Global(GlobalId((i.aux >> 32) as u32), at);
        }
        let (b, off) = self.base_of(p, off as i64);
        let (b, off) = self.within(b, off, 1);
        Spot::At(b, off)
    }
    fn exact_address(&mut self, p: Value) -> Reg {
        let (b, off) = self.base_of(p, 0);
        if off == 0 {
            return b;
        }
        let t = self.gpr_temp();
        self.a.add_far(t, b, off, T);
        t
    }
    fn near(&mut self, p: Value, room: i64) -> (Reg, i32) {
        let (b, off) = self.base_of(p, 0);
        self.within(b, off, room)
    }
    fn call_helper(&mut self, k: usize, ops: [Value; 3]) {
        for v in ops {
            if self.reg_of(v).is_none() && self.inf(v).kind == Kind::Addr {
                self.reg(v);
                self.unlock();
            }
        }
        self.fixed_args(&ops, &[D, S, N], HELPER_CLOBBERS);
        self.helper(k);
        self.bury_args(&ops);
    }
}

pub const EMITTERS: &[fn(&mut Asm)] = &[move_helper, set_helper, equal_helper, compare_helper];
const D: Reg = Reg::A0;
const S: Reg = Reg::A1;
const N: Reg = Reg::A2;
const D_END: Reg = Reg::A3;
const S_END: Reg = Reg::A4;
const LAST: Reg = Reg::A5;
const BLOCK: [Reg; 4] = [Reg::A6, Reg::A7, Reg::T0, Reg::T1];
const LIMIT: Reg = Reg::T2;

fn blocks(a: &mut Asm, forth: bool, loads: bool) {
    let (d, s) = if forth { (D, S) } else { (D_END, S_END) };
    for size in [32, 8] {
        let (again, less) = (a.label(), a.label());
        a.rri(ADDI, LIMIT, ZERO, size);
        a.branch(BGEU, LIMIT, N, less);
        a.bind(again);
        let from = if forth { 0 } else { -size };
        let regs = &BLOCK[..size as usize / 8];
        if loads {
            for (r, k) in regs.iter().zip(0..) {
                a.load(LD, *r, s, from + 8 * k);
            }
        }
        for (r, k) in regs.iter().zip(0..) {
            a.store(SD, if loads { *r } else { S }, d, from + 8 * k);
        }
        let step = if forth { size } else { -size };
        if loads {
            a.rri(ADDI, s, s, step);
        }
        a.rri(ADDI, d, d, step);
        a.rri(ADDI, N, N, -size);
        a.branch(BLTU, LIMIT, N, again);
        a.bind(less);
    }
}
fn small_sizes(a: &mut Asm, mut each: impl FnMut(&mut Asm, i32, Load, Store)) {
    for size in [4, 2, 1] {
        let smaller = a.label();
        a.rri(ANDI, LIMIT, N, size);
        a.branch(BEQ, LIMIT, ZERO, smaller);
        let (load, store) = chunk_forms(size as i64);
        each(a, size, load, store);
        a.bind(smaller);
    }
}
fn when_small(a: &mut Asm, small: Label) {
    a.rri(SLTIU, LIMIT, N, 8);
    a.branch(BNE, LIMIT, ZERO, small);
}

fn move_helper(a: &mut Asm) {
    let (small, back) = (a.label(), a.label());
    a.rrr(ADD, D_END, D, N);
    a.rrr(ADD, S_END, S, N);
    when_small(a, small);
    a.rrr(SUB, LIMIT, D, S);
    a.branch(BLTU, LIMIT, N, back);
    a.load(LD, LAST, S_END, -8);
    blocks(a, true, true);
    a.store(SD, LAST, D_END, -8);
    a.ret();
    a.bind(back);
    a.load(LD, LAST, S, 0);
    blocks(a, false, true);
    a.store(SD, LAST, D, 0);
    a.ret();
    a.bind(small);
    small_sizes(a, |a, n, load, store| {
        a.load(load, BLOCK[0], S, 0);
        a.load(load, BLOCK[1], S_END, -n);
        a.store(store, BLOCK[0], D, 0);
        a.store(store, BLOCK[1], D_END, -n);
        a.ret();
    });
    a.ret();
}
fn set_helper(a: &mut Asm) {
    let small = a.label();
    a.rri(ANDI, S, S, 255);
    for by in [8, 16, 32] {
        a.shift(SLLI, LIMIT, S, by);
        a.rrr(OR, S, S, LIMIT);
    }
    a.rrr(ADD, D_END, D, N);
    when_small(a, small);
    blocks(a, true, false);
    a.store(SD, S, D_END, -8);
    a.ret();
    a.bind(small);
    small_sizes(a, |a, n, _, store| {
        a.store(store, S, D, 0);
        a.store(store, S, D_END, -n);
        a.ret();
    });
    a.ret();
}
fn equal_helper(a: &mut Asm) {
    let (small, up, last, differ) = (a.label(), a.label(), a.label(), a.label());
    let [x, y, z, w] = BLOCK;
    a.rrr(ADD, D_END, D, N);
    a.rrr(ADD, S_END, S, N);
    when_small(a, small);
    a.rri(ADDI, LAST, D_END, -8);
    a.bind(up);
    a.branch(BGEU, D, LAST, last);
    a.load(LD, x, D, 0);
    a.load(LD, y, S, 0);
    a.rri(ADDI, D, D, 8);
    a.rri(ADDI, S, S, 8);
    a.branch(BEQ, x, y, up);
    a.bind(differ);
    a.mov(D, ZERO);
    a.ret();
    a.bind(last);
    a.load(LD, x, D_END, -8);
    a.load(LD, y, S_END, -8);
    a.branch(BNE, x, y, differ);
    a.rri(ADDI, D, ZERO, 1);
    a.ret();
    a.bind(small);
    small_sizes(a, |a, n, load, _| {
        a.load(load, x, D, 0);
        a.load(load, y, S, 0);
        a.load(load, z, D_END, -n);
        a.load(load, w, S_END, -n);
        a.rrr(XOR, x, x, y);
        a.rrr(XOR, z, z, w);
        a.rrr(OR, x, x, z);
        a.rri(SLTIU, D, x, 1);
        a.ret();
    });
    a.rri(ADDI, D, ZERO, 1);
    a.ret();
}
fn compare_helper(a: &mut Asm) {
    let (words, bytes, differ) = (a.label(), a.label(), a.label());
    let [x, y, ..] = BLOCK;
    a.rrr(ADD, D_END, D, N);
    a.rri(ADDI, LAST, D_END, -8);
    a.rri(ADDI, LIMIT, ZERO, 8);
    a.branch(BLTU, N, LIMIT, bytes);
    a.bind(words);
    a.branch(BLTU, LAST, D, bytes);
    a.load(LD, x, D, 0);
    a.load(LD, y, S, 0);
    a.branch(BNE, x, y, bytes);
    a.rri(ADDI, D, D, 8);
    a.rri(ADDI, S, S, 8);
    a.j(words);
    a.bind(bytes);
    let done = a.label();
    a.branch(BEQ, D, D_END, done);
    let each = a.label();
    a.bind(each);
    a.load(LBU, x, D, 0);
    a.load(LBU, y, S, 0);
    a.branch(BNE, x, y, differ);
    a.rri(ADDI, D, D, 1);
    a.rri(ADDI, S, S, 1);
    a.branch(BNE, D, D_END, each);
    a.bind(done);
    a.mov(D, ZERO);
    a.ret();
    a.bind(differ);
    a.rrr(SLTU, D, y, x);
    a.rrr(SLTU, S, x, y);
    a.rrr(SUB, D, D, S);
    a.ret();
}
