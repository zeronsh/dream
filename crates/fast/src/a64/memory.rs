use crate::a64::*;

pub const HELPERS: usize = 4;
const MOVE: usize = 0;
const SET: usize = 1;
const EQUAL: usize = 2;
const COMPARE: usize = 3;
const HELPER_CLOBBERS: u64 = 0xff | 7 << (32 + 28);
const INLINE_COPY: i64 = 128;
const INLINE_EQUAL: i64 = 64;

pub struct Parts {
    base: Reg,
    index: Option<(Reg, u32)>,
    disp: i64,
}
pub enum Spot {
    At(At),
    Low(Reg, GlobalId, i64),
}

impl Memory for Compiler64<'_> {
    fn folds_next(&self, _: Value, _: Type, _: &BlockData, _: usize) -> bool {
        false
    }
    #[inline]
    fn load(&mut self, v: Value, ty: Type, p: Value, off: i32) {
        let form = load_form(!ty.is_gpr(), ty.bytes());
        let m = self.access(p, off, form);
        self.release(p);
        let r = self.result(v);
        self.transfer(form, r, m);
    }
    #[inline]
    fn store(&mut self, x: Value, p: Value, off: i32) {
        let ty = self.inf(x).ty;
        let i = *self.inf(x);
        let zero = i.aux == 0 && ty.bytes() <= 8 && matches!(i.kind, Kind::Iconst | Kind::Fconst) && self.reg_of(x).is_none();
        let r = if zero { Reg::ZR } else { self.reg(x) };
        let form = store_form(r.is_vec(), ty.bytes());
        let m = self.access(p, off, form);
        self.transfer(form, r, m);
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
            if n0 <= 2 * size {
                let t = self.vec_temp();
                self.load_chunk(V31, from, 0, size);
                if n0 != size {
                    self.load_chunk(t, from, n0 - size, size);
                    self.store_chunk(t, to, n0 - size, size);
                }
                self.store_chunk(V31, to, 0, size);
            } else {
                for at in chunks(n0) {
                    self.load_chunk(V31, from, at, size);
                    self.store_chunk(V31, to, at, size);
                }
            }
        }
        self.release(d);
        self.release(s);
        self.release(n);
    }
    fn mem_set(&mut self, d: Value, b: Value, n: Value) {
        let small = self.iconst_of(n).filter(|n| (0..=INLINE_COPY).contains(n));
        let Some(n0) = small else { return self.call_helper(SET, [d, b, n]) };
        if n0 > 0 {
            let to = self.near(d, n0);
            let size = chunk(n0);
            if self.iconst_of(b).is_some_and(|c| c as u8 == 0) && size <= 8 {
                for at in chunks(n0) {
                    self.a.store(store_form(false, size as u32), Reg::ZR, At::Off(to.0, to.1 + at as i32));
                }
            } else {
                match self.iconst_of(b) {
                    Some(c) => self.a.movi(true, V31, imm::modified(c as u8 as u64 * 0x0101_0101_0101_0101).unwrap()),
                    None => {
                        let r = self.reg(b);
                        self.a.dup(Arr::B16, V31, r);
                    }
                }
                for at in chunks(n0) {
                    self.store_chunk(V31, to, at, size);
                }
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
            return self.define(v, Reg::X0);
        };
        let mut equal = Cnd::Const(true);
        if n0 > 0 {
            let p = self.near(x, n0);
            let q = self.near(y, n0);
            let size = chunk(n0);
            if n0 <= 16 {
                let size = size.min(8);
                let (form, w) = (load_form(false, size as u32), if size == 8 { Width::X } else { Width::W });
                for at in chunks_of(n0, size) {
                    self.a.load(form, FAR, At::Off(p.0, p.1 + at as i32));
                    self.a.load(form, TEMP, At::Off(q.0, q.1 + at as i32));
                    if at == 0 {
                        self.a.alu(SUBS, w, Reg::ZR, FAR, TEMP);
                    } else {
                        self.a.ccmp(CCMP, w, FAR, TEMP, 0, Cond::Eq);
                    }
                }
                equal = Cnd::Is(Cond::Eq);
            } else {
                let all = self.vec_temp();
                let t = self.vec_temp();
                for at in chunks(n0) {
                    self.load_chunk(V31, p, at, size);
                    self.load_chunk(t, q, at, size);
                    if at == 0 {
                        self.a.v3(EOR_V, Arr::B16, all, V31, t);
                    } else {
                        self.a.v3(EOR_V, Arr::B16, V31, V31, t);
                        self.a.v3(ORR_V, Arr::B16, all, all, V31);
                    }
                }
                self.a.v3(UMAXP, Arr::S4, V31, all, all);
                self.a.fmov(Width::X, TEMP, V31);
                equal = Cnd::Zero { width: Width::X, reg: TEMP, not: false };
            }
        }
        self.release(x);
        self.release(y);
        self.release(n);
        self.unlock();
        self.set_condition(v, equal);
    }
    fn mem_cmp(&mut self, v: Value, x: Value, y: Value, n: Value) {
        self.call_helper(COMPARE, [x, y, n]);
        self.define(v, Reg::X0);
    }
    fn atomic_load(&mut self, v: Value, ty: Type, p: Value, o: Order) {
        if ty.bytes() > 8 || o == Order::Relaxed {
            self.load(v, ty, p, 0);
            if o != Order::Relaxed {
                self.a.barrier(DMB_ISH);
            }
            return;
        }
        let b = self.exact_address(p);
        self.release(p);
        let d = self.result(v);
        let t = if d.is_vec() { TEMP } else { d };
        let weak = o != Order::SeqCst && self.newer();
        self.a.sync(if weak { LDAPR } else { LDAR }, ty.bytes().ilog2(), t, b);
        if d.is_vec() {
            self.a.fmov(Width::X, d, t);
        }
    }
    fn atomic_store(&mut self, x: Value, p: Value, o: Order) {
        let ty = self.inf(x).ty;
        if ty.bytes() > 8 || o == Order::Relaxed {
            if o != Order::Relaxed {
                self.a.barrier(DMB_ISH);
            }
            self.store(x, p, 0);
            if o == Order::SeqCst {
                self.a.barrier(DMB_ISH);
            }
            return;
        }
        let b = self.exact_address(p);
        let mut r = self.reg(x);
        if r.is_vec() {
            self.a.fmov(Width::X, TEMP, r);
            r = TEMP;
        }
        self.a.sync(STLR, ty.bytes().ilog2(), r, b);
        self.release(x);
        self.release(p);
    }
    fn atomic_rmw(&mut self, v: Value, op: RmwOp, p: Value, x: Value, o: Order) {
        let ty = self.inf(v).ty;
        assert!(ty.is_gpr(), "atomic {op} needs an integer or pointer in @{}", self.m.decls[self.id].name);
        let op = if ty == Type::B1 && matches!(op, RmwOp::Add | RmwOp::Sub) { RmwOp::Xor } else { op };
        let (acquire, release) = sides(o);
        let log2 = ty.bytes().ilog2();
        if !self.newer() {
            let b = self.exact_address(p);
            let r = self.reg(x);
            let d = self.replaced(v, x, p);
            let again = self.a.label();
            self.a.bind(again);
            self.a.sync(if acquire { LDAXR } else { LDXR }, log2, d, b);
            let alu = match op {
                RmwOp::Add => Some(ADD),
                RmwOp::Sub => Some(SUB),
                RmwOp::And => Some(AND),
                RmwOp::Or => Some(ORR),
                RmwOp::Xor => Some(EOR),
                RmwOp::Xchg => None,
                RmwOp::SMin | RmwOp::SMax | RmwOp::UMin | RmwOp::UMax => unreachable!("written as a loop before"),
            };
            if let Some(alu) = alu {
                self.a.alu(alu, Width::X, FAR, d, r);
            }
            self.a.store_exclusive(if release { STLXR } else { STXR }, log2, TEMP, if alu.is_some() { FAR } else { r }, b);
            self.a.cbnz(Width::W, TEMP, again);
            return self.define(v, d);
        }
        let b = self.exact_address(p);
        let mut r = self.reg(x);
        let d = self.replace(v, x, p);
        let code = match op {
            RmwOp::Add => LDADD,
            RmwOp::Sub => {
                self.a.alu(SUB, Width::X, TEMP, Reg::ZR, r);
                r = TEMP;
                LDADD
            }
            RmwOp::And => {
                self.a.alu(ORN, Width::X, TEMP, Reg::ZR, r);
                r = TEMP;
                LDCLR
            }
            RmwOp::Or => LDSET,
            RmwOp::Xor => LDEOR,
            RmwOp::Xchg => SWP,
            RmwOp::SMin | RmwOp::SMax | RmwOp::UMin | RmwOp::UMax => unreachable!("written as a loop before"),
        };
        self.a.rmw(code, log2, acquire, release, r, d, b);
    }
    fn cmpxchg(&mut self, v: Value, p: Value, e: Value, x: Value, o: Order, fused: bool) {
        let ty = self.inf(v).ty;
        assert!(ty.is_gpr(), "cmpxchg needs an integer or pointer in @{}", self.m.decls[self.id].name);
        let b = self.exact_address(p);
        let r = self.reg(x);
        let old = self.take(e, v);
        self.extend(TEMP, old, ty, false);
        let (acquire, release) = sides(o);
        let log2 = ty.bytes().ilog2();
        if self.newer() {
            self.a.cas(log2, acquire, release, old, r, b);
            self.a.alu(SUBS, width_of(ty), Reg::ZR, old, TEMP);
        } else {
            let (again, done) = (self.a.label(), self.a.label());
            self.a.bind(again);
            self.a.sync(if acquire { LDAXR } else { LDXR }, log2, old, b);
            self.a.alu(SUBS, width_of(ty), Reg::ZR, old, TEMP);
            self.a.b_if(Cond::Ne, done);
            self.a.store_exclusive(if release { STLXR } else { STXR }, log2, FAR, r, b);
            self.a.cbnz(Width::W, FAR, again);
            self.a.bind(done);
        }
        self.release(x);
        self.release(p);
        self.define(v, old);
        self.lock(old);
        let flag = Value(v.0 + 1);
        let hit = Cnd::Is(Cond::Eq);
        if fused {
            self.pending = Some((flag, hit));
        } else if self.inf(flag).uses != 0 {
            self.set_condition(flag, hit);
        }
    }
    fn fence(&mut self, o: Order) {
        match o {
            Order::Relaxed => {}
            Order::Acquire => self.a.barrier(DMB_ISHLD),
            _ => self.a.barrier(DMB_ISH),
        }
    }
    fn pause(&mut self) {
        self.a.barrier(ISB);
    }
    fn prefetch(&mut self, p: Value) {
        let (b, off) = self.base_of(p, 0);
        let m = self.offset(b, off, PRFM);
        self.a.prefetch(0, m);
        self.release(p);
    }
}

fn sides(o: Order) -> (bool, bool) {
    match o {
        Order::Relaxed => (false, false),
        Order::Acquire => (true, false),
        Order::Release => (false, true),
        Order::AcqRel | Order::SeqCst => (true, true),
    }
}
fn chunk(n: i64) -> i64 {
    1 << n.clamp(1, 16).ilog2()
}
fn chunks_of(n: i64, size: i64) -> impl Iterator<Item = i64> {
    (0..(n + size - 1) / size).map(move |k| (k * size).min(n - size))
}
fn chunks(n: i64) -> impl Iterator<Item = i64> {
    chunks_of(n, chunk(n))
}

impl Compiler64<'_> {
    fn newer(&self) -> bool {
        self.own.os.is_apple()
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
            return Parts { base: Reg::SP, index: None, disp: disp.wrapping_add(at) };
        }
        Parts { base: self.reg(base), index: by, disp }
    }
    pub fn finish_address(&mut self, d: Reg, p: Parts) {
        let Some((index, scale)) = p.index else { return self.add_far(d, p.base, p.disp, FAR) };
        self.add_index(d, p.base, index, scale);
        if p.disp != 0 {
            self.add_far(d, d, p.disp, FAR);
        }
    }
    fn add_index(&mut self, d: Reg, base: Reg, index: Reg, scale: u32) {
        if scale.is_power_of_two() {
            return self.a.alu_shift(ADD, Width::X, d, base, index, Shift::Lsl, scale.trailing_zeros());
        }
        self.a.mov_imm(FAR, scale as u64);
        self.a.mul4(MADD, Width::X, d, index, FAR, base);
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
            Kind::SlotAddr => (Reg::SP, self.slot_at[(i.aux >> 32) as usize] as i64 + i.aux as i32 as i64 + off),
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
    fn offset(&mut self, base: Reg, off: i64, form: Access) -> At {
        if form.reaches(off) {
            return At::Off(base, off as i32);
        }
        let t = self.gpr_temp();
        let low = off & 0xfff;
        if form.scaled(low) && off.unsigned_abs() < 1 << 24 {
            self.add_far(t, base, off - low, FAR);
            return At::Off(t, low as i32);
        }
        self.add_far(t, base, off, FAR);
        At::base(t)
    }
    #[inline]
    fn access(&mut self, p: Value, off: i32, form: Access) -> Spot {
        if let Some(r) = self.reg_of(p) {
            self.lock(r);
            return Spot::At(self.offset(r, off as i64, form));
        }
        let i = *self.inf(p);
        if i.kind == Kind::Addr {
            let p = self.deferred_parts(p, off as i64);
            if let Some((index, scale)) = p.index {
                let scaled = scale == 1 << form.log2();
                if p.disp == 0 && (scaled || scale == 1) {
                    return Spot::At(At::Index(p.base, index, Extend::Uxtx, scaled && scale != 1));
                }
                let t = self.gpr_temp();
                self.add_index(t, p.base, index, scale);
                return Spot::At(self.offset(t, p.disp, form));
            }
            return Spot::At(self.offset(p.base, p.disp, form));
        }
        if i.kind == Kind::GlobalAddr && i.uses == 1 {
            let global = GlobalId((i.aux >> 32) as u32);
            let at = i.aux as i32 as i64 + off as i64;
            if self.m.globals[global].align_log2 as u32 >= form.log2() && at & ((1 << form.log2()) - 1) == 0 && at.unsigned_abs() < 1 << 20 {
                let t = self.gpr_temp();
                self.a.adrp(t, dream_obj::RelocTarget::Sym(Sym::Global(global)), at);
                return Spot::Low(t, global, at);
            }
        }
        let (b, off) = self.base_of(p, off as i64);
        Spot::At(self.offset(b, off, form))
    }
    #[inline]
    fn transfer(&mut self, form: Access, r: Reg, m: Spot) {
        match m {
            Spot::At(m) => self.a.load(form, r, m),
            Spot::Low(t, global, at) => self.a.access_low(form, r, t, dream_obj::RelocTarget::Sym(Sym::Global(global)), at),
        }
    }
    fn exact_address(&mut self, p: Value) -> Reg {
        let (b, off) = self.base_of(p, 0);
        if off == 0 {
            return b;
        }
        let t = self.gpr_temp();
        self.add_far(t, b, off, FAR);
        t
    }
    fn near(&mut self, p: Value, room: i64) -> (Reg, i32) {
        let (b, off) = self.base_of(p, 0);
        if off >= -256 && off + room < 256 {
            return (b, off as i32);
        }
        let t = self.gpr_temp();
        self.add_far(t, b, off, FAR);
        (t, 0)
    }
    fn load_chunk(&mut self, r: Reg, (base, off): (Reg, i32), at: i64, size: i64) {
        self.a.load(load_form(true, size as u32), r, At::Off(base, off + at as i32));
    }
    fn store_chunk(&mut self, r: Reg, (base, off): (Reg, i32), at: i64, size: i64) {
        self.a.store(store_form(true, size as u32), r, At::Off(base, off + at as i32));
    }
    fn call_helper(&mut self, k: usize, ops: [Value; 3]) {
        for v in ops {
            if self.reg_of(v).is_none() && self.inf(v).kind == Kind::Addr {
                self.reg(v);
                self.unlock();
            }
        }
        self.fixed_args(&ops, &[D, S, N], HELPER_CLOBBERS);
        let l = match self.own.helpers[k] {
            Some(l) => l,
            None => *self.own.helpers[k].insert(self.a.label()),
        };
        self.a.bl(l);
        self.bury_args(&ops);
    }
    pub fn emit_helpers(&mut self) {
        for (k, emit) in EMITTERS.iter().enumerate() {
            if let Some(l) = self.own.helpers[k] {
                self.a.bind(l);
                emit(&mut self.a);
            }
        }
    }
}

const EMITTERS: [fn(&mut Asm); HELPERS] = [move_helper, set_helper, equal_helper, compare_helper];
const D: Reg = Reg::X0;
const S: Reg = Reg::X1;
const N: Reg = Reg::X2;
const D_END: Reg = Reg::X3;
const S_END: Reg = Reg::X4;
const T0: Reg = Reg::X5;
const T1: Reg = Reg::X6;
const T2: Reg = Reg::X7;
const Q0: Reg = Reg::v(28);
const Q1: Reg = Reg::v(29);
const Q2: Reg = Reg::v(30);
const Q3: Reg = V31;

fn subtract(a: &mut Asm, n: u32) {
    a.alu_imm12(SUBS, Width::X, N, N, n);
}
fn ends(a: &mut Asm, also_source: bool) {
    a.alu(ADD, Width::X, D_END, D, N);
    if also_source {
        a.alu(ADD, Width::X, S_END, S, N);
    }
}
fn small_sizes(a: &mut Asm, mut each: impl FnMut(&mut Asm, u32)) {
    for log2 in (0..5).rev() {
        let smaller = a.label();
        a.tbz(N, log2, smaller);
        each(a, 1 << log2);
        a.bind(smaller);
    }
}

fn move_helper(a: &mut Asm) {
    let (small, forth, back, down) = (a.label(), a.label(), a.label(), a.label());
    ends(a, true);
    a.alu_imm12(SUBS, Width::X, Reg::ZR, N, 32);
    a.b_if(Cond::Lo, small);
    a.alu(SUB, Width::X, T0, D, S);
    a.alu(SUBS, Width::X, Reg::ZR, T0, N);
    a.b_if(Cond::Lo, back);
    a.pair(LDP_Q, Q0, Q1, At::Off(S_END, -32));
    a.alu_imm12(SUB, Width::X, N, N, 32);
    a.bind(forth);
    a.pair(LDP_Q, Q2, Q3, At::Post(S, 32));
    a.pair(STP_Q, Q2, Q3, At::Post(D, 32));
    subtract(a, 32);
    a.b_if(Cond::Hi, forth);
    a.pair(STP_Q, Q0, Q1, At::Off(D_END, -32));
    a.ret();
    a.bind(back);
    a.pair(LDP_Q, Q0, Q1, At::base(S));
    a.alu_imm12(SUB, Width::X, N, N, 32);
    a.bind(down);
    a.pair(LDP_Q, Q2, Q3, At::Pre(S_END, -32));
    a.pair(STP_Q, Q2, Q3, At::Pre(D_END, -32));
    subtract(a, 32);
    a.b_if(Cond::Hi, down);
    a.pair(STP_Q, Q0, Q1, At::base(D));
    a.ret();
    a.bind(small);
    small_sizes(a, |a, n| {
        a.load(load_form(true, n), Q0, At::base(S));
        a.load(load_form(true, n), Q1, At::Off(S_END, -(n as i32)));
        a.store(store_form(true, n), Q0, At::base(D));
        a.store(store_form(true, n), Q1, At::Off(D_END, -(n as i32)));
        a.ret();
    });
    a.ret();
}

fn set_helper(a: &mut Asm) {
    let (small, up) = (a.label(), a.label());
    a.dup(Arr::B16, Q3, S);
    ends(a, false);
    a.alu_imm12(SUBS, Width::X, N, N, 32);
    a.b_if(Cond::Lo, small);
    a.bind(up);
    a.pair(STP_Q, Q3, Q3, At::Post(D, 32));
    subtract(a, 32);
    a.b_if(Cond::Hi, up);
    a.pair(STP_Q, Q3, Q3, At::Off(D_END, -32));
    a.ret();
    a.bind(small);
    small_sizes(a, |a, n| {
        a.store(store_form(true, n), Q3, At::base(D));
        a.store(store_form(true, n), Q3, At::Off(D_END, -(n as i32)));
        a.ret();
    });
    a.ret();
}

fn differences(a: &mut Asm) {
    a.v3(EOR_V, Arr::B16, Q0, Q0, Q2);
    a.v3(EOR_V, Arr::B16, Q1, Q1, Q3);
    a.v3(ORR_V, Arr::B16, Q0, Q0, Q1);
    a.v3(UMAXP, Arr::S4, Q0, Q0, Q0);
    a.fmov(Width::X, T0, Q0);
}

fn equal_helper(a: &mut Asm) {
    let (small, up, decide) = (a.label(), a.label(), a.label());
    ends(a, true);
    a.alu_imm12(SUBS, Width::X, N, N, 32);
    a.b_if(Cond::Lo, small);
    a.bind(up);
    a.pair(LDP_Q, Q0, Q1, At::Post(D, 32));
    a.pair(LDP_Q, Q2, Q3, At::Post(S, 32));
    differences(a);
    a.cbnz(Width::X, T0, decide);
    subtract(a, 32);
    a.b_if(Cond::Hi, up);
    a.pair(LDP_Q, Q0, Q1, At::Off(D_END, -32));
    a.pair(LDP_Q, Q2, Q3, At::Off(S_END, -32));
    differences(a);
    a.bind(decide);
    a.alu(SUBS, Width::X, Reg::ZR, T0, Reg::ZR);
    a.cset(D, Cond::Eq);
    a.ret();
    a.bind(small);
    small_sizes(a, |a, n| {
        let vec = n == 16;
        let (first, last) = (At::base, |r| At::Off(r, -(n as i32)));
        let regs = if vec { [Q0, Q2, Q1, Q3] } else { [T0, T1, T2, S_END] };
        for (r, m) in regs.into_iter().zip([first(D), first(S), last(D_END), last(S_END)]) {
            a.load(load_form(vec, n), r, m);
        }
        if vec {
            differences(a);
            return a.b(decide);
        }
        a.alu(SUBS, Width::X, Reg::ZR, T0, T1);
        a.ccmp(CCMP, Width::X, T2, S_END, 0, Cond::Eq);
        a.cset(D, Cond::Eq);
        a.ret();
    });
    a.movz(Width::W, D, 1, 0);
    a.ret();
}

fn compare_helper(a: &mut Asm) {
    let (vector, words, bytes, differ, done) = (a.label(), a.label(), a.label(), a.label(), a.label());
    a.bind(vector);
    a.alu_imm12(SUBS, Width::X, Reg::ZR, N, 16);
    a.b_if(Cond::Lo, words);
    a.load(LDR_Q, Q0, At::base(D));
    a.load(LDR_Q, Q1, At::base(S));
    a.v3(CMEQ, Arr::B16, Q0, Q0, Q1);
    a.v3(UMINP, Arr::S4, Q0, Q0, Q0);
    a.fmov(Width::X, T0, Q0);
    a.alu_imm12(ADDS, Width::X, Reg::ZR, T0, 1);
    a.b_if(Cond::Ne, words);
    a.alu_imm12(ADD, Width::X, D, D, 16);
    a.alu_imm12(ADD, Width::X, S, S, 16);
    a.alu_imm12(SUB, Width::X, N, N, 16);
    a.b(vector);
    a.bind(words);
    a.alu_imm12(SUBS, Width::X, Reg::ZR, N, 8);
    a.b_if(Cond::Lo, bytes);
    a.load(LDR_X, T0, At::Post(D, 8));
    a.load(LDR_X, T1, At::Post(S, 8));
    a.alu_imm12(SUB, Width::X, N, N, 8);
    a.alu(SUBS, Width::X, Reg::ZR, T0, T1);
    a.b_if(Cond::Eq, words);
    a.rev(Width::X, T0, T0);
    a.rev(Width::X, T1, T1);
    a.alu(SUBS, Width::X, Reg::ZR, T0, T1);
    a.b(differ);
    a.bind(bytes);
    a.cbz(Width::X, N, done);
    a.load(LDRB, T0, At::Post(D, 1));
    a.load(LDRB, T1, At::Post(S, 1));
    a.alu_imm12(SUB, Width::X, N, N, 1);
    a.alu(SUBS, Width::X, Reg::ZR, T0, T1);
    a.b_if(Cond::Eq, bytes);
    a.bind(differ);
    a.cset(D, Cond::Hi);
    a.sel(CSINV, Width::W, D, D, Reg::ZR, Cond::Hs);
    a.ret();
    a.bind(done);
    a.movz(Width::W, D, 0, 0);
    a.ret();
}
