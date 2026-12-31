use std::cmp::Ordering;

use crate::behind::Content;
use crate::call::Operand;
use crate::cx::{InstKey, Part};
use crate::fx::*;
use crate::lanes::Lanes;
use crate::layout::*;
use crate::ssa::*;
use dream_base::{Diag, Symbol, sym};
use dream_ir::{Conv, DigestOp, Param, Sig, BinOp as B, CastOp, Cc, CkOp, Fcc, Hint, Inst, Mem, Order, RedOp, ShaOp, RmwOp, TrapCode, Type, UnOp as U, Value};
use dream_obj::{Arch, Form, Os};
use dream_sema::resolve;
use dream_thir::Intrinsic as I;
use dream_thir::order;
use dream_thir::*;

const ENTRY_STACK_WORD: i32 = 10;
const WAIT_FOR_HOST: &str = "stack.leave@wasm";
const CPU_FEATURES_WORD: i32 = 16;
const EVERY_APPLE_PROCESSOR: i64 = 1 << 3 | 1 << 4 | 1 << 6 | 1 << 7;
const EVERY_MAC: i64 = EVERY_APPLE_PROCESSOR | 1 << 21;

pub fn signed(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Int(i) if i.signed())
}
fn lane_type(t: Ty) -> Ty {
    match t.kind() {
        TyKind::Simd(t, _) => t,
        _ => t,
    }
}

fn number_of(t: Ty) -> usize {
    if let TyKind::ConstInt(n) = t.kind() { n as usize } else { unreachable!("a constant argument is known when a function is built") }
}
fn order_of(t: Ty) -> Order {
    Order::ALL[number_of(t).min(Order::SeqCst as usize)]
}

const ASKS_NEAR: &str = "gpu.is_near";

impl<'a, 'c: 'a> Fx<'a, 'c> {
    fn has_no_instruction(&self, op: Intrinsic, ty: Type) -> bool {
        let arm = self.cx.opts.target.arch == Arch::A64;
        match op {
            _ if matches!(self.cx.opts.target.arch, Arch::Wasm32 | Arch::Rv64) => true,
            I::ShaHash | I::ShaHashSecond | I::ShaSchedule | I::Sha512Hash | I::Sha512HashSecond | I::Sha512MessageFirst | I::Sha512Schedule => !arm,
            I::ShaRounds | I::ShaMessageSecond => arm,
            I::MultiplyLow52 | I::MultiplyHigh52 => arm || self.cx.opts.before_avx,
            I::CarrylessLow | I::CarrylessHigh | I::AesRound | I::AesLastRound | I::AesUndoRound | I::AesUndoLastRound => (arm || self.cx.opts.before_avx) && ty.bytes() > 16,
            _ => false,
        }
    }
    fn told_at_the_end(&mut self, name: &str, before: u8) -> Value {
        let g = self.cx.global(dream_ir::Global { name: name.into(), data: vec![before], writable: true, ..Default::default() });
        let at = self.b.ins(Inst::GlobalAddr(g, 0));
        let is = self.b.ins(Inst::Load(Type::I8, at, 0, Mem::natural(Type::I8)));
        let no = self.b.iconst(Type::I8, 0);
        self.b.ins(Inst::Cmp(Cc::Ne, is, no))
    }
    pub fn intrinsic(&mut self, op: Intrinsic, targs: Tys, args: &[ExprId], l: Lay, dst: Option<Addr>) -> Place {
        if op == I::SlicePtr
            && self.is_of_an_array(args[0])
            && let Some((e, why)) = self.no_place_beneath(args[0])
        {
            self.refuse_address_of_no_place(e, why);
        }
        let one = |v: Value| Place::Val(Vals::of(&[v]));
        match op {
            I::OrderNumber => {
                let of = self.type_of(args[1]);
                let p = self.eval(args[0], None);
                if self.b.dead() {
                    return self.dead_place(l);
                }
                let Some(order) = crate::laws::order_of_numbers(self.cx, of) else {
                    self.b.trap(TrapCode::Unreachable);
                    return self.dead_place(l);
                };
                let mut all = None;
                for part in &order.parts {
                    let mut at = (p, self.lay(targs[0]));
                    for i in &part.path {
                        at = self.field(at.0, at.1, *i);
                    }
                    let x = self.read(at.0, at.1)[0];
                    let x = self.place_in_order(x, part);
                    all = Some(match all {
                        None => x,
                        Some(before) => {
                            let by = self.b.iconst(Type::I64, part.bits as i64);
                            let before = self.b.bin(dream_ir::BinOp::Shl, before, by);
                            self.b.bin(dream_ir::BinOp::Or, before, x)
                        }
                    });
                }
                return one(all.unwrap());
            }
            I::OrderText => {
                let of = self.type_of(args[1]);
                let p = self.eval(args[0], None);
                if self.b.dead() {
                    return self.dead_place(l);
                }
                let Some(path) = crate::laws::order_of_texts(self.cx, of) else {
                    self.b.trap(TrapCode::Unreachable);
                    return self.dead_place(l);
                };
                let mut at = (p, self.lay(targs[0]));
                for i in &path {
                    at = self.field(at.0, at.1, *i);
                }
                if at.1.ty == Ty::STR {
                    return Place::Val(self.read(at.0, at.1));
                }
                let (bytes, lay) = self.field(at.0, at.1, 0);
                let both = [0, 1].map(|i| {
                    let part = self.field(bytes, lay, i);
                    self.read(part.0, part.1)[0]
                });
                return Place::Val(Vals::of(&both));
            }
            I::PtrLoad => {
                let p = self.scalar(args[0]);
                self.watch_value(p, targs[0]);
                let refers = match l.ty.kind() {
                    TyKind::MutRef(_) => matches!(self.type_of(args[0]).kind(), TyKind::Ptr(t) if l.ty == crate::cx::slot(t)),
                    TyKind::View(t) => self.type_of(args[0]) == Ty::ptr(t) && !self.lay(t).ssa,
                    _ => false,
                };
                if refers {
                    return Place::Val(Vals::of(&[p]));
                }
                if l.ssa {
                    return Place::Val(l.comps.iter().map(|c| self.b.load(c.ty, p, c.off as i32, self.loosely(c.ty).with(self.apart))).collect());
                }
                let d = dst.unwrap_or_else(|| self.temp(l));
                self.copy_as(d, Addr::ptr(p), l, 1, false);
                return Place::Mem(d);
            }
            I::HeldLoad => {
                let p = self.scalar(args[0]);
                self.watch_value(p, targs[0]);
                if self.b.dead() {
                    return self.dead_place(l);
                }
                if l.ssa {
                    return Place::Val(l.comps.iter().map(|c| self.b.load(c.ty, p, c.off as i32, Mem::natural(c.ty).with(Mem::ONCE))).collect());
                }
                let d = dst.unwrap_or_else(|| self.temp(l));
                self.copy_as(d, Addr::ptr(p), l, l.align, false);
                if let (Base::Slot(s), 0) = (d.base, d.off) {
                    let slot = &mut self.b.f.slots[s];
                    slot.lent = slot.size as u64 == l.size;
                }
                self.b.emit(Inst::Fence(Order::Relaxed));
                return Place::Mem(d);
            }
            I::Blank if !l.ssa => return Place::Mem(dst.unwrap_or_else(|| self.temp(l))),
            I::Blank | I::Zeroed => {
                if self.b.dead() {
                    return self.dead_place(l);
                }
                if l.ssa {
                    return Place::Val(l.comps.iter().map(|c| self.zero_of(c.ty)).collect());
                }
                let d = dst.unwrap_or_else(|| self.temp(l));
                let to = self.pointer(d);
                let (zero, bytes) = (self.b.iconst(Type::I8, 0), self.b.i64(l.size as i64));
                self.b.emit(Inst::MemSet(to, zero, bytes, l.align.trailing_zeros() as u8));
                return Place::Mem(d);
            }
            I::RefPlace => {
                let r = self.value(args[0]);
                return Place::Val(r);
            }
            I::RefLoad => {
                let p = self.place(args[0]);
                if l.ssa {
                    return Place::Val(self.read(p, l));
                }
                let Place::Mem(from) = p else { return p };
                let d = dst.unwrap_or_else(|| self.temp(l));
                self.copy(d, from, l, false);
                return Place::Mem(d);
            }
            I::PtrPeek => {
                let p = self.scalar(args[0]);
                self.watch_value(p, targs[0]);
                let shown = if self.type_of(args[0]) == Ty::ptr(l.ty) { l } else { self.viewed(l) };
                return match (shown.ssa, shown.ty == l.ty) {
                    (true, _) => Place::Val(self.load_all(Addr::ptr(p), l)),
                    (false, true) => Place::Mem(Addr::ptr(p)),
                    (false, false) => one(p),
                };
            }
            I::PtrStore => {
                let vl = self.lay_of(args[1]);
                let (mut p, mut v) = (Value::NONE, Self::unit());
                order::list(args, &mut |k, _, a| {
                    if k == 0 {
                        p = self.scalar(a);
                    } else {
                        let given = self.eval(a, None);
                        v = self.settle(given, vl);
                    }
                });
                if self.b.dead() {
                    return Self::unit();
                }
                self.watch_writes(p, vl.ty, None);
                if vl.ssa {
                    let parts = self.read(v, vl);
                    let typed = self.body().exprs[args[0]].ty.has(flags::PARAM);
                    for (c, v) in vl.comps.iter().zip(parts.iter()) {
                        let plain = if typed && c.holds == Holds::Plain { Mem::PLAIN } else { 0 };
                        self.b.store(*v, p, c.off as i32, self.loosely(c.ty).with(self.apart | plain));
                    }
                } else if let Place::Mem(from) = v {
                    self.copy_as(Addr::ptr(p), from, vl, 1, false);
                } else {
                    self.put(Addr::ptr(p), v, vl);
                }
                return Self::unit();
            }
            I::AddrOf | I::AddrOfMut => {
                if let Some(copy) = self.copied_in_registers(args[0]) {
                    self.refuse_address_of_a_copy(copy);
                } else if let Some((e, why)) = self.no_place_beneath(args[0]) {
                    self.refuse_address_of_no_place(e, why);
                }
                let (p, al) = match self.constant_beneath(args[0]) {
                    None => self.operand_to(args[0], targs.first().copied()),
                    laid => {
                        let old = std::mem::replace(&mut self.laid, laid);
                        let p = self.place(args[0]);
                        self.laid = old;
                        (p, self.lay_of(args[0]))
                    }
                };
                let p = self.settle(p, al);
                if self.b.dead() {
                    return self.dead_place(l);
                }
                return match p {
                    Place::Mem(a) => one(self.pointer(a)),
                    _ if al.zero() => one(self.dangling(al)),
                    Place::Val(_) => {
                        let t = self.temp(al).kept();
                        self.put(t, p, al);
                        one(self.pointer(t))
                    }
                    _ => {
                        self.unsupported("the address of this variable");
                        self.dead_place(l)
                    }
                };
            }
            I::TypeTable => {
                let at = self.cx.table_of(Content::Value(targs[0]), None);
                return one(self.b.ins(Inst::GlobalAddr(at, 0)));
            }
            I::TableBehind | I::Behind => {
                let (p, al) = self.operand(args[0]);
                if self.b.dead() {
                    return self.dead_place(l);
                }
                if !matches!(al.ty.kind(), TyKind::Any(_)) {
                    if op == I::Behind {
                        return one(self.dangling(al));
                    }
                    let at = self.cx.table_of(Content::Value(al.ty), None);
                    return one(self.b.ins(Inst::GlobalAddr(at, 0)));
                }
                let pair = self.read(p, al);
                return one(pair[(op == I::TableBehind) as usize]);
            }
            I::SpentBuffer => {
                let (p, il) = self.operand(args[0]);
                if self.b.dead() {
                    return self.dead_place(l);
                }
                let TyKind::Adt(_, &[item]) = l.ty.kind() else { unreachable!() };
                let item = self.lay(item);
                if let Some((ptr, cap)) = self.spent_buffer(p, il, item) {
                    let zero = self.b.size(0);
                    return Place::Val(Vals::of(&[ptr, zero, cap]));
                }
                if let Some(count) = self.count_to_come(p, il, item) {
                    let (room, out) = (self.cx.lang.vec_for_count, self.frames[self.fr].out);
                    let count = Operand { place: count, lay: self.lay(Ty::USIZE), mode: Mode::Read };
                    return self.call_def(room, intern_tys(&[item.ty]), vec![count], l, None, out);
                }
                let (none, zero) = (self.dangling(item), self.b.size(0));
                return Place::Val(Vals::of(&[none, zero, zero]));
            }
            I::Dispose => {
                let of = self.body().exprs[args[0]].ty;
                let of = if let TyKind::View(t) | TyKind::MutRef(t) = of.kind() { t } else { of };
                let of = self.mono(of);
                let (p, al) = self.operand_to(args[0], Some(of));
                let f = &self.frames[self.fr];
                if f.is_lent || !self.cx.asks_whose_it_ends(f.def) {
                    self.dispose_in_place(p, al);
                }
                return Self::unit();
            }
            I::FnAddr | I::StackNeed => return self.code_address(op, args[0], l),
            I::MainAddr => {
                let Some(main) = self.cx.p.main.or(self.cx.p.mains.first().copied()) else {
                    self.cx.error_of_a_program("E0904", dream_base::Span::NONE, "the app has no `main` function".to_string());
                    self.b.trap(TrapCode::Unreachable);
                    return self.dead_place(l);
                };
                return self.address_of(I::FnAddr, InstKey { def: main, part: Part::Entry, args: &[] });
            }
            I::WaitsElsewhere => {
                let is = crate::crossing::waits_elsewhere(self.cx, self.type_of(args[0]));
                return one(self.b.iconst(Type::B1, is as i64));
            }
            I::MayWait => {
                let may = crate::crossing::may_wait(self.cx, self.type_of(args[0]));
                return one(self.b.iconst(Type::B1, may as i64));
            }
            I::CrossesCores => {
                let ty = self.type_of(args[0]);
                crate::crossing::check(self.cx, ty, self.io_here(), self.body().exprs[args[0]].span);
                return Self::unit();
            }
            I::CCall => return self.call_c(args, l),
            I::Foreign | I::ForeignWaits | I::ForeignVariadic => return self.call_foreign(op, args, l, dst),
            I::ForeignPointer => return self.call_c_pointer(args, l, dst),
            I::Machine | I::MachinePure => return self.call_machine(args, l, dst),
            I::PreservedRegisters => return self.preserved_registers(l),
            I::ForeignPlace => return self.place_of_c(args, l),
            I::OwnPlace | I::OwnPlaceOfThread => return self.own_place(args, l),
            I::OwnPlacesOfThreads => return self.own_places_of_threads(),
            I::ForeignEntry => return self.entry_of_c(args[0], l),
            I::ForeignClosure => return self.entry_of_closure(args[0], args[1]),
            I::HostCall => return self.call_host(args, l),
            I::Privileged => return self.privileged(args, l),
            I::InterruptAddr => return self.entry_of_interrupt(args, l),
            I::CardCall => return self.call_card(args, l),
            I::CardMade => return self.made_for_card(args, l),
            I::CardEarly => return self.done_early(args, l),
            I::MemoryGrow | I::MemorySize => return self.ask_engine(op, args, l),
            I::WindowsCall | I::WindowsCallAt => return self.call_windows(op, args, l),
            I::BlackBox if !l.ssa || l.n() != 1 => {
                let p = self.eval(args[0], dst);
                let p = self.settle(p, l);
                if self.b.dead() {
                    return p;
                }
                if l.ssa {
                    let v = self.read(p, l);
                    return Place::Val(v.iter().map(|x| self.b.ins(Inst::BlackBox(*x))).collect());
                }
                if let Place::Mem(a) = p {
                    let q = self.pointer(a);
                    let q = self.b.ins(Inst::BlackBox(q));
                    return Place::Mem(Addr { temp: a.temp, ..Addr::ptr(q) });
                }
                return p;
            }
            _ => {}
        }
        let mut v = Vals::EMPTY;
        let mut tys = vec![];
        order::list(args, &mut |_, _, a| {
            tys.push(self.type_of(a));
            let x = self.value(a);
            x.iter().for_each(|x| v.push(*x));
        });
        if self.b.dead() {
            return self.dead_place(l);
        }
        let t0 = targs.first().copied().unwrap_or(Ty::UNIT);
        let ty = l.comps.first().map_or(Type::I64, |c| c.ty);
        self.watch_operation(op, t0, targs, &v);
        if ty == Type::I16 && crate::half::is_half(if op == I::FloatBits { t0 } else { l.ty })
            && let Some(r) = self.half_intrinsic(op, &v)
        {
            return Place::Val(Vals::of(&[r]));
        }
        let r = match op {
            I::SizeOf => {
                self.cx.asks_for_the_size(t0);
                let x = self.solid_lay(t0).size;
                self.b.size(x as i64)
            }
            I::AlignOf => {
                self.cx.asks_for_the_size(t0);
                let x = self.solid_lay(t0).align;
                self.b.size(x as i64)
            }
            I::IsCopy => {
                let c = resolve::is_copy(self.cx.p, t0);
                self.b.iconst(Type::B1, c as i64)
            }
            I::IsLinear => {
                let c = dream_borrow::is_linear(self.cx.p, t0);
                self.b.iconst(Type::B1, c as i64)
            }
            I::OwnsMemory => {
                let owns = self.frees_all() && self.cx.owns_in_place(t0);
                self.b.iconst(Type::B1, owns as i64)
            }
            I::IsHidden => self.b.iconst(Type::B1, matches!(t0.kind(), TyKind::Any(_)) as i64),
            I::TypeName => return Place::Val(self.str_value(&self.cx.p.ty_str(t0))),
            I::PtrAdd => {
                let el = self.solid_lay(t0);
                if el.zero() { v[0] } else { self.b.addr(v[0], v[1], el.stride(), 0) }
            }
            I::PtrCast | I::LooseCast => v[0],
            I::PtrToInt => self.b.number_of(v[0]),
            I::IntToPtr => self.b.pointer_at(v[0]),
            I::PtrCopy | I::PtrMove => {
                let el = self.solid_lay(t0);
                if !el.zero() {
                    let n = self.b.times(v[2], el.size);
                    let a = el.align.trailing_zeros() as u8;
                    self.b.emit(if op == I::PtrCopy { Inst::MemCopy(v[0], v[1], n, a) } else { Inst::MemMove(v[0], v[1], n, a) });
                }
                return Self::unit();
            }
            I::PtrSet => {
                let n = self.b.wide(v[2]);
                self.b.emit(Inst::MemSet(v[0], v[1], n, 0));
                return Self::unit();
            }
            I::PtrEqBytes => {
                let n = self.b.wide(v[2]);
                self.b.ins(Inst::MemEq(v[0], v[1], n))
            }
            I::PtrCmpBytes => {
                let n = self.b.wide(v[2]);
                self.b.ins(Inst::MemCmp(v[0], v[1], n))
            }
            I::SliceFromRaw | I::MutSliceFromRaw | I::StrFromBytes | I::StrBytes => return Place::Val(v),
            I::SlicePtr => v[0],
            I::Clz | I::Ctz | I::Popcnt => {
                let u = match op {
                    I::Clz => U::Clz,
                    I::Ctz => U::Ctz,
                    _ => U::Popcnt,
                };
                let x = self.b.un(u, v[0]);
                self.b.resize(x, ty, false)
            }
            I::Bswap => self.b.un(U::Bswap, v[0]),
            I::Bitrev => self.b.un(U::Bitrev, v[0]),
            I::Rotl | I::Rotr => {
                let n = self.b.resize(v[1], ty, false);
                self.b.bin(if op == I::Rotl { B::Rotl } else { B::Rotr }, v[0], n)
            }
            I::ExtractBits | I::DepositBits if self.cx.opts.target.arch != Arch::X64 || self.cx.opts.before_avx => {
                self.b.trap(TrapCode::Unreachable);
                return self.dead_place(l);
            }
            I::ExtractBits | I::DepositBits => {
                let wide = if ty.scalar_bits() < 32 { Type::I32 } else { ty };
                let (x, mask) = (self.b.resize(v[0], wide, false), self.b.resize(v[1], wide, false));
                let r = self.b.ins(Inst::Digest(if op == I::ExtractBits { DigestOp::ExtractBits } else { DigestOp::DepositBits }, x, mask));
                self.b.resize(r, ty, false)
            }
            I::MulWide => return self.mul_wide(t0, v[0], v[1]),
            I::AddCarry | I::SubBorrow => return self.carry(targs[0], op == I::SubBorrow, v[0], v[1], v[2]),
            I::AddOverflow | I::SubOverflow | I::MulOverflow => {
                let k = match (op, signed(t0)) {
                    (I::AddOverflow, true) => CkOp::SAdd,
                    (I::AddOverflow, false) => CkOp::UAdd,
                    (I::SubOverflow, true) => CkOp::SSub,
                    (I::SubOverflow, false) => CkOp::USub,
                    (_, true) => CkOp::SMul,
                    (_, false) => CkOp::UMul,
                };
                let (a, b) = self.b.ins2(Inst::Ovf(k, v[0], v[1]));
                return self.two(l, a, b);
            }
            I::Min | I::Max | I::SimdMin | I::SimdMax => {
                let least = matches!(op, I::Min | I::SimdMin);
                let o = if ty.is_float() {
                    if least { B::FMin } else { B::FMax }
                } else {
                    match (signed(lane_type(l.ty)), least) {
                        (true, true) => B::SMin,
                        (true, false) => B::SMax,
                        (false, true) => B::UMin,
                        (false, false) => B::UMax,
                    }
                };
                self.b.bin(o, v[0], v[1])
            }
            I::Abs => self.b.un(if ty.is_float() { U::FAbs } else { U::Abs }, v[0]),
            I::Sqrt => self.b.un(U::FSqrt, v[0]),
            I::Floor => self.b.un(U::FFloor, v[0]),
            I::Ceil => self.b.un(U::FCeil, v[0]),
            I::Trunc => self.b.un(U::FTrunc, v[0]),
            I::Round => self.b.un(U::FRound, v[0]),
            I::Copysign => self.b.bin(B::FCopysign, v[0], v[1]),
            I::Fma | I::SimdFma if self.cx.opts.before_avx => self.fused(v[0], v[1], v[2]),
            I::Fma | I::SimdFma => self.b.ins(Inst::Fma(v[0], v[1], v[2])),
            I::FloatBits | I::FloatFromBits => self.b.cast(CastOp::Bitcast, ty, v[0]),

            I::SimdSplat => self.b.ins(Inst::Splat(ty, v[0])),
            I::SimdLoad => self.b.load(ty, v[0], 0, Mem::align(ty.scalar_bytes())),
            I::SimdStore => {
                let a = self.b.ty(v[1]).scalar_bytes();
                self.b.store(v[1], v[0], 0, Mem::align(a));
                return Self::unit();
            }
            I::SimdAdd | I::SimdSub | I::SimdMul | I::SimdDiv | I::SimdAnd | I::SimdOr | I::SimdXor | I::SimdAndNot => {
                let f = ty.is_float();
                let o = match op {
                    I::SimdAdd => if f { B::FAdd } else { B::Add },
                    I::SimdSub => if f { B::FSub } else { B::Sub },
                    I::SimdMul => if f { B::FMul } else { B::Mul },
                    I::SimdDiv if f => B::FDiv,
                    I::SimdAnd => B::And,
                    I::SimdOr => B::Or,
                    I::SimdXor => B::Xor,
                    I::SimdAndNot => B::AndNot,
                    _ => return Place::Val(Vals::of(&[self.divide_lanes(v[0], v[1], lane_type(l.ty))])),
                };
                if f && matches!(o, B::And | B::Or | B::Xor | B::AndNot) {
                    let bits = Type::int_of_bytes(ty.scalar_bytes()).vec(ty.lanes());
                    let (x, y) = (self.b.cast(CastOp::Bitcast, bits, v[0]), self.b.cast(CastOp::Bitcast, bits, v[1]));
                    let r = self.b.bin(o, x, y);
                    self.b.cast(CastOp::Bitcast, ty, r)
                } else {
                    self.b.bin(o, v[0], v[1])
                }
            }
            I::SimdShl | I::SimdShr => {
                let n = self.b.resize(v[1], ty.scalar(), false);
                let n = self.b.ins(Inst::Splat(ty, n));
                let o = if op == I::SimdShl { B::Shl } else if signed(lane_type(l.ty)) { B::AShr } else { B::LShr };
                self.b.bin(o, v[0], n)
            }
            I::SimdEq | I::SimdLt | I::SimdGt => {
                let m = if ty.is_float() {
                    let cc = match op {
                        I::SimdEq => Fcc::Eq,
                        I::SimdLt => Fcc::Lt,
                        _ => Fcc::Gt,
                    };
                    self.b.ins(Inst::Fcmp(cc, v[0], v[1]))
                } else {
                    let cc = match (op, signed(lane_type(l.ty))) {
                        (I::SimdEq, _) => Cc::Eq,
                        (I::SimdLt, true) => Cc::Slt,
                        (I::SimdLt, false) => Cc::Ult,
                        (_, true) => Cc::Sgt,
                        (_, false) => Cc::Ugt,
                    };
                    self.b.ins(Inst::Cmp(cc, v[0], v[1]))
                };
                if self.b.ty(m) == ty { m } else { self.b.cast(CastOp::Bitcast, ty, m) }
            }
            I::SimdSelect => {
                let m = self.b.ty(v[0]);
                let mask = if m.is_float() { self.b.cast(CastOp::Bitcast, Type::int_of_bytes(m.scalar_bytes()).vec(m.lanes()), v[0]) } else { v[0] };
                let mask = if self.b.f.holds_whole_lanes(mask, 6) {
                    mask
                } else {
                    let m = self.b.ty(mask);
                    let zero = self.b.iconst(m.scalar(), 0);
                    let zeros = self.b.ins(Inst::Splat(m, zero));
                    self.b.cmp(Cc::Slt, mask, zeros)
                };
                self.b.ins(Inst::Select(mask, v[1], v[2]))
            }
            I::SimdMask | I::SimdMaskWide => {
                let bits = self.b.ins(Inst::Un(U::MoveMask, v[0]));
                match self.b.ty(bits).bytes().cmp(&ty.bytes()) {
                    Ordering::Less => self.b.cast(CastOp::Zext, ty, bits),
                    Ordering::Equal => bits,
                    Ordering::Greater => self.b.cast(CastOp::Trunc, ty, bits),
                }
            }
            I::SimdShuffleBytes => self.b.ins(Inst::ShuffleBytes(v[0], v[1])),
            I::SimdExtract | I::SimdInsert => {
                let lanes = self.b.ty(v[0]).lanes() as i64;
                let Some(k) = self.b.as_const(v[1]) else {
                    return self.lane_in_memory(v[0], v[1], if op == I::SimdExtract { None } else { Some(v[2]) });
                };
                if k < 0 || k >= lanes {
                    self.b.trap(TrapCode::Bounds);
                    return self.dead_place(l);
                }
                self.b.ins(if op == I::SimdExtract { Inst::Extract(v[0], k as u8) } else { Inst::Insert(v[0], v[2], k as u8) })
            }
            I::SimdReduceAdd => self.b.ins(Inst::Reduce(if ty.is_float() { RedOp::FAdd } else { RedOp::Add }, v[0])),
            I::SimdCast => match self.vector_cast(v[0], lane_type(tys[0]), lane_type(l.ty), ty) {
                Some(x) => x,
                None => {
                    self.unsupported("this conversion between vector types");
                    return self.dead_place(l);
                }
            },

            I::SimdAddSat | I::SimdSubSat | I::SimdMulHigh | I::SimdNeg | I::SimdSteps | I::SimdBits | I::SimdReduceMin | I::SimdReduceMax | I::SimdReinterpret | I::SimdNarrow
            | I::SimdLow | I::SimdHigh | I::SimdJoin | I::SimdPermute | I::SimdPick => {
                let from = lane_type(tys.first().copied().unwrap_or(l.ty));
                match self.lanes(op, &v, &Lanes { from, to: lane_type(l.ty), ty }) {
                    Ok(x) => x,
                    Err(what) => {
                        self.wrong_vector(what);
                        return self.dead_place(l);
                    }
                }
            }

            I::AtomicLoad => self.b.ins(Inst::AtomicLoad(ty, v[0], Order::SeqCst)),
            I::AtomicObserve => self.b.ins(Inst::AtomicLoad(ty, v[0], Order::Acquire)),
            I::AtomicPeek => self.b.ins(Inst::AtomicLoad(ty, v[0], Order::Relaxed)),
            I::AtomicStore | I::AtomicPublish | I::AtomicPut => {
                let order = match op {
                    I::AtomicStore => Order::SeqCst,
                    I::AtomicPublish => Order::Release,
                    _ => Order::Relaxed,
                };
                self.b.emit(Inst::AtomicStore(v[1], v[0], order));
                return Self::unit();
            }
            I::AtomicTally => {
                self.b.ins(Inst::AtomicRmw(RmwOp::Add, v[0], v[1], Order::Relaxed));
                return Self::unit();
            }
            I::AtomicAdd | I::AtomicSub | I::AtomicAnd | I::AtomicOr | I::AtomicXchg => {
                let o = match op {
                    I::AtomicAdd => RmwOp::Add,
                    I::AtomicSub => RmwOp::Sub,
                    I::AtomicAnd => RmwOp::And,
                    I::AtomicOr => RmwOp::Or,
                    _ => RmwOp::Xchg,
                };
                self.b.ins(Inst::AtomicRmw(o, v[0], v[1], Order::SeqCst))
            }
            I::AtomicChange => {
                let what = match number_of(targs[1]) {
                    6 if signed(targs[0]) => RmwOp::SMin,
                    6 => RmwOp::UMin,
                    7 if signed(targs[0]) => RmwOp::SMax,
                    7 => RmwOp::UMax,
                    k => RmwOp::OF_PROCESSORS[k % RmwOp::OF_PROCESSORS.len()],
                };
                self.b.ins(Inst::AtomicRmw(what, v[0], v[1], order_of(targs[2])))
            }
            I::AtomicReplace => {
                let (a, b) = self.b.ins2(Inst::CmpXchg(v[0], v[1], v[2], order_of(targs[1])));
                return self.two(l, a, b);
            }
            I::VolatileLoad => {
                if !l.ssa || l.comps.len() != 1 {
                    self.unsupported("a volatile access to anything but one number or pointer");
                    return self.dead_place(l);
                }
                self.b.load(ty, v[0], 0, Mem::natural(ty).with(Mem::VOLATILE))
            }
            I::IsWritten if self.cx.opts.interpreted => {
                let of = self.lay(targs[0]);
                let of = of.comps.first().map_or(Type::I8, |c| c.ty);
                let shown = self.b.load(of, v[0], 0, Mem::natural(of).with(Mem::IS_WRITTEN));
                let none = self.b.iconst(of, 0);
                self.b.cmp(Cc::Ne, shown, none)
            }
            I::IsWritten => {
                self.cx.asks_for_the_target(self.frames[self.fr].def);
                self.b.iconst(Type::B1, 1)
            }
            I::VolatileStore => {
                let given = self.lay_of(args[1]);
                if !given.ssa || given.comps.len() != 1 {
                    self.unsupported("a volatile access to anything but one number or pointer");
                    return self.dead_place(l);
                }
                let mem = Mem::natural(self.b.ty(v[1])).with(Mem::VOLATILE);
                self.b.store(v[1], v[0], 0, mem);
                return Self::unit();
            }
            I::FenceOf => {
                self.b.emit(Inst::Fence(order_of(targs[0])));
                return Self::unit();
            }
            I::AtomicCas => {
                let (a, b) = self.b.ins2(Inst::CmpXchg(v[0], v[1], v[2], Order::SeqCst));
                return self.two(l, a, b);
            }
            I::Publish => {
                self.b.emit(Inst::Fence(Order::Relaxed));
                return Self::unit();
            }
            I::Fence => {
                self.b.emit(Inst::Fence(Order::SeqCst));
                return Self::unit();
            }

            I::Syscall if self.cx.opts.target.os.is_apple() => {
                const NO_SUCH_CALL_ON_MACOS: i64 = -78;
                self.b.iconst(ty, NO_SUCH_CALL_ON_MACOS)
            }
            I::Syscall if matches!(self.cx.opts.target.os, Os::Windows | Os::None) => {
                const NO_SUCH_CALL: i64 = -38;
                self.b.iconst(ty, NO_SUCH_CALL)
            }
            I::Syscall => {
                let taken = self.b.f.as_iconst(v[0]).and_then(|n| self.cx.opts.target.arguments_of_system_call(n)).unwrap_or(v.len());
                let list = self.b.f.vals.extend(v.iter().take(1 + taken).copied());
                self.b.ins(Inst::Syscall(list))
            }
            I::IsAssociative => {
                let is = crate::laws::associative(self.cx, tys[0]);
                self.b.iconst(Type::B1, is as i64)
            }
            I::OrdersNumbers | I::OrdersByNumber | I::OrdersFloats => {
                let is = crate::laws::order_of_numbers(self.cx, tys[0]).is_some_and(|o| o.answers(op));
                self.b.iconst(Type::B1, is as i64)
            }
            I::OrdersByText => {
                let is = crate::laws::order_of_texts(self.cx, tys[0]).is_some();
                self.b.iconst(Type::B1, is as i64)
            }
            I::ByCores => {
                let is = self.is_by_cores();
                self.b.iconst(Type::B1, is as i64)
            }
            I::OnLibc => {
                self.cx.asks_for_the_target(self.frames[self.fr].def);
                let is = self.cx.target_of(self.frames[self.fr].def).form != Form::Static;
                self.b.iconst(Type::B1, is as i64)
            }
            I::InLibrary => {
                self.cx.asks_for_the_target(self.frames[self.fr].def);
                let is = self.cx.target_of(self.frames[self.fr].def).form == Form::Library;
                self.b.iconst(Type::B1, is as i64)
            }
            I::OnMacos | I::OnIos | I::OnAndroid | I::OnFreebsd | I::OnBsd | I::OnArm | I::OnRiscv | I::OnX64 | I::OnWindows | I::OnWasm | I::OnWeb | I::OnCores | I::OnBare | I::OnCard => {
                self.cx.asks_for_the_target(self.frames[self.fr].def);
                let target = self.cx.target_of(self.frames[self.fr].def);
                let is = match op {
                    I::OnMacos => target.os.is_apple(),
                    I::OnIos => target.os.is_ios(),
                    I::OnAndroid => target.os == Os::Android,
                    I::OnFreebsd => target.os == Os::FreeBsd,
                    I::OnBsd => target.os.is_bsd(),
                    I::OnWindows => target.os == Os::Windows,
                    I::OnRiscv => target.arch == Arch::Rv64,
                    I::OnWasm => target.arch == Arch::Wasm32,
                    I::OnWeb => target.os == Os::Web,
                    I::OnCores => target.moves_tasks,
                    I::OnX64 => target.arch == Arch::X64 && !target.is_wasm(),
                    I::OnBare => target.is_bare(),
                    I::OnCard => self.cx.opts.card,
                    _ => target.arch == Arch::A64,
                };
                self.b.iconst(Type::B1, is as i64)
            }
            I::BeforeAvx => {
                self.cx.asks_for_the_target(self.frames[self.fr].def);
                self.b.iconst(Type::B1, self.cx.opts.before_avx as i64)
            }
            I::ForDebug => {
                self.cx.asks_for_the_target(self.frames[self.fr].def);
                self.b.iconst(Type::B1, self.cx.opts.for_debug as i64)
            }
            I::ClosesWhatEnded => {
                self.cx.asks_for_the_target(self.frames[self.fr].def);
                self.b.iconst(Type::B1, self.cx.opts.closes_what_ended as i64)
            }
            I::ClosesEveryPage => {
                self.cx.asks_for_the_target(self.frames[self.fr].def);
                self.b.iconst(Type::B1, self.cx.opts.closes_every_page as i64)
            }
            I::Interpreted => {
                self.cx.asks_for_the_target(self.frames[self.fr].def);
                self.b.iconst(Type::B1, self.cx.opts.interpreted as i64)
            }
            I::ForSize => {
                self.cx.asks_for_the_target(self.frames[self.fr].def);
                if self.cx.opts.for_debug {
                    self.b.iconst(Type::B1, 1)
                } else {
                    self.told_at_the_end(dream_ir::FOR_SIZE, 0)
                }
            }
            I::EnteredByC => {
                self.cx.asks_for_the_target(self.frames[self.fr].def);
                match self.cx.target_of(self.frames[self.fr].def).form {
                    Form::Hosted => self.told_at_the_end(dream_ir::ENTERED_BY_C, 1),
                    form => self.b.iconst(Type::B1, (form == Form::Library) as i64),
                }
            }
            I::ThreadPtr => self.b.ins(Inst::ThreadPtr),
            I::WatchTable => self.watch_table(),
            I::CoverTable => self.cover_table(),
            I::PowersTable => self.powers_table(),
            I::OrderTable => self.order_table(),
            I::CpuFeatures if self.cx.opts.target.arch == Arch::A64 && self.cx.opts.target.os.is_apple() => {
                let known = if self.cx.opts.target.os == Os::MacOs { EVERY_MAC } else { EVERY_APPLE_PROCESSOR };
                self.b.iconst(ty, known)
            }
            I::CpuFeatures if self.cx.opts.target.arch == Arch::Wasm32 => self.b.iconst(ty, 0),
            I::CpuFeatures => {
                let t = self.b.ins(Inst::ThreadPtr);
                self.b.load(ty, t, self.b.word_at(CPU_FEATURES_WORD), Mem::natural(ty).with(Mem::DEREF))
            }
            I::ShaMessageFirst | I::ShaMessageSecond | I::ShaRounds | I::ShaHash | I::ShaHashSecond | I::ShaSchedule | I::Sha512Hash | I::Sha512HashSecond | I::Sha512MessageFirst | I::Sha512Schedule | I::CarrylessLow | I::CarrylessHigh | I::MultiplyLow52 | I::MultiplyHigh52 | I::Crc32cWord | I::AesRound | I::AesLastRound | I::AesUndoRound | I::AesUndoLastRound if self.has_no_instruction(op, ty) => {
                self.b.trap(TrapCode::Unreachable);
                return self.dead_place(l);
            }
            I::AesRound | I::AesLastRound | I::AesUndoRound | I::AesUndoLastRound if self.cx.opts.target.arch == Arch::A64 => {
                let op = match op {
                    I::AesRound => DigestOp::AesKeyed,
                    I::AesLastRound => DigestOp::AesKeyedLast,
                    I::AesUndoRound => DigestOp::AesUnkeyed,
                    _ => DigestOp::AesUnkeyedLast,
                };
                let none = self.zero_of(ty);
                let mixed = self.b.ins(Inst::Digest(op, v[0], none));
                self.b.bin(dream_ir::BinOp::Xor, mixed, v[1])
            }
            I::ShaRounds => self.b.ins(Inst::Sha(ShaOp::Rounds, v[0], v[1], v[2])),
            I::ShaHash => self.b.ins(Inst::Sha(ShaOp::Hash, v[0], v[1], v[2])),
            I::ShaHashSecond => self.b.ins(Inst::Sha(ShaOp::HashSecond, v[0], v[1], v[2])),
            I::ShaSchedule => self.b.ins(Inst::Sha(ShaOp::Schedule, v[0], v[1], v[2])),
            I::Sha512Hash => self.b.ins(Inst::Sha(ShaOp::Hash512, v[0], v[1], v[2])),
            I::Sha512HashSecond => self.b.ins(Inst::Sha(ShaOp::HashSecond512, v[0], v[1], v[2])),
            I::Sha512Schedule => self.b.ins(Inst::Sha(ShaOp::Schedule512, v[0], v[1], v[2])),
            I::Sha512MessageFirst => self.b.ins(Inst::Digest(DigestOp::Sha512Msg1, v[0], v[1])),
            I::CarrylessLow => self.b.ins(Inst::Digest(DigestOp::ClmulLow, v[0], v[1])),
            I::CarrylessHigh => self.b.ins(Inst::Digest(DigestOp::ClmulHigh, v[0], v[1])),
            I::MultiplyLow52 => self.b.ins(Inst::Digest(DigestOp::MulLow52, v[0], v[1])),
            I::MultiplyHigh52 => self.b.ins(Inst::Digest(DigestOp::MulHigh52, v[0], v[1])),
            I::Crc32cWord => self.b.ins(Inst::Digest(DigestOp::Crc32c, v[0], v[1])),
            I::ShaMessageFirst => self.b.ins(Inst::Digest(DigestOp::ShaMsg1, v[0], v[1])),
            I::ShaMessageSecond => self.b.ins(Inst::Digest(DigestOp::ShaMsg2, v[0], v[1])),
            I::AesRound => self.b.ins(Inst::Digest(DigestOp::AesEnc, v[0], v[1])),
            I::AesLastRound => self.b.ins(Inst::Digest(DigestOp::AesEncLast, v[0], v[1])),
            I::AesUndoRound => self.b.ins(Inst::Digest(DigestOp::AesDec, v[0], v[1])),
            I::AesUndoLastRound => self.b.ins(Inst::Digest(DigestOp::AesDecLast, v[0], v[1])),
            I::EntryStack => {
                let t = self.b.ins(Inst::ThreadPtr);
                self.b.load(ty, t, self.b.word_at(ENTRY_STACK_WORD), Mem::natural(ty))
            }
            I::SwitchStack | I::SwitchTask => {
                let to = self.b.pointer_at(v[1]);
                let arg = self.b.wide(v[2]);
                let block = if op == I::SwitchTask { v[3] } else { Value::NONE };
                let maker = self.cx.opts.leaks.then(|| self.maker_word());
                let given = self.b.ins(Inst::SwitchStack { save: v[0], to, arg, block });
                if let Some(maker) = maker {
                    self.set_maker(maker);
                }
                let word = self.b.word();
                if word == Type::I64 { given } else { self.b.cast(CastOp::Trunc, word, given) }
            }
            I::CallAddr => {
                let abi = crate::abi::plain(self.cx, &[Ty::USIZE], Ty::USIZE);
                let sig = self.local_sig(&abi.sig);
                let f = self.b.pointer_at(v[0]);
                let word = self.b.word();
                self.b.call(dream_ir::Callee::Indirect(f, sig), &[v[1]], &[word])[0]
            }
            I::CallCode => {
                let abi = crate::abi::plain(self.cx, &[Ty::USIZE], Ty::UNIT);
                let sig = self.local_sig(&abi.sig);
                let f = self.b.pointer_at(v[0]);
                self.b.call(dream_ir::Callee::Indirect(f, sig), &[v[1]], &[]);
                return Self::unit();
            }
            I::CallSystem if self.cx.opts.target.is_wasm() => {
                self.b.trap(TrapCode::Unreachable);
                return self.dead_place(l);
            }
            I::CallSystem => {
                let word = Param::new(Type::I64);
                let sig = Sig { params: vec![word; 2], rets: vec![Type::I64], conv: Conv::System, errs: None };
                let sig = self.local_sig(&sig);
                let f = self.b.cast(CastOp::IntToPtr, Type::PTR, v[0]);
                self.b.call(dream_ir::Callee::Indirect(f, sig), &v[1..3], &[Type::I64])[0]
            }
            I::Trap | I::TrapElsewhere => {
                let here = self.b.span;
                if op == I::TrapElsewhere {
                    self.b.span = dream_base::Span::NONE;
                }
                self.b.trap(TrapCode::Panic);
                self.b.span = here;
                return self.dead_place(l);
            }
            I::Unreachable => {
                self.b.unreachable();
                return self.dead_place(l);
            }
            I::Likely | I::Unlikely => {
                let (t, f) = (self.b.join(0), self.b.join(0));
                let end = self.b.join(1);
                self.b.branch(v[0], t, f, if op == I::Likely { Hint::Likely } else { Hint::Unlikely });
                for (j, k) in [(t, 1), (f, 0)] {
                    self.b.seal(j);
                    let c = self.b.iconst(Type::B1, k);
                    self.b.goto(end, &[c]);
                }
                return Place::Val(self.b.seal(end));
            }
            I::Pause => {
                self.b.emit(Inst::Pause);
                return Self::unit();
            }
            I::Prefetch => {
                self.b.emit(Inst::Prefetch(v[0]));
                return Self::unit();
            }
            I::CycleCount => self.b.ins(Inst::CycleCount),
            I::BlackBox => self.b.ins(Inst::BlackBox(v[0])),
            I::ServiceData => match self.env_find(t0).addr {
                Some(a) => {
                    let p = self.pointer(a);
                    self.b.number_of(p)
                }
                None => self.b.size(0),
            },
            I::TypeInfo | I::TokenOp | I::CodeOp => {
                self.unsupported("a compile-time operation in running code");
                return self.dead_place(l);
            }
            I::Zeroed | I::Blank | I::OrderNumber | I::OrderText | I::RefPlace | I::RefLoad | I::PtrLoad | I::PtrPeek | I::HeldLoad | I::PtrStore | I::AddrOf | I::AddrOfMut | I::TypeTable | I::TableBehind | I::Behind | I::SpentBuffer | I::Dispose | I::FnAddr | I::MainAddr | I::StackNeed | I::CrossesCores | I::WaitsElsewhere | I::MayWait | I::Machine | I::MachinePure | I::PreservedRegisters | I::Privileged | I::InterruptAddr | I::CCall | I::WindowsCall | I::WindowsCallAt | I::HostCall | I::CardCall | I::CardMade | I::CardEarly | I::MemoryGrow | I::MemorySize | I::Foreign | I::ForeignWaits | I::ForeignVariadic | I::ForeignPointer | I::ForeignPlace | I::OwnPlace | I::OwnPlaceOfThread | I::OwnPlacesOfThreads | I::ForeignEntry | I::ForeignClosure => unreachable!(),
        };
        one(r)
    }

    fn place_in_order(&mut self, x: Value, order: &crate::laws::NumberPart) -> Value {
        let ty = self.b.f.ty(x);
        let (bits, whole) = match ty {
            Type::F32 => (Type::I32, true),
            Type::F64 => (Type::I64, true),
            _ => (ty, false),
        };
        let given = x;
        let mut x = x;
        if order.equals_differ {
            let zero = self.b.fconst(ty, 0);
            x = self.b.bin(dream_ir::BinOp::FAdd, x, zero);
        }
        if whole {
            x = self.b.cast(CastOp::Bitcast, bits, x);
        }
        if order.signed {
            let last = bits.scalar_bits() as i64 - 1;
            if whole {
                let by = self.b.iconst(bits, last);
                let negative = self.b.bin(dream_ir::BinOp::AShr, x, by);
                let by = self.b.iconst(bits, 1);
                let turned = self.b.bin(dream_ir::BinOp::LShr, negative, by);
                x = self.b.bin(dream_ir::BinOp::Xor, x, turned);
            }
            let sign = self.b.iconst(bits, i64::MIN >> (63 - last));
            x = self.b.bin(dream_ir::BinOp::Xor, x, sign);
        }
        if order.equals_differ {
            let last = self.b.iconst(bits, -1);
            let number = self.b.ins(Inst::Fcmp(Fcc::Eq, given, given));
            x = self.b.ins(Inst::Select(number, x, last));
        }
        if order.down {
            let all = self.b.iconst(bits, -1);
            x = self.b.bin(dream_ir::BinOp::Xor, x, all);
        }
        if bits == Type::I64 { x } else { self.b.cast(CastOp::Zext, Type::I64, x) }
    }

    fn count_to_come(&mut self, mut p: Place, mut il: Lay, item: Lay) -> Option<Place> {
        if item.zero() || self.cx.opts.small {
            return None;
        }
        loop {
            let TyKind::Opaque(def, _) = il.ty.kind() else { return None };
            let Place::Known(k) = p else { return None };
            let Known::Iter { params, .. } = &self.known[k as usize] else { return None };
            let from = &params.first()?.0;
            (p, il) = (from.place, from.lay);
            let lang = &self.cx.lang;
            let of_map = [lang.map_iter, lang.map_keys, lang.map_values, lang.map_into_iter].contains(&def);
            if !of_map && def != lang.set_iter {
                if !self.cx.face(def).gives_each {
                    return None;
                }
                continue;
            }
            let (map, ml) = if of_map { (p, il) } else { self.field(p, il, 0) };
            let TyKind::Adt(d, _) = ml.ty.kind() else { return None };
            let len = self.cx.p.adts[&d].variants[0].fields.iter().position(|f| f.name.as_str() == "len")?;
            let (count, cl) = self.field(map, ml, len as u32);
            return Some(Place::Val(self.read(count, cl)));
        }
    }

    fn spent_buffer(&mut self, mut p: Place, mut il: Lay, item: Lay) -> Option<(Value, Value)> {
        if item.zero() || !self.current_alloc().is_some_and(|record| self.cx.is_arena(record)) {
            return None;
        }
        let (mut made_by, mut taken) = (None, None);
        loop {
            let TyKind::Opaque(def, _) = il.ty.kind() else { return None };
            if def != self.cx.lang.vec_into_iter && !self.cx.face(def).thins {
                return None;
            }
            (p, il) = match p {
                Place::Known(k) => {
                    let Known::Iter { params, ours, lent, arena, .. } = &self.known[k as usize] else { return None };
                    if ours.is_some() || lent.is_some() {
                        return None;
                    }
                    (made_by, taken) = (*arena, Some(k));
                    (params[0].0.place, params[0].0.lay)
                }
                _ => {
                    let il = self.solid(il);
                    self.field(p, il, 1)
                }
            };
            if def != self.cx.lang.vec_into_iter {
                continue;
            }
            let TyKind::Adt(_, &[from]) = il.ty.kind() else { return None };
            let from = self.lay(from);
            return ((from.size, from.align) == (item.size, item.align)).then(|| {
                let v = self.read(p, il);
                if self.cx.opts.contracts {
                    let fits = self.b.cmp(Cc::Ule, v[1], v[2]);
                    self.claimed(fits);
                }
                let here = self.env_find(self.cx.alloc_service());
                if let Some(Known::Iter { arena, .. }) = taken.map(|k| &mut self.known[k as usize]) {
                    *arena = None;
                }
                if made_by.is_some_and(|by| by.ty == here.ty && by.addr == here.addr) {
                    return (v[0], v[2]);
                }
                let (none, zero) = (self.dangling(item), self.b.size(0));
                let is_ours = self.has_made(v[0], v[2], item);
                (self.b.select(is_ours, v[0], none), self.b.select(is_ours, v[2], zero))
            });
        }
    }
    pub fn two(&mut self, l: Lay, a: Value, b: Value) -> Place {
        debug_assert_eq!(l.n(), 2);
        Place::Val(Vals::of(&[a, b]))
    }
    fn carry(&mut self, t: Ty, subtracts: bool, a: Value, b: Value, c: Value) -> Place {
        let ty = self.b.ty(a);
        let s = signed(t);
        if ty == Type::I64 && !s {
            let (sum, out) = self.b.ins2(Inst::Carry(subtracts, a, b, c));
            return Place::Val(Vals::of(&[sum, out]));
        }
        let k = match (subtracts, s) {
            (false, false) => CkOp::UAdd,
            (false, true) => CkOp::SAdd,
            (true, false) => CkOp::USub,
            (true, true) => CkOp::SSub,
        };
        let (part, once) = self.b.ins2(Inst::Ovf(k, a, b));
        let c = self.b.resize(c, ty, false);
        let (sum, again) = self.b.ins2(Inst::Ovf(k, part, c));
        let out = self.b.bin(if s { B::Xor } else { B::Or }, once, again);
        Place::Val(Vals::of(&[sum, out]))
    }
    fn mul_wide(&mut self, t: Ty, a: Value, b: Value) -> Place {
        let ty = self.b.ty(a);
        let s = signed(t);
        if ty == Type::I64 {
            let (lo, hi) = self.b.ins2(Inst::MulWide(s, a, b));
            return Place::Val(Vals::of(&[lo, hi]));
        }
        let wide = Type::int_of_bytes(ty.bytes() * 2);
        let (x, y) = (self.b.resize(a, wide, s), self.b.resize(b, wide, s));
        let p = self.b.bin(B::Mul, x, y);
        let n = self.b.iconst(wide, ty.scalar_bits() as i64);
        let h = self.b.bin(B::LShr, p, n);
        let (lo, hi) = (self.b.resize(p, ty, false), self.b.resize(h, ty, false));
        Place::Val(Vals::of(&[lo, hi]))
    }
    pub fn vector_cast(&mut self, v: Value, from: Ty, to: Ty, ty: Type) -> Option<Value> {
        let ft = self.b.ty(v);
        if ft == ty {
            return Some(v);
        }
        if ft.lanes() != ty.lanes() {
            return (ft.bytes() == ty.bytes()).then(|| self.b.cast(CastOp::Bitcast, ty, v));
        }
        let op = match (ft.is_float(), ty.is_float()) {
            (false, false) => match ft.scalar_bytes().cmp(&ty.scalar_bytes()) {
                std::cmp::Ordering::Less if signed(from) => CastOp::Sext,
                std::cmp::Ordering::Less => CastOp::Zext,
                std::cmp::Ordering::Greater => CastOp::Trunc,
                std::cmp::Ordering::Equal => return Some(v),
            },
            (true, true) if ft.scalar_bytes() < ty.scalar_bytes() => CastOp::FpExt,
            (true, true) => CastOp::FpTrunc,
            (true, false) => if signed(to) { CastOp::FpToSi } else { CastOp::FpToUi },
            (false, true) => if signed(from) { CastOp::SiToFp } else { CastOp::UiToFp },
        };
        Some(self.b.cast(op, ty, v))
    }

    fn lane_in_memory(&mut self, v: Value, lane: Value, new: Option<Value>) -> Place {
        if self.b.dead() {
            return Place::Val(Vals::dead(1));
        }
        let ty = self.b.ty(v);
        let (bytes, whole) = (ty.scalar_bytes(), Mem::align(ty.bytes()));
        let count = self.b.size(ty.lanes() as i64);
        let inside = self.b.cmp(Cc::Ult, lane, count);
        self.b.check(inside, TrapCode::Bounds);
        let slot = self.b.slot(ty.bytes() as u64, ty.bytes());
        let base = self.b.slot_addr(slot, 0);
        self.b.store(v, base, 0, whole);
        let at = self.b.addr(base, lane, bytes, 0);
        let r = match new {
            None => self.b.load(ty.scalar(), at, 0, Mem::align(bytes)),
            Some(x) => {
                self.b.store(x, at, 0, Mem::align(bytes));
                self.b.load(ty, base, 0, whole)
            }
        };
        Place::Val(Vals::of(&[r]))
    }
    fn divide_lanes(&mut self, a: Value, b: Value, el: Ty) -> Value {
        if self.b.dead() {
            return Value::NONE;
        }
        let mut r = a;
        for k in 0..self.b.ty(a).lanes() as u8 {
            let (x, y) = (self.b.ins(Inst::Extract(a, k)), self.b.ins(Inst::Extract(b, k)));
            let q = self.binary(ExprId::NONE, BinOp::Div, Overflow::Trap, el, x, y);
            r = self.b.ins(Inst::Insert(r, q, k));
        }
        r
    }

    fn call_c(&mut self, args: &[ExprId], l: Lay) -> Place {
        const IN_REGISTERS: usize = 8;
        const VARIADIC: [(&str, usize); 4] = [("open", 2), ("openat", 3), ("fcntl", 2), ("ioctl", 2)];
        let ExprKind::Str(name) = self.kind(args[0]) else {
            self.unsupported("a C function whose name is not written out");
            return self.dead_place(l);
        };
        let mut given: Vec<Value> = vec![];
        order::list(&args[1..], &mut |_, _, a| given.push(self.value(a)[0]));
        if self.b.dead() {
            return self.dead_place(l);
        }
        if self.cx.opts.target.os == Os::FreeBsd {
            let is_static = self.cx.opts.target.form == Form::Static;
            if let Some(number) = crate::freebsd::number_of(name.as_str()).filter(|_| is_static || name.as_str() != "fork") {
                let mut words = vec![self.b.i64(number)];
                words.extend(given);
                if name.as_str() == "sendfile" {
                    words.push(self.b.i64(0));
                }
                let list = self.b.f.vals.extend(words);
                return Place::Val(Vals::of(&[self.b.ins(Inst::Syscall(list))]));
            }
            if is_static {
                self.unsupported("a function of C that is no system call of FreeBSD");
                return self.dead_place(l);
            }
            if name.as_str().starts_with("pthread_") {
                let name = Symbol::intern(&format!("{name}@pthread"));
                let (f, _) = self.cx.inst(InstKey { def: DefId::NONE, part: Part::Extern(name, given.len() as u8), args: &[] });
                return Place::Val(Vals::of(&self.b.call(dream_ir::Callee::Func(f), &given, &[Type::I64])));
            }
        }
        if let Some((_, fixed)) = VARIADIC.iter().find(|v| v.0 == name.as_str()) {
            let none = self.b.i64(0);
            given.splice(*fixed..*fixed, std::iter::repeat_n(none, IN_REGISTERS - fixed));
        }
        let (f, _) = self.cx.inst(InstKey { def: DefId::NONE, part: Part::Extern(name, given.len() as u8), args: &[] });
        Place::Val(Vals::of(&self.b.call(dream_ir::Callee::Func(f), &given, &[Type::I64])))
    }
    fn number_of(&mut self, e: ExprId) -> Option<i128> {
        match self.kind(e) {
            ExprKind::Const(d, args) => {
                let args = self.mono_list(args);
                self.cx.fold_const(d, args, 0)
            }
            _ => self.known_number(e),
        }
    }
    fn privileged(&mut self, args: &[ExprId], l: Lay) -> Place {
        let ExprKind::Str(name) = self.kind(args[0]) else {
            self.unsupported("an instruction whose name is not written out");
            return self.dead_place(l);
        };
        let (Some(op), Some(number)) = (dream_ir::PrivilegedOp::from_name(name.as_str()), self.number_of(args[1])) else {
            self.unsupported("an instruction this compiler does not know");
            return self.dead_place(l);
        };
        let arch = self.cx.opts.target.arch;
        let is_known_here = if op.is_of_arm() { arch == Arch::A64 } else { arch == Arch::X64 };
        if !is_known_here {
            self.b.trap(TrapCode::Unreachable);
            return self.dead_place(l);
        }
        let given: Vec<Value> = args[2..].iter().map(|a| self.value(*a)[0]).collect();
        if self.b.dead() {
            return self.dead_place(l);
        }
        let r = self.b.ins(Inst::Privileged(op, number as u32, given[0], given[1]));
        Place::Val(Vals::of(&[r]))
    }
    fn entry_of_interrupt(&mut self, args: &[ExprId], l: Lay) -> Place {
        let Some(line) = self.number_of(args[1]).and_then(|n| u32::try_from(n).ok()) else {
            self.unsupported("the entry of an interrupt whose number is not written out");
            return self.dead_place(l);
        };
        if !self.cx.opts.target.is_bare() {
            self.b.trap(TrapCode::Unreachable);
            return self.dead_place(l);
        }
        let Some(InstKey { def, part: Part::OwnedCode(closure), args }) = self.callback(args[0]) else { return self.dead_place(l) };
        if self.b.dead() {
            return self.dead_place(l);
        }
        let (entry, _) = self.cx.inst(InstKey { def, part: Part::Interrupt { closure, line }, args });
        let p = self.b.ins(Inst::FuncAddr(entry));
        Place::Val(Vals::of(&[self.b.number_of(p)]))
    }
    fn call_host(&mut self, args: &[ExprId], l: Lay) -> Place {
        if self.cx.opts.target.arch != Arch::Wasm32 {
            self.b.trap(TrapCode::Unreachable);
            return self.dead_place(l);
        }
        let ExprKind::Str(name) = self.kind(args[0]) else {
            self.unsupported("a function of the host whose name is not written out");
            return self.dead_place(l);
        };
        let words = match self.kind(args[1]) {
            ExprKind::Tuple(words) => self.body().expr_lists[words].to_vec(),
            _ => vec![args[1]],
        };
        let given: Vec<Value> = words.iter().flat_map(|w| self.value(*w).to_vec()).collect();
        if self.b.dead() {
            return self.dead_place(l);
        }
        if name.as_str() == WAIT_FOR_HOST {
            let nothing = self.b.iconst(self.b.word(), 0);
            let to = self.b.pointer_at(nothing);
            let nothing = self.b.wide(nothing);
            self.b.ins(Inst::SwitchStack { save: given[0], to, arg: nothing, block: Value::NONE });
            return Place::Val(Vals::of(&[]));
        }
        self.call_import(name, &given, l)
    }
    fn loosely(&self, ty: Type) -> Mem {
        if self.cx.opts.card { Mem::natural(ty) } else { Mem::align(1) }
    }
    fn words_of(&self, e: ExprId) -> Vec<ExprId> {
        match self.kind(e) {
            ExprKind::Tuple(words) => self.body().expr_lists[words].to_vec(),
            _ => vec![e],
        }
    }
    fn call_card(&mut self, args: &[ExprId], l: Lay) -> Place {
        if !self.cx.opts.card {
            self.b.trap(TrapCode::Unreachable);
            return self.dead_place(l);
        }
        let ExprKind::Str(name) = self.kind(args[0]) else {
            self.unsupported("a function of the graphics card whose name is not written out");
            return self.dead_place(l);
        };
        if name.as_str() == ASKS_NEAR {
            self.cx.asked_near.store(true, std::sync::atomic::Ordering::Relaxed);
            let near = self.cx.opts.near as i64;
            return Place::Val(Vals::of(&[self.b.iconst(Type::B1, near)]));
        }
        let words = self.words_of(args[1]);
        let given: Vec<Value> = words.iter().flat_map(|w| self.value(*w).to_vec()).collect();
        if self.b.dead() {
            return self.dead_place(l);
        }
        let mut parts = vec![];
        if matches!(l.kind, Kind::Scalar) && l.n() == 1 && l.comps[0].ty.is_ptr() {
            parts.push(crate::card::Leaf { ty: l.comps[0].ty, at: 0, rest: 0, is_half: false });
        } else if crate::card::leaves(l, 0, &mut parts).is_err() {
            self.unsupported("a function of the graphics card that returns something else than numbers");
            return self.dead_place(l);
        }
        let rets: Vec<Type> = parts.iter().map(|p| p.ty).collect();
        let f = self.cx.card_call(name, given.iter().map(|v| self.b.f.ty(*v)).collect(), &rets);
        let made = self.b.call(dream_ir::Callee::Func(f), &given, &rets);
        if l.ssa {
            return Place::Val(Vals::of(&made));
        }
        let to = self.temp(l);
        for (p, v) in parts.iter().zip(made.to_vec()) {
            self.store_as(to.add(p.at), v, Holds::Plain);
        }
        Place::Mem(to)
    }
    fn made_for_card(&mut self, args: &[ExprId], l: Lay) -> Place {
        let (ExprKind::FnItem(def, []), ExprKind::Str(stage), ExprKind::Int(group), ExprKind::Str(what)) = (self.kind(args[0]), self.kind(args[1]), self.kind(args[2]), self.kind(args[3])) else {
            self.unsupported("a function for the graphics card that is not written out");
            return self.dead_place(l);
        };
        let span = self.cx.sources.called(self.body().exprs[args[0]].span);
        let Some(card) = self.cx.card(self.frames[self.fr].def, def, stage.as_str(), group as u32, span) else {
            self.b.trap(TrapCode::Unreachable);
            return self.dead_place(l);
        };
        Place::Val(match what.as_str() {
            "code" => self.aligned_bytes_value(&card.made.code),
            "facts" => self.bytes_value(&card.made.facts),
            "least" => self.bytes_value(&[card.least]),
            "code_otherwise" => self.aligned_bytes_value(card.otherwise.as_ref().map_or(&[], |o| &o.1.code)),
            "facts_otherwise" => self.bytes_value(card.otherwise.as_ref().map_or(&[], |o| &o.1.facts)),
            _ => self.bytes_value(card.troubles.as_bytes()),
        })
    }
    fn done_early(&mut self, args: &[ExprId], l: Lay) -> Place {
        let (ExprKind::FnItem(def, []), ExprKind::Str(stage), ExprKind::Int(group)) = (self.kind(args[0]), self.kind(args[1]), self.kind(args[2])) else {
            self.unsupported("a function for the graphics card that is not written out");
            return self.dead_place(l);
        };
        let given = self.value(args[3])[0];
        if self.b.dead() {
            return self.dead_place(l);
        }
        let span = self.cx.sources.called(self.body().exprs[args[0]].span);
        let mut fits = None;
        if let Some(card) = self.cx.card(self.frames[self.fr].def, def, stage.as_str(), group as u32, span)
            && card.early.is_some()
        {
            let (f, _) = self.cx.inst(InstKey { def, part: Part::Early, args: &[] });
            let place = self.b.pointer_at(given);
            self.b.call(dream_ir::Callee::Func(f), &[place], &[]);
            if let Some((at, _)) = card.otherwise {
                let word = self.b.load(Type::I32, place, at as i32, Mem::natural(Type::I32));
                let zero = self.b.iconst(Type::I32, 0);
                fits = Some(self.b.cmp(dream_ir::Cc::Ne, word, zero));
            }
        }
        let fits = fits.unwrap_or_else(|| self.b.iconst(Type::B1, 1));
        Place::Val(Vals::of(&[fits]))
    }
    fn aligned_bytes_value(&mut self, b: &[u8]) -> Vals {
        let g = self.cx.global(dream_ir::Global { data: b.to_vec(), align_log2: 2, ..dream_ir::Global::default() });
        let ptr = self.b.ins(Inst::GlobalAddr(g, 0));
        let n = self.b.size(b.len() as i64);
        self.pair(ptr, n)
    }
    fn ask_engine(&mut self, op: Intrinsic, args: &[ExprId], l: Lay) -> Place {
        if self.cx.opts.target.arch != Arch::Wasm32 {
            self.b.trap(TrapCode::Unreachable);
            return self.dead_place(l);
        }
        let given: Vec<Value> = args.iter().map(|a| self.value(*a)[0]).collect();
        if self.b.dead() {
            return self.dead_place(l);
        }
        let name = if op == Intrinsic::MemoryGrow { "memory.grow@wasm" } else { "memory.size@wasm" };
        self.call_import(Symbol::intern(name), &given, l)
    }
    fn call_import(&mut self, name: Symbol, given: &[Value], l: Lay) -> Place {
        let params = given.iter().map(|v| Param::new(self.b.f.ty(*v))).collect();
        let rets: Vec<Type> = l.comps.iter().map(|c| c.ty).collect();
        let sig = crate::c::kept(Sig { params, rets: rets.clone(), conv: dream_ir::Conv::Wasm, ..Sig::default() });
        let (f, _) = self.cx.inst(InstKey { def: DefId::NONE, part: Part::Import(name, sig), args: &[] });
        Place::Val(Vals::of(&self.b.call(dream_ir::Callee::Func(f), given, &rets)))
    }
    fn call_windows(&mut self, op: Intrinsic, args: &[ExprId], l: Lay) -> Place {
        if self.cx.opts.target.os != Os::Windows {
            self.b.trap(TrapCode::Unreachable);
            return self.dead_place(l);
        }
        let ExprKind::Array(words) = self.kind(args[1]) else {
            self.unsupported("a function of Windows whose arguments are not written out");
            return self.dead_place(l);
        };
        let code = (op == Intrinsic::WindowsCallAt).then(|| self.value(args[0])[0]);
        let words = self.body().expr_lists[words].to_vec();
        let given: Vec<Value> = words.iter().map(|w| self.value(*w)[0]).collect();
        if self.b.dead() {
            return self.dead_place(l);
        }
        let callee = if let Some(code) = code {
            let sig = self.local_sig(&crate::abi::of_system(self.cx, given.len()).sig);
            dream_ir::Callee::Indirect(self.b.cast(CastOp::IntToPtr, Type::PTR, code), sig)
        } else if let ExprKind::Str(name) = self.kind(args[0]) {
            dream_ir::Callee::Func(self.cx.inst(InstKey { def: DefId::NONE, part: Part::Extern(name, given.len() as u8), args: &[] }).0)
        } else {
            self.unsupported("a function of Windows whose name is not written out");
            return self.dead_place(l);
        };
        Place::Val(Vals::of(&self.b.call(callee, &given, &[Type::I64])))
    }
    fn code_address(&mut self, op: Intrinsic, f: ExprId, l: Lay) -> Place {
        let held = self.type_of(f);
        if op == Intrinsic::FnAddr
            && let TyKind::Fn(t) = held.kind()
            && t.kind == FnKind::Address
        {
            let held = self.lay(held);
            let place = self.place(f);
            let at = self.read(place, held)[0];
            return if self.b.dead() { self.dead_place(l) } else { Place::Val(Vals::of(&[self.b.number_of(at)])) };
        }
        if let ExprKind::FnItem(def, args) = self.kind(f) {
            let args = self.mono_list(args);
            return self.address_of(op, self.cx.whole(def, args));
        }
        match self.callback(f) {
            Some(key) => self.address_of(op, key),
            None => self.dead_place(l),
        }
    }
    fn callback(&mut self, f: ExprId) -> Option<InstKey> {
        let ty = self.type_of(f);
        let TyKind::Closure(def, id, args) = ty.kind() else {
            self.unsupported("the address of this kind of function");
            return None;
        };
        let body = self.cx.bodies.body(def).unwrap();
        if !body.closures[ClosureId(id)].params.is_empty() {
            self.unsupported("the address of a callback with parameters");
            return None;
        }
        Some(InstKey { def, part: Part::OwnedCode(id), args })
    }
    fn address_of(&mut self, op: Intrinsic, key: InstKey) -> Place {
        if self.b.dead() {
            return Place::Val(Vals::dead(1));
        }
        let (id, _) = self.cx.inst(key);
        let r = if op == Intrinsic::FnAddr {
            let p = self.b.ins(Inst::FuncAddr(id));
            self.b.number_of(p)
        } else {
            let g = self.cx.stack_need(id);
            let p = self.b.ins(Inst::GlobalAddr(g, 0));
            let word = self.b.word();
            self.b.load(word, p, 0, Mem::natural(word))
        };
        Place::Val(Vals::of(&[r]))
    }
}

#[derive(Clone, Copy)]
enum NoPlace {
    Value,
    Field,
    Name,
}
enum NameOf {
    Let,
    Part,
    Error,
    Loop(IterSource, Mode),
}
enum Named {
    Own,
    Copy,
    Part(ExprId),
}

fn itself(mut t: Ty) -> Ty {
    while let TyKind::View(of) | TyKind::MutRef(of) = t.kind() {
        t = of;
    }
    t
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    fn copied_in_registers(&mut self, given: ExprId) -> Option<LocalId> {
        let refers = |t: Ty| matches!(t.kind(), TyKind::View(_) | TyKind::MutRef(_));
        let (mut e, mut t) = (given, self.type_of(given));
        let is_written = self.body().exprs[given].span != self.b.span;
        if !is_written || refers(t) || self.lay(t).zero() {
            return None;
        }
        while let ExprKind::Field(x, _) = self.kind(e) {
            (e, t) = (x, self.type_of(x));
            if refers(t) {
                return None;
            }
        }
        let ExprKind::Local(l) = self.kind(e) else { return None };
        let local = &self.body().locals[l];
        let is_part_or_self = e != given || local.name == sym::SELF_VALUE;
        if !is_part_or_self || !self.lay(t).ssa || matches!(local.ty.kind(), TyKind::Param(..)) {
            return None;
        }
        let body = self.body();
        let is_named_alone = || body.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Let { pat, .. } if matches!(body.pats[pat].kind, PatKind::Bind { local, .. } if local == l)));
        (local.kind == LocalKind::Param(Mode::Read) || local.kind == LocalKind::Borrow && !is_named_alone()).then_some(l)
    }
    fn is_of_an_array(&mut self, given: ExprId) -> bool {
        let mut e = given;
        loop {
            if matches!(self.type_of(e).kind(), TyKind::Array(..)) {
                return true;
            }
            e = match self.kind(e) {
                ExprKind::Coerce(Coercion::ArrayToSlice | Coercion::ToView, x) | ExprKind::Slice { base: x, .. } => x,
                _ => return false,
            };
        }
    }
    fn no_place_beneath(&mut self, given: ExprId) -> Option<(ExprId, NoPlace)> {
        if self.body().exprs[given].span == self.b.span {
            return None;
        }
        let mut e = given;
        loop {
            match self.type_of(e).kind() {
                TyKind::MutRef(_) => return None,
                TyKind::View(of) if !self.is_handed_over(of) => return None,
                _ => {}
            }
            e = match self.kind(e) {
                ExprKind::Local(l) => match self.beneath_a_name(l, e) {
                    Named::Own => return None,
                    Named::Copy => return self.unless_empty(given, e, NoPlace::Name),
                    Named::Part(from) => from,
                },
                ExprKind::Const(..) | ExprKind::Intrinsic { op: I::PtrPeek, .. } => return None,
                ExprKind::Field(x, i) => {
                    if self.keeps_a_copy(x, i) {
                        return self.unless_empty(given, e, NoPlace::Field);
                    }
                    x
                }
                ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } => match itself(self.type_of(x)).kind() {
                    TyKind::Array(..) => x,
                    _ => return None,
                },
                ExprKind::Coerce(Coercion::Through | Coercion::VecToSlice | Coercion::StringToStr, _) => return None,
                ExprKind::Coerce(_, x) => x,
                _ => return self.unless_empty(given, e, NoPlace::Value),
            };
        }
    }
    fn constant_beneath(&mut self, given: ExprId) -> Option<ExprId> {
        let mut e = given;
        loop {
            e = match self.kind(e) {
                ExprKind::Const(..) => return Some(e),
                ExprKind::Field(x, i) if !self.keeps_a_copy(x, i) => x,
                ExprKind::Index(x, _) if matches!(self.type_of(x).kind(), TyKind::Array(..)) => x,
                _ => return None,
            };
        }
    }
    fn unless_empty(&mut self, given: ExprId, e: ExprId, why: NoPlace) -> Option<(ExprId, NoPlace)> {
        (!self.lay_of(given).zero()).then_some((e, why))
    }
    fn is_handed_over(&mut self, t: Ty) -> bool {
        if matches!(t.kind(), TyKind::Slice(_) | TyKind::Str | TyKind::Any(_) | TyKind::View(_) | TyKind::MutRef(_)) {
            return false;
        }
        let l = self.lay(t);
        l.ssa && !l.zero()
    }
    fn is_a_view_of_what_is_copied(&mut self, t: Ty, args: Tys) -> bool {
        let TyKind::View(x) = t.kind() else { return false };
        let x = self.cx.mono(x, args);
        if matches!(x.kind(), TyKind::Slice(_) | TyKind::Str | TyKind::Any(_) | TyKind::View(_) | TyKind::MutRef(_)) {
            return false;
        }
        self.is_handed_over(x) || resolve::is_copy(self.cx.p, x)
    }
    fn keeps_a_copy(&mut self, of: ExprId, i: u32) -> bool {
        let TyKind::Adt(d, args) = itself(self.type_of(of)).kind() else { return false };
        let of = &self.cx.p.adts[&d];
        !of.is_enum && self.is_a_view_of_what_is_copied(of.variants[0].fields[i as usize].ty, args)
    }
    fn reaches_into_others(&self, t: Ty, open: &mut Vec<Ty>) -> bool {
        t.any(&mut |x| match x.kind() {
            TyKind::View(_) | TyKind::MutRef(_) | TyKind::Slice(_) | TyKind::Any(_) | TyKind::Param(..) | TyKind::Assoc { .. } => true,
            TyKind::Adt(d, args) if !open.contains(&x) => {
                open.push(x);
                self.cx.p.adts[&d].variants.iter().flat_map(|v| &v.fields).any(|f| matches!(f.ty.kind(), TyKind::View(_)) || self.reaches_into_others(self.cx.mono(f.ty, args), open))
            }
            _ => false,
        })
    }
    fn beneath_a_name(&mut self, l: LocalId, e: ExprId) -> Named {
        let kind = self.body().locals[l].kind;
        if !matches!(kind, LocalKind::Borrow | LocalKind::Var) {
            return Named::Own;
        }
        let Some((pat, from, from_a)) = self.pattern_of(l) else { return Named::Own };
        let written = self.body().pats[pat].ty;
        let ty_of_all = self.mono(written);
        if matches!(from_a, NameOf::Let) && self.is_a_variable_beside_others(pat, from, l) {
            return Named::Own;
        }
        let named = self.type_of(e);
        let ty = itself(named);
        let is_lent = kind == LocalKind::Borrow || matches!(named.kind(), TyKind::View(_));
        let is_copied = resolve::is_copy(self.cx.p, ty) || is_lent && self.is_handed_over(ty);
        let is_an_item_of_its_own = match from_a {
            NameOf::Loop(IterSource::Range, _) => true,
            NameOf::Loop(IterSource::Slice | IterSource::Array, Mode::Move) => {
                let mut list = from;
                while let ExprKind::Coerce(_, x) = self.kind(list) {
                    list = x;
                }
                !matches!(self.type_of(list).kind(), TyKind::Slice(_) | TyKind::View(_) | TyKind::MutRef(_))
            }
            NameOf::Loop(_, Mode::Move) => matches!(written.kind(), TyKind::Param(..)),
            _ => false,
        };
        let is_of_a_value = match from_a {
            NameOf::Error => !self.reaches_into_others(ty_of_all, &mut vec![]),
            _ => is_an_item_of_its_own || self.is_made_anew(from),
        };
        if kind == LocalKind::Var && !is_copied || is_of_a_value {
            return Named::Own;
        }
        if is_copied { Named::Copy } else { Named::Part(from) }
    }
    fn pattern_of(&self, l: LocalId) -> Option<(PatId, ExprId, NameOf)> {
        let b = self.body();
        let names = |pat: PatId| {
            let mut found = false;
            pat_nodes(b, pat, &mut |p| found |= matches!(b.pats[p].kind, PatKind::Bind { local, .. } if local == l));
            found
        };
        let of_a_let = b.stmts.raw.iter().find_map(|s| match s.kind {
            StmtKind::Let { pat, init, .. } if names(pat) => Some((pat, init, NameOf::Let)),
            _ => None,
        });
        if let Some((pat, ..)) = of_a_let {
            return of_a_let.filter(|_| !matches!(b.pats[pat].kind, PatKind::Bind { sub, .. } if sub.is_none()));
        }
        b.exprs.raw.iter().find_map(|x| match x.kind {
            ExprKind::Is(v, _, pat) if names(pat) => Some((pat, v, NameOf::Part)),
            ExprKind::For { pat, iter, source, mode, .. } if names(pat) => Some((pat, iter, NameOf::Loop(source, mode))),
            ExprKind::Match { scrut, arms, .. } => b.arms[arms].iter().find(|a| names(a.pat)).map(|a| (a.pat, scrut, NameOf::Part)),
            ExprKind::Catch { value, arms } | ExprKind::CatchResult { value, arms } => b.arms[arms].iter().find(|a| names(a.pat)).map(|a| (a.pat, value, NameOf::Error)),
            _ => None,
        })
    }
    fn is_a_variable_beside_others(&self, pat: PatId, from: ExprId, l: LocalId) -> bool {
        let b = self.body();
        match (b.pats[pat].kind, b.exprs[from].kind) {
            (PatKind::Bind { local, sub }, _) => local == l && sub.is_none(),
            (PatKind::Tuple(pats), ExprKind::Tuple(values)) if pats.len() == values.len() => {
                b.pat_lists[pats].iter().zip(&b.expr_lists[values]).any(|(p, v)| self.is_a_variable_beside_others(*p, *v, l))
            }
            _ => false,
        }
    }
    fn is_made_anew(&mut self, e: ExprId) -> bool {
        match self.kind(e) {
            ExprKind::Call { callee, .. } => {
                let given = self.type_of(e);
                !self.shows_what_it_was_given(callee) && !self.reaches_into_others(given, &mut vec![])
            }
            ExprKind::Tuple(all) | ExprKind::Array(all) => {
                let all = self.body().expr_lists[all].to_vec();
                all.into_iter().all(|e| self.is_made_anew(e))
            }
            ExprKind::Coerce(Coercion::ArrayToSlice | Coercion::VecToSlice, x) | ExprKind::Repeat(x, _) => self.is_made_anew(x),
            ExprKind::Adt { fields, base, .. } => {
                let all: Vec<ExprId> = self.body().field_inits[fields].iter().map(|f| f.value).chain(base.is_some().then_some(base)).collect();
                all.into_iter().all(|e| self.is_made_anew(e))
            }
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Unary(..) | ExprKind::Binary(..) | ExprKind::Logic(..) | ExprKind::Cast(_) => true,
            _ => false,
        }
    }
    fn shows_what_it_was_given(&mut self, callee: Callee) -> bool {
        let def = match callee {
            Callee::Fn { def, .. } => def,
            Callee::Trait { method, args, .. } => {
                let args = self.mono_list(args);
                let Some((def, _)) = self.resolve_trait(method, args) else { return true };
                def
            }
            Callee::Service { .. } | Callee::Value(_) => return true,
        };
        let Some(sig) = self.cx.p.fns.get(&def) else { return true };
        self.reaches_into_others(sig.ret, &mut vec![]) || self.reaches_into_others(sig.written, &mut vec![])
    }
    fn refuse_address_of_no_place(&mut self, e: ExprId, why: NoPlace) {
        let ty = self.type_of(e);
        let ty = self.cx.p.ty_str(ty);
        let (what, notes) = match why {
            NoPlace::Field => (
                format!("this field keeps a copy, a `{ty}`"),
                ["a field of type `view T` keeps a copy where `T` is `Copy`, or small and without an array: keep a `ptr`, or take the address where the value lies", ""],
            ),
            NoPlace::Name => (
                format!("this name is a copy of a part, a `{ty}`"),
                ["what a pattern names is a copy where it is `Copy`, or small and without an array: take the address of the part itself, `addr_of(p.peek().part)`, or bind it with `mut`", "where the address of a copy will do, say so with a variable of its own: `let own = ..`"],
            ),
            NoPlace::Value => (
                format!("this is a value and no place, a `{ty}`"),
                ["what a call, an `if`, a `match` or a block gives lies in a place of its own, also a `view T` where `T` is `Copy`, or small and without an array: let a function give a `ptr`, or a `mut`, or take the address where the value lies, `addr_of(p.peek().part)`", "where the address of a copy will do, say so with a variable of its own: `let own = ..`"],
            ),
        };
        let d = notes.into_iter().filter(|n| !n.is_empty()).fold(Diag::error("E0726", self.b.span, format!("{what}, so this is not the address that its owner knows")), |d, n| d.note(n));
        self.errors += 1;
        self.cx.error_once(d);
    }
    fn refuse_address_of_a_copy(&mut self, l: LocalId) {
        let local = &self.body().locals[l];
        let (name, ty) = (local.name, self.cx.p.ty_str(local.ty));
        let d = Diag::error("E0726", self.b.span, format!("`{name}` is a copy here, so this is not the address that its owner knows"))
            .note(format!("a `{ty}` is small enough to be handed over in registers; a type that holds an array never is, so what needs one address for all, such as a lock, is kept in one: `turn: [u32; 1]`"))
            .note(format!("where the address of a copy will do, say so with a variable of its own: `let own = {name}`"));
        self.errors += 1;
        self.cx.error_once(d);
    }
}
