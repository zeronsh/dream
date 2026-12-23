use crate::code::{Code, Num, Op};
use crate::helpers::Helper;
use crate::op::*;
use crate::select::{Held, Select};
use dream_ir::{BinOp, CastOp, Cc, CkOp, Inst, TrapCode, Type, UnOp, Value};

const DEEPEST_LOOK: u32 = 6;

fn bits(ty: Type) -> u32 {
    if ty.is_ptr() { 32 } else { ty.scalar_bits() }
}
fn is_wide(ty: Type) -> bool {
    Num::of(ty) == Num::I64
}
fn either(ty: Type, narrow: Code, wide: Code) -> Code {
    if is_wide(ty) { wide } else { narrow }
}

impl Select<'_> {
    pub fn constant(&mut self, ty: Type, v: i64) {
        if is_wide(ty) { self.i64(v) } else { self.i32(v as i32) }
    }
    pub fn zero_above(&self, v: Value) -> bool {
        self.known_zero(v, DEEPEST_LOOK)
    }
    fn known_zero(&self, v: Value, deep: u32) -> bool {
        let ty = self.ty(v);
        let n = bits(ty);
        if n >= 32 || n == 1 {
            return true;
        }
        let Some(op) = self.f.def_inst(v).filter(|_| deep > 0) else { return false };
        match op {
            Inst::Iconst(_, c) => c >= 0,
            Inst::Bin(BinOp::And, a, b) => self.known_zero(a, deep - 1) || self.known_zero(b, deep - 1),
            Inst::Bin(BinOp::Or | BinOp::Xor, a, b) => self.known_zero(a, deep - 1) && self.known_zero(b, deep - 1),
            Inst::Bin(BinOp::UMin | BinOp::UMax | BinOp::LShr | BinOp::UDiv | BinOp::URem | BinOp::UAddSat | BinOp::USubSat | BinOp::UMulHi | BinOp::Rotl | BinOp::Rotr, ..) => true,
            Inst::Un(UnOp::Clz | UnOp::Ctz | UnOp::Popcnt | UnOp::Bswap | UnOp::Bitrev, _) => true,
            Inst::Select(_, a, b) => self.known_zero(a, deep - 1) && self.known_zero(b, deep - 1),
            Inst::Cast(CastOp::Zext, ..) | Inst::Load(..) | Inst::Extract(..) | Inst::AtomicLoad(..) => true,
            Inst::Cast(CastOp::Trunc, _, a) => match self.f.def_inst(a) {
                Some(Inst::Bin(BinOp::And, _, c)) => self.f.as_iconst(c).is_some_and(|c| (0..1 << n).contains(&c)),
                Some(Inst::Bin(BinOp::LShr, _, c)) => self.f.as_iconst(c).is_some_and(|c| bits(self.ty(a)) - (c as u32 & (bits(self.ty(a)) - 1)) <= n),
                Some(Inst::Cast(CastOp::Zext, _, b)) => bits(self.ty(b)) <= n && self.known_zero(b, deep - 1),
                _ => false,
            },
            _ => false,
        }
    }
    pub fn emit_zero(&mut self, v: Value) {
        let n = bits(self.ty(v));
        if n < 32 && n > 1 {
            let mask = (1i64 << n) - 1;
            if let Some(c) = self.f.as_iconst(v) {
                self.i32((c & mask) as i32);
                return;
            }
            let clean = self.zero_above(v);
            self.emit(v);
            if !clean {
                self.i32(mask as i32);
                self.put(i32_and);
            }
            return;
        }
        self.emit(v);
    }
    pub fn emit_signed(&mut self, v: Value) {
        let ty = self.ty(v);
        if let Some(c) = self.f.as_iconst(v).filter(|_| ty != Type::B1) {
            self.constant(ty, c);
            return;
        }
        match ty {
            Type::B1 => {
                self.i32(0);
                self.emit(v);
                self.put(i32_sub);
            }
            Type::I8 | Type::I16 => {
                if let Some(Inst::Load(_, p, o, m)) = self.inlined(v) {
                    self.load(if ty == Type::I8 { i32_load8_s } else { i32_load16_s }, p, o, m, ty.bytes());
                    return;
                }
                self.emit(v);
                self.put(if ty == Type::I8 { i32_extend8_s } else { i32_extend16_s });
            }
            _ => self.emit(v),
        }
    }
    pub fn emit_low(&mut self, v: Value) {
        if !is_wide(self.ty(v)) {
            return self.emit_zero(v);
        }
        if let Some(c) = self.f.as_iconst(v) {
            return self.i32(c as i32);
        }
        match self.inlined(v) {
            Some(Inst::Cast(CastOp::Zext, _, a)) => self.emit_zero(a),
            Some(Inst::Cast(CastOp::Sext, _, a)) => self.emit_signed(a),
            Some(Inst::Cast(CastOp::PtrToInt, _, a)) => self.emit(a),
            Some(Inst::Bin(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor), a, b)) => {
                self.emit_low(a);
                self.emit_low(b);
                self.put(match op {
                    BinOp::Add => i32_add,
                    BinOp::Sub => i32_sub,
                    BinOp::Mul => i32_mul,
                    BinOp::And => i32_and,
                    BinOp::Or => i32_or,
                    _ => i32_xor,
                });
            }
            Some(Inst::Bin(BinOp::Shl, a, b)) if self.f.as_iconst(b).is_some_and(|k| k & 63 < 32) => {
                self.emit_low(a);
                self.i32(self.f.as_iconst(b).unwrap() as i32 & 63);
                self.put(i32_shl);
            }
            Some(Inst::Load(_, p, o, m)) => self.load(i32_load, p, o, m, 4),
            _ => {
                self.emit(v);
                self.put(i32_wrap_i64);
            }
        }
    }

    fn cut(&mut self, ty: Type) {
        if ty == Type::B1 {
            self.i32(1);
            self.put(i32_and);
        }
    }
    fn pair(&mut self, a: Value, b: Value, code: Code) {
        self.emit(a);
        self.emit(b);
        self.put(code);
    }

    pub fn bin(&mut self, op: BinOp, ty: Type, a: Value, b: Value) {
        use BinOp::*;
        let n = bits(ty);
        let plain = |narrow, wide| either(ty, narrow, wide);
        match op {
            Add | Sub | Mul => {
                self.pair(a, b, match op {
                    Add => plain(i32_add, i64_add),
                    Sub => plain(i32_sub, i64_sub),
                    _ => plain(i32_mul, i64_mul),
                });
                self.cut(ty);
            }
            And => self.pair(a, b, plain(i32_and, i64_and)),
            Or => self.pair(a, b, plain(i32_or, i64_or)),
            Xor => self.pair(a, b, plain(i32_xor, i64_xor)),
            AndNot => {
                self.emit(a);
                self.emit(b);
                self.constant(ty, -1);
                self.put(plain(i32_xor, i64_xor));
                self.put(plain(i32_and, i64_and));
            }
            UDiv | URem => {
                self.emit_zero(a);
                self.emit_zero(b);
                self.put(if op == UDiv { plain(i32_div_u, i64_div_u) } else { plain(i32_rem_u, i64_rem_u) });
            }
            SDiv | SRem => {
                self.emit_signed(a);
                self.emit_signed(b);
                self.put(if op == SDiv { plain(i32_div_s, i64_div_s) } else { plain(i32_rem_s, i64_rem_s) });
                self.cut(ty);
            }
            Shl | LShr | AShr if n == 1 => {
                self.emit(a);
                self.emit(b);
                self.put(drop);
            }
            Shl | LShr | AShr => {
                match op {
                    Shl => self.emit(a),
                    LShr => self.emit_zero(a),
                    _ => self.emit_signed(a),
                }
                self.amount(b, n);
                self.put(match op {
                    Shl => plain(i32_shl, i64_shl),
                    LShr => plain(i32_shr_u, i64_shr_u),
                    _ => plain(i32_shr_s, i64_shr_s),
                });
            }
            Rotl | Rotr if n >= 32 => self.pair(a, b, if op == Rotl { plain(i32_rotl, i64_rotl) } else { plain(i32_rotr, i64_rotr) }),
            Rotl | Rotr if n == 1 => {
                self.emit(a);
                self.emit(b);
                self.put(drop);
            }
            Rotl | Rotr => {
                self.emit_zero(a);
                let x = self.keep(Num::I32);
                self.amount(b, n);
                let s = self.keep(Num::I32);
                self.put(if op == Rotl { i32_shl } else { i32_shr_u });
                self.get(x);
                self.i32(n as i32);
                self.get(s);
                self.put(i32_sub);
                self.put(if op == Rotl { i32_shr_u } else { i32_shl });
                self.put(i32_or);
                self.i32((1 << n) - 1);
                self.put(i32_and);
            }
            SMin | SMax | UMin | UMax => {
                let signed = matches!(op, SMin | SMax);
                let (x, y) = (self.held_extended(a, signed), self.held_extended(b, signed));
                self.held_extended_again(x, a, signed);
                self.held_extended_again(y, b, signed);
                self.put(match op {
                    SMin => plain(i32_lt_s, i64_lt_s),
                    SMax => plain(i32_gt_s, i64_gt_s),
                    UMin => plain(i32_lt_u, i64_lt_u),
                    _ => plain(i32_gt_u, i64_gt_u),
                });
                self.put(select);
                self.cut(ty);
            }
            SAddSat | SSubSat | UAddSat | USubSat => self.saturating(op, ty, a, b),
            SMulHi | UMulHi if n == 64 => {
                self.emit(a);
                self.emit(b);
                self.high_product(op == SMulHi);
            }
            SMulHi | UMulHi if n == 32 => {
                let (extend, shift) = if op == SMulHi { (i64_extend_i32_s, i64_shr_s) } else { (i64_extend_i32_u, i64_shr_u) };
                self.emit(a);
                self.put(extend);
                self.emit(b);
                self.put(extend);
                self.put(i64_mul);
                self.i64(32);
                self.put(shift);
                self.put(i32_wrap_i64);
            }
            SMulHi | UMulHi => {
                let signed = op == SMulHi;
                for v in [a, b] {
                    if signed { self.emit_signed(v) } else { self.emit_zero(v) }
                }
                self.put(i32_mul);
                self.i32(n as i32);
                self.put(if signed { i32_shr_s } else { i32_shr_u });
                self.cut(ty);
            }
            FAdd | FSub | FMul | FDiv | FMin | FMax | FCopysign => self.float_bin(op, ty, a, b),
        }
    }
    fn one_more(&self, c: Value, a: Value, b: Value) -> Option<(Value, BinOp, bool)> {
        if self.ty(c) != Type::B1 || bits(self.ty(a)) < 32 {
            return None;
        }
        [(a, b, true), (b, a, false)].into_iter().find_map(|(more, from, when)| match self.inlined(more) {
            Some(Inst::Bin(op @ (BinOp::Add | BinOp::Sub), x, k)) if x == from => match (self.f.as_iconst(k), op) {
                (Some(1), _) => Some((from, op, when)),
                (Some(-1), BinOp::Add) => Some((from, BinOp::Sub, when)),
                _ => None,
            },
            _ => None,
        })
    }
    fn amount(&mut self, b: Value, n: u32) {
        if let Some(c) = self.f.as_iconst(b) {
            return self.constant(self.ty(b), c & (n as i64 - 1));
        }
        let of = |s: &Self, v: Value| match s.inlined(v) {
            Some(Inst::Bin(BinOp::And, x, c)) if s.f.as_iconst(c).is_some_and(|c| c & (n as i64 - 1) == n as i64 - 1) => Some(x),
            _ => None,
        };
        match self.inlined(b) {
            Some(Inst::Cast(CastOp::Zext, to, a)) if is_wide(to) && let Some(x) = of(self, a) => {
                self.emit(x);
                self.put(i64_extend_i32_u);
            }
            _ => {
                let b = of(self, b).unwrap_or(b);
                self.emit(b);
            }
        }
        if n < 32 {
            self.i32(n as i32 - 1);
            self.put(i32_and);
        }
    }
    fn held_extended(&mut self, v: Value, signed: bool) -> Held {
        let n = bits(self.ty(v));
        if n >= 32 || !signed && self.zero_above(v) {
            return self.hold(v);
        }
        if signed { self.emit_signed(v) } else { self.emit_zero(v) }
        if self.f.as_iconst(v).is_some() {
            return Held::Again(v);
        }
        Held::Var(self.keep(Num::I32))
    }
    fn held_extended_again(&mut self, h: Held, v: Value, signed: bool) {
        match h {
            Held::Again(_) if signed => self.emit_signed(v),
            Held::Again(_) => self.emit_zero(v),
            _ => self.held(h),
        }
    }
    fn saturating(&mut self, op: BinOp, ty: Type, a: Value, b: Value) {
        let (n, num) = (bits(ty), Num::of(ty));
        let plain = |narrow, wide| either(ty, narrow, wide);
        let (signed, adds) = (matches!(op, BinOp::SAddSat | BinOp::SSubSat), matches!(op, BinOp::SAddSat | BinOp::UAddSat));
        if n < 32 {
            for v in [a, b] {
                if signed { self.emit_signed(v) } else { self.emit_zero(v) }
            }
            self.put(if adds { i32_add } else { i32_sub });
            let (low, high) = if signed { (-(1i64 << (n - 1)), (1i64 << (n - 1)) - 1) } else { (0, (1i64 << n) - 1) };
            if signed || !adds {
                self.clamp(low as i32, i32_gt_s);
            }
            if signed || adds {
                self.clamp(high as i32, i32_lt_s);
            }
            self.cut(ty);
            return;
        }
        let x = self.hold(a);
        let y = self.hold(b);
        self.put(if adds { plain(i32_add, i64_add) } else { plain(i32_sub, i64_sub) });
        let r = self.stash(num);
        match op {
            BinOp::UAddSat => {
                self.constant(ty, -1);
                self.get(r);
                self.get(r);
                self.held(x);
                self.put(plain(i32_lt_u, i64_lt_u));
            }
            BinOp::USubSat => {
                self.constant(ty, 0);
                self.get(r);
                self.held(x);
                self.held(y);
                self.put(plain(i32_lt_u, i64_lt_u));
            }
            _ => {
                self.held(x);
                self.constant(ty, n as i64 - 1);
                self.put(plain(i32_shr_s, i64_shr_s));
                self.constant(ty, if n == 64 { i64::MAX } else { i32::MAX as i64 });
                self.put(plain(i32_xor, i64_xor));
                self.get(r);
                self.signs_overflow(ty, x, y, r, adds);
            }
        }
        self.put(select);
    }
    fn clamp(&mut self, limit: i32, keep: Code) {
        let x = self.keep(Num::I32);
        self.i32(limit);
        self.get(x);
        self.i32(limit);
        self.put(keep);
        self.put(select);
    }
    fn signs_overflow(&mut self, ty: Type, x: Held, y: Held, r: crate::code::Var, adds: bool) {
        let plain = |narrow, wide| either(ty, narrow, wide);
        self.held(x);
        if adds { self.get(r) } else { self.held(y) }
        self.put(plain(i32_xor, i64_xor));
        if adds { self.held(y) } else { self.held(x) }
        self.get(r);
        self.put(plain(i32_xor, i64_xor));
        self.put(plain(i32_and, i64_and));
        self.constant(ty, 0);
        self.put(plain(i32_lt_s, i64_lt_s));
    }

    fn overflow(&mut self, op: CkOp, ty: Type, a: Value, b: Value) -> crate::code::Var {
        use CkOp::*;
        let (n, num) = (bits(ty), Num::of(ty));
        let plain = |narrow, wide| either(ty, narrow, wide);
        let signed = matches!(op, SAdd | SSub | SMul);
        if n < 32 {
            for v in [a, b] {
                if signed { self.emit_signed(v) } else { self.emit_zero(v) }
            }
            self.put(match op {
                SAdd | UAdd => i32_add,
                SSub | USub => i32_sub,
                _ => i32_mul,
            });
            let r = self.keep(Num::I32);
            if signed {
                self.put(if n == 8 { i32_extend8_s } else { i32_extend16_s });
                self.get(r);
                self.put(i32_ne);
            } else {
                self.i32((1 << n) - 1);
                self.put(i32_gt_u);
            }
            return r;
        }
        let constant = self.f.as_iconst(b);
        match op {
            SAdd | SSub if constant.is_some_and(|c| c != i64::MIN >> (64 - n)) => {
                let x = self.hold(a);
                self.emit(b);
                self.put(if op == SAdd { plain(i32_add, i64_add) } else { plain(i32_sub, i64_sub) });
                let r = self.keep(num);
                self.held(x);
                let grows = (constant.unwrap() >= 0) == (op == SAdd);
                self.put(if grows { plain(i32_lt_s, i64_lt_s) } else { plain(i32_gt_s, i64_gt_s) });
                r
            }
            SAdd | SSub => {
                let x = self.hold(a);
                let y = self.hold(b);
                self.put(if op == SAdd { plain(i32_add, i64_add) } else { plain(i32_sub, i64_sub) });
                let r = self.stash(num);
                self.signs_overflow(ty, x, y, r, op == SAdd);
                r
            }
            UAdd => {
                let x = self.hold(a);
                self.emit(b);
                self.put(plain(i32_add, i64_add));
                let r = self.keep(num);
                self.held(x);
                self.put(plain(i32_lt_u, i64_lt_u));
                r
            }
            USub => {
                let x = self.hold(a);
                let y = self.hold(b);
                self.put(plain(i32_sub, i64_sub));
                let r = self.stash(num);
                self.held(x);
                self.held(y);
                self.put(plain(i32_lt_u, i64_lt_u));
                r
            }
            SMul | UMul if constant.is_some_and(|c| c != 0 && c != -1) => {
                let c = constant.unwrap();
                let x = self.hold(a);
                self.constant(ty, c);
                self.put(plain(i32_mul, i64_mul));
                let r = self.stash(num);
                self.held(x);
                if op == UMul {
                    let c = if n == 64 { c as u64 } else { c as u32 as u64 };
                    self.constant(ty, ((u64::MAX >> (64 - n)) / c) as i64);
                } else {
                    let (least, most) = (i64::MIN >> (64 - n), i64::MAX >> (64 - n));
                    let (low, high) = if c > 0 { (least / c, most / c) } else { (most / c, least / c) };
                    self.constant(ty, low);
                    self.put(plain(i32_sub, i64_sub));
                    self.constant(ty, high.wrapping_sub(low));
                }
                self.put(plain(i32_gt_u, i64_gt_u));
                r
            }
            SMul | UMul if n == 32 => {
                let extend = if signed { i64_extend_i32_s } else { i64_extend_i32_u };
                self.emit(a);
                self.put(extend);
                self.emit(b);
                self.put(extend);
                self.put(i64_mul);
                let whole = self.keep(Num::I64);
                self.put(i32_wrap_i64);
                let r = self.keep(Num::I32);
                self.put(extend);
                self.get(whole);
                self.put(i64_ne);
                r
            }
            SMul | UMul => {
                self.emit(a);
                self.emit(b);
                self.helper(if signed { Helper::SMulOverflow } else { Helper::UMulOverflow });
                let flag = self.stash(Num::I32);
                let r = self.stash(Num::I64);
                self.get(flag);
                r
            }
        }
    }

    pub fn un(&mut self, op: UnOp, ty: Type, a: Value) {
        use UnOp::*;
        let n = bits(ty);
        let plain = |narrow, wide| either(ty, narrow, wide);
        if n == 1 {
            self.emit(a);
            if matches!(op, Not | Clz | Ctz) {
                self.put(i32_eqz);
            }
            return;
        }
        match op {
            Neg => {
                self.constant(ty, 0);
                self.emit(a);
                self.put(plain(i32_sub, i64_sub));
            }
            Not => {
                self.emit(a);
                self.constant(ty, -1);
                self.put(plain(i32_xor, i64_xor));
            }
            Abs => {
                self.emit_signed(a);
                let x = self.keep(Num::of(ty));
                self.constant(ty, if n == 64 { 63 } else { 31 });
                self.put(plain(i32_shr_s, i64_shr_s));
                let sign = self.keep(Num::of(ty));
                self.get(x);
                self.put(plain(i32_xor, i64_xor));
                self.get(sign);
                self.put(plain(i32_sub, i64_sub));
            }
            Clz => {
                self.emit_zero(a);
                self.put(plain(i32_clz, i64_clz));
                if n < 32 {
                    self.i32(32 - n as i32);
                    self.put(i32_sub);
                }
            }
            Ctz => {
                self.emit(a);
                if n < 32 {
                    self.i32(1 << n);
                    self.put(i32_or);
                }
                self.put(plain(i32_ctz, i64_ctz));
            }
            Popcnt => {
                self.emit_zero(a);
                self.put(plain(i32_popcnt, i64_popcnt));
            }
            Bswap => self.bswap(n, a),
            Bitrev if n == 64 => {
                self.emit(a);
                self.helper(Helper::Bitrev64);
            }
            Bitrev => {
                self.emit(a);
                self.helper(Helper::Bitrev32);
                if n < 32 {
                    self.i32(32 - n as i32);
                    self.put(i32_shr_u);
                }
            }
            FNeg | FAbs | FSqrt | FFloor | FCeil | FTrunc | FRound => self.float_un(op, ty, a),
            MoveMask => unreachable!(),
        }
    }
    fn bswap(&mut self, n: u32, a: Value) {
        match n {
            8 => self.emit_zero(a),
            16 => {
                self.emit_zero(a);
                let x = self.keep(Num::I32);
                self.i32(8);
                self.put(i32_shr_u);
                self.get(x);
                self.i32(8);
                self.put(i32_shl);
                self.i32(0xff00);
                self.put(i32_and);
                self.put(i32_or);
            }
            32 => {
                self.emit(a);
                let x = self.keep(Num::I32);
                self.i32(0x00ff_00ff);
                self.put(i32_and);
                self.i32(8);
                self.put(i32_rotr);
                self.get(x);
                self.i32(0xff00_ff00u32 as i32);
                self.put(i32_and);
                self.i32(8);
                self.put(i32_rotl);
                self.put(i32_or);
            }
            _ => {
                self.emit(a);
                for (mask, by) in [(0x00ff_00ff_00ff_00ffu64, 8), (0x0000_ffff_0000_ffff, 16)] {
                    let x = self.keep(Num::I64);
                    self.i64(by);
                    self.put(i64_shr_u);
                    self.i64(mask as i64);
                    self.put(i64_and);
                    self.get(x);
                    self.i64(mask as i64);
                    self.put(i64_and);
                    self.i64(by);
                    self.put(i64_shl);
                    self.put(i64_or);
                }
                self.i64(32);
                self.put(i64_rotl);
            }
        }
    }

    pub fn cast(&mut self, op: CastOp, to: Type, a: Value) {
        let from = self.ty(a);
        let wide = is_wide(to);
        match op {
            CastOp::Zext => {
                if wide && let Some(Inst::Load(ty, p, o, m)) = self.inlined(a) {
                    let code = match ty.bytes() {
                        1 => i64_load8_u,
                        2 => i64_load16_u,
                        _ => i64_load32_u,
                    };
                    return self.load(code, p, o, m, ty.bytes());
                }
                self.emit_zero(a);
                if wide {
                    self.put(i64_extend_i32_u);
                }
            }
            CastOp::Sext => {
                if wide && from != Type::B1 && let Some(Inst::Load(ty, p, o, m)) = self.inlined(a) {
                    let code = match ty.bytes() {
                        1 => i64_load8_s,
                        2 => i64_load16_s,
                        _ => i64_load32_s,
                    };
                    return self.load(code, p, o, m, ty.bytes());
                }
                self.emit_signed(a);
                if wide {
                    self.put(i64_extend_i32_s);
                }
            }
            CastOp::Trunc | CastOp::Exact => {
                if is_wide(from) { self.emit_low(a) } else { self.emit(a) }
                self.cut(to);
            }
            CastOp::PtrToInt => {
                self.emit(a);
                self.put(i64_extend_i32_u);
            }
            CastOp::IntToPtr => self.emit_low(a),
            CastOp::Bitcast => {
                self.emit(a);
                match (Num::of(from), Num::of(to)) {
                    (x, y) if x == y => {}
                    (Num::I32, Num::F32) => self.put(f32_reinterpret_i32),
                    (Num::F32, Num::I32) => self.put(i32_reinterpret_f32),
                    (Num::I64, Num::F64) => self.put(f64_reinterpret_i64),
                    (Num::F64, Num::I64) => self.put(i64_reinterpret_f64),
                    (Num::I32, Num::I64) => self.put(i64_extend_i32_u),
                    (Num::I64, Num::I32) => self.put(i32_wrap_i64),
                    (Num::I32, Num::F64) => {
                        self.put(i64_extend_i32_u);
                        self.put(f64_reinterpret_i64);
                    }
                    (Num::F64, Num::I32) => {
                        self.put(i64_reinterpret_f64);
                        self.put(i32_wrap_i64);
                    }
                    _ => self.refuse("a bit pattern of another size"),
                }
            }
            CastOp::FpToSi | CastOp::FpToUi => {
                self.emit(a);
                let double = from == Type::F64;
                let signed = op == CastOp::FpToSi;
                self.put(match (wide, double, signed) {
                    (false, false, true) => i32_trunc_sat_f32_s,
                    (false, false, false) => i32_trunc_sat_f32_u,
                    (false, true, true) => i32_trunc_sat_f64_s,
                    (false, true, false) => i32_trunc_sat_f64_u,
                    (true, false, true) => i64_trunc_sat_f32_s,
                    (true, false, false) => i64_trunc_sat_f32_u,
                    (true, true, true) => i64_trunc_sat_f64_s,
                    (true, true, false) => i64_trunc_sat_f64_u,
                });
                let n = bits(to);
                if n < 32 {
                    if signed {
                        self.clamp(-(1 << (n - 1)), i32_gt_s);
                        self.clamp((1 << (n - 1)) - 1, i32_lt_s);
                    } else {
                        self.clamp(((1i64 << n) - 1) as i32, i32_lt_u);
                    }
                    self.cut(to);
                }
            }
            CastOp::SiToFp | CastOp::UiToFp => {
                let signed = op == CastOp::SiToFp;
                if signed { self.emit_signed(a) } else { self.emit_zero(a) }
                let signed = signed || bits(from) < 32;
                self.put(match (is_wide(from), to == Type::F64, signed) {
                    (false, false, true) => f32_convert_i32_s,
                    (false, false, false) => f32_convert_i32_u,
                    (false, true, true) => f64_convert_i32_s,
                    (false, true, false) => f64_convert_i32_u,
                    (true, false, true) => f32_convert_i64_s,
                    (true, false, false) => f32_convert_i64_u,
                    (true, true, true) => f64_convert_i64_s,
                    (true, true, false) => f64_convert_i64_u,
                });
            }
            CastOp::FpExt => {
                self.emit(a);
                self.put(f64_promote_f32);
            }
            CastOp::FpTrunc => {
                self.emit(a);
                self.put(f32_demote_f64);
            }
        }
    }

    pub fn cmp(&mut self, cc: Cc, a: Value, b: Value) {
        use Cc::*;
        let ty = self.ty(a);
        let signed = matches!(cc, Slt | Sle | Sgt | Sge);
        for (k, v) in [a, b].into_iter().enumerate() {
            if k == 1 && matches!(cc, Eq | Ne) && self.f.as_iconst(b) == Some(0) {
                self.put(either(ty, i32_eqz, i64_eqz));
                if cc == Ne {
                    self.put(i32_eqz);
                }
                return;
            }
            if signed { self.emit_signed(v) } else { self.emit_zero(v) }
        }
        let plain = |narrow, wide| either(ty, narrow, wide);
        self.put(match cc {
            Eq => plain(i32_eq, i64_eq),
            Ne => plain(i32_ne, i64_ne),
            Slt => plain(i32_lt_s, i64_lt_s),
            Sle => plain(i32_le_s, i64_le_s),
            Sgt => plain(i32_gt_s, i64_gt_s),
            Sge => plain(i32_ge_s, i64_ge_s),
            Ult => plain(i32_lt_u, i64_lt_u),
            Ule => plain(i32_le_u, i64_le_u),
            Ugt => plain(i32_gt_u, i64_gt_u),
            Uge => plain(i32_ge_u, i64_ge_u),
        });
    }

    pub fn value(&mut self, v: Value, op: &Inst) {
        let ty = self.ty(v);
        match *op {
            Inst::Bin(BinOp::Mul, a, b) if self.ty(a) != ty => self.two(a, b, i32x4_dot_i16x8_s),
            Inst::Fma(a, b, c) if self.ty(a) != ty => {
                [a, b, c].into_iter().for_each(|x| self.emit(x));
                self.put(i32x4_relaxed_dot_i8x16_i7x16_add_s);
            }
            _ if self.is_vector_work(op, ty) => self.vector_value(op, ty),
            Inst::Bin(o, a, b) => self.bin(o, ty, a, b),
            Inst::Un(o, a) => self.un(o, ty, a),
            Inst::Cast(o, to, a) => self.cast(o, to, a),
            Inst::Cmp(cc, a, b) => self.cmp(cc, a, b),
            Inst::Fcmp(cc, a, b) => self.fcmp(cc, a, b),
            Inst::Select(c, a, b) if let Some((from, op, when)) = self.one_more(c, a, b) => {
                self.emit(from);
                self.emit(c);
                if !when {
                    self.put(i32_eqz);
                }
                if is_wide(ty) {
                    self.put(i64_extend_i32_u);
                }
                self.put(match op {
                    BinOp::Add => either(ty, i32_add, i64_add),
                    _ => either(ty, i32_sub, i64_sub),
                });
            }
            Inst::Select(c, a, b) => {
                self.emit(a);
                self.emit(b);
                match self.ty(c) {
                    Type::I64 => {
                        self.emit(c);
                        self.i64(0);
                        self.put(i64_ne);
                    }
                    _ => self.emit_zero(c),
                }
                self.put(select);
            }
            Inst::Fma(a, b, c) if self.relaxed => {
                let (splat, extract) = if ty == Type::F64 { (f64x2_splat, f64x2_extract_lane) } else { (f32x4_splat, f32x4_extract_lane) };
                self.fused(a, b, c, ty == Type::F32, |s, v| {
                    s.emit(v);
                    s.put(splat);
                });
                self.op(Op::Lane(extract, 0));
            }
            Inst::Fma(a, b, c) => {
                self.emit(a);
                self.emit(b);
                self.emit(c);
                self.helper(if ty == Type::F64 { Helper::Fma64 } else { Helper::Fma32 });
            }
            Inst::Ck(o, a, b) => {
                let r = self.overflow(o, ty, a, b);
                self.op(Op::TrapIf(TrapCode::Overflow, self.span));
                self.get(r);
            }
            Inst::Addr { base, index, scale, disp } => self.address(base, index, scale, disp),
            Inst::Load(ty, p, o, m) => self.load_plain(ty, p, o, m),
            Inst::MemEq(a, b, n) => self.mem_eq(a, b, n),
            Inst::MemCmp(a, b, n) => {
                self.emit(a);
                self.emit(b);
                self.emit_low(n);
                self.helper(Helper::MemCmp);
            }
            Inst::Call(callee, args) => self.call(callee, args),
            Inst::AtomicLoad(ty, p, _) => self.load_plain(ty, p, 0, dream_ir::Mem::natural(ty)),
            Inst::AtomicRmw(o, p, x, _) => self.atomic(o, ty, p, x),
            Inst::BlackBox(a) => {
                self.emit(a);
                let num = Num::of(ty);
                self.op(Op::SetHidden(num, 0));
                self.op(Op::GetHidden(num, 0));
            }
            Inst::Syscall(_) => self.refuse("a WebAssembly module makes no system calls"),
            Inst::Privileged(..) => self.refuse("a WebAssembly module has no instructions for the machine below it"),
            Inst::CycleCount => self.refuse("a WebAssembly module cannot count cycles"),
            Inst::SwitchStack { .. } => self.refuse("a WebAssembly module cannot switch stacks"),
            _ => self.refuse(format!("no code for {op:?}")),
        }
    }
    pub fn effect(&mut self, op: &Inst) {
        match *op {
            Inst::Check(c, code) => {
                self.emit(c);
                self.put(i32_eqz);
                self.op(Op::TrapIf(code, self.span));
            }
            Inst::Store(v, p, o, m) => self.store(v, p, o, m),
            Inst::AtomicStore(v, p, _) => self.store(v, p, 0, dream_ir::Mem::natural(self.ty(v))),
            Inst::MemCopy(d, s, n, _) | Inst::MemMove(d, s, n, _) => self.mem_copy(d, s, n),
            Inst::MemSet(d, b, n, _) => self.mem_set(d, b, n),
            Inst::Call(callee, args) => self.call(callee, args),
            Inst::Fence(_) | Inst::Prefetch(_) | Inst::Pause | Inst::Nop | Inst::Assume(_) | Inst::Valid(..) => {}
            _ => self.refuse(format!("no code for {op:?}")),
        }
    }
    fn high_product(&mut self, signed: bool) {
        if self.wide {
            self.put(if signed { i64_mul_wide_s } else { i64_mul_wide_u });
            let high = self.stash(Num::I64);
            self.put(drop);
            self.get(high);
        } else {
            self.helper(if signed { Helper::SMulHigh } else { Helper::UMulHigh });
        }
    }
    pub fn fused(&mut self, a: Value, b: Value, c: Value, is_single: bool, each: impl Fn(&mut Self, Value)) {
        let negated = [a, b].map(|v| if let Some(Inst::Un(UnOp::FNeg, x)) = self.inlined(v) { Some(x) } else { None });
        each(self, negated[0].unwrap_or(a));
        each(self, negated[1].unwrap_or(b));
        each(self, c);
        self.put(match (is_single, negated[0].is_some() != negated[1].is_some()) {
            (true, false) => f32x4_relaxed_madd,
            (true, true) => f32x4_relaxed_nmadd,
            (false, false) => f64x2_relaxed_madd,
            (false, true) => f64x2_relaxed_nmadd,
        });
    }
    pub fn several(&mut self, op: &Inst, results: Vec<Value>) {
        match *op {
            Inst::Call(callee, args) => {
                self.call(callee, args);
                results.into_iter().rev().for_each(|v| self.result(v));
            }
            Inst::Ovf(o, a, b) => {
                let r = self.overflow(o, self.ty(a), a, b);
                self.result(results[1]);
                self.get(r);
                self.result(results[0]);
            }
            Inst::MulWide(signed, a, b) if self.wide => {
                self.emit(a);
                self.emit(b);
                self.put(if signed { i64_mul_wide_s } else { i64_mul_wide_u });
                self.result(results[1]);
                self.result(results[0]);
            }
            Inst::MulWide(signed, a, b) => {
                let x = self.hold(a);
                let y = self.hold(b);
                self.helper(if signed { Helper::SMulHigh } else { Helper::UMulHigh });
                let high = self.stash(Num::I64);
                self.held(x);
                self.held(y);
                self.put(i64_mul);
                self.result(results[0]);
                self.get(high);
                self.result(results[1]);
            }
            Inst::Carry(subtracts, a, b, c) => {
                let x = self.hold(a);
                let y = self.hold(b);
                self.put(if subtracts { i64_sub } else { i64_add });
                let first = self.keep(Num::I64);
                self.emit(c);
                self.put(i64_extend_i32_u);
                let carry = self.keep(Num::I64);
                self.put(if subtracts { i64_sub } else { i64_add });
                let sum = self.stash(Num::I64);
                if subtracts {
                    self.held(x);
                    self.held(y);
                    self.put(i64_lt_u);
                    self.get(first);
                    self.get(carry);
                } else {
                    self.get(first);
                    self.held(x);
                    self.put(i64_lt_u);
                    self.get(sum);
                    self.get(first);
                }
                self.put(i64_lt_u);
                self.put(i32_or);
                self.result(results[1]);
                self.get(sum);
                self.result(results[0]);
            }
            Inst::CmpXchg(p, e, x, _) => self.exchange(p, e, x, results),
            _ => self.refuse(format!("no code for {op:?}")),
        }
    }
}
