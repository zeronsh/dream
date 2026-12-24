use crate::code::{Code, Num, Op};
use crate::lanes::uniform;
use crate::op::*;
use crate::select::{Held, Select};
use dream_ir::{BinOp, CastOp, Cc, Fcc, Inst, Mem, Type, UnOp, Value};

fn size(ty: Type) -> usize {
    ty.scalar_bytes().trailing_zeros() as usize
}
fn repeated(ty: Type, lane: u64) -> [u8; 16] {
    let n = ty.scalar_bytes() as usize;
    std::array::from_fn(|i| lane.to_le_bytes()[i % n])
}
fn sign(ty: Type) -> u64 {
    1 << (ty.scalar_bytes() * 8 - 1)
}
fn single(ty: Type) -> bool {
    ty.scalar() == Type::F32
}
const BY_SIZE_ADD: [Code; 4] = [i8x16_add, i16x8_add, i32x4_add, i64x2_add];
const BY_SIZE_SUB: [Code; 4] = [i8x16_sub, i16x8_sub, i32x4_sub, i64x2_sub];
const BY_SIZE_SHL: [Code; 4] = [i8x16_shl, i16x8_shl, i32x4_shl, i64x2_shl];
const BY_SIZE_SHR_S: [Code; 4] = [i8x16_shr_s, i16x8_shr_s, i32x4_shr_s, i64x2_shr_s];
const BY_SIZE_SHR_U: [Code; 4] = [i8x16_shr_u, i16x8_shr_u, i32x4_shr_u, i64x2_shr_u];
const BY_SIZE_NEG: [Code; 4] = [i8x16_neg, i16x8_neg, i32x4_neg, i64x2_neg];
const BY_SIZE_ABS: [Code; 4] = [i8x16_abs, i16x8_abs, i32x4_abs, i64x2_abs];
const EXTEND_S: [Code; 3] = [i16x8_extend_low_i8x16_s, i32x4_extend_low_i16x8_s, i64x2_extend_low_i32x4_s];
const EXTEND_U: [Code; 3] = [i16x8_extend_low_i8x16_u, i32x4_extend_low_i16x8_u, i64x2_extend_low_i32x4_u];

const LOW_HALF_AS_F64: u64 = 0x4330_0000_0000_0000;
const HIGH_HALF_AS_F64: u64 = 0x4530_0000_0000_0000;
const LOW_HALF_AS_F64_IN_HIGH: u64 = 1 << 20;

impl Select<'_> {
    pub fn is_vector_work(&self, op: &Inst, ty: Type) -> bool {
        match *op {
            Inst::Call(..) | Inst::BlackBox(_) => false,
            Inst::Extract(..) | Inst::Un(UnOp::MoveMask, _) => true,
            Inst::Cast(_, _, a) => ty.is_vector() || self.ty(a).is_vector(),
            _ => ty.is_vector(),
        }
    }
    fn lanes(&mut self, ty: Type, lane: u64) {
        self.vector(repeated(ty, lane));
    }

    pub fn vector_value(&mut self, op: &Inst, ty: Type) {
        let k = size(ty);
        match *op {
            Inst::Bin(o, a, b) => self.vector_bin(o, ty, a, b),
            Inst::Un(UnOp::MoveMask, a) => self.bits_of_lanes(a),
            Inst::Un(o, a) => self.vector_un(o, ty, a),
            Inst::Cast(o, to, a) => self.vector_cast(o, to, a),
            Inst::Cmp(cc, a, b) => self.vector_cmp(cc, a, b),
            Inst::Fcmp(cc, a, b) => self.vector_fcmp(cc, a, b),
            Inst::Select(c, a, b) => {
                self.emit(a);
                self.emit(b);
                self.emit(c);
                let mask = self.ty(c);
                if mask.is_vector() {
                    let is_whole = mask.scalar() != Type::B1;
                    if !is_whole {
                        self.put(i8x16_neg);
                    }
                    self.put(if self.relaxed { i8x16_relaxed_laneselect } else { v128_bitselect });
                } else {
                    self.put(select);
                }
            }
            Inst::Load(ty, p, o, m) => {
                let code = match ty.bytes() {
                    16 => v128_load,
                    8 => v128_load64_zero,
                    4 => v128_load32_zero,
                    _ => v128_load16_splat,
                };
                self.load(code, p, o, m, ty.bytes());
            }
            Inst::Splat(_, a) => {
                if let Some(Inst::Load(one, p, o, m)) = self.inlined(a) {
                    return self.load([v128_load8_splat, v128_load16_splat, v128_load32_splat, v128_load64_splat][k], p, o, m, one.bytes());
                }
                self.emit(a);
                self.splat(ty);
            }
            Inst::Extract(a, lane) => {
                self.emit(a);
                self.extract(self.ty(a), lane);
            }
            Inst::Insert(a, x, lane) => {
                self.emit(a);
                self.emit(x);
                self.op(Op::Lane(
                    match ty.scalar() {
                        Type::F32 => f32x4_replace_lane,
                        Type::F64 => f64x2_replace_lane,
                        _ => [i8x16_replace_lane, i16x8_replace_lane, i32x4_replace_lane, i64x2_replace_lane][k],
                    },
                    lane,
                ));
            }
            Inst::Shuffle(a, b, c) => {
                let from = self.ty(a);
                let (n, bytes) = (from.lanes() as usize, from.scalar_bytes() as usize);
                let mask = &self.f.consts[c];
                let lanes: [u8; 16] = std::array::from_fn(|i| {
                    let l = mask[i / bytes % mask.len()] as usize;
                    (if l < n { l * bytes } else { 16 + (l - n) * bytes } + i % bytes) as u8
                });
                self.emit(a);
                self.emit(b);
                if (0..mask.len() * bytes).all(|i| lanes[i] as usize == i) {
                    self.put(drop);
                } else {
                    self.shuffle(lanes);
                }
            }
            Inst::Fma(a, b, c) => self.fused(a, b, c, single(ty), |s, v| s.emit(v)),
            Inst::ShuffleBytes(a, x) => {
                self.emit(a);
                self.emit(x);
                if !self.picks_bytes(x) {
                    self.lanes(ty, 0x8f);
                    self.put(v128_and);
                }
                self.put(if self.relaxed { i8x16_relaxed_swizzle } else { i8x16_swizzle });
            }
            Inst::AtomicLoad(ty, p, _) => self.load(v128_load, p, 0, Mem::natural(ty), 16),
            _ => self.refuse(format!("no code for {op:?}")),
        }
    }
    pub fn store_vector(&mut self, v: Value, p: Value, o: i32, m: Mem) {
        let bytes = self.ty(v).bytes();
        let spot = self.place(p, o);
        self.emit(v);
        let align = m.align_log2.min(bytes.trailing_zeros() as u8);
        match bytes {
            16 => self.access(v128_store, spot, align),
            8 => self.access_lane(v128_store64_lane, spot, align, 0),
            4 => self.access_lane(v128_store32_lane, spot, align, 0),
            _ => self.access_lane(v128_store16_lane, spot, align, 0),
        }
    }
    fn splat(&mut self, ty: Type) {
        self.put(match ty.scalar() {
            Type::F32 => f32x4_splat,
            Type::F64 => f64x2_splat,
            _ => [i8x16_splat, i16x8_splat, i32x4_splat, i64x2_splat][size(ty)],
        });
    }
    fn extract(&mut self, ty: Type, lane: u8) {
        self.op(Op::Lane(
            match ty.scalar() {
                Type::F32 => f32x4_extract_lane,
                Type::F64 => f64x2_extract_lane,
                _ => [i8x16_extract_lane_u, i16x8_extract_lane_u, i32x4_extract_lane, i64x2_extract_lane][size(ty)],
            },
            lane,
        ));
    }
    pub fn two(&mut self, a: Value, b: Value, code: Code) {
        self.emit(a);
        self.emit(b);
        self.put(code);
    }
    fn shifted(&mut self, code: Code, by: i32) {
        self.i32(by);
        self.put(code);
    }

    fn vector_bin(&mut self, op: BinOp, ty: Type, a: Value, b: Value) {
        use BinOp::*;
        let k = size(ty);
        if ty.scalar() == Type::B1 {
            return match op {
                Add | Sub | Xor => self.two(a, b, v128_xor),
                Mul | And | UMin | SMax => self.two(a, b, v128_and),
                Or | UMax | SMin => self.two(a, b, v128_or),
                AndNot => self.two(a, b, v128_andnot),
                _ => self.refuse(format!("no code for {op} of {ty}")),
            };
        }
        match op {
            Add => self.two(a, b, BY_SIZE_ADD[k]),
            Sub => self.two(a, b, BY_SIZE_SUB[k]),
            Mul if k == 0 => {
                let x = self.hold(a);
                let y = self.hold(b);
                self.put(i16x8_extmul_low_i8x16_u);
                self.held(x);
                self.held(y);
                self.put(i16x8_extmul_high_i8x16_u);
                self.shuffle(std::array::from_fn(|i| 2 * i as u8));
            }
            Mul => self.two(a, b, [i16x8_mul, i32x4_mul, i64x2_mul][k - 1]),
            And => self.two(a, b, v128_and),
            Or => self.two(a, b, v128_or),
            Xor => self.two(a, b, v128_xor),
            AndNot => self.two(a, b, v128_andnot),
            Shl | LShr if k == 0 && let Some(Err(by)) = uniform(self.f, b) => {
                let by = by as i32 & 7;
                self.emit(a);
                self.emit(b);
                self.put(drop);
                self.shifted(if op == Shl { i16x8_shl } else { i16x8_shr_u }, by);
                self.lanes(ty, if op == Shl { 0xff << by & 0xff } else { 0xff >> by });
                self.put(v128_and);
            }
            Shl | LShr | AShr => {
                self.emit(a);
                self.amount_of(b);
                self.put(match op {
                    Shl => BY_SIZE_SHL[k],
                    LShr => BY_SIZE_SHR_U[k],
                    _ => BY_SIZE_SHR_S[k],
                });
            }
            Rotl | Rotr => {
                let bits = 8 << k;
                self.emit(a);
                let x = self.keep(Num::V128);
                if let Some(Err(by)) = uniform(self.f, b) {
                    self.emit(b);
                    self.put(drop);
                    let by = by as i32 & (bits - 1);
                    let by = if op == Rotl { by } else { (bits - by) & (bits - 1) };
                    if by % 8 == 0 {
                        self.get(x);
                        let n = 1 << k;
                        self.shuffle(std::array::from_fn(|i| (i / n * n + (i % n + n - by as usize / 8) % n) as u8));
                        return;
                    }
                    self.shifted(BY_SIZE_SHL[k], by);
                    self.get(x);
                    self.shifted(BY_SIZE_SHR_U[k], bits - by);
                    self.put(v128_or);
                    return;
                }
                self.emit(b);
                self.extract(ty, 0);
                if k == 3 {
                    self.put(i32_wrap_i64);
                }
                let by = self.keep(Num::I32);
                self.put(if op == Rotl { BY_SIZE_SHL[k] } else { BY_SIZE_SHR_U[k] });
                self.get(x);
                self.i32(0);
                self.get(by);
                self.put(i32_sub);
                self.put(if op == Rotl { BY_SIZE_SHR_U[k] } else { BY_SIZE_SHL[k] });
                self.put(v128_or);
            }
            SMin | SMax | UMin | UMax if k < 3 => {
                let first = [i8x16_min_s, i16x8_min_s, i32x4_min_s][k];
                let at = [SMin, UMin, SMax, UMax].iter().position(|o| *o == op).unwrap() as u32;
                self.two(a, b, Code(first.0 + at));
            }
            SMin | SMax | UMin | UMax => {
                let x = self.hold(a);
                let y = self.hold(b);
                for h in [x, y] {
                    self.held(h);
                    if matches!(op, UMin | UMax) {
                        self.lanes(ty, sign(ty));
                        self.put(v128_xor);
                    }
                }
                self.put(if matches!(op, SMin | UMin) { i64x2_lt_s } else { i64x2_gt_s });
                self.put(v128_bitselect);
            }
            SAddSat | UAddSat | SSubSat | USubSat if k < 2 => {
                let (add, sub) = ([i8x16_add_sat_s, i16x8_add_sat_s][k], [i8x16_sub_sat_s, i16x8_sub_sat_s][k]);
                self.two(a, b, match op {
                    SAddSat => add,
                    UAddSat => Code(add.0 + 1),
                    SSubSat => sub,
                    _ => Code(sub.0 + 1),
                });
            }
            SAddSat | UAddSat | SSubSat | USubSat => self.vector_saturating(op, ty, a, b),
            SMulHi | UMulHi => {
                let signed = op == SMulHi;
                let (low, high) = match (k, signed) {
                    (1, true) => (i32x4_extmul_low_i16x8_s, i32x4_extmul_high_i16x8_s),
                    (1, false) => (i32x4_extmul_low_i16x8_u, i32x4_extmul_high_i16x8_u),
                    (_, true) => (i64x2_extmul_low_i32x4_s, i64x2_extmul_high_i32x4_s),
                    (_, false) => (i64x2_extmul_low_i32x4_u, i64x2_extmul_high_i32x4_u),
                };
                let x = self.hold(a);
                let y = self.hold(b);
                self.put(low);
                self.held(x);
                self.held(y);
                self.put(high);
                let n = 1 << k;
                self.shuffle(std::array::from_fn(|i| (i / n * 2 * n + n + i % n) as u8));
            }
            FMin | FMax => {
                self.emit(b);
                self.emit(a);
                self.put(match (op, single(ty)) {
                    (FMin, true) => f32x4_pmin,
                    (FMin, false) => f64x2_pmin,
                    (_, true) => f32x4_pmax,
                    (_, false) => f64x2_pmax,
                });
            }
            FCopysign => {
                self.emit(a);
                self.emit(b);
                self.lanes(ty, sign(ty) - 1);
                self.put(v128_bitselect);
            }
            FAdd => self.two(a, b, if single(ty) { f32x4_add } else { f64x2_add }),
            FSub => self.two(a, b, if single(ty) { f32x4_sub } else { f64x2_sub }),
            FMul => self.two(a, b, if single(ty) { f32x4_mul } else { f64x2_mul }),
            FDiv => self.two(a, b, if single(ty) { f32x4_div } else { f64x2_div }),
            UDiv | SDiv | URem | SRem => self.refuse(format!("no code for {op} of {ty}")),
        }
    }
    fn amount_of(&mut self, b: Value) {
        let ty = self.ty(b);
        self.emit(b);
        match uniform(self.f, b) {
            Some(Err(by)) => {
                self.put(drop);
                self.i32(by as i32 & (ty.scalar_bits() as i32 - 1));
            }
            _ => {
                self.extract(ty, 0);
                if size(ty) == 3 {
                    self.put(i32_wrap_i64);
                }
            }
        }
    }
    fn vector_saturating(&mut self, op: BinOp, ty: Type, a: Value, b: Value) {
        use BinOp::*;
        let k = size(ty);
        let adds = matches!(op, SAddSat | UAddSat);
        let x = self.hold(a);
        let y = self.hold(b);
        self.put(if adds { BY_SIZE_ADD[k] } else { BY_SIZE_SUB[k] });
        let r = self.stash(Num::V128);
        if matches!(op, UAddSat | USubSat) {
            self.get(r);
            let (less, than) = if adds { (Held::Var(r), x) } else { (x, y) };
            for h in [less, than] {
                self.held(h);
                self.lanes(ty, sign(ty));
                self.put(v128_xor);
            }
            self.put(if k == 3 { i64x2_lt_s } else { Code(i32x4_eq.0 + 2) });
            self.put(if adds { v128_or } else { v128_andnot });
            return;
        }
        self.held(x);
        self.shifted(BY_SIZE_SHR_S[k], (8 << k) - 1);
        self.lanes(ty, sign(ty) - 1);
        self.put(v128_xor);
        self.get(r);
        self.held(x);
        if adds { self.get(r) } else { self.held(y) }
        self.put(v128_xor);
        if adds { self.held(y) } else { self.held(x) }
        self.get(r);
        self.put(v128_xor);
        self.put(v128_and);
        self.shifted(BY_SIZE_SHR_S[k], (8 << k) - 1);
        self.put(v128_bitselect);
    }

    fn picks_bytes(&self, x: Value) -> bool {
        match self.f.def_inst(x) {
            Some(Inst::Bin(BinOp::LShr, _, by)) => size(self.ty(x)) == 0 && matches!(uniform(self.f, by), Some(Err(by)) if by & 7 >= 4),
            Some(Inst::Vconst(_, c)) => self.f.consts[c].iter().all(|b| b & 0x70 == 0),
            Some(Inst::Bin(BinOp::And, a, b)) => self.picks_bytes(a) || self.picks_bytes(b),
            _ => false,
        }
    }
    fn bits_of_lanes(&mut self, a: Value) {
        let ty = self.ty(a);
        match self.inlined(a) {
            Some(Inst::Bin(BinOp::Shl, x, by)) if ty.scalar() == Type::I8 && let Some(Err(bits)) = uniform(self.f, by) => {
                self.emit(x);
                self.emit(by);
                self.put(drop);
                self.shifted(i16x8_shl, bits as i32 & 7);
            }
            _ => self.emit(a),
        }
        if ty.scalar() == Type::B1 {
            self.shifted(i16x8_shl, 7);
        }
        self.put([i8x16_bitmask, i16x8_bitmask, i32x4_bitmask, i64x2_bitmask][size(ty)]);
        if ty.bytes() < 16 {
            self.i32((1 << ty.lanes()) - 1);
            self.put(i32_and);
        }
    }

    fn ones(&mut self, ty: Type) {
        let k = size(ty);
        self.put(i8x16_popcnt);
        if k > 0 {
            self.put(i16x8_extadd_pairwise_i8x16_u);
        }
        if k > 1 {
            self.put(i32x4_extadd_pairwise_i16x8_u);
        }
        if k > 2 {
            let x = self.keep(Num::V128);
            self.shifted(i64x2_shr_u, 32);
            self.get(x);
            self.lanes(ty, 0xffff_ffff);
            self.put(v128_and);
            self.put(i64x2_add);
        }
    }
    fn zeros_below(&mut self, ty: Type) {
        let k = size(ty);
        let x = self.stash(Num::V128);
        self.get(x);
        self.lanes(ty, 1);
        self.put(BY_SIZE_SUB[k]);
        self.get(x);
        self.put(v128_andnot);
        self.ones(ty);
    }
    fn reversed(&mut self, k: usize) {
        let n = 1 << k;
        if n > 1 {
            let x = self.keep(Num::V128);
            self.get(x);
            self.shuffle(std::array::from_fn(|i| (i / n * n + n - 1 - i % n) as u8));
        }
        let x = self.stash(Num::V128);
        for (table, high) in [(std::array::from_fn(|i| (i as u8).reverse_bits()), false), (std::array::from_fn(|i| (i as u8).reverse_bits() >> 4), true)] {
            self.vector(table);
            self.get(x);
            if high {
                self.shifted(i16x8_shr_u, 4);
            }
            self.vector([15; 16]);
            self.put(v128_and);
            self.put(i8x16_swizzle);
        }
        self.put(v128_or);
    }

    fn vector_un(&mut self, op: UnOp, ty: Type, a: Value) {
        use UnOp::*;
        let k = size(ty);
        self.emit(a);
        if ty.scalar() == Type::B1 {
            if matches!(op, Not | Clz | Ctz) {
                self.lanes(ty, 1);
                self.put(v128_xor);
            }
            return;
        }
        match op {
            Neg => self.put(BY_SIZE_NEG[k]),
            Not => self.put(v128_not),
            Abs => self.put(BY_SIZE_ABS[k]),
            Popcnt => self.ones(ty),
            Bitrev => self.reversed(k),
            Ctz if k == 2 => {
                let x = self.keep(Num::V128);
                self.get(x);
                self.put(i32x4_neg);
                self.put(v128_and);
                self.put(f32x4_convert_i32x4_s);
                self.put(f32x4_abs);
                self.shifted(i32x4_shr_u, 23);
                self.lanes(ty, 127);
                self.put(i32x4_sub);
                self.lanes(ty, 32);
                self.put(i32x4_min_u);
            }
            Ctz => self.zeros_below(ty),
            Clz if k == 2 => {
                let x = self.stash(Num::V128);
                self.lanes(ty, 158);
                self.get(x);
                self.get(x);
                self.shifted(i32x4_shr_u, 1);
                self.put(v128_andnot);
                self.put(f32x4_convert_i32x4_u);
                self.shifted(i32x4_shr_u, 23);
                self.put(i32x4_sub);
                self.lanes(ty, 32);
                self.put(i32x4_min_u);
            }
            Clz => {
                self.reversed(k);
                self.zeros_below(ty);
            }
            Bswap if k == 0 => {}
            Bswap => {
                let x = self.keep(Num::V128);
                self.get(x);
                let n = 1 << k;
                self.shuffle(std::array::from_fn(|i| (i / n * n + n - 1 - i % n) as u8));
            }
            FNeg => self.put(if single(ty) { f32x4_neg } else { f64x2_neg }),
            FAbs => self.put(if single(ty) { f32x4_abs } else { f64x2_abs }),
            FSqrt => self.put(if single(ty) { f32x4_sqrt } else { f64x2_sqrt }),
            FFloor => self.put(if single(ty) { f32x4_floor } else { f64x2_floor }),
            FCeil => self.put(if single(ty) { f32x4_ceil } else { f64x2_ceil }),
            FTrunc => self.put(if single(ty) { f32x4_trunc } else { f64x2_trunc }),
            FRound => self.put(if single(ty) { f32x4_nearest } else { f64x2_nearest }),
            MoveMask => self.refuse(format!("no code for {op} of {ty}")),
        }
    }

    fn narrowed(&mut self, from: usize, to: usize) {
        let x = self.keep(Num::V128);
        self.get(x);
        let (wide, small) = (1 << from, 1 << to);
        self.shuffle(std::array::from_fn(|i| ((i / small * wide) % 16 + i % small) as u8));
    }
    fn vector_cast(&mut self, op: CastOp, to: Type, a: Value) {
        let from = self.ty(a);
        let (f, t) = (size(from), size(to));
        match op {
            CastOp::Zext | CastOp::Sext => {
                if from.bytes() == 8
                    && t == f + 1
                    && let Some(Inst::Load(_, p, o, m)) = self.inlined(a).filter(|_| from.scalar() != Type::B1)
                {
                    let first = [v128_load8x8_s, v128_load16x4_s, v128_load32x2_s][f];
                    return self.load(Code(first.0 + (op == CastOp::Zext) as u32), p, o, m, 8);
                }
                self.emit(a);
                if op == CastOp::Sext && from.scalar() == Type::B1 {
                    self.put(i8x16_neg);
                }
                for k in f..t {
                    self.put(if op == CastOp::Zext { EXTEND_U[k] } else { EXTEND_S[k] });
                }
            }
            CastOp::Trunc | CastOp::Exact => {
                self.emit(a);
                if f > t {
                    self.narrowed(f, t);
                }
                if to.scalar() == Type::B1 {
                    self.lanes(to, 1);
                    self.put(v128_and);
                }
            }
            CastOp::FpToSi | CastOp::FpToUi => {
                let signed = op == CastOp::FpToSi;
                self.emit(a);
                self.put(match (single(from), signed) {
                    (true, true) => i32x4_trunc_sat_f32x4_s,
                    (true, false) => i32x4_trunc_sat_f32x4_u,
                    (false, true) => i32x4_trunc_sat_f64x2_s_zero,
                    (false, false) => i32x4_trunc_sat_f64x2_u_zero,
                });
                if t < 2 {
                    let whole = Type::I32.vec(4);
                    let bits = 8 << t;
                    if signed {
                        self.lanes(whole, (1u64 << (bits - 1)) - 1);
                        self.put(i32x4_min_s);
                        self.lanes(whole, (-(1i64 << (bits - 1))) as u64);
                        self.put(i32x4_max_s);
                    } else {
                        self.lanes(whole, (1u64 << bits) - 1);
                        self.put(i32x4_min_u);
                    }
                    self.narrowed(2, t);
                }
            }
            CastOp::SiToFp | CastOp::UiToFp if f == 3 => {
                let sign = if op == CastOp::SiToFp { 1 << 31 } else { 0 };
                let x = self.hold(a);
                self.shifted(i64x2_shr_u, 32);
                self.lanes(from, HIGH_HALF_AS_F64 | sign);
                self.put(v128_xor);
                self.lanes(from, HIGH_HALF_AS_F64 + LOW_HALF_AS_F64_IN_HIGH + sign);
                self.put(f64x2_sub);
                self.held(x);
                self.lanes(from, u32::MAX as u64);
                self.put(v128_and);
                self.lanes(from, LOW_HALF_AS_F64);
                self.put(v128_or);
                self.put(f64x2_add);
            }
            CastOp::SiToFp | CastOp::UiToFp => {
                let signed = op == CastOp::SiToFp;
                self.emit(a);
                if signed && from.scalar() == Type::B1 {
                    self.put(i8x16_neg);
                }
                for k in f..2 {
                    self.put(if signed { EXTEND_S[k] } else { EXTEND_U[k] });
                }
                let signed = signed || f < 2;
                self.put(match (single(to), signed) {
                    (true, true) => f32x4_convert_i32x4_s,
                    (true, false) => f32x4_convert_i32x4_u,
                    (false, true) => f64x2_convert_low_i32x4_s,
                    (false, false) => f64x2_convert_low_i32x4_u,
                });
            }
            CastOp::FpExt => {
                self.emit(a);
                self.put(f64x2_promote_low_f32x4);
            }
            CastOp::FpTrunc => {
                self.emit(a);
                self.put(f32x4_demote_f64x2_zero);
            }
            CastOp::Bitcast => {
                self.emit(a);
                if from.is_vector() && to.is_vector() {
                    return;
                }
                if to.is_vector() {
                    let num = Num::of(from);
                    let wide_address = from.is_ptr() && from.bytes() == 8;
                    if wide_address {
                        self.put(i64_extend_i32_u);
                    }
                    self.put(match num {
                        Num::I64 => i64x2_splat,
                        Num::F64 => f64x2_splat,
                        Num::F32 => f32x4_splat,
                        _ if wide_address => i64x2_splat,
                        _ => i32x4_splat,
                    });
                } else {
                    let whole = match to {
                        Type::I16 => Type::I16.vec(8),
                        Type::F32 => Type::F32.vec(4),
                        Type::F64 => Type::F64.vec(2),
                        Type::I64 => Type::I64.vec(2),
                        _ => Type::I32.vec(4),
                    };
                    self.extract(whole, 0);
                }
            }
            CastOp::PtrToInt | CastOp::IntToPtr => self.refuse("vectors of addresses"),
        }
    }

    fn vector_cmp(&mut self, cc: Cc, a: Value, b: Value) {
        use Cc::*;
        let ty = self.ty(a);
        let k = size(ty);
        let cc = if ty.scalar() == Type::B1 {
            match cc {
                Slt => Ugt,
                Sle => Uge,
                Sgt => Ult,
                Sge => Ule,
                other => other,
            }
        } else {
            cc
        };
        let order = [Eq, Ne, Slt, Ult, Sgt, Ugt, Sle, Ule, Sge, Uge];
        let at = order.iter().position(|c| *c == cc).unwrap() as u32;
        if k < 3 {
            return self.two(a, b, Code([i8x16_eq, i16x8_eq, i32x4_eq][k].0 + at));
        }
        let unsigned = matches!(cc, Ult | Ule | Ugt | Uge);
        for v in [a, b] {
            self.emit(v);
            if unsigned {
                self.lanes(ty, sign(ty));
                self.put(v128_xor);
            }
        }
        self.put(match cc {
            Eq => i64x2_eq,
            Ne => i64x2_ne,
            Slt | Ult => i64x2_lt_s,
            Sgt | Ugt => i64x2_gt_s,
            Sle | Ule => i64x2_le_s,
            Sge | Uge => i64x2_ge_s,
        });
    }
    fn vector_fcmp(&mut self, cc: Fcc, a: Value, b: Value) {
        let one = single(self.ty(a));
        let plain = |x: Code, y: Code| if one { x } else { y };
        if matches!(cc, Fcc::Ord | Fcc::Uno) {
            for v in [a, b] {
                self.emit(v);
                let x = self.keep(Num::V128);
                self.get(x);
                self.put(if cc == Fcc::Ord { plain(f32x4_eq, f64x2_eq) } else { plain(f32x4_ne, f64x2_ne) });
            }
            self.put(if cc == Fcc::Ord { v128_and } else { v128_or });
            return;
        }
        self.two(a, b, match cc {
            Fcc::Eq => plain(f32x4_eq, f64x2_eq),
            Fcc::Ne => plain(f32x4_ne, f64x2_ne),
            Fcc::Lt => plain(f32x4_lt, f64x2_lt),
            Fcc::Le => plain(f32x4_le, f64x2_le),
            Fcc::Gt => plain(f32x4_gt, f64x2_gt),
            _ => plain(f32x4_ge, f64x2_ge),
        });
    }
}
