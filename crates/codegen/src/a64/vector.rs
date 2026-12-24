use super::address::{NO_INDEX, load_form};
use super::bytes::{joined_thirds, third};
use super::compare::is_signed;
use super::masks::leaves;
use super::{*, MInst};
use crate::expand::b1_op;
use crate::mir::*;
use dream_a64::Encode;
use dream_a64::op::*;
use dream_cpu::Feature;
use dream_ir::*;

const ALL: Arr = Arr::B16;

fn third_register(off: i32, k: usize) -> R {
    const FIRST: u8 = 16;
    const TURNS: i32 = 4;
    R::v(FIRST + 3 * off.div_euclid(3 * abi::PART as i32).rem_euclid(TURNS) as u8 + k as u8)
}

pub fn lane_log2(ty: Type) -> u32 {
    ty.scalar_bytes().ilog2()
}
pub fn arr(ty: Type) -> Arr {
    assert!(ty.bytes() <= 16, "a vector of {} bytes was not split", ty.bytes());
    Arr::new(lane_log2(ty), ty.bytes() == 16)
}
fn bytes_of(arr: Arr) -> Arr {
    Arr::new(0, arr.q() != 0)
}
fn same(o: BinOp, size: u32) -> Option<(Kind, Vec3)> {
    let wide = size == 3;
    Some(match o {
        BinOp::Add => (Kind::VAdd, ADD_V),
        BinOp::Sub => (Kind::VAdd, SUB_V),
        BinOp::Mul if !wide => (Kind::VMul32, MUL_V),
        BinOp::And => (Kind::VLogic, AND_V),
        BinOp::Or => (Kind::VLogic, ORR_V),
        BinOp::Xor => (Kind::VLogic, EOR_V),
        BinOp::AndNot => (Kind::VLogic, BIC_V),
        BinOp::SMin if !wide => (Kind::VMinMax, SMIN),
        BinOp::SMax if !wide => (Kind::VMinMax, SMAX),
        BinOp::UMin if !wide => (Kind::VMinMax, UMIN),
        BinOp::UMax if !wide => (Kind::VMinMax, UMAX),
        BinOp::SAddSat => (Kind::VAddSat, SQADD),
        BinOp::SSubSat => (Kind::VAddSat, SQSUB),
        BinOp::UAddSat => (Kind::VAddSat, UQADD),
        BinOp::USubSat => (Kind::VAddSat, UQSUB),
        BinOp::FAdd => (Kind::FAdd, FADD),
        BinOp::FSub => (Kind::FAdd, FSUB),
        BinOp::FMul => (Kind::FMul, FMUL),
        BinOp::FDiv => (if wide { Kind::FDiv64 } else { Kind::FDiv32 }, FDIV),
        _ => return None,
    })
}
fn chosen(o: BinOp) -> Option<(Vec3, bool)> {
    Some(match o {
        BinOp::SMin => (CMGT, true),
        BinOp::SMax => (CMGT, false),
        BinOp::UMin => (CMHI, true),
        BinOp::UMax => (CMHI, false),
        BinOp::FMin => (FCMGT, true),
        BinOp::FMax => (FCMGT, false),
        _ => return None,
    })
}
fn across_op(o: RedOp) -> Option<(Across, Vec3)> {
    Some(match o {
        RedOp::Add => (ADDV, ADDP),
        RedOp::SMin => (SMINV, SMINP),
        RedOp::SMax => (SMAXV, SMAXP),
        RedOp::UMin => (UMINV, UMINP),
        RedOp::UMax => (UMAXV, UMAXP),
        _ => return None,
    })
}

const MOST_TABLES: usize = 4;
const TABLES: [u8; 2] = [24, 20];

#[derive(Clone, Copy)]
pub enum Turn {
    Permute(Permute),
    Ext(u32),
    Rev(Vec2, u32),
    Dup(u32),
}
impl Turn {
    fn byte(self, arr: Arr, at: u32) -> (u32, u32) {
        let whole = if arr.q() != 0 { 16 } else { 8 };
        let size = arr.size();
        let lanes = whole >> size;
        let (k, j) = (at >> size, at & ((1 << size) - 1));
        let (operand, lane) = match self {
            Turn::Permute(ZIP1) => (k & 1, k / 2),
            Turn::Permute(ZIP2) => (k & 1, k / 2 + lanes / 2),
            Turn::Permute(UZP1) => (2 * k / lanes, 2 * k % lanes),
            Turn::Permute(UZP2) => ((2 * k + 1) / lanes, (2 * k + 1) % lanes),
            Turn::Permute(TRN1) => (k & 1, k & !1),
            Turn::Permute(_) => (k & 1, k | 1),
            Turn::Ext(first) => return ((at + first) / whole, (at + first) % whole),
            Turn::Rev(_, container) => (0, k ^ ((container >> size) - 1)),
            Turn::Dup(lane) => (0, lane),
        };
        (operand, lane << size | j)
    }
}

const USES_OF_HALVES: u32 = 4;

impl Isel<'_, A64> {
    fn v2(&mut self, kind: Kind, o: Vec2, arr: Arr, d: VReg, x: VReg) {
        self.put(kind, word(|e| e.v2(o, arr, V, V)), d, &[x]);
    }
    fn v3(&mut self, kind: Kind, o: Vec3, arr: Arr, d: VReg, x: VReg, y: VReg) {
        self.put(kind, word(|e| e.v3(o, arr, V, V, V)), d, &[x, y]);
    }
    fn every_byte(&mut self, b: u8, bytes: u32) -> VReg {
        self.rodata(&vec![b; bytes.next_power_of_two().max(8) as usize])
    }
    fn vec_like(&mut self, ty: Type) -> VReg {
        self.vec(ty.bytes().max(8) as u8)
    }
    pub fn splat_bits(&self, v: Value) -> Option<u64> {
        crate::expand::splat_bits(self.f, v)
    }
    pub fn is_zero_vector(&self, v: Value) -> bool {
        match self.def(v) {
            Some(Inst::Fconst(_, c)) => c == 0,
            Some(Inst::Vconst(_, c)) => self.f.consts[c].iter().all(|b| *b == 0),
            Some(Inst::Splat(_, x)) => self.constant_bytes(x) == Some([0; 8]),
            _ => false,
        }
    }
    fn lanes_in_a_row(&self, v: Value) -> Option<(Value, u8)> {
        let Some(Inst::Shuffle(a, _, m)) = self.takes(v) else { return None };
        let mask = &self.f.consts[m];
        let start = mask[0];
        let within = start as usize + mask.len() <= self.ty(a).lanes() as usize;
        (within && mask.iter().enumerate().all(|(k, m)| *m as usize == start as usize + k)).then_some((a, start))
    }
    fn quarter(&self, v: Value) -> Option<(Value, u8)> {
        let (wide, start) = self.lanes_in_a_row(v)?;
        let Some(Inst::Cast(CastOp::Zext, _, half)) = self.def(wide) else { return None };
        if !self.repeats() || self.needed(wide) || self.def_block(wide) != self.cur || self.uses[wide.0 as usize] > USES_OF_HALVES || self.ty(half) != Type::I8.vec(8) {
            return None;
        }
        let (all, more) = self.lanes_in_a_row(half)?;
        (self.ty(all) == Type::I8.vec(16) && self.ty(v).lanes() == 4 && start % 4 == 0).then_some((all, start + more))
    }
    fn high_half(&self, v: Value) -> Option<Value> {
        let Some(Inst::Shuffle(a, _, m)) = self.def(v) else { return None };
        let mask = &self.f.consts[m];
        let n = mask.len();
        (!self.needed(v) && self.def_block(v) == self.cur && self.ty(a).bytes() == 16 && self.ty(v).bytes() == 8 && mask.iter().enumerate().all(|(k, m)| *m as usize == n + k)).then_some(a)
    }

    pub fn vec_cmp(&mut self, r: Value, k: Cc, a: Value, b: Value) {
        let ty = self.ty(a);
        let arr = arr(ty);
        let d = self.reg(r);
        let k = if is_signed(k) && ty.scalar() == Type::B1 { k.swap() } else { k };
        let x = self.reg(a);
        if self.is_zero_vector(b) {
            let o = match k {
                Cc::Eq => Some(CMEQ0),
                Cc::Sgt => Some(CMGT0),
                Cc::Sge => Some(CMGE0),
                Cc::Slt => Some(CMLT0),
                Cc::Sle => Some(CMLE0),
                _ => None,
            };
            if let Some(o) = o {
                return self.v2(Kind::VCmpEq, o, arr, d, x);
            }
            if matches!(k, Cc::Ne | Cc::Ugt) {
                return self.v3(Kind::VCmpEq, CMTST, arr, d, x, x);
            }
        }
        let y = self.reg(b);
        let (o, x, y) = match k {
            Cc::Eq | Cc::Ne => (CMEQ, x, y),
            Cc::Sgt => (CMGT, x, y),
            Cc::Sge => (CMGE, x, y),
            Cc::Ugt => (CMHI, x, y),
            Cc::Uge => (CMHS, x, y),
            Cc::Slt => (CMGT, y, x),
            Cc::Sle => (CMGE, y, x),
            Cc::Ult => (CMHI, y, x),
            Cc::Ule => (CMHS, y, x),
        };
        if k != Cc::Ne {
            return self.v3(Kind::VCmpEq, o, arr, d, x, y);
        }
        let t = self.vec_like(ty);
        self.v3(Kind::VCmpEq, o, arr, t, x, y);
        self.v2(Kind::VLogic, NOT, bytes_of(arr), d, t);
    }
    pub fn vec_fcmp(&mut self, r: Value, k: Fcc, a: Value, b: Value) {
        let ty = self.ty(a);
        let arr = arr(ty);
        let d = self.reg(r);
        let (x, y) = (self.reg(a), self.reg(b));
        let inverted = matches!(k, Fcc::Ne | Fcc::Uno);
        let out = if inverted { self.vec_like(ty) } else { d };
        let (o, x, y) = match k {
            Fcc::Eq | Fcc::Ne => (FCMEQ, x, y),
            Fcc::Gt => (FCMGT, x, y),
            Fcc::Ge => (FCMGE, x, y),
            Fcc::Lt => (FCMGT, y, x),
            Fcc::Le => (FCMGE, y, x),
            Fcc::Ord | Fcc::Uno => {
                let (s, t) = (self.vec_like(ty), self.vec_like(ty));
                self.v3(Kind::FCmp, FCMGE, arr, s, x, y);
                self.v3(Kind::FCmp, FCMGT, arr, t, y, x);
                (ORR_V, s, t)
            }
        };
        self.v3(if o == ORR_V { Kind::VLogic } else { Kind::FCmp }, o, arr, out, x, y);
        if inverted {
            self.v2(Kind::VLogic, NOT, ALL, d, out);
        }
    }
    fn no_less_than_nothing(&self, c: Value, a: Value, b: Value) -> Option<(Value, Value)> {
        let Some(Inst::Cmp(k, p, q)) = self.takes(c) else { return None };
        let (difference, k) = if self.is_zero_vector(b) { (a, k) } else if self.is_zero_vector(a) { (b, k.negate()) } else { return None };
        let (more, less) = match k {
            Cc::Ugt | Cc::Uge => (p, q),
            Cc::Ult | Cc::Ule => (q, p),
            _ => return None,
        };
        let same = self.ty(difference) == self.ty(more) && more != less && matches!(self.takes(difference), Some(Inst::Bin(BinOp::Sub, x, y)) if (x, y) == (more, less));
        (same && self.ty(more).scalar() != Type::B1).then_some((more, less))
    }
    pub fn vec_select(&mut self, r: Value, c: Value, a: Value, b: Value) {
        let d = self.reg(r);
        if let Some((x, y)) = self.no_less_than_nothing(c, a, b) {
            let (arr, x, y) = (arr(self.ty(x)), self.reg(x), self.reg(y));
            return self.v3(Kind::VAddSat, UQSUB, arr, d, x, y);
        }
        let (mut m, x, y) = (self.reg(c), self.reg(a), self.reg(b));
        let ty = self.ty(c);
        if ty.scalar() == Type::B1 {
            let t = self.vec_like(ty);
            self.v2(Kind::VAdd, NEG, ALL, t, m);
            m = t;
        }
        self.choose_bits(d, m, x, y);
    }
    fn choose(&mut self, (greater, smaller): (Vec3, bool), arr: Arr, d: VReg, x: VReg, y: VReg) {
        let m = self.vec(16);
        let kind = if greater == FCMGT { Kind::FCmp } else { Kind::VCmpEq };
        if smaller {
            self.v3(kind, greater, arr, m, y, x);
        } else {
            self.v3(kind, greater, arr, m, x, y);
        }
        self.choose_bits(d, m, x, y);
    }

    pub fn splat(&mut self, r: Value, ty: Type, a: Value) {
        let d = self.reg(r);
        if self.out.vregs[d].is_remat() {
            return;
        }
        let size = lane_log2(ty);
        let from = self.ty(a);
        if from.is_gpr() && from != Type::B1 && self.load_foldable(a) {
            let am = self.fold_load(a, size).unwrap();
            let t = self.vec(16);
            self.load_as(load_form(true, from.bytes()), t, am, MInst::READS);
            return self.put(Kind::VBroadcast, word(|e| e.dup_lane(arr(ty), V, V, 0)), d, &[t]);
        }
        if let Some(Inst::Extract(v, k)) = self.takes(a)
            && self.ty(v).bytes() <= 16
        {
            let x = self.reg(v);
            return self.put(Kind::VBroadcast, word(|e| e.dup_lane(arr(ty), V, V, k as u32)), d, &[x]);
        }
        let x = self.reg(a);
        if from.is_gpr() {
            self.put(Kind::VBroadcastGpr, word(|e| e.dup(arr(ty), V, O)), d, &[x]);
        } else {
            self.put(Kind::VBroadcast, word(|e| e.dup_lane(arr(ty), V, V, 0)), d, &[x]);
        }
    }
    pub fn extract(&mut self, r: Value, a: Value, lane: u32) {
        let ty = self.ty(a);
        let size = lane_log2(ty);
        let d = self.reg(r);
        let x = self.reg(a);
        if !ty.scalar().is_gpr() {
            if lane == 0 {
                return self.as_one(d, x);
            }
            return self.put(Kind::VShuffle, word(|e| e.s_dup_lane(size, V, V, lane)), d, &[x]);
        }
        if lane == 0 && size >= 2 {
            return self.put(Kind::VToGpr, word(|e| e.fmov(width(ty), O, V)), d, &[x]);
        }
        self.put(Kind::VExtractLane, word(|e| e.umov(size, O, V, lane)), d, &[x]);
    }
    fn lanes_apart(&self, a: Value, b: Value, lane: u32) -> Option<Vec<Value>> {
        let ty = self.ty(a);
        let ready = |x: Value| if self.ty(x).is_gpr() { self.single(x) && !self.needed(x) && self.load_foldable(x) } else { true };
        if ty.bytes() > 16 || ty.scalar() == Type::B1 || !ready(b) {
            return None;
        }
        let mut lanes = vec![Value::NONE; ty.lanes() as usize];
        lanes[lane as usize] = b;
        let mut v = a;
        loop {
            match self.takes(v)? {
                Inst::Insert(a, x, k) if ready(x) && lanes[k as usize].is_none() => {
                    lanes[k as usize] = x;
                    v = a;
                }
                Inst::Splat(_, x) if ready(x) && self.splat_bits(v).is_none() => {
                    let mut left = lanes.iter_mut().filter(|l| l.is_none());
                    *left.next()? = x;
                    return left.next().is_none().then_some(lanes);
                }
                _ => return None,
            }
        }
    }
    pub fn insert(&mut self, r: Value, a: Value, b: Value, lane: u32) {
        let size = lane_log2(self.ty(a));
        let d = self.reg(r);
        if let Some(lanes) = self.lanes_apart(a, b, lane) {
            let mut parts: Vec<VReg> = vec![];
            for x in lanes {
                parts.push(if self.ty(x).is_gpr() {
                    let (am, t) = (self.fold_load(x, size).unwrap(), self.vec(16));
                    self.load_as(load_form(true, 1 << size), t, am, MInst::READS);
                    t
                } else {
                    self.reg(x)
                });
            }
            for size in size..4 {
                let last = parts.len() == 2;
                let pairs: Vec<(VReg, VReg)> = parts.chunks(2).map(|p| (p[0], p[1])).collect();
                parts.clear();
                for (x, y) in pairs {
                    let to = if last { d } else { self.vec(16) };
                    self.put(Kind::VUnpack, word(|e| e.permute(ZIP1, Arr::new(size, true), V, V, V)), to, &[x, y]);
                    parts.push(to);
                }
                if last {
                    return;
                }
            }
        }
        if let Some(Inst::Extract(v, k)) = self.takes(b)
            && self.ty(b).is_gpr()
            && self.ty(v).bytes() <= 16
            && !(self.is_zero_vector(a) && lane == 0 && size >= 2)
        {
            let (y, from) = (self.reg(v), self.reg(a));
            return self.change(Kind::VShuffle, word(|e| e.ins_lane(size, V, lane, V, k as u32)), d, from, &[y]);
        }
        let alone = self.is_zero_vector(a) && lane == 0 && size >= 2;
        if self.ty(b).is_gpr() && self.ty(b) != Type::B1 && !alone && self.load_foldable(b) {
            let (am, t) = (self.fold_load(b, size).unwrap(), self.vec(16));
            self.load_as(load_form(true, 1 << size), t, am, MInst::READS);
            let from = self.reg(a);
            return self.change(Kind::VShuffle, word(|e| e.ins_lane(size, V, lane, V, 0)), d, from, &[t]);
        }
        let x = self.reg(b);
        if alone {
            if self.out.class(x) == Class::Gpr {
                let w = if size == 3 { Width::X } else { Width::W };
                return self.put(Kind::GprToV, word(|e| e.fmov(w, V, O)), d, &[x]);
            }
            return self.put(Kind::VMove, word(|e| e.fp2(FMOV_S, size == 3, V, V)), d, &[x]);
        }
        if let Some(Inst::Splat(ty, other)) = self.takes(a)
            && ty.lanes() == 2
            && !ty.scalar().is_gpr()
            && self.splat_bits(a).is_none()
        {
            let other = self.reg(other);
            let sides = if lane == 0 { [x, other] } else { [other, x] };
            return self.put(Kind::VUnpack, word(|e| e.permute(ZIP1, arr(ty), V, V, V)), d, &sides);
        }
        let from = self.reg(a);
        if self.out.class(x) == Class::Gpr {
            return self.change(Kind::VInsertLane, word(|e| e.ins(size, V, lane, O)), d, from, &[x]);
        }
        self.change(Kind::VShuffle, word(|e| e.ins_lane(size, V, lane, V, 0)), d, from, &[x]);
    }

    pub fn shuffle(&mut self, r: Value, a: Value, b: Value, mask: ConstId) {
        let f = self.f;
        let (from, ty) = (self.ty(a), self.ty(r));
        let size = ty.scalar_bytes();
        if a != b && matches!(self.def(b), Some(Inst::Load(..))) && self.every_third(r) {
            return;
        }
        let wanted = self.moved_bytes(ty, a, b, mask);
        let n = ty.bytes();
        let d = self.reg(r);
        if from.bytes() > n
            && !self.needed(a)
            && let Some((p, off)) = self.loaded_part(&Inst::Shuffle(a, b, mask))
        {
            let from = self.memory_behind(a);
            let am = self.amode(p, off, n.ilog2()).within(from);
            return self.load_as(load_form(true, n), d, am, MInst::READS);
        }
        let mask = &f.consts[mask];
        for side in 0..2 {
            if wanted.iter().enumerate().all(|(k, w)| *w == (side, k as u32)) {
                let x = self.reg(if side == 0 { a } else { b });
                return self.copy(d, x);
            }
        }
        if n == 16
            && a != b
            && let Some((p, q)) = self.cut_in_half(a, b, mask)
            && self.shifted_halves(d, p, q, lane_log2(ty))
        {
            return;
        }
        if let (Some(Inst::Cast(CastOp::Trunc, _, p)), Some(Inst::Cast(CastOp::Trunc, _, q))) = (self.takes(a), self.takes(b))
            && a != b
            && n == 16
            && from.bytes() == 8
            && self.ty(p).bytes() == 16
            && from.scalar() != Type::B1
            && wanted.iter().enumerate().all(|(k, w)| *w == (k as u32 / 8, k as u32 % 8))
        {
            let (x, y) = (self.reg(p), self.reg(q));
            return self.put(Kind::VPack, word(|e| e.permute(UZP1, arr(ty), V, V, V)), d, &[x, y]);
        }
        if a != b && n == 16 && from.bytes() == 8 && wanted.iter().enumerate().all(|(k, w)| *w == (k as u32 / 8, k as u32 % 8)) && self.upper_half(d, a, b) {
            return;
        }
        if n == 16
            && let Some((x, y)) = self.odd_halves(a, b, mask)
        {
            let half = 8 << lane_log2(ty);
            if let (Some(x), Some(y)) = (self.rounded(x, half), self.rounded(y, half)) {
                let (x, y, low) = (self.reg(x), self.reg(y), self.vec(16));
                let shift = |full| word(|e| e.v_shr(RSHRN, Arr::new(lane_log2(ty), full), V, V, half));
                self.put(Kind::VShiftImm, shift(false), low, &[x]);
                return self.change(Kind::VShiftImm, shift(true), d, low, &[y]);
            }
            let (x, y) = (self.reg(x), self.reg(y));
            return self.put(Kind::VPack, word(|e| e.permute(UZP2, arr(ty), V, V, V)), d, &[x, y]);
        }
        if let Some((turn, arr, x, y)) = turned(&wanted, from.bytes()) {
            let pick = |s: &mut Self, k: u32| s.reg(if k == 0 { a } else { b });
            let x = pick(self, x);
            return match turn {
                Turn::Permute(o) => {
                    let y = pick(self, y);
                    self.put(Kind::VUnpack, word(|e| e.permute(o, arr, V, V, V)), d, &[x, y])
                }
                Turn::Ext(first) => {
                    let y = pick(self, y);
                    self.put(Kind::VAlign, word(|e| e.ext(arr.q() != 0, V, V, V, first)), d, &[x, y])
                }
                Turn::Rev(o, _) => self.v2(Kind::VShuffle, o, arr, d, x),
                Turn::Dup(lane) => self.put(Kind::VBroadcast, word(|e| e.dup_lane(arr, V, V, lane)), d, &[x]),
            };
        }
        for base in 0..2 {
            let mut lane = None;
            let ok = (0..n / size).all(|k| {
                let w = wanted[(k * size) as usize];
                w == (base, k * size) || lane.replace((k, w)).is_none()
            });
            if ok && let Some((k, (side, at))) = lane {
                let (x, y) = (self.reg(if base == 0 { a } else { b }), self.reg(if side == 0 { a } else { b }));
                let log2 = size.ilog2();
                return self.change(Kind::VShuffle, word(|e| e.ins_lane(log2, V, k, V, at >> log2)), d, x, &[y]);
            }
        }
        if n == 16 && self.from_the_sources(d, a, b, &wanted) {
            return;
        }
        let table = |s: &mut Self, side: u32| {
            let mut t = vec![0xffu8; n.max(8) as usize];
            wanted.iter().zip(&mut t).filter(|(w, _)| w.0 == side).for_each(|(w, t)| *t = w.1 as u8);
            s.rodata(&t)
        };
        let first = wanted[0].0;
        let one = wanted.iter().all(|w| w.0 == first);
        let (x, y) = if first == 0 { (a, b) } else { (b, a) };
        let (x, t) = (self.reg(x), table(self, first));
        let out = if one { d } else { self.vec(16) };
        self.put(Kind::VShufB, word(|e| e.tbl(true, false, V, V, 1, V)), out, &[x, t]);
        if !one {
            let (y, t) = (self.reg(y), table(self, 1 - first));
            self.change(Kind::VShufB, word(|e| e.tbl(true, true, V, V, 1, V)), d, out, &[y, t]);
        }
    }
    fn every_third(&mut self, r: Value) -> bool {
        const GROUP: usize = 7;
        let f = self.f;
        let Some(t) = third(f, r) else { return false };
        if t.loads.iter().any(|l| self.needed(l.1) || self.readable(l.0).is_none()) {
            return false;
        }
        let Def::Inst(own, _) = f.values[r].def else { unreachable!() };
        let end = self.pos[own.0 as usize] as usize;
        let mut all = [None; 3];
        for &i in &f.blocks[self.cur].insts[end.saturating_sub(GROUP)..end] {
            if matches!(f.insts[i].op, Inst::Shuffle(..))
                && let v = f.insts[i].first
                && self.needed(v)
                && let Some(o) = third(f, v)
                && o.loads == t.loads
                && o.log2 == t.log2
            {
                all[o.which] = Some((i, v));
            }
        }
        let [Some(x), Some(y), Some(z)] = all else { return false };
        let mut is_read = false;
        for &i in &f.blocks[self.cur].insts[end.saturating_sub(GROUP)..end] {
            f.operands(&f.insts[i].op, |v| is_read |= [x.1, y.1, z.1].contains(&v));
        }
        if is_read {
            return false;
        }
        let (p, off) = t.place;
        let mut defs = [Opnd::reg(VReg::NONE); 3];
        for (k, (i, v)) in [x, y, z].into_iter().enumerate() {
            defs[k] = Opnd::fixed(self.reg(v), third_register(off, k));
            self.mark_done(i);
        }
        let at = self.start_of_thirds(p, off);
        self.push(MInst { imm: t.log2 as i32, flags: MInst::READS, ..MInst::new(Op::LoadThirds, 16) }, &defs, &[Opnd::reg(at)]);
        true
    }
    fn start_of_thirds(&mut self, p: Value, off: i32) -> VReg {
        let am = self.amode(p, off, NO_INDEX);
        let (b, below) = self.base_and_offset(am);
        if below == 0 {
            return b;
        }
        let at = self.gpr();
        self.add_imm(8, at, b, below);
        at
    }
    pub fn stored_in_thirds(&mut self, v: Value, p: Value, m: dream_ir::Mem) -> bool {
        const GROUP: usize = 12;
        const PART: i32 = abi::PART as i32;
        let f = self.f;
        let is_plain = |v: Value, m: dream_ir::Mem| f.ty(v).is_vector() && f.ty(v).bytes() == abi::PART && !m.has(dream_ir::Mem::VOLATILE | dream_ir::Mem::NONTEMPORAL);
        if !is_plain(v, m) || !matches!(self.takes(v), Some(Inst::Shuffle(..) | Inst::Cast(CastOp::Bitcast, ..))) {
            return false;
        }
        let end = self.root_pos as usize;
        let mut all: Vec<(i32, InstId, Value)> = vec![];
        for &i in f.blocks[self.cur].insts[end.saturating_sub(GROUP)..end].iter().rev() {
            match f.insts[i].op {
                Inst::Store(v, q, off, m) if q == p && is_plain(v, m) => all.push((off, i, v)),
                op if op.has_effect() || op.reads_mem() => break,
                _ => {}
            }
            if all.len() == 3 {
                break;
            }
        }
        all.sort_unstable_by_key(|s| s.0);
        let [a, b, c] = all[..] else { return false };
        if a.0.checked_add(PART) != Some(b.0) || b.0.checked_add(PART) != Some(c.0) {
            return false;
        }
        let Some((parts, log2)) = joined_thirds(f, [a.2, b.2, c.2], |v| self.takes(v).is_some()) else { return false };
        let mut uses = [Opnd::reg(VReg::NONE); 4];
        for (k, v) in parts.into_iter().enumerate() {
            uses[k] = Opnd::fixed(self.reg(v), third_register(a.0, k));
        }
        uses[3] = Opnd::reg(self.start_of_thirds(p, a.0));
        for s in [a, b, c] {
            self.mark_done(s.1);
        }
        self.push(MInst { imm: log2 as i32, flags: MInst::WRITES | MInst::EFFECT, ..MInst::new(Op::StoreThirds, 16) }, &[], &uses);
        true
    }
    fn moved_bytes(&self, ty: Type, a: Value, b: Value, mask: ConstId) -> Vec<(u32, u32)> {
        let (size, lanes) = (ty.scalar_bytes(), self.ty(a).lanes());
        let mask = &self.f.consts[mask];
        let byte = |k: u32| {
            let m = mask[(k / size) as usize] as u32;
            ((m >= lanes && a != b) as u32, m % lanes * size + k % size)
        };
        (0..ty.bytes()).map(byte).collect()
    }
    fn from_the_sources(&mut self, d: VReg, a: Value, b: Value, wanted: &[(u32, u32)]) -> bool {
        const MOST: usize = 4;
        let steps = |wanted: &[(u32, u32)]| 1 + wanted.iter().any(|w| w.0 != wanted[0].0) as usize;
        let mut bytes: Vec<(Value, u32)> = wanted.iter().map(|w| (if w.0 == 0 { a } else { b }, w.1)).collect();
        let mut before = steps(wanted);
        loop {
            let inner = bytes.iter().map(|b| b.0).find(|v| self.ty(*v).bytes() == 16 && matches!(self.takes(*v), Some(Inst::Shuffle(p, ..)) if self.ty(p).bytes() <= 16));
            let Some(v) = inner else { break };
            let Some(Inst::Shuffle(p, q, m)) = self.takes(v) else { unreachable!() };
            let moved = self.moved_bytes(self.ty(v), p, q, m);
            before += if turned(&moved, self.ty(p).bytes()).is_some() { 1 } else { steps(&moved) };
            for b in bytes.iter_mut().filter(|b| b.0 == v) {
                let (side, at) = moved[b.1 as usize];
                *b = (if side == 0 { p } else { q }, at);
            }
        }
        let mut sources: Vec<Value> = vec![];
        for (v, _) in &bytes {
            if !sources.contains(v) {
                sources.push(*v);
            }
        }
        if sources.len() >= before || sources.len() > MOST {
            return false;
        }
        let mut out = VReg::NONE;
        for (k, v) in sources.iter().enumerate() {
            let table: Vec<u8> = bytes.iter().map(|b| if b.0 == *v { b.1 as u8 } else { 0xff }).collect();
            let (x, t) = (self.reg(*v), self.rodata(&table));
            let to = if k + 1 == sources.len() { d } else { self.vec(16) };
            if k == 0 { self.put(Kind::VShufB, word(|e| e.tbl(true, false, V, V, 1, V)), to, &[x, t]) } else { self.change(Kind::VShufB, word(|e| e.tbl(true, true, V, V, 1, V)), to, out, &[x, t]) }
            out = to;
        }
        true
    }
    fn cut_in_half(&self, a: Value, b: Value, mask: &[u8]) -> Option<(Value, Value)> {
        let ty = self.ty(a);
        let step = match ty.bytes() {
            8 => 1,
            16 => 2,
            _ => return None,
        };
        let wide = |v: Value| match self.takes(v)? {
            Inst::Cast(CastOp::Trunc, _, x) if step == 1 && self.ty(x).scalar_bytes() == 2 * ty.scalar_bytes() => Some(x),
            Inst::Cast(CastOp::Bitcast, _, x) if step == 2 && self.ty(x).is_vector() && self.ty(x).scalar_bytes() == 2 * ty.scalar_bytes() => Some(x),
            _ => None,
        };
        let whole = ty.scalar() != Type::B1 && ty.scalar().is_gpr() && mask.iter().enumerate().all(|(k, m)| *m as usize == step * k);
        whole.then_some((wide(a)?, wide(b)?))
    }
    fn shifted_halves(&mut self, d: VReg, p: Value, q: Value, narrow: u32) -> bool {
        let (Some((o, x, k)), Some((u, y, l))) = (self.shifted_down(p, narrow), self.shifted_down(q, narrow)) else { return false };
        let (x, y, low) = (self.reg(x), self.reg(y), self.vec(16));
        self.put(Kind::VShiftImm, word(|e| e.v_shr(o, Arr::new(narrow, false), V, V, k)), low, &[x]);
        self.change(Kind::VShiftImm, word(|e| e.v_shr(u, Arr::new(narrow, true), V, V, l)), d, low, &[y]);
        true
    }
    fn upper_half(&mut self, d: VReg, a: Value, b: Value) -> bool {
        let Some(op) = self.takes(b) else { return false };
        let narrow = lane_log2(self.ty(b));
        let (kind, code, x) = match op {
            Inst::Cast(CastOp::FpTrunc, _, x) => (Kind::FConvertNarrow, word(|e| e.v2(FCVTN, Arr::S4, V, V)), x),
            Inst::Cast(CastOp::Trunc, _, x) if self.ty(b).scalar() != Type::B1 && lane_log2(self.ty(x)) == narrow + 1 => {
                match self.shifted_down(x, narrow) {
                    Some((o, y, k)) => (Kind::VShiftImm, word(|e| e.v_shr(o, Arr::new(narrow, true), V, V, k)), y),
                    None => (Kind::VPack, word(|e| e.v2(XTN, Arr::new(narrow, true), V, V)), x),
                }
            }
            _ => return false,
        };
        let (low, x) = (self.reg(a), self.reg(x));
        self.change(kind, code, d, low, &[x]);
        true
    }
    fn shifted_down(&self, x: Value, narrow: u32) -> Option<(ShiftRight, Value, u32)> {
        let Some(Inst::Bin(BinOp::LShr | BinOp::AShr, y, k)) = self.takes(x) else { return None };
        let k = self.splat_bits(k)? as u32 & 0xff;
        if !(1..=8 << narrow).contains(&k) {
            return None;
        }
        Some(self.rounded(y, k).map_or((SHRN, y, k), |z| (RSHRN, z, k)))
    }
    fn rounded(&self, y: Value, k: u32) -> Option<Value> {
        let Some(Inst::Bin(BinOp::Add, z, half)) = self.takes(y) else { return None };
        let lane = u64::MAX >> (64 - self.ty(y).scalar_bits());
        (self.splat_bits(half)? & lane == 1 << (k - 1)).then_some(z)
    }
    fn odd_halves(&self, a: Value, b: Value, mask: &[u8]) -> Option<(Value, Value)> {
        let ty = self.ty(a);
        if !mask.iter().enumerate().all(|(k, m)| *m as usize == 2 * k) || ty.bytes() != 16 {
            return None;
        }
        let shifted = |v: Value| match self.takes(v)? {
            Inst::Cast(CastOp::Bitcast, _, x) => match self.takes(x)? {
                Inst::Bin(BinOp::LShr | BinOp::AShr, y, k) if self.ty(y).scalar_bytes() == 2 * ty.scalar_bytes() && self.splat_bits(k)? as u32 & 0xff == 8 * ty.scalar_bytes() => Some(y),
                _ => None,
            },
            _ => None,
        };
        Some((shifted(a)?, shifted(b)?))
    }
    fn whole_lookup(&self, by: Value) -> Option<Value> {
        let below = |v: Value, limit: i64| self.splat_const(v).is_some_and(|c| (0..limit).contains(&(c & 0xff)));
        match self.def(by)? {
            Inst::Bin(BinOp::UAddSat, x, past) if self.splat_const(past).is_some_and(|c| c & 0xff == 0x70) => Some(x),
            Inst::Bin(BinOp::And, x, y) if below(x, 16) || below(y, 16) => Some(by),
            Inst::Bin(BinOp::LShr, _, n) if self.splat_const(n).is_some_and(|n| (4..8).contains(&n)) => Some(by),
            _ => None,
        }
    }
    fn placed_bytes(&mut self, d: VReg, a: Value, places: ConstId) {
        const NONE: u8 = 0xff;
        let places: Vec<u8> = self.f.consts[places].iter().map(|p| if p & 0x80 != 0 { NONE } else { p & 15 }).collect();
        let from = |by: usize| -> Vec<u8> { (0..16).map(|k| if k < 16 - by { (k + by) as u8 } else { NONE }).collect() };
        let up = |by: usize| -> Vec<u8> { (0..16).map(|k| if k < by { NONE } else { (k - by) as u8 }).collect() };
        let x = self.reg(a);
        if let Some(by) = (1..16).find(|by| places == from(*by) || places == up(*by)) {
            let nothing = self.every_byte(0, 16);
            let (first, second, at) = if places == from(by) { (x, nothing, by) } else { (nothing, x, 16 - by) };
            return self.put(Kind::VAlign, word(|e| e.ext(true, V, V, V, at as u32)), d, &[first, second]);
        }
        let at = self.rodata(&places);
        self.put(Kind::VShufB, word(|e| e.tbl(true, false, V, V, 1, V)), d, &[x, at]);
    }
    pub fn shuffle_bytes(&mut self, r: Value, a: Value, b: Value) {
        let d = self.reg(r);
        if let Some(at) = self.whole_lookup(b) {
            let (x, y) = (self.reg(a), self.reg(at));
            return self.put(Kind::VShufB, word(|e| e.tbl(true, false, V, V, 1, V)), d, &[x, y]);
        }
        if let Some(Inst::Vconst(_, c)) = self.def(b)
            && self.f.consts[c].len() == 16
        {
            return self.placed_bytes(d, a, c);
        }
        let (x, y) = (self.reg(a), self.reg(b));
        let m = self.every_byte(0x8f, 16);
        let t = self.vec(16);
        self.v3(Kind::VLogic, AND_V, ALL, t, y, m);
        self.put(Kind::VShufB, word(|e| e.tbl(true, false, V, V, 1, V)), d, &[x, t]);
    }

    pub fn reduce(&mut self, r: Value, o: RedOp, a: Value) {
        let ty = self.ty(a);
        let size = lane_log2(ty);
        let lanes = ty.lanes();
        let d = self.reg(r);
        let x = self.reg(a);
        let b1 = ty.scalar() == Type::B1;
        let bin = o.bin();
        if let Some((across, pair)) = across_op(o).filter(|_| !b1 && (size < 3 || o == RedOp::Add)) {
            let mut t = self.vec(16);
            if lanes >= 4 && ty.bytes() >= 8 {
                self.put(Kind::VSad, word(|e| e.across(across, arr(ty), V, V)), t, &[x]);
            } else {
                let mut from = x;
                let mut left = lanes;
                while left > 1 {
                    t = self.vec(16);
                    self.v3(Kind::VAdd, pair, arr(ty), t, from, from);
                    from = t;
                    left /= 2;
                }
            }
            return self.put(Kind::VToGpr, word(|e| e.fmov(width(ty), O, V)), d, &[t]);
        }
        let bin = if b1 { b1_op(bin).expect("no such reduction") } else { bin };
        if let Some(alu) = match bin {
            BinOp::And => Some(AND),
            BinOp::Or => Some(ORR),
            BinOp::Xor => Some(EOR),
            _ => None,
        } {
            let mut bytes = ty.bytes();
            let mut g = self.gpr();
            if bytes == 16 {
                let h = self.gpr();
                self.put(Kind::VToGpr, word(|e| e.fmov(Width::X, O, V)), g, &[x]);
                self.put(Kind::VExtractLane, word(|e| e.umov(3, O, V, 1)), h, &[x]);
                bytes = 8;
                let t = if bytes == ty.scalar_bytes() { d } else { self.gpr() };
                self.put(Kind::Alu, word(|e| e.alu(alu, Width::X, O, O, O)), t, &[g, h]);
                g = t;
            } else {
                self.put(Kind::VToGpr, word(|e| e.fmov(if bytes == 8 { Width::X } else { Width::W }, O, V)), g, &[x]);
            }
            while bytes > ty.scalar_bytes() {
                bytes /= 2;
                let t = if bytes == ty.scalar_bytes() { d } else { self.gpr() };
                let w = if bytes == 4 { Width::X } else { Width::W };
                self.put(Kind::LeaS, word(|e| e.alu_shift(alu, w, O, O, O, Shift::Lsr, bytes * 8)), t, &[g, g]);
                g = t;
            }
            return;
        }
        if size == 3 && !bin.is_float() {
            let (p, q) = (self.gpr(), self.gpr());
            self.put(Kind::VToGpr, word(|e| e.fmov(Width::X, O, V)), p, &[x]);
            self.put(Kind::VExtractLane, word(|e| e.umov(3, O, V, 1)), q, &[x]);
            if bin == BinOp::Mul {
                return self.put(Kind::Mul, word(|e| e.alu(MUL, Width::X, O, O, O)), d, &[p, q]);
            }
            self.test(Kind::Alu, word(|e| e.alu(SUBS, Width::X, O, O, O)), &[p, q]);
            let c = match bin {
                BinOp::SMin => Cond::Lt,
                BinOp::SMax => Cond::Gt,
                BinOp::UMin => Cond::Lo,
                _ => Cond::Hi,
            };
            return self.put_if(Kind::Cmov, word(|e| e.sel(CSEL, Width::X, O, O, O, c)), d, &[p, q]);
        }
        let mut cur = x;
        let mut bytes = ty.bytes();
        let gpr = ty.scalar().is_gpr();
        while bytes > ty.scalar_bytes() {
            let half = bytes / 2;
            let high = self.vec(16);
            self.put(Kind::VAlign, word(|e| e.ext(bytes == 16, V, V, V, half)), high, &[cur, cur]);
            let to = if half == ty.scalar_bytes() && !gpr { d } else { self.vec(16) };
            match (same(bin, size), chosen(bin)) {
                (Some((kind, o)), _) => self.v3(kind, o, arr(ty), to, cur, high),
                (_, Some(c)) => self.choose(c, arr(ty), to, cur, high),
                _ => unreachable!("no such reduction"),
            }
            cur = to;
            bytes = half;
        }
        if gpr {
            self.put(Kind::VToGpr, word(|e| e.fmov(Width::W, O, V)), d, &[cur]);
        }
    }

    fn widened(&self, v: Value) -> Option<(bool, Value)> {
        match self.def(v) {
            Some(Inst::Cast(o @ (CastOp::Zext | CastOp::Sext), to, x))
                if !self.needed(v) && self.def_block(v) == self.cur && self.ty(x).scalar() != Type::B1 && self.ty(x).scalar_bytes() * 2 == to.scalar_bytes() && to.bytes() == 16 =>
            {
                Some((o == CastOp::Sext, x))
            }
            _ => None,
        }
    }
    fn long_product_with_one(&mut self, a: Value, b: Value) -> Option<(Code, Code, VReg, VReg)> {
        for (p, q) in [(a, b), (b, a)] {
            let Some((signed, x)) = self.widened(p) else { continue };
            let bits = self.ty(x).scalar_bits();
            let limit = (u64::MAX >> (64 - bits)) >> signed as u32;
            let factor = if let Some(c) = self.splat_bits(q) {
                let wide = 64 - 2 * bits;
                let c = if signed { (c as i64) << wide >> wide } else { (c << wide >> wide) as i64 };
                if c as u64 > limit && !(signed && c < 0 && !c as u64 <= limit) {
                    continue;
                }
                let lane = (c as u64).to_le_bytes();
                self.rodata(&lane[..bits as usize / 8].repeat(128 / bits as usize))
            } else if let Some((s, y)) = self.widened(q)
                && s == signed
                && let Some(Inst::Shuffle(whole, _, m)) = self.def(y)
                && let Some(Inst::Splat(..)) = self.def(whole)
                && self.ty(whole).bytes() == 16
                && self.f.consts[m].iter().all(|l| (*l as u32) < self.ty(whole).lanes())
            {
                self.reg(whole)
            } else {
                continue;
            };
            let (narrow, x) = match self.high_half(x) {
                Some(h) => (arr(self.ty(x)).full(), h),
                None => (arr(self.ty(x)), x),
            };
            let (long, sum) = if signed { (SMULL_V, SMLAL) } else { (UMULL_V, UMLAL) };
            let x = self.reg(x);
            return Some((word(|e| e.long3(long, narrow, V, V, V)), word(|e| e.long3(sum, narrow, V, V, V)), x, factor));
        }
        None
    }
    fn long_product(&mut self, a: Value, b: Value) -> Option<(Code, Code, VReg, VReg)> {
        if let Some(found) = self.long_product_with_one(a, b) {
            return Some(found);
        }
        if let Some(found) = self.product_of_lower_halves(a, b) {
            return Some(found);
        }
        let ((s, x), (t, y)) = (self.widened(a)?, self.widened(b)?);
        if s != t {
            return None;
        }
        let narrow = arr(self.ty(x));
        let (long, sum) = if s { (SMULL_V, SMLAL) } else { (UMULL_V, UMLAL) };
        let (narrow, x, y) = match (self.high_half(x), self.high_half(y)) {
            (Some(p), Some(q)) => (narrow.full(), p, q),
            _ => (narrow, x, y),
        };
        let (x, y) = (self.reg(x), self.reg(y));
        Some((word(|e| e.long3(long, narrow, V, V, V)), word(|e| e.long3(sum, narrow, V, V, V)), x, y))
    }
    fn lanes_in_pairs(&self, a: Value, b: Value) -> Option<(Vec2, Value)> {
        let half = self.ty(a).scalar_bits() / 2;
        let by_half = |k: Value| self.splat_bits(k).is_some_and(|k| k == half as u64);
        [(a, b), (b, a)].into_iter().find_map(|(low, high)| match (self.takes(low)?, self.takes(high)?) {
            (Inst::Bin(BinOp::And, x, m), Inst::Bin(BinOp::LShr, y, k)) if x == y && by_half(k) && self.splat_bits(m)? == u64::MAX >> (64 - half) => Some((UADDLP, x)),
            (Inst::Bin(BinOp::AShr, up, l), Inst::Bin(BinOp::AShr, y, k)) if by_half(k) && by_half(l) => match self.takes(up)? {
                Inst::Bin(BinOp::Shl, x, n) if x == y && by_half(n) => Some((SADDLP, x)),
                _ => None,
            },
            _ => None,
        })
    }
    fn distance(&self, a: Value, b: Value) -> Option<(Vec3, Value, Value)> {
        let (Some(Inst::Bin(most, x, y)), Some(Inst::Bin(least, p, q))) = (self.takes(a), self.takes(b)) else { return None };
        let o = match (most, least) {
            (BinOp::UMax, BinOp::UMin) => UABD,
            (BinOp::SMax, BinOp::SMin) => SABD,
            _ => return None,
        };
        (self.ty(a).scalar() != Type::B1 && ((x, y) == (p, q) || (x, y) == (q, p))).then_some((o, x, y))
    }
    fn lower_half(&self, v: Value) -> Option<(bool, Value)> {
        if let Some((false, x)) = self.widened(v) {
            return Some((true, x));
        }
        const LOWER: u64 = u32::MAX as u64;
        match self.def(v)? {
            Inst::Bin(BinOp::And, x, k) if self.splat_bits(k).is_some_and(|k| k == LOWER) => Some((false, if self.takes(v).is_some() { x } else { v })),
            Inst::Bin(BinOp::And, _, k) if self.splat_bits(k).is_some_and(|k| k < LOWER) => Some((false, v)),
            Inst::Bin(BinOp::LShr, _, k) if self.splat_bits(k).is_some_and(|k| (32..64).contains(&k)) => Some((false, v)),
            Inst::Cast(CastOp::Zext, _, _) => Some((false, v)),
            Inst::Vconst(..) | Inst::Splat(..) if self.splat_bits(v).is_some_and(|k| k <= LOWER) => Some((false, v)),
            _ => None,
        }
    }
    fn product_of_lower_halves(&mut self, a: Value, b: Value) -> Option<(Code, Code, VReg, VReg)> {
        if self.ty(a).bytes() != 16 || self.ty(a).scalar_bytes() != 8 || self.widened(a).is_some() && self.widened(b).is_some() {
            return None;
        }
        let sides = [self.lower_half(a)?, self.lower_half(b)?];
        let [x, y] = sides.map(|(narrow, v)| {
            let x = self.reg(v);
            if narrow {
                return x;
            }
            let t = self.vec(16);
            self.v2(Kind::VPack, XTN, Arr::S2, t, x);
            t
        });
        Some((word(|e| e.long3(UMULL_V, Arr::S2, V, V, V)), word(|e| e.long3(UMLAL, Arr::S2, V, V, V)), x, y))
    }
    fn part_of_table(&self, v: Value) -> Option<(Value, Value)> {
        let Inst::ShuffleBytes(table, at) = self.def(v)? else { return None };
        match self.def(at)? {
            Inst::Bin(BinOp::UAddSat, x, past) if self.splat_const(past).is_some_and(|c| c & 0xff == 0x70) => Some((table, x)),
            _ => None,
        }
    }
    fn parts_of_table(&self, v: Value, parts: &mut Vec<(Value, Value)>) -> bool {
        match self.def(v) {
            Some(Inst::Bin(BinOp::Or, a, b)) => self.single(v) && self.parts_of_table(a, parts) && self.parts_of_table(b, parts),
            _ => parts.len() < 2 * MOST_TABLES && self.part_of_table(v).is_some_and(|p| self.single(v) && (parts.push(p), true).1),
        }
    }
    fn long_table(&mut self, r: Value, a: Value, b: Value) -> bool {
        let mut parts = vec![];
        if !self.parts_of_table(a, &mut parts) || !self.parts_of_table(b, &mut parts) {
            return false;
        }
        let behind = |s: &Self, x: Value, start: Value| match s.def(x) {
            _ if x == start => Some(0),
            Some(Inst::Bin(BinOp::Add, y, c)) if y == start => s.splat_const(c).map(|c| (c as u8).wrapping_neg() as usize),
            _ => None,
        };
        let in_order = |s: &Self, start: Value| -> Option<Vec<(Value, Value)>> {
            let mut sorted = vec![None; parts.len()];
            for &(table, x) in &parts {
                let at = behind(s, x, start)?;
                let place = sorted.get_mut(at / 16).filter(|p| at % 16 == 0 && p.is_none())?;
                *place = Some((table, x));
            }
            sorted.into_iter().collect()
        };
        let Some(parts) = parts.iter().find_map(|p| in_order(self, p.1)) else { return false };
        let d = self.reg(r);
        let mut found = vec![];
        for (group, tables) in parts.chunks(MOST_TABLES).enumerate() {
            let x = self.reg(tables[0].1);
            let mut uses = vec![Opnd::reg(x)];
            for (k, (table, _)) in tables.iter().enumerate() {
                let mut t = self.reg(*table);
                if uses.iter().any(|u| u.v == t) {
                    let again = self.vec(16);
                    self.copy(again, t);
                    t = again;
                }
                uses.push(Opnd::fixed(t, R::v(TABLES[group] + k as u8)));
            }
            found.push((uses, if parts.len() > MOST_TABLES { self.vec(16) } else { d }));
        }
        for (uses, to) in &found {
            self.push(MInst::new(Op::LookUp, 16), &[Opnd::reg(*to)], uses);
        }
        if let [first, second] = &found[..] {
            self.v3(Kind::VLogic, ORR_V, ALL, d, first.1, second.1);
        }
        true
    }
    pub fn vec_bin(&mut self, r: Value, o: BinOp, a: Value, b: Value) {
        use BinOp::*;
        let ty = self.ty(a);
        if !ty.is_vector() {
            return self.scalar_bin(r, o, a, b);
        }
        let o = if ty.scalar() == Type::B1 { b1_op(o).unwrap_or_else(|| panic!("{o} on a b1 vector must be expanded")) } else { o };
        let (arr, size, bits) = (arr(ty), lane_log2(ty), ty.scalar_bytes() * 8);
        if o == Or && ty == Type::I8.vec(16) && self.long_table(r, a, b) {
            return;
        }
        let d = self.reg(r);
        if size < 3
            && let Some((x, y)) = self.lane_mean(o, a, b)
        {
            let (x, y) = (self.reg(x), self.reg(y));
            return self.put(Kind::VAdd, word(|e| e.v3(URHADD, arr, V, V, V)), d, &[x, y]);
        }
        if o == Sub
            && size < 3
            && let Some((o, x, y)) = self.distance(a, b)
        {
            let (x, y) = (self.reg(x), self.reg(y));
            return self.v3(Kind::VAbs, o, arr, d, x, y);
        }
        if matches!(o, Add | Sub) {
            let sides = if o == Add { [(a, b), (b, a)] } else { [(a, b), (a, b)] };
            for (p, q) in sides {
                let Some(Inst::Bin(Mul, x, y)) = self.takes(q) else { continue };
                if let Some((_, sum, x, y)) = self.long_product(x, y) {
                    let base = self.reg(p);
                    let sum = if o == Add { sum } else { Code(sum.0 ^ 0x2000) };
                    return self.change(Kind::VMadd, sum, d, base, &[x, y]);
                }
                if size < 3 {
                    let (base, x, y) = (self.reg(p), self.reg(x), self.reg(y));
                    return self.change(Kind::VMadd, word(|e| e.v3(if o == Add { MLA } else { MLS }, arr, V, V, V)), d, base, &[x, y]);
                }
            }
            if ty.bytes() == 16 {
                if let (Some((s, x)), Some((t, y))) = (self.widened(a).filter(|_| self.single(a)), self.widened(b).filter(|_| self.single(b)))
                    && s == t
                    && a != b
                {
                    let narrow = super::vector::arr(self.ty(x));
                    let (narrow, x, y) = match (self.high_half(x), self.high_half(y)) {
                        (Some(p), Some(q)) => (narrow.full(), p, q),
                        _ => (narrow, x, y),
                    };
                    let long = match (o, s) {
                        (Add, true) => SADDL,
                        (Add, false) => UADDL,
                        (_, true) => SSUBL,
                        _ => USUBL,
                    };
                    let (x, y) = (self.reg(x), self.reg(y));
                    return self.put(Kind::VAdd, word(|e| e.long3(long, narrow, V, V, V)), d, &[x, y]);
                }
                let sides = if o == Add { [(a, b), (b, a)] } else { [(a, b), (a, b)] };
                for (p, q) in sides {
                    if let Some((signed, x)) = self.widened(q).filter(|_| self.single(q)) {
                        let narrow = super::vector::arr(self.ty(x));
                        let (narrow, x) = match self.high_half(x) {
                            Some(h) => (narrow.full(), h),
                            None => (narrow, x),
                        };
                        let long = match (o, signed) {
                            (Add, true) => SADDW,
                            (Add, false) => UADDW,
                            (_, true) => SSUBW,
                            _ => USUBW,
                        };
                        let (p, x) = (self.reg(p), self.reg(x));
                        return self.put(Kind::VAdd, word(|e| e.long3(long, narrow, V, V, V)), d, &[p, x]);
                    }
                }
            }
        }
        if o == Add
            && size > 0
            && let Some((o, x)) = self.lanes_in_pairs(a, b)
        {
            let x = self.reg(x);
            return self.v2(Kind::VSad, o, Arr::new(size - 1, arr.q() != 0), d, x);
        }
        if o == Add {
            for (p, q) in [(a, b), (b, a)] {
                if let Some(Inst::Un(UnOp::Popcnt, x)) = self.takes(q)
                    && size > 0
                {
                    let (base, x) = (self.reg(p), self.reg(x));
                    if size == 2 && self.cx.cpu.features.has(Feature::DotProd) {
                        return self.add_bits_in_fours(d, base, x, arr.q() != 0);
                    }
                    let pairs = self.bits_in_pairs(x, ty, size - 1);
                    return self.change(Kind::VSad, word(|e| e.v2(UADALP, Arr::new(size - 1, arr.q() != 0), V, V)), d, base, &[pairs]);
                }
                if let Some(Inst::Bin(s @ (LShr | AShr), x, k)) = self.takes(q)
                    && let Some(k) = self.splat_bits(k).map(|k| k as u32 & (bits - 1)).filter(|k| *k > 0)
                {
                    let (base, x) = (self.reg(p), self.reg(x));
                    return self.change(Kind::VMadd, word(|e| e.v_shr(if s == LShr { USRA } else { SSRA }, arr, V, V, k)), d, base, &[x]);
                }
            }
        }
        if o == Xor && ty.bytes() == 16 && ty.scalar() != Type::B1 && self.cx.cpu.features.has(Feature::Sha3) {
            for (p, q) in [(a, b), (b, a)] {
                let (code, x, y) = match self.takes(q) {
                    Some(Inst::Bin(Xor, x, y)) => (EOR3, x, y),
                    Some(Inst::Bin(AndNot, x, y)) => (BCAX, x, y),
                    _ => continue,
                };
                let (p, x, y) = (self.reg(p), self.reg(x), self.reg(y));
                return self.put(Kind::VTernary, word(|e| e.logic4(code, V, V, V, V)), d, &[p, x, y]);
            }
        }
        if o == Mul
            && let Some((long, _, x, y)) = self.long_product(a, b)
        {
            return self.put(Kind::VMulWide, long, d, &[x, y]);
        }
        if let Some(c) = self.splat_bits(b).filter(|_| matches!(o, Shl | LShr | AShr | Rotl | Rotr)) {
            let c = c as u32 & (bits - 1);
            if o == Shl
                && c < bits / 2
                && self.single(a)
                && let Some((signed, y)) = self.widened(a)
            {
                let (narrow, y) = self.high_half(y).map_or((Arr::new(size - 1, false), y), |h| (Arr::new(size - 1, true), h));
                let y = self.reg(y);
                return self.put(Kind::VExtend, word(|e| e.v_shl(if signed { SSHLL } else { USHLL }, narrow, V, V, c)), d, &[y]);
            }
            let x = self.reg(a);
            let left = match o {
                Rotl => c,
                Rotr => bits - c & (bits - 1),
                _ if c == 0 => return self.copy(d, x),
                Shl => return self.put(Kind::VShiftImm, word(|e| e.v_shl(SHL, arr, V, V, c)), d, &[x]),
                LShr => return self.put(Kind::VShiftImm, word(|e| e.v_shr(USHR, arr, V, V, c)), d, &[x]),
                _ => return self.put(Kind::VShiftImm, word(|e| e.v_shr(SSHR, arr, V, V, c)), d, &[x]),
            };
            if left == 0 {
                return self.copy(d, x);
            }
            let swap = match (bits / 2 == left, size) {
                (true, 1) => Some(REV16_V),
                (true, 2) => Some(REV32_V),
                (true, 3) => Some(REV64),
                _ => None,
            };
            if let Some(o) = swap {
                return self.v2(Kind::VShuffle, o, Arr::new(size - 1, arr.q() != 0), d, x);
            }
            let t = self.vec_like(ty);
            self.put(Kind::VShiftImm, word(|e| e.v_shl(SHL, arr, V, V, left)), t, &[x]);
            return self.change(Kind::VShiftImm, word(|e| e.v_shr(SRI, arr, V, V, bits - left)), d, t, &[x]);
        }
        if o == And {
            for (p, q) in [(a, b), (b, a)] {
                let n = match self.takes(q) {
                    Some(Inst::Un(UnOp::Not, x)) => Some(x),
                    Some(Inst::Bin(Xor, x, k)) if self.splat_bits(k).is_some_and(|c| c << (64 - bits) == u64::MAX << (64 - bits)) => Some(x),
                    _ => None,
                };
                if let Some(n) = n.filter(|_| ty.scalar() != Type::B1) {
                    let (x, y) = (self.reg(p), self.reg(n));
                    return self.v3(Kind::VLogic, BIC_V, arr, d, x, y);
                }
            }
        }
        if o == FMul && (self.quotient_of_ints(d, ty, a, b) || self.quotient_of_ints(d, ty, b, a) || self.multiplied_by_lane(d, ty, a, b)) {
            return;
        }
        let (x, y) = (self.reg(a), self.reg(b));
        if let Some((kind, o)) = same(o, size) {
            let arr = if o.1 == Lanes::Bits { bytes_of(arr) } else { arr };
            return self.v3(kind, o, arr, d, x, y);
        }
        if let Some(c) = chosen(o) {
            return self.choose(c, arr, d, x, y);
        }
        match o {
            FCopysign => self.copysign(ty, d, x, y),
            Shl | LShr | AShr => {
                let m = self.every_byte(bits as u8 - 1, ty.bytes());
                let mut n = self.vec_like(ty);
                self.v3(Kind::VLogic, AND_V, ALL, n, y, m);
                if o != Shl {
                    let t = self.vec_like(ty);
                    self.v2(Kind::VAdd, NEG, ALL, t, n);
                    n = t;
                }
                self.v3(Kind::VShiftVar, if o == AShr { SSHL } else { USHL }, arr, d, x, n);
            }
            Rotl | Rotr => {
                let mut by = y;
                if o == Rotr {
                    by = self.vec_like(ty);
                    self.v2(Kind::VAdd, NEG, ALL, by, y);
                }
                let m = self.every_byte(bits as u8 - 1, ty.bytes());
                let whole = self.every_byte(bits as u8, ty.bytes());
                let (l, r) = (self.vec_like(ty), self.vec_like(ty));
                let (hi, lo) = (self.vec_like(ty), self.vec_like(ty));
                self.v3(Kind::VLogic, AND_V, ALL, l, by, m);
                self.v3(Kind::VAdd, SUB_V, ALL, r, l, whole);
                self.v3(Kind::VShiftVar, USHL, arr, hi, x, l);
                self.v3(Kind::VShiftVar, USHL, arr, lo, x, r);
                self.v3(Kind::VLogic, ORR_V, ALL, d, hi, lo);
            }
            SMulHi | UMulHi if bits < 64 => {
                let long = if o == SMulHi { SMULL_V } else { UMULL_V };
                let (p, q) = (self.vec(16), self.vec(16));
                self.put(Kind::VMulWide, word(|e| e.long3(long, Arr::new(size, false), V, V, V)), p, &[x, y]);
                if arr.q() != 0 {
                    self.put(Kind::VMulWide, word(|e| e.long3(long, arr, V, V, V)), q, &[x, y]);
                    return self.put(Kind::VPack, word(|e| e.permute(UZP2, arr, V, V, V)), d, &[p, q]);
                }
                self.put(Kind::VPack, word(|e| e.permute(UZP2, arr.full(), V, V, V)), d, &[p, p]);
            }
            Mul => {
                let t: [VReg; 6] = std::array::from_fn(|_| self.vec(16));
                self.v2(Kind::VShuffle, REV64, Arr::S4, t[0], y);
                self.v3(Kind::VMul32, MUL_V, Arr::S4, t[1], t[0], x);
                self.v2(Kind::VSad, UADDLP, Arr::S4, t[2], t[1]);
                self.v2(Kind::VPack, XTN, Arr::S2, t[3], x);
                self.v2(Kind::VPack, XTN, Arr::S2, t[4], y);
                self.put(Kind::VShiftImm, word(|e| e.v_shl(SHL, Arr::D2, V, V, 32)), t[5], &[t[2]]);
                self.change(Kind::VMadd, word(|e| e.long3(UMLAL, Arr::S2, V, V, V)), d, t[5], &[t[3], t[4]]);
            }
            _ => unreachable!("{o} on lanes of {bits} bits must be expanded"),
        }
    }

    pub fn vec_un(&mut self, r: Value, o: UnOp, a: Value) {
        use UnOp::*;
        let ty = self.ty(a);
        if o == MoveMask {
            return self.move_mask(r, a);
        }
        if !ty.is_vector() {
            return self.scalar_un(r, o, a);
        }
        let arr = arr(ty);
        let bytes = bytes_of(arr);
        let size = lane_log2(ty);
        let d = self.reg(r);
        let x = self.reg(a);
        if ty.scalar() == Type::B1 {
            if !matches!(o, Not | Clz | Ctz) {
                return self.copy(d, x);
            }
            let one = self.every_byte(1, ty.bytes());
            return self.v3(Kind::VLogic, EOR_V, ALL, d, x, one);
        }
        let turn = [None, Some(REV16_V), Some(REV32_V), Some(REV64)][size as usize];
        let simple = match o {
            Neg => Some((Kind::VAdd, NEG, arr)),
            Not => Some((Kind::VLogic, NOT, bytes)),
            Abs => Some((Kind::VAbs, ABS, arr)),
            FNeg => Some((Kind::FLogic, FNEG, arr)),
            FAbs => Some((Kind::FLogic, FABS, arr)),
            FSqrt => Some((if size == 3 { Kind::FSqrt64 } else { Kind::FSqrt32 }, FSQRT, arr)),
            FFloor => Some((Kind::FRound, FRINTM, arr)),
            FCeil => Some((Kind::FRound, FRINTP, arr)),
            FTrunc => Some((Kind::FRound, FRINTZ, arr)),
            FRound => Some((Kind::FRound, FRINTN, arr)),
            Clz if size < 3 => Some((Kind::VLzcnt, CLZ_V, arr)),
            Bswap => match turn {
                Some(o) => Some((Kind::VShuffle, o, bytes)),
                None => return self.copy(d, x),
            },
            _ => None,
        };
        if let Some((kind, o, arr)) = simple {
            return self.v2(kind, o, arr, d, x);
        }
        match o {
            Bitrev | Ctz => {
                let mut from = x;
                if let Some(o) = turn {
                    from = self.vec_like(ty);
                    self.v2(Kind::VShuffle, o, bytes, from, x);
                }
                let to = if o == Ctz { self.vec_like(ty) } else { d };
                self.v2(Kind::VShuffle, RBIT_V, bytes, to, from);
                if o == Ctz {
                    self.v2(Kind::VLzcnt, CLZ_V, arr, d, to);
                }
            }
            Popcnt => {
                if size == 0 {
                    return self.v2(Kind::VPopcntB, CNT, bytes, d, x);
                }
                let pairs = self.bits_in_pairs(x, ty, size - 1);
                self.v2(Kind::VSad, UADDLP, Arr::new(size - 1, arr.q() != 0), d, pairs);
            }
            _ => unreachable!("{o} on lanes of {} bytes must be expanded", ty.scalar_bytes()),
        }
    }
    fn add_bits_in_fours(&mut self, d: VReg, base: VReg, x: VReg, full: bool) {
        let bytes = if full { 16 } else { 8 };
        let (n, one) = (self.vec(bytes as u8), self.every_byte(1, bytes));
        self.v2(Kind::VPopcntB, CNT, Arr::new(0, full), n, x);
        self.change(Kind::VMadd, word(|e| e.v3(UDOT, Arr::new(0, full), V, V, V)), d, base, &[n, one]);
    }
    fn bits_in_pairs(&mut self, x: VReg, ty: Type, size: u32) -> VReg {
        let full = ty.bytes() == 16;
        let mut n = self.vec_like(ty);
        if size == 2 && self.cx.cpu.features.has(Feature::DotProd) {
            let none = self.every_byte(0, ty.bytes());
            self.add_bits_in_fours(n, none, x, full);
            return n;
        }
        self.v2(Kind::VPopcntB, CNT, Arr::new(0, full), n, x);
        for k in 0..size {
            let to = self.vec_like(ty);
            self.v2(Kind::VSad, UADDLP, Arr::new(k, full), to, n);
            n = to;
        }
        n
    }
    pub fn digest(&mut self, r: Value, o: DigestOp, a: Value, b: Value) {
        let (d, x, y) = (self.reg(r), self.reg(a), self.reg(b));
        let (first, then) = match o {
            DigestOp::Crc32c => return self.put(Kind::Mul, word(|e| e.wide3(CRC32CX, O, O, O)), d, &[x, y]),
            DigestOp::ClmulLow => return self.put(Kind::VMul16, word(|e| e.long3(PMULL, Arr::D1, V, V, V)), d, &[x, y]),
            DigestOp::ClmulHigh => return self.put(Kind::VMul16, word(|e| e.long3(PMULL, Arr::D2, V, V, V)), d, &[x, y]),
            DigestOp::ShaMsg1 => (SHA256SU0, None),
            DigestOp::Sha512Msg1 => (SHA512SU0, None),
            DigestOp::AesKeyed => (AESE, Some(AESMC)),
            DigestOp::AesKeyedLast => (AESE, None),
            DigestOp::AesUnkeyed => (AESD, Some(AESIMC)),
            DigestOp::AesUnkeyedLast => (AESD, None),
            _ => panic!("{o} has no instruction on this processor"),
        };
        let second = then.map_or(0, |c| word(|e| e.crypto2(c, V, V)).0 as i32);
        let either = if matches!(o, DigestOp::ShaMsg1 | DigestOp::Sha512Msg1) { 1 } else { 3 };
        let i = MInst { disp: CHANGED, imm: second, ..plain(Kind::VMul16, word(|e| e.crypto2(first, V, V))) };
        self.push(i, &[Opnd::tied(d, either)], &[Opnd::reg(x), Opnd::reg(y)]);
    }
    pub fn sha(&mut self, r: Value, o: ShaOp, a: Value, b: Value, c: Value) {
        let code = match o {
            ShaOp::Hash => SHA256H,
            ShaOp::HashSecond => SHA256H2,
            ShaOp::Schedule => SHA256SU1,
            ShaOp::Hash512 => SHA512H,
            ShaOp::HashSecond512 => SHA512H2,
            ShaOp::Schedule512 => SHA512SU1,
            ShaOp::Rounds => panic!("{o} has no instruction on this processor"),
        };
        let (d, x, y, z) = (self.reg(r), self.reg(a), self.reg(b), self.reg(c));
        self.change(Kind::VMul16, word(|e| e.crypto3(code, V, V, V)), d, x, &[y, z]);
    }
    pub fn joined_masks(&mut self, d: VReg, a: Value, b: Value, bits: u32) -> bool {
        let mut parts = vec![];
        let free = |v: Value| self.takes(v).is_some();
        let found = leaves(self.f, a, 4, &free, &mut parts).and_then(|_| leaves(self.f, b, 4, &free, &mut parts));
        parts.sort_by_key(|p| p.1);
        let Some(&(first, 0)) = parts.first().filter(|_| found.is_some()) else { return false };
        let lanes = self.ty(first).lanes();
        let all = lanes * parts.len() as u32;
        let alike = |(k, p): (usize, &(Value, u32))| p.1 == lanes * k as u32 && self.ty(p.0).lanes() == lanes && self.ty(p.0).bytes() == 16;
        if !matches!(all, 16 | 32 | 64) || !parts.iter().enumerate().all(alike) {
            return false;
        }
        let weights = self.rodata(&[1, 2, 4, 8, 16, 32, 64, 128].repeat(2));
        let mut whole: Vec<VReg> = parts.iter().map(|p| self.whole_lanes(p.0)).collect();
        for size in (0..(16 / lanes).ilog2()).rev() {
            whole = whole.chunks(2).map(|p| (p[0], p[1])).collect::<Vec<_>>().into_iter().map(|(x, y)| {
                let t = self.vec(16);
                self.put(Kind::VPack, word(|e| e.permute(UZP1, Arr::new(size, true), V, V, V)), t, &[x, y]);
                t
            }).collect();
        }
        let mut sums = vec![];
        for m in whole {
            let w = self.vec(16);
            self.v3(Kind::VLogic, AND_V, ALL, w, m, weights);
            sums.push(w);
        }
        for _ in 0..3 {
            let last = *sums.last().unwrap();
            sums = sums.chunks(2).map(|p| (p[0], *p.get(1).unwrap_or(&last))).collect::<Vec<_>>().into_iter().map(|(x, y)| {
                let t = self.vec(16);
                self.v3(Kind::VAdd, ADDP, Arr::B16, t, x, y);
                t
            }).collect();
        }
        if all == 16 {
            self.put(Kind::VExtractLane, word(|e| e.umov(1, O, V, 0)), d, &[sums[0]]);
            return true;
        }
        let w = if all == 64 && bits == 64 { Width::X } else { Width::W };
        self.put(Kind::VToGpr, word(|e| e.fmov(w, O, V)), d, &[sums[0]]);
        true
    }
    fn whole_lanes(&mut self, a: Value) -> VReg {
        let ty = self.ty(a);
        let x = self.reg(a);
        if self.f.holds_whole_lanes(a, 4) {
            return x;
        }
        let m = self.vec(16);
        if ty.scalar() == Type::B1 { self.v2(Kind::VAdd, NEG, arr(ty), m, x) } else { self.put(Kind::VShiftImm, word(|e| e.v_shr(SSHR, arr(ty), V, V, ty.scalar_bits())), m, &[x]) }
        m
    }
    pub fn count_of_mask(&mut self, d: VReg, a: Value) {
        let ty = self.ty(a);
        let (form, bits) = (arr(ty), 8 * ty.scalar_bytes());
        let mut ones = self.reg(a);
        if ty.scalar() != Type::B1 {
            let t = self.vec(16);
            self.put(Kind::VShiftImm, word(|e| e.v_shr(USHR, form, V, V, bits - 1)), t, &[ones]);
            ones = t;
        }
        let t = self.vec(16);
        if ty.lanes() == 2 {
            self.v3(Kind::VAdd, ADDP, form, t, ones, ones);
        } else {
            self.put(Kind::VSad, word(|e| e.across(ADDV, form, V, V)), t, &[ones]);
        }
        self.put(Kind::VToGpr, word(|e| e.fmov(Width::W, O, V)), d, &[t]);
    }
    fn move_mask(&mut self, r: Value, a: Value) {
        let ty = self.ty(a);
        let form = arr(ty);
        let size = ty.scalar_bytes() as usize;
        let d = self.reg(r);
        let (m, w) = (self.whole_lanes(a), self.vec(16));
        let mut weights = vec![0u8; ty.bytes().max(8) as usize];
        for lane in 0..ty.lanes() as usize {
            weights[lane * size] = 1 << (lane & 7);
        }
        let weights = self.rodata(&weights);
        self.v3(Kind::VLogic, AND_V, ALL, w, m, weights);
        let mut sums = w;
        let mut arr = form;
        if ty.lanes() == 16 {
            let (h, z) = (self.vec(16), self.vec(16));
            self.put(Kind::VAlign, word(|e| e.ext(true, V, V, V, 8)), h, &[w, w]);
            self.put(Kind::VUnpack, word(|e| e.permute(ZIP1, Arr::B16, V, V, V)), z, &[w, h]);
            sums = z;
            arr = Arr::H8;
        }
        let t = self.vec(16);
        if arr.size() == 3 || arr == Arr::S2 {
            self.v3(Kind::VAdd, ADDP, arr, t, sums, sums);
        } else {
            self.put(Kind::VSad, word(|e| e.across(ADDV, arr, V, V)), t, &[sums]);
        }
        self.put(Kind::VToGpr, word(|e| e.fmov(Width::W, O, V)), d, &[t]);
    }

    pub fn vec_cast(&mut self, r: Value, o: CastOp, to: Type, a: Value) {
        use CastOp::*;
        let from = self.ty(a);
        if o == Bitcast {
            if from.is_gpr() || to.is_gpr() {
                return self.float_cast(r, o, from, to, a);
            }
            let (d, x) = (self.reg(r), self.reg(a));
            return self.copy(d, x);
        }
        let d = self.reg(r);
        self.lanes_cast(d, o, to, a, 0);
    }
    fn quotient_of_ints(&mut self, d: VReg, ty: Type, a: Value, b: Value) -> bool {
        let Some(Inst::Cast(o @ (CastOp::SiToFp | CastOp::UiToFp), _, x)) = self.takes(a) else { return false };
        let Some(factor) = self.splat_bits(b) else { return false };
        let (mantissa, one) = if ty.scalar() == Type::F64 { (52, 1023) } else { (23, 127) };
        let bits = ty.scalar_bits();
        let factor = factor & u64::MAX >> (64 - bits);
        let by = one - (factor >> mantissa) as i64;
        let from = self.ty(x);
        if factor << (64 - mantissa) != 0 || !(1..=bits as i64).contains(&by) || from.scalar() == Type::B1 || lane_log2(from) > lane_log2(ty) {
            return false;
        }
        self.lanes_cast(d, o, ty, x, by as u32);
        true
    }
    fn lanes_cast(&mut self, d: VReg, o: CastOp, to: Type, a: Value, by: u32) {
        use CastOp::*;
        let from = self.ty(a);
        let (s, t) = (lane_log2(from), lane_log2(to));
        let truth = from.scalar() == Type::B1;
        let full = to.bytes() == 16;
        match o {
            Zext | Sext | SiToFp | UiToFp => {
                let signed = matches!(o, Sext | SiToFp);
                let mut cur = VReg::NONE;
                let mut start = s;
                let last = t.max(s);
                let floats = to.is_float();
                if s == 3 && t == 2 {
                    return self.lanes_to_float(d, signed, a);
                }
                if (s, t) == (1, 2)
                    && !signed
                    && let Some((v, first)) = self.quarter(a)
                {
                    let places: [u8; 16] = std::array::from_fn(|k| if k % 4 == 0 { first + k as u8 / 4 } else { 0xff });
                    let (x, y) = (self.reg(v), self.rodata(&places));
                    cur = if floats { self.vec(16) } else { d };
                    self.put(Kind::VShufB, word(|e| e.tbl(true, false, V, V, 1, V)), cur, &[x, y]);
                    start = last;
                } else if s < t
                    && !truth
                    && let Some(h) = self.high_half(a)
                {
                    let x = self.reg(h);
                    cur = if s + 1 == t && !floats { d } else { self.vec(16) };
                    self.put(Kind::VExtend, word(|e| e.v_shl(if signed { SSHLL } else { USHLL }, Arr::new(s, true), V, V, 0)), cur, &[x]);
                    start = s + 1;
                }
                if cur == VReg::NONE {
                    cur = self.reg(a);
                    if truth && signed {
                        let n = if s == t && !floats { d } else { self.vec(16) };
                        self.v2(Kind::VAdd, NEG, ALL, n, cur);
                        cur = n;
                    }
                }
                for k in start..last {
                    let to = if k + 1 == last && !floats { d } else { self.vec(16) };
                    self.put(Kind::VExtend, word(|e| e.v_shl(if signed { SSHLL } else { USHLL }, Arr::new(k, false), V, V, 0)), to, &[cur]);
                    cur = to;
                }
                if by > 0 {
                    self.put(Kind::FConvert, word(|e| e.v_shr(if signed { SCVTF_FIX } else { UCVTF_FIX }, Arr::new(t, full), V, V, by)), d, &[cur]);
                } else if floats {
                    self.v2(Kind::FConvert, if signed { SCVTF } else { UCVTF }, Arr::new(t, full), d, cur);
                } else if cur != d {
                    self.copy(d, cur);
                }
            }
            Trunc => {
                let ones = to.scalar() == Type::B1;
                if s == t + 1
                    && !ones
                    && let Some((o, x, k)) = self.shifted_down(a, t)
                {
                    let x = self.reg(x);
                    return self.put(Kind::VShiftImm, word(|e| e.v_shr(o, Arr::new(t, false), V, V, k)), d, &[x]);
                }
                let mut cur = self.reg(a);
                for k in (t..s).rev() {
                    let to = if k == t && !ones { d } else { self.vec(16) };
                    self.v2(Kind::VPack, XTN, Arr::new(k, false), to, cur);
                    cur = to;
                }
                if ones {
                    let one = self.every_byte(1, 16);
                    self.v3(Kind::VLogic, AND_V, ALL, d, cur, one);
                } else if cur != d {
                    self.copy(d, cur);
                }
            }
            FpExt if let Some(h) = self.high_half(a) => {
                let x = self.reg(h);
                self.v2(Kind::FConvertWiden, FCVTL, Arr::S4, d, x);
            }
            FpExt => {
                let x = self.reg(a);
                self.v2(Kind::FConvertWiden, FCVTL, Arr::S2, d, x);
            }
            FpTrunc => {
                let x = self.reg(a);
                self.v2(Kind::FConvertNarrow, FCVTN, Arr::S2, d, x);
            }
            FpToSi | FpToUi => {
                let signed = o == FpToSi;
                let mut cur = self.reg(a);
                if to.scalar() == Type::B1 {
                    let one = if signed { -1.0f64 } else { 1.0 };
                    let lane = if s == 3 { one.to_bits().to_le_bytes().to_vec() } else { (one as f32).to_bits().to_le_bytes().to_vec() };
                    let one = self.rodata(&lane.iter().copied().cycle().take(16).collect::<Vec<u8>>());
                    let (p, q) = if signed { (one, cur) } else { (cur, one) };
                    let m = self.vec(16);
                    self.v3(Kind::FCmp, FCMGE, arr(from), m, p, q);
                    cur = m;
                    for k in (0..s).rev() {
                        let n = self.vec(16);
                        self.v2(Kind::VPack, XTN, Arr::new(k, false), n, cur);
                        cur = n;
                    }
                    let ones = self.every_byte(1, 16);
                    return self.v3(Kind::VLogic, AND_V, ALL, d, cur, ones);
                }
                let mut size = s;
                if t > s {
                    let w = self.vec(16);
                    self.v2(Kind::FConvertWiden, FCVTL, Arr::S2, w, cur);
                    cur = w;
                    size = 3;
                }
                let form = Arr::new(size, from.bytes().max(to.bytes()) == 16);
                let n = if size == t { d } else { self.vec(16) };
                self.v2(Kind::FConvert, if signed { FCVTZS } else { FCVTZU }, form, n, cur);
                cur = n;
                for k in (t..size).rev() {
                    let n = if k == t { d } else { self.vec(16) };
                    self.v2(Kind::VPack, if signed { SQXTN } else { UQXTN }, Arr::new(k, false), n, cur);
                    cur = n;
                }
            }
            _ => unreachable!(),
        }
    }
    fn lanes_to_float(&mut self, d: VReg, signed: bool, a: Value) {
        let x = self.reg(a);
        let parts: [VReg; 2] = std::array::from_fn(|k| {
            let (g, v) = (self.gpr(), self.vec(16));
            if k == 0 { self.put(Kind::VToGpr, word(|e| e.fmov(Width::X, O, V)), g, &[x]) } else { self.put(Kind::VExtractLane, word(|e| e.umov(3, O, V, 1)), g, &[x]) }
            self.put(Kind::IntToFloat, word(|e| e.from_int(if signed { SCVTF_G } else { UCVTF_G }, Width::X, false, V, O)), v, &[g]);
            v
        });
        self.put(Kind::VUnpack, word(|e| e.permute(ZIP1, Arr::S2, V, V, V)), d, &parts);
    }
}

pub fn turned(wanted: &[(u32, u32)], have: u32) -> Option<(Turn, Arr, u32, u32)> {
    let n = wanted.len() as u32;
    let fits = |t: Turn, arr: Arr, x: u32, y: u32| {
        wanted.iter().enumerate().all(|(k, w)| {
            let (operand, byte) = t.byte(arr, k as u32);
            byte < have && *w == (if operand == 0 { x } else { y }, byte)
        })
    };
    const PAIRS: [(u32, u32); 4] = [(0, 1), (1, 0), (0, 0), (1, 1)];
    for full in [n == 16, true] {
        for side in 0..2 {
            for size in (0..4).rev() {
                let arr = Arr::new(size, full);
                if size < 3 || full {
                    let lane = wanted[0].1 >> size;
                    if wanted[0].0 == side && fits(Turn::Dup(lane), arr, side, side) {
                        return Some((Turn::Dup(lane), arr, side, side));
                    }
                }
                for (o, container) in [(REV64, 8), (REV32_V, 4), (REV16_V, 2)] {
                    if 1 << size < container && fits(Turn::Rev(o, container), arr, side, side) {
                        return Some((Turn::Rev(o, container), arr, side, side));
                    }
                }
            }
        }
        for (x, y) in PAIRS {
            for size in (0..if full { 4 } else { 3 }).rev() {
                let arr = Arr::new(size, full);
                for o in [ZIP1, ZIP2, UZP1, UZP2, TRN1, TRN2] {
                    if fits(Turn::Permute(o), arr, x, y) {
                        return Some((Turn::Permute(o), arr, x, y));
                    }
                }
            }
            for first in 1..if full { 16 } else { 8 } {
                let arr = Arr::new(0, full);
                if fits(Turn::Ext(first), arr, x, y) {
                    return Some((Turn::Ext(first), arr, x, y));
                }
            }
        }
    }
    None
}
