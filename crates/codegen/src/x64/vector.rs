use crate::expand::{b1_op, splat_bits};
use crate::isel::*;
use crate::mir::*;
use super::{MInst, Op, X64};
use crate::x64::timing::feature;
use crate::x64::wide::has_masks;
use dream_cpu::Feature;
use dream_ir::*;
use dream_x64::asm::{Alu, Cond, L, VShift, Vop, vop};

pub fn lane_op(ops: [Vop; 4], sb: u32) -> Vop {
    ops[sb.trailing_zeros() as usize]
}
pub const VADD: [Vop; 4] = [vop::VPADDB, vop::VPADDW, vop::VPADDD, vop::VPADDQ];
pub const VSUB: [Vop; 4] = [vop::VPSUBB, vop::VPSUBW, vop::VPSUBD, vop::VPSUBQ];
const REVERSED_BITS: u64 = 0x8040_2010_0804_0201;
const TURNS: [(i64, i64); 3] = [(7, 0x00aa_00aa_00aa_00aa), (14, 0x0000_cccc_0000_cccc), (28, 0xf0f0_f0f0)];
pub const VCMPEQ: [Vop; 4] = [vop::VPCMPEQB, vop::VPCMPEQW, vop::VPCMPEQD, vop::VPCMPEQQ];
pub const VCMPGT: [Vop; 4] = [vop::VPCMPGTB, vop::VPCMPGTW, vop::VPCMPGTD, vop::VPCMPGTQ];
pub const VBROADCAST: [Vop; 4] = [vop::VPBROADCASTB, vop::VPBROADCASTW, vop::VPBROADCASTD, vop::VPBROADCASTQ];

fn float_op(o: BinOp, ty: Type) -> Vop {
    let k = (ty.scalar() == Type::F64) as usize + 2 * !ty.is_vector() as usize;
    match o {
        BinOp::FAdd => [vop::VADDPS, vop::VADDPD, vop::VADDSS, vop::VADDSD][k],
        BinOp::FSub => [vop::VSUBPS, vop::VSUBPD, vop::VSUBSS, vop::VSUBSD][k],
        BinOp::FMul => [vop::VMULPS, vop::VMULPD, vop::VMULSS, vop::VMULSD][k],
        BinOp::FDiv => [vop::VDIVPS, vop::VDIVPD, vop::VDIVSS, vop::VDIVSD][k],
        BinOp::FMin => [vop::VMINPS, vop::VMINPD, vop::VMINSS, vop::VMINSD][k],
        BinOp::FMax => [vop::VMAXPS, vop::VMAXPD, vop::VMAXSS, vop::VMAXSD][k],
        _ => unreachable!(),
    }
}
fn shift_op(o: BinOp, sb: u32) -> Option<Vop> {
    Some(match (o, sb) {
        (BinOp::Shl, 2) => vop::VPSLLVW,
        (BinOp::Shl, 4) => vop::VPSLLVD,
        (BinOp::Shl, 8) => vop::VPSLLVQ,
        (BinOp::LShr, 2) => vop::VPSRLVW,
        (BinOp::LShr, 4) => vop::VPSRLVD,
        (BinOp::LShr, 8) => vop::VPSRLVQ,
        (BinOp::AShr, 2) => vop::VPSRAVW,
        (BinOp::AShr, 4) => vop::VPSRAVD,
        (BinOp::AShr, 8) => vop::VPSRAVQ,
        _ => return None,
    })
}
fn int_op(o: BinOp, sb: u32) -> Option<Vop> {
    use BinOp::*;
    let z = Vop(0);
    let t = match o {
        Add => VADD,
        Sub => VSUB,
        Mul => [z, vop::VPMULLW, vop::VPMULLD, z],
        And => [vop::VPAND; 4],
        Or => [vop::VPOR; 4],
        Xor => [vop::VPXOR; 4],
        SMin => [vop::VPMINSB, vop::VPMINSW, vop::VPMINSD, z],
        SMax => [vop::VPMAXSB, vop::VPMAXSW, vop::VPMAXSD, z],
        UMin => [vop::VPMINUB, vop::VPMINUW, vop::VPMINUD, z],
        UMax => [vop::VPMAXUB, vop::VPMAXUW, vop::VPMAXUD, z],
        SAddSat => [vop::VPADDSB, vop::VPADDSW, z, z],
        SSubSat => [vop::VPSUBSB, vop::VPSUBSW, z, z],
        UAddSat => [vop::VPADDUSB, vop::VPADDUSW, z, z],
        USubSat => [vop::VPSUBUSB, vop::VPSUBUSW, z, z],
        SMulHi => [z, vop::VPMULHW, z, z],
        UMulHi => [z, vop::VPMULHUW, z, z],
        _ => [z; 4],
    };
    let v = lane_op(t, sb);
    if v == z { None } else { Some(v) }
}

fn logic(o: BinOp, a: u8, b: u8) -> Option<u8> {
    Some(match o {
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        BinOp::AndNot => a & !b,
        _ => return None,
    })
}

pub fn converts_directly(f: &Function, x: Value, to: Type, signed: bool) -> bool {
    let (known, bits) = (floats::span(f, x), to.scalar_bits());
    if signed { known.holds(true, bits) || bits >= 32 && known.below(bits) } else { known.holds(false, bits.min(63)) }
}

impl Isel<'_, X64> {
    pub fn has(&self, v: Vop) -> bool {
        let have = self.cx.cpu.features;
        have.has(Feature::Avx512vl) && feature(v).is_some_and(|f| have.has(f))
    }
    fn ternary(&mut self, r: Value, o: BinOp, a: Value, b: Value) -> bool {
        const FIRST: u8 = 0xf0;
        const SECOND: u8 = 0xcc;
        const THIRD: u8 = 0xaa;
        let ty = self.ty(a);
        if !self.has(vop::VPTERNLOGD) || ty.scalar() == Type::B1 || logic(o, 0, 0).is_none() {
            return false;
        }
        let inner = |s: &Self, v: Value| match s.def(v) {
            Some(Inst::Bin(i, x, y)) if s.single(v) && !s.needed(v) && s.def_block(v) == s.cur => logic(i, FIRST, SECOND).map(|t| (t, x, y)),
            _ => None,
        };
        let (table, x, y, z) = if let Some((t, x, y)) = inner(self, a) {
            (logic(o, t, THIRD), x, y, b)
        } else if let Some((t, x, y)) = inner(self, b) {
            (logic(o, THIRD, t), x, y, a)
        } else {
            return false;
        };
        for k in 0..self.parts_of(ty) {
            let (d, x, y, z) = (self.part(r, k), self.part(x, k), self.part(y, k), self.part(z, k));
            let i = MInst { vop: vop::VPTERNLOGD, imm: table.unwrap() as i32, flags: MInst::HAS_IMM, ..MInst::new(Op::VTernary, self.width(ty)) };
            self.push(i, &[Opnd::tied(d, 1)], &[Opnd::reg(x), Opnd::reg(y).late(), Opnd::reg(z).late()]);
        }
        true
    }
    pub fn v2(&mut self, op: Vop, w: u8, d: VReg, s: VReg) {
        self.push(MInst { vop: op, ..MInst::new(Op::V2, w) }, &[Opnd::reg(d)], &[Opnd::reg(s)]);
    }
    pub fn v2i(&mut self, op: Vop, w: u8, d: VReg, s: VReg, imm: u8) {
        self.push(MInst { vop: op, imm: imm as i32, flags: MInst::HAS_IMM, ..MInst::new(Op::V2, w) }, &[Opnd::reg(d)], &[Opnd::reg(s)]);
    }
    pub fn v2m(&mut self, op: Vop, w: u8, d: VReg, s: Src) {
        self.push_vrm(MInst { vop: op, ..MInst::new(Op::V2, w) }, &[Opnd::reg(d)], &[], s);
    }
    pub fn v3(&mut self, op: Vop, w: u8, d: VReg, a: VReg, b: VReg) {
        self.v3m(op, w, d, a, Src::R(b));
    }
    pub fn v3m(&mut self, op: Vop, w: u8, d: VReg, a: VReg, b: Src) {
        self.push_vrm(MInst { vop: op, ..MInst::new(Op::V3, w) }, &[Opnd::reg(d)], &[Opnd::reg(a)], b);
    }
    pub fn v3i(&mut self, op: Vop, w: u8, d: VReg, a: VReg, b: VReg, imm: u8) {
        self.push_vrm(MInst { vop: op, imm: imm as i32, flags: MInst::HAS_IMM, ..MInst::new(Op::V3, w) }, &[Opnd::reg(d)], &[Opnd::reg(a)], Src::R(b));
    }
    pub fn v4(&mut self, op: Vop, w: u8, d: VReg, a: VReg, b: VReg, m: VReg) {
        let i = MInst { vop: op, ..MInst::new(Op::V4, w) };
        if self.is_before_avx() {
            return self.push(i, &[Opnd::tied(d, 1)], &[Opnd::reg(a), Opnd::reg(b).late(), Opnd::fixed(m, dream_x64::Reg::v(0)).late()]);
        }
        self.push(i, &[Opnd::reg(d)], &[Opnd::reg(a), Opnd::reg(b), Opnd::reg(m)]);
    }
    pub fn vshift(&mut self, s: VShift, w: u8, d: VReg, a: VReg, n: u8) {
        let d = if self.is_before_avx() { Opnd::tied(d, 1) } else { Opnd::reg(d) };
        self.push(MInst { sub: s as u8, imm: n as i32, ..MInst::new(Op::VShift, w) }, &[d], &[Opnd::reg(a)]);
    }
    fn mem_width(&self, i: &MInst) -> u8 {
        if self.wide {
            return if matches!(i.vop, vop::VMOVSS | vop::VMOVSD) { 0 } else { i.vop.folds(L::of_bytes(i.size as u32)) };
        }
        if i.vop.needs_evex() {
            return 0;
        }
        let scalar_pp = i.vop.0 >> 10 & 3 >= 2;
        let map = i.vop.0 >> 8 & 3;
        match (map, i.vop.0 as u8) {
            (1, 0x51 | 0x58 | 0x59 | 0x5c..=0x5f | 0xc2) if scalar_pp => if i.vop.0 >> 10 & 3 == 2 { 4 } else { 8 },
            (1, 0x2a..=0x2f) => if i.vop.0 >> 10 & 3 == 2 || i.vop.0 >> 10 & 3 == 0 { 4 } else { 8 },
            (3, 0x0a) => 4,
            (3, 0x0b) => 8,
            (2, 0x20..=0x25 | 0x30..=0x35 | 0x18 | 0x19 | 0x1a | 0x5a | 0x58 | 0x59 | 0x78 | 0x79) => 0,
            (1, 0x6e | 0x7e | 0x12 | 0x16 | 0x10 | 0xe6 | 0x5a) => 0,
            (3, 0x18 | 0x38 | 0x20..=0x22) | (1, 0xc4 | 0xd7 | 0x50) => 0,
            (1, 0xd1..=0xd3 | 0xe1 | 0xe2 | 0xf1..=0xf3) => 16,
            _ => i.size,
        }
    }
    pub fn push_vrm(&mut self, i: MInst, defs: &[Opnd], uses: &[Opnd], s: Src) {
        let over = self.over_the_first(&i, defs, uses, &s);
        let defs = over.as_ref().map_or(defs, std::slice::from_ref);
        match s {
            Src::R(b) => {
                let n = self.mem_width(&i);
                let o = if n != 0 && self.out.vregs[b].bytes >= n { Opnd::mem_ok(b) } else { Opnd::reg(b) };
                let o = if over.is_some_and(|d| d.arg == 1) { self.second(o) } else { o };
                let mut u = [Opnd::reg(VReg::NONE); 4];
                u[..uses.len()].copy_from_slice(uses);
                u[uses.len()] = o;
                self.push(i, defs, &u[..uses.len() + 1]);
            }
            Src::M(m) => self.push_mem(MInst { flags: i.flags | MInst::READS, ..i }, defs, uses, m),
            Src::I(_) => unreachable!(),
        }
    }
    pub fn vrm(&mut self, v: Value, bytes: u8) -> Src {
        if self.ty(v).bytes() == bytes as u32 && (bytes < 16 || self.ty(v).bytes() >= 16) { self.rm(v) } else { Src::R(self.reg(v)) }
    }
    fn is_whole(&self, ty: Type) -> bool {
        matches!(ty.bytes(), 16 | 32) || self.wide && ty.bytes() == 64
    }
    pub fn vrm_part(&mut self, v: Value, k: u32) -> Src {
        let ty = self.ty(v);
        if self.is_whole(ty) {
            return self.rm(v);
        }
        Src::R(self.part(v, k))
    }
    fn splat_of_memory(&self, v: Value) -> Option<Value> {
        let ty = self.ty(v);
        if !has_masks(self.cx.cpu) || !self.single(v) || self.needed(v) || !self.is_whole(ty) || ty.scalar_bytes() < 4 {
            return None;
        }
        match self.def(v) {
            Some(Inst::Splat(_, x)) if self.def_block(v) == self.cur && self.load_foldable(x) => Some(x),
            _ => None,
        }
    }
    pub fn memory_foldable(&self, v: Value) -> bool {
        self.load_foldable(v) || self.splat_of_memory(v).is_some()
    }
    pub fn vrm_of(&mut self, op: Vop, v: Value, k: u32) -> (Vop, Src) {
        if let Some(x) = self.splat_of_memory(v) {
            let size = self.ty(x).bytes();
            let op = match op {
                vop::VPAND if size == 8 => vop::VPANDQ,
                vop::VPOR if size == 8 => vop::VPORQ,
                vop::VPXOR if size == 8 => vop::VPXORQ,
                _ => op,
            };
            if op.lane_for_each().map(u32::from) == Some(size) {
                return (op, Src::M(Am { each: true, ..self.fold_load(x).unwrap() }));
            }
        }
        (op, self.vrm_part(v, k))
    }
    fn quad_op(&self, o: BinOp, sb: u32) -> Option<Vop> {
        let op = match o {
            _ if sb != 8 => return None,
            BinOp::Mul => vop::VPMULLQ,
            BinOp::SMin => vop::VPMINSQ,
            BinOp::SMax => vop::VPMAXSQ,
            BinOp::UMin => vop::VPMINUQ,
            BinOp::UMax => vop::VPMAXUQ,
            _ => return None,
        };
        self.has(op).then_some(op)
    }
    pub fn splat_bytes(&mut self, pattern: &[u8], w: u8) -> VReg {
        let data: Vec<u8> = pattern.iter().copied().cycle().take(w as usize).collect();
        self.rodata(&data)
    }

    pub fn vload_bytes(&mut self, d: VReg, bytes: u32, am: Am, flags: u8) {
        let op = match bytes {
            1 | 2 => {
                let t = self.gpr();
                self.push_mem(MInst { flags, ..MInst::new(Op::Movzx, bytes as u8) }, &[Opnd::reg(t)], &[], am);
                return self.v2(vop::VMOVD, 16, d, t);
            }
            4 => vop::VMOVSS,
            8 => vop::VMOVSD,
            16 | 32 | 64 => vop::VMOVUPS,
            _ => unreachable!(),
        };
        self.push_mem(MInst { vop: op, flags, ..MInst::new(Op::V2, bytes.max(16) as u8) }, &[Opnd::reg(d)], &[], am);
    }
    pub fn vstore_bytes(&mut self, v: VReg, bytes: u8, am: Am) {
        let op = match bytes {
            1 | 2 => {
                let t = self.gpr();
                self.vstore_reg(vop::VMOVD_ST, 16, t, v);
                return self.store_reg(bytes, t, am);
            }
            4 => vop::VMOVSS_ST,
            8 => vop::VMOVSD_ST,
            _ => vop::VMOVUPS_ST,
        };
        self.vstore_op(op, bytes.max(16), v, am, None);
    }
    fn vstore_op(&mut self, op: Vop, w: u8, v: VReg, am: Am, imm: Option<u8>) {
        let flags = MInst::WRITES | if imm.is_some() { MInst::HAS_IMM } else { 0 };
        self.push_mem(MInst { vop: op, flags, imm: imm.unwrap_or(0) as i32, ..MInst::new(Op::VStore, w) }, &[], &[Opnd::reg(v)], am);
    }
    pub fn vstore_reg(&mut self, op: Vop, w: u8, d: VReg, s: VReg) {
        self.push(MInst { vop: op, ..MInst::new(Op::VStore, w) }, &[Opnd::reg(d)], &[Opnd::reg(s)]);
    }
    pub fn vextract(&mut self, op: Vop, w: u8, d: VReg, s: VReg, imm: u8) {
        self.push(MInst { vop: op, flags: MInst::HAS_IMM, imm: imm as i32, ..MInst::new(Op::VStore, w) }, &[Opnd::reg(d)], &[Opnd::reg(s)]);
    }
    pub fn high_half(&mut self, s: VReg) -> VReg {
        let d = self.vec(16);
        self.vextract(vop::VEXTRACTI128_ST, 32, d, s, 1);
        d
    }
    fn joined(&self, v: Value) -> Option<(Value, Value)> {
        let Some(Inst::Shuffle(a, b, m)) = self.def(v) else { return None };
        let (ty, half) = (self.ty(v), self.ty(a));
        let whole = ty.bytes() >= 32 && self.is_whole(ty) && half.lanes() * 2 == ty.lanes();
        let in_order = |m: &[u8]| m.iter().enumerate().all(|(k, l)| *l as usize == k);
        let mut first = a;
        while let Some(Inst::Shuffle(x, ..)) = self.def(first) {
            first = x;
        }
        let by_lanes = matches!(self.def(first), Some(Inst::Insert(..)));
        (whole && !by_lanes && self.single(v) && !self.needed(v) && in_order(&self.f.consts[m])).then_some((a, b))
    }

    pub fn vec_store(&mut self, v: Value, p: Value, off: i32, m: Mem) {
        let ty = self.ty(v);
        if !m.has(Mem::VOLATILE)
            && let Some(Inst::Extract(x, 0)) = self.def(v)
            && !self.needed(v)
        {
            let s = self.reg(x);
            let am = self.amode(p, off).within(m);
            return self.vstore_bytes(s, ty.bytes() as u8, am);
        }
        if !m.has(Mem::VOLATILE | Mem::NONTEMPORAL)
            && let Some((a, b)) = self.joined(v)
        {
            let halves = [self.reg(a), self.reg(b)];
            let am = self.amode(p, off).within(m);
            let n = ty.bytes() / 2;
            for (k, r) in halves.into_iter().enumerate() {
                self.vstore_bytes(r, n as u8, am.offset((n * k as u32) as i32));
            }
            return;
        }
        let regs: Vec<VReg> = (0..self.parts_of(ty)).map(|k| self.part(v, k)).collect();
        let am = self.amode(p, off).within(m);
        let n = self.part_bytes_exact(ty) as u8;
        for (k, r) in regs.into_iter().enumerate() {
            let am = am.offset((self.chunk * k as u32) as i32);
            if m.has(Mem::NONTEMPORAL) && n >= 16 && 1u32 << m.align_log2 >= n as u32 {
                self.vstore_op(vop::VMOVNTPS_ST, n, r, am, None);
            } else {
                self.vstore_bytes(r, n, am);
            }
        }
    }

    fn sum_of_products(&mut self, r: Value, o: BinOp, a: Value, b: Value) -> bool {
        let ty = self.ty(r);
        if o != BinOp::Add || ty.scalar() != Type::I32 || ty.bytes() < 16 || self.parts_of(ty) > 1 || self.needed(a) || self.needed(b) {
            return false;
        }
        let half = ty.bytes() as usize / 2;
        let f = self.f;
        let side = |v: Value, odd: usize| {
            let Some(Inst::Cast(CastOp::Bitcast, _, x)) = f.def_inst(v) else { return None };
            let Some(Inst::Shuffle(low, high, m)) = f.def_inst(x) else { return None };
            let picks = &f.consts[m];
            let paired = picks.len() == half && picks.iter().enumerate().all(|(k, p)| *p as usize == k / 2 * 2 + odd + k % 2 * half);
            paired.then_some((low, high))
        };
        let Some((low, high)) = side(a, 0).filter(|x| side(b, 1) == Some(*x)) else { return false };
        let (Some(Inst::Bin(BinOp::Mul, x, y)), Some(Inst::Bin(BinOp::SMulHi, z, w))) = (f.def_inst(low), f.def_inst(high)) else { return false };
        if (x, y) != (z, w) || self.ty(x).scalar() != Type::I16 || self.ty(x).lanes() as usize != half {
            return false;
        }
        let (x, y) = if self.load_foldable(x) && !self.load_foldable(y) { (y, x) } else { (x, y) };
        let (d, x) = (self.part(r, 0), self.part(x, 0));
        let y = self.vrm_part(y, 0);
        self.v3m(vop::VPMADDWD, ty.bytes() as u8, d, x, y);
        true
    }
    pub fn vec_bin(&mut self, r: Value, o: BinOp, a: Value, b: Value) {
        let ty = self.ty(a);
        let w = self.width(ty);
        let sb = ty.scalar_bytes();
        let o = if ty.scalar() == Type::B1 { b1_op(o).unwrap_or_else(|| panic!("{o} on a b1 vector must be expanded")) } else { o };
        if ty.is_vector()
            && sb <= 2
            && let Some((x, y)) = self.lane_mean(o, a, b)
        {
            for k in 0..self.parts_of(ty) {
                let (d, x) = (self.part(r, k), self.part(x, k));
                let y = self.vrm_part(y, k);
                self.v3m(if sb == 1 { vop::VPAVGB } else { vop::VPAVGW }, w, d, x, y);
            }
            return;
        }
        if o == BinOp::Xor && sb == 8 && ty.is_vector() && self.turned_squares(r, a, b) {
            return;
        }
        if o == BinOp::Or && ty.scalar() == Type::I8 && self.table_of_blocks(r, a, b) {
            return;
        }
        if o == BinOp::And
            && let Some((c, v)) = self.easier_when_turned(a).map(|c| (c, b)).or_else(|| self.easier_when_turned(b).map(|c| (c, a)))
        {
            for k in 0..self.parts_of(ty) {
                let (d, m) = (self.part(r, k), self.turned_part(c, k));
                let y = self.vrm_part(v, k);
                self.v3m(vop::VPANDN, w, d, m, y);
            }
            return;
        }
        if self.ternary(r, o, a, b) || self.sum_of_products(r, o, a, b) || self.sum_with_product(r, o, a, b) {
            return;
        }
        let (a, b) = if (o.commutative() && self.memory_foldable(a)) && !self.memory_foldable(b) { (b, a) } else { (a, b) };
        let shift_count = if matches!(o, BinOp::Shl | BinOp::LShr | BinOp::AShr | BinOp::Rotl | BinOp::Rotr) { self.splat_const(b) } else { None };
        if let Some(n) = shift_count
            && self.shifted_high_words(r, o, a, n as u32 & (sb * 8 - 1))
        {
            return;
        }
        let widened = if o == BinOp::Mul && sb == 8 { self.widened_mul(a, b) } else { None };
        let (a, b) = if widened.is_some() { (self.low_halves(a), self.low_halves(b)) } else { (a, b) };
        let foldable = shift_count.is_none() && (ty.is_vector() && o.is_float() && o != BinOp::FCopysign || int_op(o, sb).is_some());
        let source = if foldable && self.parts_of(ty) > 1 && ty.bytes() % 32 == 0 { self.fold_load(b) } else { None };
        for k in 0..self.parts_of(ty) {
            let d = self.part(r, k);
            let x = self.part(a, k);
            if let Some(op) = widened {
                let y = self.part(b, k);
                self.v3(op, w, d, x, y);
                continue;
            }
            if let Some(am) = source {
                let op = if o.is_float() { float_op(o, ty) } else { int_op(o, sb).unwrap() };
                self.v3m(op, w, d, x, Src::M(am.offset(k as i32 * 32)));
                continue;
            }
            if let Some(n) = shift_count {
                self.shift_const(o, sb, w, d, x, (n as u32 & (sb * 8 - 1)) as u8);
                continue;
            }
            if o.is_float() && o != BinOp::FCopysign {
                let op = float_op(o, ty);
                let (op, y) = if ty.is_vector() { self.vrm_of(op, b, k) } else { (op, self.vrm(b, sb as u8)) };
                self.v3m(op, w, d, x, y);
                continue;
            }
            if let Some(op) = int_op(o, sb).or_else(|| self.quad_op(o, sb)) {
                let (op, y) = self.vrm_of(op, b, k);
                self.v3m(op, w, d, x, y);
                continue;
            }
            let y = self.part(b, k);
            if let Some(op) = shift_op(o, sb).filter(|_| super::places::shifts_as_said(self.f, b)) {
                self.v3(op, w, d, x, y);
                continue;
            }
            if sb == 4 && matches!(o, BinOp::SMulHi | BinOp::UMulHi) {
                let signed = o == BinOp::SMulHi;
                match (self.splat_const(a), self.splat_const(b)) {
                    (_, Some(_)) => self.high_words(signed, w, d, x, [y, y]),
                    (Some(_), _) => self.high_words(signed, w, d, y, [x, x]),
                    _ => self.lanes(o, sb, w, d, x, y),
                }
                continue;
            }
            self.lanes(o, sb, w, d, x, y);
        }
    }
    fn high_words(&mut self, signed: bool, w: u8, d: VReg, x: VReg, y: [VReg; 2]) {
        let op = if signed { vop::VPMULDQ } else { vop::VPMULUDQ };
        let t: [VReg; 4] = std::array::from_fn(|_| self.vec(w));
        self.v3(op, w, t[0], x, y[0]);
        self.vshift(VShift::Qrl, w, t[1], x, 32);
        self.v3(op, w, t[2], t[1], y[1]);
        self.vshift(VShift::Qrl, w, t[3], t[0], 32);
        if self.wide {
            return self.blend_const(4, w, d, t[3], t[2], 0xaaaa & (1 << (w / 4)) - 1);
        }
        self.v3i(vop::VPBLENDD, w, d, t[3], t[2], 0xaa);
    }
    fn shifted_high_words(&mut self, r: Value, o: BinOp, a: Value, n: u32) -> bool {
        let Some(Inst::Bin(m, x, y)) = self.def(a) else { return false };
        let signed = o == BinOp::AShr;
        if !self.wide || n == 0 || self.ty(a).scalar_bytes() != 4 || !self.single(a) || self.needed(a) || (o, m) != if signed { (o, BinOp::SMulHi) } else { (BinOp::LShr, BinOp::UMulHi) } {
            return false;
        }
        let (x, y) = if self.splat_const(x).is_some() { (y, x) } else { (x, y) };
        if self.splat_const(y).is_none() {
            return false;
        }
        let w = self.width(self.ty(a));
        let op = if signed { vop::VPMULDQ } else { vop::VPMULUDQ };
        for k in 0..self.parts_of(self.ty(a)) {
            let (d, x, y) = (self.part(r, k), self.part(x, k), self.part(y, k));
            let t: [VReg; 4] = std::array::from_fn(|_| self.vec(w));
            self.v3(op, w, t[0], x, y);
            self.vshift(VShift::Qrl, w, t[1], x, 32);
            self.v3(op, w, t[2], t[1], y);
            self.shift_const(o, 8, w, t[3], t[0], 32 + n as u8);
            self.shift_const_over(o, 4, w, d, t[2], n as u8, 0xaaaa & (1 << (w / 4)) - 1, t[3]);
        }
        true
    }
    fn low_halves(&self, v: Value) -> Value {
        match self.def(v) {
            Some(Inst::Bin(BinOp::And, x, m)) if self.splat_const(m) == Some(u32::MAX as i64) => x,
            _ => self.extended_in_place(v).unwrap_or(v),
        }
    }
    fn extended_in_place(&self, v: Value) -> Option<Value> {
        let Some(Inst::Bin(BinOp::AShr, up, down)) = self.def(v) else { return None };
        let Some(Inst::Bin(BinOp::Shl, x, by)) = self.def(up) else { return None };
        (self.splat_const(down) == Some(32) && self.splat_const(by) == Some(32)).then_some(x)
    }
    pub fn whole_test(&mut self, c: Cc, a: Value, b: Value) -> Option<u8> {
        if !matches!(c, Cc::Eq | Cc::Ne) {
            return None;
        }
        let taken = |s: &Self, v: Value| s.single(v) && !s.needed(v);
        let (Some(Inst::Un(UnOp::MoveMask, m)), Some(bits)) = (self.def(a), self.iconst(b)) else { return None };
        let Some(Inst::Cmp(each, x, y)) = self.def(m) else { return None };
        let ty = self.ty(x);
        let full = (ty.lanes() < 64).then(|| (1u64 << ty.lanes()) - 1).unwrap_or(u64::MAX);
        let bits = if self.ty(a) == Type::I32 { bits as u32 as u64 } else { bits as u64 };
        let is_whole = each == Cc::Ne && bits == 0 || each == Cc::Eq && bits == full;
        if !is_whole || !taken(self, a) || !taken(self, m) || ty.scalar() == Type::B1 || !matches!(ty.bytes(), 16 | 32) || self.parts_of(ty) != 1 {
            return None;
        }
        let w = self.width(ty);
        if self.is_zero(y) {
            let (p, q) = match self.def(x) {
                Some(Inst::Bin(BinOp::And, p, q)) if taken(self, x) => (p, q),
                _ => (x, x),
            };
            let (p, q) = (self.reg(p), self.reg(q));
            self.push(MInst { vop: vop::VPTEST, ..MInst::new(Op::VCmp, w) }, &[], &[Opnd::reg(p), Opnd::reg(q)]);
        } else if each == Cc::Ne || ty.scalar_bytes() == 2 {
            let (x, y) = if self.load_foldable(x) && !self.load_foldable(y) { (y, x) } else { (x, y) };
            let (t, bits) = (self.vec(w), self.gpr());
            let x = self.reg(x);
            let y = self.vrm(y, w);
            self.v3m(vop::VPCMPEQB, w, t, x, y);
            self.v2(vop::VPMOVMSKB, w, bits, t);
            self.cmp_imm(bits, 4, if w == 32 { -1 } else { 0xffff });
        } else {
            return None;
        }
        Some(if c == Cc::Eq { Cond::E } else { Cond::Ne } as u8)
    }
    fn turned_squares(&mut self, r: Value, a: Value, b: Value) -> bool {
        if !self.cx.cpu.features.has(Feature::Gfni) {
            return false;
        }
        let mut left = TURNS.to_vec();
        let mut x = None;
        while !left.is_empty() {
            let (a, b) = match x.map(|x| self.def(x)) {
                None => (a, b),
                Some(Some(Inst::Bin(BinOp::Xor, a, b))) => (a, b),
                _ => return false,
            };
            let Some((k, from)) = left.iter().enumerate().find_map(|(k, t)| Some((k, self.half_turned(a, b, *t)?))) else { return false };
            left.remove(k);
            x = Some(from);
        }
        let (x, ty) = (x.unwrap(), self.ty(r));
        let w = self.width(ty);
        let last: Vec<u8> = (0..w).map(|i| (i & 15) ^ 7).collect();
        for k in 0..self.parts_of(ty) {
            let (d, x) = (self.part(r, k), self.part(x, k));
            let (m, bytes) = (self.rodata(&last), self.vec(w));
            self.v3(vop::VPSHUFB, w, bytes, x, m);
            let one = self.splat_bytes(&REVERSED_BITS.to_le_bytes(), w);
            self.v3i(vop::VGF2P8AFFINEQB, w, d, one, bytes, 0);
        }
        true
    }
    fn half_turned(&self, a: Value, b: Value, (by, mask): (i64, i64)) -> Option<Value> {
        let xor = |v: Value| if let Some(Inst::Bin(BinOp::Xor, a, b)) = self.def(v) { Some([a, b]) } else { None };
        let shifted = |v: Value, o: BinOp| match self.def(v) {
            Some(Inst::Bin(p, x, n)) if p == o && self.splat_const(n) == Some(by) => Some(x),
            _ => None,
        };
        let parts = [[a, b], [b, a]].into_iter().find_map(|[one, two]| xor(two).map(|[c, d]| [one, c, d]))?;
        (0..3).find_map(|k| {
            let t = shifted(parts[k], BinOp::Shl)?;
            let x = match [parts[(k + 1) % 3], parts[(k + 2) % 3]] {
                [x, u] | [u, x] if u == t => x,
                _ => return None,
            };
            let Some(Inst::Bin(BinOp::And, p, m)) = self.def(t) else { return None };
            let [p, m] = if self.splat_const(m).is_some() { [p, m] } else { [m, p] };
            let is_other = |[c, d]: [Value; 2]| c == x && shifted(d, BinOp::LShr) == Some(x);
            (self.splat_const(m) == Some(mask) && xor(p).is_some_and(|[c, d]| is_other([c, d]) || is_other([d, c]))).then_some(x)
        })
    }
    fn widened_mul(&self, a: Value, b: Value) -> Option<Vop> {
        let from = |v: Value| match self.def(v) {
            Some(Inst::Cast(o @ (CastOp::Sext | CastOp::Zext), _, x)) => Some((o == CastOp::Sext, self.ty(x).scalar_bits())),
            _ if self.extended_in_place(v).is_some() => Some((true, 32)),
            Some(Inst::Bin(BinOp::And, _, m)) => self.splat_const(m).filter(|m| (0..1 << 32).contains(m)).map(|m| (false, 64 - m.leading_zeros())),
            Some(Inst::Bin(BinOp::LShr, _, by)) => self.splat_const(by).filter(|n| (32..64).contains(n)).map(|n| (false, 64 - n as u32)),
            Some(Inst::Vconst(_, c)) => {
                let lanes = || self.f.consts[c].chunks_exact(8).map(|l| i64::from_le_bytes(l.try_into().unwrap()));
                let most = lanes().fold(0, |m, l| m | l);
                let fits = lanes().all(|l| l as i32 as i64 == l);
                if (0..1 << 32).contains(&most) { Some((false, 64 - most.leading_zeros())) } else { fits.then_some((true, 32)) }
            }
            Some(Inst::Splat(_, x)) => match self.iconst(x)? {
                m @ 0..=0xffff_ffff => Some((false, 64 - m.leading_zeros())),
                -0x8000_0000..=-1 => Some((true, 32)),
                _ => None,
            },
            _ => None,
        };
        let signed = |v| from(v).is_some_and(|(s, bits)| s || bits < 32);
        let unsigned = |v| from(v).is_some_and(|(s, _)| !s);
        if signed(a) && signed(b) {
            Some(vop::VPMULDQ)
        } else if unsigned(a) && unsigned(b) {
            Some(vop::VPMULUDQ)
        } else {
            None
        }
    }
    pub fn shift_const(&mut self, o: BinOp, sb: u32, w: u8, d: VReg, x: VReg, n: u8) {
        if n == 0 {
            return self.copy(d, x);
        }
        let k = match (o, sb) {
            (BinOp::Shl, 2) => VShift::Wll,
            (BinOp::Shl, 4) => VShift::Dll,
            (BinOp::Shl, 8) => VShift::Qll,
            (BinOp::LShr, 2) => VShift::Wrl,
            (BinOp::LShr, 4) => VShift::Drl,
            (BinOp::LShr, 8) => VShift::Qrl,
            (BinOp::AShr, 2) => VShift::Wra,
            (BinOp::AShr, 4) => VShift::Dra,
            (BinOp::AShr, 8) if self.has(vop::VPSRAVQ) => VShift::Qra,
            (BinOp::Rotl | BinOp::Rotr, _) => {
                let bits = sb as u8 * 8;
                let left = if o == BinOp::Rotl { n } else { bits - n };
                if sb < 4 || !self.has(vop::VPROLVD) {
                    let from = |i: u8| i / sb as u8 * sb as u8 + (i % sb as u8 + sb as u8 - left / 8) % sb as u8;
                    let places: [u8; 16] = std::array::from_fn(|i| from(i as u8));
                    let places = self.splat_bytes(&places, w);
                    return self.v3(vop::VPSHUFB, w, d, x, places);
                }
                return self.vshift(if sb == 4 { VShift::RotateD } else { VShift::RotateQ }, w, d, x, left);
            }
            (BinOp::Shl, 1) if n == 1 => return self.v3(vop::VPADDB, w, d, x, x),
            (BinOp::Shl, 1) => {
                let t = self.vec(w);
                self.vshift(VShift::Wll, w, t, x, n);
                let m = self.splat_bytes(&[0xffu8 << n], w);
                return self.v3(vop::VPAND, w, d, t, m);
            }
            (BinOp::LShr, 1) => {
                let t = self.vec(w);
                self.vshift(VShift::Wrl, w, t, x, n);
                let m = self.splat_bytes(&[0xffu8 >> n], w);
                return self.v3(vop::VPAND, w, d, t, m);
            }
            (BinOp::AShr, _) => {
                if n as u32 == sb * 8 - 1 && self.wide {
                    let k = self.knew();
                    self.v2(vop::VPMOVB2M, w, k, x);
                    return self.v2(vop::VPMOVM2B, w, d, k);
                }
                if n as u32 == sb * 8 - 1 {
                    let z = self.constant(Remat::Zero, w);
                    return self.v3(lane_op(VCMPGT, sb), w, d, z, x);
                }
                let (t, u) = (self.vec(w), self.vec(w));
                self.shift_const(BinOp::LShr, sb, w, t, x, n);
                let m = if sb == 1 { vec![0x80u8 >> n] } else { (1u64 << (63 - n)).to_le_bytes().to_vec() };
                let m = self.splat_bytes(&m, w);
                self.v3(vop::VPXOR, w, u, t, m);
                return self.v3(lane_op(VSUB, sb), w, d, u, m);
            }
            _ => unreachable!(),
        };
        self.vshift(k, w, d, x, n);
    }
    pub fn lanes(&mut self, o: BinOp, sb: u32, w: u8, d: VReg, x: VReg, y: VReg) {
        if let Some(op) = int_op(o, sb) {
            return self.v3(op, w, d, x, y);
        }
        match (o, sb) {
            (BinOp::Shl | BinOp::LShr | BinOp::AShr, 1) if self.wide => self.shift_bytes(o, w, d, x, y),
            (BinOp::SMulHi | BinOp::UMulHi, 1) if self.wide => self.high_bytes(o == BinOp::SMulHi, w, d, x, y),
            (BinOp::Mul, 8) if self.has(vop::VPMULLQ) => self.v3(vop::VPMULLQ, w, d, x, y),
            (BinOp::SMin, 8) => self.v3(vop::VPMINSQ, w, d, x, y),
            (BinOp::SMax, 8) => self.v3(vop::VPMAXSQ, w, d, x, y),
            (BinOp::UMin, 8) => self.v3(vop::VPMINUQ, w, d, x, y),
            (BinOp::UMax, 8) => self.v3(vop::VPMAXUQ, w, d, x, y),
            (BinOp::Rotl, _) => self.v3(if sb == 4 { vop::VPROLVD } else { vop::VPROLVQ }, w, d, x, y),
            (BinOp::Rotr, _) => self.v3(if sb == 4 { vop::VPRORVD } else { vop::VPRORVQ }, w, d, x, y),
            (BinOp::AndNot, _) => self.v3(vop::VPANDN, w, d, y, x),
            (BinOp::FCopysign, _) => {
                let (lo, hi) = if sb == 4 { (0x7fff_ffffu32.to_le_bytes().to_vec(), 0x8000_0000u32.to_le_bytes().to_vec()) } else { ((i64::MAX as u64).to_le_bytes().to_vec(), (1u64 << 63).to_le_bytes().to_vec()) };
                let (lo, hi) = (self.splat_bytes(&lo, w), self.splat_bytes(&hi, w));
                let (t, u) = (self.vec(w), self.vec(w));
                self.v3(vop::VANDPS, w, t, x, lo);
                self.v3(vop::VANDPS, w, u, y, hi);
                self.v3(vop::VORPS, w, d, t, u);
            }
            (BinOp::Mul, 1) => {
                let (e, a1, b1, o1, em) = (self.vec(w), self.vec(w), self.vec(w), self.vec(w), self.vec(w));
                let lo = self.splat_bytes(&[0xff, 0], w);
                self.v3(vop::VPMULLW, w, e, x, y);
                self.v3(vop::VPAND, w, em, e, lo);
                self.vshift(VShift::Wrl, w, a1, x, 8);
                self.v3(vop::VPANDN, w, b1, lo, y);
                self.v3(vop::VPMULLW, w, o1, a1, b1);
                self.v3(vop::VPOR, w, d, em, o1);
            }
            (BinOp::Mul, 8) => {
                let t: [VReg; 7] = std::array::from_fn(|_| self.vec(w));
                self.v3(vop::VPMULUDQ, w, t[0], x, y);
                self.vshift(VShift::Qrl, w, t[1], x, 32);
                self.v3(vop::VPMULUDQ, w, t[2], t[1], y);
                self.vshift(VShift::Qrl, w, t[3], y, 32);
                self.v3(vop::VPMULUDQ, w, t[4], x, t[3]);
                self.v3(vop::VPADDQ, w, t[5], t[2], t[4]);
                self.vshift(VShift::Qll, w, t[6], t[5], 32);
                self.v3(vop::VPADDQ, w, d, t[0], t[6]);
            }
            (BinOp::SMulHi | BinOp::UMulHi, 4) => {
                let odd = self.vec(w);
                self.vshift(VShift::Qrl, w, odd, y, 32);
                self.high_words(o == BinOp::SMulHi, w, d, x, [y, odd]);
            }
            _ => match shift_op(o, sb) {
                Some(op) => self.masked_vshift(op, sb as u8 * 8 - 1, sb, w, d, x, y),
                None => panic!("vector {o} on {}-byte lanes must be expanded", sb),
            },
        }
    }
    fn masked_vshift(&mut self, op: Vop, m: u8, sb: u32, w: u8, d: VReg, x: VReg, n: VReg) {
        let mut pat = vec![0u8; sb as usize];
        pat[0] = m;
        let k = self.splat_bytes(&pat, w);
        let t = self.vec(w);
        self.v3(vop::VPAND, w, t, n, k);
        self.v3(op, w, d, x, t);
    }

    pub fn vec_un(&mut self, r: Value, o: UnOp, a: Value) {
        let ty = self.ty(a);
        let (w, sb) = (self.width(ty), ty.scalar_bytes());
        if o == UnOp::MoveMask {
            return self.movemask(r, a);
        }
        for k in 0..self.parts_of(ty) {
            let d = self.part(r, k);
            let x = self.part(a, k);
            let f64_ = ty.scalar() == Type::F64;
            match o {
                UnOp::Not if ty.scalar() == Type::B1 => {
                    let m = self.splat_bytes(&[1], w);
                    self.v3(vop::VPXOR, w, d, x, m);
                }
                UnOp::Not => {
                    let m = self.constant(Remat::Ones, w);
                    self.v3(vop::VPXOR, w, d, x, m);
                }
                UnOp::Neg => {
                    let z = self.constant(Remat::Zero, w);
                    self.v3(lane_op(VSUB, sb), w, d, z, x);
                }
                UnOp::Abs if sb == 8 && self.has(vop::VPABSQ) => self.v2(vop::VPABSQ, w, d, x),
                UnOp::Abs if sb == 8 => {
                    let z = self.constant(Remat::Zero, w);
                    let (s, t) = (self.vec(w), self.vec(w));
                    self.v3(vop::VPCMPGTQ, w, s, z, x);
                    self.v3(vop::VPXOR, w, t, x, s);
                    self.v3(vop::VPSUBQ, w, d, t, s);
                }
                UnOp::Abs => self.v2(lane_op([vop::VPABSB, vop::VPABSW, vop::VPABSD, vop::VPABSD], sb), w, d, x),
                UnOp::FNeg | UnOp::FAbs => {
                    let bits: Vec<u8> = match (o, f64_) {
                        (UnOp::FNeg, false) => (1u32 << 31).to_le_bytes().to_vec(),
                        (UnOp::FNeg, true) => (1u64 << 63).to_le_bytes().to_vec(),
                        (_, false) => (i32::MAX as u32).to_le_bytes().to_vec(),
                        (_, true) => (i64::MAX as u64).to_le_bytes().to_vec(),
                    };
                    let m = self.splat_bytes(&bits, w);
                    self.v3(if o == UnOp::FNeg { vop::VXORPS } else { vop::VANDPS }, w, d, x, m);
                }
                UnOp::FSqrt => {
                    if ty.is_vector() {
                        self.v2(if f64_ { vop::VSQRTPD } else { vop::VSQRTPS }, w, d, x);
                    } else {
                        self.v3(if f64_ { vop::VSQRTSD } else { vop::VSQRTSS }, w, d, x, x);
                    }
                }
                UnOp::FFloor | UnOp::FCeil | UnOp::FTrunc | UnOp::FRound => {
                    let imm = match o {
                        UnOp::FFloor => 9,
                        UnOp::FCeil => 10,
                        UnOp::FTrunc => 11,
                        _ => 8,
                    };
                    if ty.is_vector() {
                        self.v2i(if f64_ { vop::VROUNDPD } else { vop::VROUNDPS }, w, d, x, imm);
                    } else {
                        self.v3i(if f64_ { vop::VROUNDSD } else { vop::VROUNDSS }, w, d, x, x, imm);
                    }
                }
                UnOp::Popcnt if ty.scalar() == Type::B1 => self.copy(d, x),
                UnOp::Popcnt => self.vpopcnt(sb, w, d, x),
                UnOp::Bswap => {
                    if sb == 1 {
                        self.copy(d, x);
                    } else {
                        let m: Vec<u8> = (0..w).map(|i| (i & 15) ^ (sb as u8 - 1)).collect();
                        let m = self.rodata(&m);
                        self.v3(vop::VPSHUFB, w, d, x, m);
                    }
                }
                UnOp::Bitrev => {
                    let m: Vec<u8> = (0..w).map(|i| (i & 15) ^ (sb as u8 - 1)).collect();
                    let m = self.rodata(&m);
                    if self.cx.cpu.features.has(Feature::Gfni) {
                        let bytes = if sb == 1 { x } else { self.vec(w) };
                        if sb > 1 {
                            self.v3(vop::VPSHUFB, w, bytes, x, m);
                        }
                        let turned = self.splat_bytes(&REVERSED_BITS.to_le_bytes(), w);
                        return self.v3i(vop::VGF2P8AFFINEQB, w, d, bytes, turned, 0);
                    }
                    let nib = self.splat_bytes(&[15], w);
                    let lut_lo: Vec<u8> = (0..16u8).map(|i| i.reverse_bits()).collect();
                    let lut_hi: Vec<u8> = (0..16u8).map(|i| i.reverse_bits() >> 4).collect();
                    let (ll, lh) = (self.splat_bytes(&lut_lo, w), self.splat_bytes(&lut_hi, w));
                    let t: [VReg; 6] = std::array::from_fn(|_| self.vec(w));
                    self.v3(vop::VPSHUFB, w, t[0], x, m);
                    self.v3(vop::VPAND, w, t[1], t[0], nib);
                    self.vshift(VShift::Wrl, w, t[2], t[0], 4);
                    self.v3(vop::VPAND, w, t[3], t[2], nib);
                    self.v3(vop::VPSHUFB, w, t[4], ll, t[1]);
                    self.v3(vop::VPSHUFB, w, t[5], lh, t[3]);
                    self.v3(vop::VPOR, w, d, t[4], t[5]);
                }
                UnOp::Clz | UnOp::Ctz | UnOp::MoveMask => panic!("vector {o} must be expanded"),
            }
        }
    }
    fn vpopcnt(&mut self, sb: u32, w: u8, d: VReg, x: VReg) {
        let whole = lane_op([vop::VPOPCNTB, vop::VPOPCNTW, vop::VPOPCNTD, vop::VPOPCNTQ], sb);
        if self.has(whole) {
            return self.v2(whole, w, d, x);
        }
        let nib = self.splat_bytes(&[15], w);
        let lut: Vec<u8> = (0..16u8).map(|i| i.count_ones() as u8).collect();
        let lut = self.splat_bytes(&lut, w);
        let t: [VReg; 5] = std::array::from_fn(|_| self.vec(w));
        self.v3(vop::VPAND, w, t[0], x, nib);
        self.vshift(VShift::Wrl, w, t[1], x, 4);
        self.v3(vop::VPAND, w, t[2], t[1], nib);
        self.v3(vop::VPSHUFB, w, t[3], lut, t[0]);
        self.v3(vop::VPSHUFB, w, t[4], lut, t[2]);
        let bytes = if sb == 1 { d } else { self.vec(w) };
        self.v3(vop::VPADDB, w, bytes, t[3], t[4]);
        match sb {
            1 => {}
            8 => {
                let z = self.constant(Remat::Zero, w);
                self.v3(vop::VPSADBW, w, d, bytes, z);
            }
            _ => {
                let one = self.splat_bytes(&[1], w);
                let u = if sb == 2 { d } else { self.vec(w) };
                self.v3(vop::VPMADDUBSW, w, u, bytes, one);
                if sb == 4 {
                    let one = self.splat_bytes(&[1, 0], w);
                    self.v3(vop::VPMADDWD, w, d, u, one);
                }
            }
        }
    }
    pub fn shifted_left(&self, op: Inst) -> Option<(Value, u32)> {
        match op {
            Inst::Bin(BinOp::Add, x, y) if x == y => Some((x, 1)),
            Inst::Bin(BinOp::Shl, x, n) => {
                let n = self.splat_const(n)?;
                (n > 0 && n < self.ty(x).scalar_bits() as i64).then_some((x, n as u32))
            }
            _ => None,
        }
    }
    fn movemask(&mut self, r: Value, a: Value) {
        let ty = self.ty(a);
        let shifted = if ty.scalar() == Type::I8 && self.single(a) && !self.needed(a) { self.def(a).and_then(|op| self.shifted_left(op)) } else { None };
        let (a, shift) = shifted.unwrap_or((a, 0));
        let (w, sb) = (self.width(ty), ty.scalar_bytes());
        let parts = self.parts_of(ty);
        let per = ty.lanes() / parts;
        let mut acc: Option<VReg> = None;
        let turned = self.easier_when_turned(a).filter(|_| parts == 1 && ty.lanes() <= 32);
        for k in 0..parts {
            let mut x = match turned {
                Some(c) => self.turned_part(c, k),
                None => self.part(a, k),
            };
            if ty.scalar() == Type::B1 {
                let t = self.vec(w);
                self.vshift(VShift::Wll, w, t, x, 7);
                x = t;
            }
            if shift > 0 {
                let t = self.vec(w);
                self.vshift(VShift::Wll, w, t, x, shift as u8);
                x = t;
            }
            let narrow = ty.bytes() < 16;
            let m = if parts == 1 && !narrow && turned.is_none() { self.reg(r) } else { self.gpr() };
            match sb {
                1 => self.v2(vop::VPMOVMSKB, w, m, x),
                2 => {
                    let t = self.vec(16);
                    if w == 32 {
                        let h = self.high_half(x);
                        self.v3(vop::VPACKSSWB, 16, t, x, h);
                    } else {
                        let z = self.constant(Remat::Zero, 16);
                        self.v3(vop::VPACKSSWB, 16, t, x, z);
                    }
                    self.v2(vop::VPMOVMSKB, 16, m, t);
                }
                4 => self.v2(vop::VMOVMSKPS, w, m, x),
                _ => self.v2(vop::VMOVMSKPD, w, m, x),
            }
            let m = if turned.is_some() {
                let other = if narrow { self.gpr() } else { self.reg(r) };
                self.alu_ri(Alu::Xor, 4, other, m, (u32::MAX >> (32 - ty.lanes())) as i32);
                other
            } else {
                m
            };
            if narrow {
                let d = self.reg(r);
                self.alu_ri(Alu::And, 4, d, m, ((1u64 << ty.lanes()) - 1) as i32);
                return;
            }
            if parts == 1 {
                return;
            }
            let shifted = if k * per >= 32 {
                continue;
            } else if k == 0 {
                m
            } else {
                let t = self.gpr();
                self.shift_imm(dream_x64::Shift::Shl, 4, t, m, (k * per) as u8);
                t
            };
            acc = Some(match acc {
                None => shifted,
                Some(p) => {
                    let t = self.gpr();
                    self.alu_rr(Alu::Or, 4, t, p, shifted);
                    t
                }
            });
        }
        let d = self.reg(r);
        self.mov32(d, acc.unwrap());
    }

    pub fn vec_cmp(&mut self, r: Value, k: Cc, a: Value, b: Value) {
        let ty = self.ty(a);
        let (w, sb) = (self.width(ty), ty.scalar_bytes());
        let b1 = ty.scalar() == Type::B1;
        let k = match k {
            Cc::Slt if b1 => Cc::Ugt,
            Cc::Sgt if b1 => Cc::Ult,
            Cc::Sle if b1 => Cc::Uge,
            Cc::Sge if b1 => Cc::Ule,
            k => k,
        };
        let (a, b) = if k == Cc::Eq && self.load_foldable(a) && !self.load_foldable(b) { (b, a) } else { (a, b) };
        if let Some((k, x, bounds)) = self.nearer_bound(k, a, b) {
            for (p, y) in bounds.into_iter().enumerate() {
                let (d, x) = (self.part(r, p as u32), self.part(x, p as u32));
                self.cmp_part(k, sb, w, d, x, y);
            }
            return;
        }
        for p in 0..self.parts_of(ty) {
            let d = self.part(r, p);
            if matches!(k, Cc::Eq | Cc::Sgt) {
                let x = self.part(a, p);
                let y = self.vrm_part(b, p);
                self.v3m(lane_op(if k == Cc::Eq { VCMPEQ } else { VCMPGT }, sb), w, d, x, y);
                continue;
            }
            if k == Cc::Slt {
                let y = self.part(b, p);
                let x = self.vrm_part(a, p);
                self.v3m(lane_op(VCMPGT, sb), w, d, y, x);
                continue;
            }
            let (x, y) = (self.part(a, p), self.part(b, p));
            self.cmp_part(k, sb, w, d, x, y);
        }
    }
    fn same_with_another_bound(&self, k: Cc, a: Value, b: Value) -> Option<(Cc, Value, Vec<u8>)> {
        let ty = self.ty(a);
        let sb = ty.scalar_bytes() as usize;
        let lanes = |v: Value| match self.def(v) {
            Some(Inst::Vconst(_, c)) => Some(self.f.consts[c].to_vec()),
            Some(Inst::Splat(_, x)) => self.constant_bytes(x).map(|x| x[..sb].repeat(ty.lanes() as usize)),
            _ => None,
        };
        if !ty.is_int() || ty.scalar() == Type::B1 {
            return None;
        }
        let (k, x, bound) = match lanes(b) {
            Some(bound) => (k, a, bound),
            None => (k.swap(), b, lanes(a)?),
        };
        let (all, sign) = (u64::MAX >> (64 - 8 * sb), 1 << (8 * sb - 1));
        let (k, last, step) = match k {
            Cc::Ult if sb < 8 => (Cc::Ule, 0, all),
            Cc::Ugt if sb < 8 => (Cc::Uge, all, 1),
            Cc::Ule if sb == 8 => (Cc::Ult, all, 1),
            Cc::Uge if sb == 8 => (Cc::Ugt, 0, all),
            Cc::Sle => (Cc::Slt, sign - 1, 1),
            Cc::Sge => (Cc::Sgt, sign, all),
            _ => return None,
        };
        let mut moved = Vec::with_capacity(bound.len());
        for lane in bound.chunks(sb) {
            let mut bits = [0; 8];
            bits[..sb].copy_from_slice(lane);
            let bits = u64::from_le_bytes(bits);
            if bits == last {
                return None;
            }
            moved.extend_from_slice(&bits.wrapping_add(step).to_le_bytes()[..sb]);
        }
        Some((k, x, moved))
    }
    fn nearer_bound(&mut self, k: Cc, a: Value, b: Value) -> Option<(Cc, Value, Vec<VReg>)> {
        let (k, x, bound) = self.same_with_another_bound(k, a, b)?;
        let step = self.part_bytes(self.ty(a)) as usize;
        Some((k, x, bound.chunks(step).map(|part| self.vector_rodata(part)).collect()))
    }
    fn easier_when_turned(&self, v: Value) -> Option<(Cc, Value, Value)> {
        let Some(Inst::Cmp(k, a, b)) = self.def(v) else { return None };
        let ty = self.ty(a);
        let is_long = ty.scalar_bytes() == 8;
        let is_turned_back = match k {
            Cc::Ne => true,
            Cc::Ult | Cc::Ugt => !is_long,
            Cc::Ule | Cc::Uge | Cc::Sle | Cc::Sge => is_long,
            _ => false,
        };
        let own = is_turned_back && !self.wide && ty.is_vector() && ty.scalar() != Type::B1 && self.ty(v).scalar() != Type::B1 && self.single(v) && !self.needed(v) && self.def_block(v) == self.cur;
        (own && self.same_with_another_bound(k, a, b).is_none()).then_some((k.negate(), a, b))
    }
    fn turned_part(&mut self, (k, a, b): (Cc, Value, Value), p: u32) -> VReg {
        let ty = self.ty(a);
        let (w, x, y) = (self.width(ty), self.part(a, p), self.part(b, p));
        let t = self.vec(w);
        self.cmp_part(k, ty.scalar_bytes(), w, t, x, y);
        t
    }
    fn vnot(&mut self, w: u8, d: VReg, x: VReg) {
        let m = self.constant(Remat::Ones, w);
        self.v3(vop::VPXOR, w, d, x, m);
    }
    fn cmp_part(&mut self, k: Cc, sb: u32, w: u8, d: VReg, x: VReg, y: VReg) {
        match k {
            Cc::Eq => self.v3(lane_op(VCMPEQ, sb), w, d, x, y),
            Cc::Sgt => self.v3(lane_op(VCMPGT, sb), w, d, x, y),
            Cc::Slt => self.v3(lane_op(VCMPGT, sb), w, d, y, x),
            Cc::Ne | Cc::Sle | Cc::Sge if k == Cc::Ne || sb == 8 => {
                let t = self.vec(w);
                self.cmp_part(k.negate(), sb, w, t, x, y);
                self.vnot(w, d, t);
            }
            Cc::Ugt | Cc::Ult | Cc::Uge | Cc::Ule if sb == 8 => {
                let m = self.splat_bytes(&(1u64 << 63).to_le_bytes(), w);
                let (p, q) = (self.vec(w), self.vec(w));
                self.v3(vop::VPXOR, w, p, x, m);
                self.v3(vop::VPXOR, w, q, y, m);
                let k = match k {
                    Cc::Ugt => Cc::Sgt,
                    Cc::Ult => Cc::Slt,
                    Cc::Uge => Cc::Sge,
                    _ => Cc::Sle,
                };
                self.cmp_part(k, sb, w, d, p, q);
            }
            Cc::Ugt | Cc::Ult => {
                let t = self.vec(w);
                self.cmp_part(k.negate(), sb, w, t, x, y);
                self.vnot(w, d, t);
            }
            _ => {
                let o = match k {
                    Cc::Sle => BinOp::SMin,
                    Cc::Sge => BinOp::SMax,
                    Cc::Ule => BinOp::UMin,
                    _ => BinOp::UMax,
                };
                let t = self.vec(w);
                self.lanes(o, sb, w, t, x, y);
                self.v3(lane_op(VCMPEQ, sb), w, d, t, x);
            }
        }
    }
    pub fn fpred(k: Fcc) -> u8 {
        match k {
            Fcc::Eq => 0,
            Fcc::Lt => 17,
            Fcc::Le => 18,
            Fcc::Uno => 3,
            Fcc::Ne => 4,
            Fcc::Ord => 7,
            Fcc::Gt => 30,
            Fcc::Ge => 29,
        }
    }
    pub fn vec_fcmp(&mut self, r: Value, k: Fcc, a: Value, b: Value) {
        let ty = self.ty(a);
        let w = self.width(ty);
        let op = if ty.scalar() == Type::F64 { vop::VCMPPD } else { vop::VCMPPS };
        let (k, a, b) = self.turned(k, a, b);
        for p in 0..self.parts_of(ty) {
            let d = self.part(r, p);
            let x = self.part(a, p);
            let y = self.vrm_part(b, p);
            self.push_vrm(MInst { vop: op, imm: Self::fpred(k) as i32, flags: MInst::HAS_IMM, ..MInst::new(Op::V3, w) }, &[Opnd::reg(d)], &[Opnd::reg(x)], y);
        }
    }

    pub fn is_zero(&self, v: Value) -> bool {
        match self.def(v) {
            Some(Inst::Fconst(_, 0)) => true,
            Some(Inst::Vconst(_, c)) => self.f.consts[c].iter().all(|b| *b == 0),
            Some(Inst::Splat(_, x)) => self.iconst(x) == Some(0) || matches!(self.def(x), Some(Inst::Fconst(_, 0))),
            _ => false,
        }
    }
    pub fn min_max_pattern(&self, k: Value, a: Value, b: Value) -> Option<(BinOp, Value, Value)> {
        if !self.ty(a).is_float() {
            return None;
        }
        let Some(Inst::Fcmp(c, x, y)) = self.def(k) else { return None };
        let (c, x, y) = match c {
            Fcc::Gt => (Fcc::Lt, y, x),
            c => (c, x, y),
        };
        if c != Fcc::Lt {
            return None;
        }
        if (x, y) == (a, b) {
            Some((BinOp::FMin, a, b))
        } else if (x, y) == (b, a) {
            Some((BinOp::FMax, a, b))
        } else {
            None
        }
    }
    pub fn load_some_lanes(&mut self, r: Value, ty: Type, m: Value, at: Am) {
        let op = match ty.scalar() {
            Type::F32 => vop::VMASKMOVPS,
            Type::F64 => vop::VMASKMOVPD,
            x => if x.bytes() == 8 { vop::VPMASKMOVQ } else { vop::VPMASKMOVD },
        };
        let (d, m) = (self.reg(r), self.reg(m));
        self.push_mem(MInst { vop: op, ..MInst::new(Op::V3, self.width(ty)) }, &[Opnd::reg(d)], &[Opnd::reg(m)], at);
    }
    pub fn vec_select(&mut self, r: Value, k: Value, a: Value, b: Value) {
        let ty = self.ty(a);
        let w = self.width(ty);
        if let Some((o, x, y)) = self.min_max_pattern(k, a, b) {
            return self.vec_bin(r, o, x, y);
        }
        let op = match ty.scalar() {
            Type::F32 => vop::VBLENDVPS,
            Type::F64 => vop::VBLENDVPD,
            _ => vop::VPBLENDVB,
        };
        let turned = self.easier_when_turned(k);
        let (a, b) = if turned.is_some() { (b, a) } else { (a, b) };
        for p in 0..self.parts_of(ty) {
            let d = self.part(r, p);
            let mut m = match turned {
                Some(c) => self.turned_part(c, p),
                None => self.part(k, p),
            };
            if self.ty(k).scalar() == Type::B1 {
                let (z, t) = (self.constant(Remat::Zero, w), self.vec(w));
                self.v3(vop::VPCMPGTB, w, t, m, z);
                m = t;
            }
            if self.is_zero(b) {
                let x = self.vrm_part(a, p);
                self.v3m(vop::VPAND, w, d, m, x);
            } else if self.is_zero(a) {
                let x = self.vrm_part(b, p);
                self.v3m(vop::VPANDN, w, d, m, x);
            } else {
                let (x, y) = (self.part(a, p), self.part(b, p));
                self.v4(op, w, d, y, x, m);
            }
        }
    }
    pub fn converted_or_least(&self, fits: Value, whole: Value, least: Value) -> Option<Value> {
        let Some(Inst::Cast(CastOp::FpToSi, to, x)) = self.def(whole) else { return None };
        let fits = if let Some(Inst::Cast(CastOp::Trunc, _, m)) = self.def(fits) { m } else { fits };
        let Some(Inst::Fcmp(Fcc::Lt, y, top)) = self.def(fits) else { return None };
        let limit = if self.ty(x).scalar() == Type::F32 { 2147483648f32.to_bits() as u64 } else { 2147483648f64.to_bits() };
        let known = to.is_vector() && to.scalar() == Type::I32 && splat_bits(self.f, top) == Some(limit) && splat_bits(self.f, least) == Some(1 << 31);
        (known && x == y).then_some(x)
    }
    pub fn converted_or_least_number(&self, fits: Value, whole: Value, least: Value) -> Option<Value> {
        let Some(Inst::Cast(CastOp::FpToSi, to @ (Type::I32 | Type::I64), x)) = self.def(whole) else { return None };
        let Some(Inst::Fcmp(Fcc::Lt, y, top)) = self.def(fits) else { return None };
        let Some(Inst::Fconst(from, limit)) = self.def(top) else { return None };
        let power = 2f64.powi(to.scalar_bits() as i32 - 1);
        let wanted = if from == Type::F32 { (power as f32).to_bits() as u64 } else { power.to_bits() };
        let known = limit == wanted && self.f.as_iconst(least) == Some(if to == Type::I32 { i32::MIN as i64 } else { i64::MIN });
        (known && x == y).then_some(x)
    }
    pub fn convert_or_least_number(&mut self, r: Value, x: Value) {
        let (from, to) = (self.ty(x), self.ty(r));
        let (d, x) = (self.reg(r), self.reg(x));
        let op = if from == Type::F64 { vop::VCVTTSD2SI } else { vop::VCVTTSS2SI };
        self.v2(op.wide_if(to == Type::I64), 16, d, x);
    }
    pub fn convert_or_least(&mut self, r: Value, x: Value) {
        let (from, to) = (self.ty(x), self.ty(r));
        if from.scalar() == Type::F64 {
            return self.narrow(r, to, x, vop::VCVTTPD2DQ);
        }
        if let Some(above_zero) = self.kept_above_zero(x) {
            for k in 0..self.parts_of(from) {
                let (d, x) = (self.part(r, k), self.part(above_zero, k));
                self.converted_above_zero(self.width(from), d, x);
            }
            return;
        }
        for k in 0..self.parts_of(from) {
            let (d, x) = (self.part(r, k), self.part(x, k));
            self.v2(vop::VCVTTPS2DQ, self.width(from), d, x);
        }
    }
    pub fn kept_above_zero(&self, v: Value) -> Option<Value> {
        let Some(Inst::Bin(BinOp::FMax, x, zero)) = self.def(v) else { return None };
        let own = self.ty(v).scalar() == Type::F32 && self.single(v) && !self.needed(v) && self.def_block(v) == self.cur;
        let nothing_above = floats::Span { nan: false, ..floats::span(self.f, x) }.below(32);
        (own && self.is_zero(zero) && nothing_above).then_some(x)
    }
    pub fn converted_above_zero(&mut self, w: u8, d: VReg, x: VReg) {
        let (t, zero) = (self.vec(w), self.constant(Remat::Zero, w));
        self.v2(vop::VCVTTPS2DQ, w, t, x);
        self.v3(vop::VPMAXSD, w, d, t, zero);
    }
    pub fn select_vec_by_flag(&mut self, r: Value, k: Value, a: Value, b: Value) {
        let ty = self.ty(a);
        if let Some((o, x, y)) = self.min_max_pattern(k, a, b) {
            return self.vec_bin(r, o, x, y);
        }
        if let Some(Inst::Fcmp(c, x, y)) = self.def(k)
            && !ty.is_vector()
            && ty.is_float()
            && self.ty(x) == ty
            && !self.needed(k)
            && self.single(k)
        {
            let f64_ = ty == Type::F64;
            let d = self.reg(r);
            let m = self.vec(16);
            let (c, x, y) = self.turned(c, x, y);
            let xr = self.reg(x);
            let yr = self.vrm(y, ty.bytes() as u8);
            let op = if f64_ { vop::VCMPSD } else { vop::VCMPSS };
            self.push_vrm(MInst { vop: op, imm: Self::fpred(c) as i32, flags: MInst::HAS_IMM, ..MInst::new(Op::V3, 16) }, &[Opnd::reg(m)], &[Opnd::reg(xr)], yr);
            if self.is_zero(b) {
                let t = self.reg(a);
                self.v3(vop::VANDPS, 16, d, m, t);
            } else if self.is_zero(a) {
                let t = self.reg(b);
                self.v3(vop::VANDNPS, 16, d, m, t);
            } else {
                let (t, e) = (self.reg(a), self.reg(b));
                self.v4(if f64_ { vop::VBLENDVPD } else { vop::VBLENDVPS }, 16, d, e, t, m);
            }
            return;
        }
        let n = self.parts_of(ty);
        let t: Vec<VReg> = (0..n).map(|p| self.part(a, p)).collect();
        let e: Vec<VReg> = (0..n).map(|p| self.part(b, p)).collect();
        let d: Vec<VReg> = (0..n).map(|p| self.part(r, p)).collect();
        let mut c = self.cond(k);
        let (mut t, mut e) = (t, e);
        if c == cc::TRUE || c == cc::FALSE {
            for p in 0..n as usize {
                self.copy(d[p], if c == cc::TRUE { t[p] } else { e[p] });
            }
            return;
        }
        if c == cc::EQ_ORD {
            c = cc::NE_UNO;
            std::mem::swap(&mut t, &mut e);
        }
        for p in 0..n as usize {
            self.push(MInst { sub: c, ..MInst::new(Op::VCmov, self.width(ty)) }, &[Opnd::tied(d[p], 1)], &[Opnd::reg(e[p]), Opnd::reg(t[p]).late()]);
        }
    }

    pub fn fma(&mut self, r: Value, a: Value, b: Value, c: Value) {
        let ty = self.ty(a);
        let w = self.width(ty);
        let strip = |s: &Self, v: Value| match s.def(v) {
            Some(Inst::Un(UnOp::FNeg, x)) if !s.needed(v) && s.single(v) => (x, true),
            _ => (v, false),
        };
        let (a, na) = strip(self, a);
        let (b, nb) = strip(self, b);
        let (c, nc) = strip(self, c);
        let kind = ((na ^ nb) as u8) << 1 | nc as u8;
        let scalar = !ty.is_vector();
        let mw = if scalar { ty.bytes() as u8 } else { w };
        let sub = kind | (scalar as u8) << 2 | ((ty.scalar() == Type::F64) as u8) << 3;
        for p in 0..self.parts_of(ty) {
            let d = self.part(r, p);
            let i = MInst { sub, imm: 3, ..MInst::new(Op::Fma, w) };
            let whole = scalar || self.is_whole(ty);
            let pick = [c, b, a].into_iter().position(|v| whole && self.memory_foldable(v));
            match pick {
                Some(j) => {
                    let which = 2 - j;
                    let regs: Vec<VReg> = [a, b, c].into_iter().enumerate().filter(|(n, _)| *n != which).map(|(_, v)| v).collect::<Vec<_>>().into_iter().map(|v| self.reg(v)).collect();
                    let m = match self.splat_of_memory([a, b, c][which]) {
                        Some(x) => Am { each: true, ..self.fold_load(x).unwrap() },
                        None => self.fold_load([a, b, c][which]).unwrap(),
                    };
                    self.push_mem(MInst { imm: which as i32, flags: MInst::READS, ..i }, &[Opnd::tied(d, 3)], &[Opnd::reg(regs[0]), Opnd::reg(regs[1])], m);
                }
                None => {
                    let (x, y, z) = (self.part(a, p), self.part(b, p), self.part(c, p));
                    let o = |s: &Self, v: VReg| if s.out.vregs[v].bytes >= mw { Opnd::mem_ok(v) } else { Opnd::reg(v) };
                    let u = [o(self, x), o(self, y), o(self, z)];
                    self.push(i, &[Opnd::tied(d, 7)], &u);
                }
            }
        }
    }

    pub fn splat(&mut self, r: Value, ty: Type, a: Value) {
        let w = self.width(ty);
        let sb = ty.scalar_bytes();
        if self.constant_bytes(a).is_some() {
            return;
        }
        let first = self.reg(r);
        let through_a_register = self.is_before_avx() && sb < 4;
        if let Some(am) = if through_a_register { None } else { self.fold_load(a) } {
            let op = match ty.scalar() {
                Type::F32 => vop::VBROADCASTSS,
                Type::F64 if w > 16 => vop::VBROADCASTSD,
                Type::F64 => vop::VMOVDDUP,
                _ => lane_op(VBROADCAST, sb),
            };
            self.v2m(op, w, first, Src::M(am));
        } else {
            let x = self.reg(a);
            let x = if ty.is_float() {
                x
            } else {
                let t = self.vec(16);
                self.v2(if sb == 8 { vop::VMOVQ_GPR } else { vop::VMOVD }, 16, t, x);
                t
            };
            let op = match ty.scalar() {
                Type::F32 => vop::VBROADCASTSS,
                Type::F64 if w > 16 => vop::VBROADCASTSD,
                Type::F64 => vop::VMOVDDUP,
                _ => lane_op(VBROADCAST, sb),
            };
            self.v2(op, w, first, x);
        }
        for k in 1..self.parts_of(ty) {
            let d = self.part(r, k);
            self.copy(d, first);
        }
    }

    pub fn extract(&mut self, r: Value, a: Value, lane: u32) {
        let ty = self.ty(a);
        let sb = ty.scalar_bytes();
        let per = 32 / sb;
        let mut x = self.part(a, lane / per);
        let mut lane = lane % per;
        let d = self.reg(r);
        if lane * sb >= 16 {
            x = self.high_half(x);
            lane -= 16 / sb;
        }
        self.extract_low(d, x, lane, ty.scalar());
    }
    pub fn extract_low(&mut self, d: VReg, x: VReg, lane: u32, ty: Type) {
        match (ty, lane) {
            (Type::F32 | Type::F64, 0) => self.as_one(d, x),
            (Type::F64, _) => self.v2i(vop::VPERMILPD, 16, d, x, 1),
            (Type::F32, 1) => self.v2(vop::VMOVSHDUP, 16, d, x),
            (Type::F32, _) => self.v2i(vop::VPERMILPS, 16, d, x, lane as u8),
            (Type::I64 | Type::PTR, 0) => self.vstore_reg(vop::VMOVQ_GPR_ST, 16, d, x),
            (_, 0) => self.vstore_reg(vop::VMOVD_ST, 16, d, x),
            (Type::I64 | Type::PTR, k) => self.vextract(vop::VPEXTRQ_ST, 16, d, x, k as u8),
            (Type::I32, k) => self.vextract(vop::VPEXTRD_ST, 16, d, x, k as u8),
            (Type::I16, k) => self.vextract(vop::VPEXTRW_ST, 16, d, x, k as u8),
            (_, k) => self.vextract(vop::VPEXTRB_ST, 16, d, x, k as u8),
        }
    }
    fn lanes_apart(&self, a: Value, b: Value, lane: u32) -> Option<Vec<Value>> {
        let ty = self.ty(a);
        let count = ty.lanes() as usize;
        if ty.bytes() != 16 || !ty.is_float() || count > 2 && self.load_foldable(b) {
            return None;
        }
        let mut lanes = vec![Value::NONE; count];
        lanes[lane as usize] = b;
        let mut v = a;
        loop {
            match self.takes(v)? {
                Inst::Insert(a, x, k) if lanes[k as usize].is_none() && !self.load_foldable(x) => {
                    lanes[k as usize] = x;
                    v = a;
                }
                Inst::Splat(_, x) if self.constant_bytes(v).is_none() => {
                    let mut left = lanes.iter_mut().filter(|l| l.is_none());
                    *left.next()? = x;
                    return left.next().is_none().then_some(lanes);
                }
                _ => return None,
            }
        }
    }
    fn insert_into_zeros(&mut self, r: Value, a: Value, v: Value, lane: u32) -> bool {
        if self.ty(a) != Type::F32.vec(4) {
            return false;
        }
        let mut lanes = [None; 4];
        lanes[lane as usize] = Some(v);
        let mut from = a;
        while let Some(Inst::Insert(a, x, k)) = self.takes(from) {
            lanes[k as usize].get_or_insert(x);
            from = a;
        }
        let (true, Some(first)) = (from != a && self.is_zero(from), lanes[0]) else { return false };
        let zeros = (0..4).filter(|k| lanes[*k].is_none()).fold(0, |m, k| m | 1 << k);
        let others: Vec<(usize, Value)> = (1..4).filter_map(|k| Some((k, lanes[k]?))).collect();
        let mut x = self.reg(first);
        for (n, &(k, v)) in others.iter().enumerate() {
            let last = n + 1 == others.len();
            let d = if last { self.reg(r) } else { self.vec(16) };
            let y = self.rm(v);
            let imm = (k << 4) as i32 | if last { zeros } else { 0 };
            self.push_vrm(MInst { vop: vop::VINSERTPS, imm, flags: MInst::HAS_IMM, ..MInst::new(Op::V3, 16) }, &[Opnd::reg(d)], &[Opnd::reg(x)], y);
            x = d;
        }
        !others.is_empty()
    }
    pub fn insert_apart(&mut self, r: Value, a: Value, v: Value, lane: u32) -> bool {
        if self.insert_into_zeros(r, a, v, lane) {
            return true;
        }
        let Some(lanes) = self.lanes_apart(a, v, lane) else { return false };
        let d = self.reg(r);
        if let [a, b] = lanes[..] {
            let x = self.reg(a);
            if self.load_foldable(b) {
                let y = self.rm(b);
                self.push_vrm(MInst { vop: vop::VMOVHPD, ..MInst::new(Op::V3, 16) }, &[Opnd::reg(d)], &[Opnd::reg(x)], y);
            } else {
                let y = self.reg(b);
                self.v3(vop::VUNPCKLPD, 16, d, x, y);
            }
            return true;
        }
        let [low, high] = [0, 2].map(|k| {
            let (x, y, t) = (self.reg(lanes[k]), self.reg(lanes[k + 1]), self.vec(16));
            self.v3(vop::VUNPCKLPS, 16, t, x, y);
            t
        });
        self.v3(vop::VUNPCKLPD, 16, d, low, high);
        true
    }
    pub fn insert(&mut self, r: Value, a: Value, v: Value, lane: u32) {
        if self.insert_apart(r, a, v, lane) {
            return;
        }
        let ty = self.ty(a);
        let sb = ty.scalar_bytes();
        let per = 32 / sb;
        for k in 0..self.parts_of(ty) {
            if k != lane / per {
                let (d, x) = (self.part(r, k), self.part(a, k));
                self.copy(d, x);
            }
        }
        let d = self.part(r, lane / per);
        let x = self.part(a, lane / per);
        let lane = lane % per;
        if lane * sb >= 16 {
            let h = self.high_half(x);
            let t = self.vec(16);
            self.insert_low(t, h, v, lane - 16 / sb, ty.scalar());
            self.v3i(vop::VINSERTI128, 32, d, x, t, 1);
        } else if ty.bytes() >= 32 {
            let t = self.vec(16);
            self.insert_low(t, x, v, lane, ty.scalar());
            self.v3i(vop::VPBLENDD, 32, d, x, t, 0x0f);
        } else {
            self.insert_low(d, x, v, lane, ty.scalar());
        }
    }
    pub fn insert_low(&mut self, d: VReg, x: VReg, v: Value, lane: u32, ty: Type) {
        let k = lane as u8;
        match ty {
            Type::F32 => {
                let y = self.rm(v);
                self.push_vrm(MInst { vop: vop::VINSERTPS, imm: (k << 4) as i32, flags: MInst::HAS_IMM, ..MInst::new(Op::V3, 16) }, &[Opnd::reg(d)], &[Opnd::reg(x)], y);
            }
            Type::F64 => {
                let y = self.reg(v);
                if k == 0 {
                    self.v3i(vop::VBLENDPD, 16, d, x, y, 1);
                } else {
                    self.v3(vop::VUNPCKLPD, 16, d, x, y);
                }
            }
            _ => {
                let op = match ty.scalar_bytes() {
                    1 => vop::VPINSRB,
                    2 => vop::VPINSRW,
                    4 => vop::VPINSRD,
                    _ => vop::VPINSRQ,
                };
                let y = self.rm(v);
                self.push_vrm(MInst { vop: op, imm: k as i32, flags: MInst::HAS_IMM, ..MInst::new(Op::V3, 16) }, &[Opnd::reg(d)], &[Opnd::reg(x)], y);
            }
        }
    }

    pub fn shuffle_bytes(&mut self, r: Value, a: Value, b: Value) {
        let ty = self.ty(a);
        for k in 0..self.parts_of(ty) {
            let d = self.part(r, k);
            let x = self.part(a, k);
            let y = self.vrm_part(b, k);
            self.v3m(vop::VPSHUFB, self.width(ty), d, x, y);
        }
    }

    fn sum_with_product(&mut self, r: Value, o: BinOp, a: Value, b: Value) -> bool {
        if o != BinOp::Add {
            return false;
        }
        for (sum, product) in [(a, b), (b, a)] {
            if let Some(Inst::Digest(k @ (DigestOp::MulLow52 | DigestOp::MulHigh52), x, y)) = self.def(product)
                && self.single(product)
                && !self.needed(product)
                && self.def_block(product) == self.cur
            {
                for part in 0..self.parts_of(self.ty(r)) {
                    let (d, sum) = (self.part(r, part), self.part(sum, part));
                    let by = (self.part(x, part), self.part(y, part));
                    self.multiply_52(k, self.width(self.ty(r)), d, sum, by);
                }
                return true;
            }
        }
        false
    }
    fn multiply_52(&mut self, o: DigestOp, w: u8, d: VReg, sum: VReg, by: (VReg, VReg)) {
        let vop = if o == DigestOp::MulLow52 { vop::VPMADD52LUQ } else { vop::VPMADD52HUQ };
        self.push(MInst { vop, ..MInst::new(Op::VTernary, w) }, &[Opnd::tied(d, 1)], &[Opnd::reg(sum), Opnd::reg(by.0).late(), Opnd::reg(by.1).late()]);
    }
    pub fn digest(&mut self, r: Value, o: DigestOp, a: Value, b: Value) {
        let ty = self.ty(a);
        if matches!(o, DigestOp::MulLow52 | DigestOp::MulHigh52) {
            for part in 0..self.parts_of(ty) {
                let none = self.constant(Remat::Zero, self.width(ty));
                let (d, x, y) = (self.part(r, part), self.part(a, part), self.part(b, part));
                self.multiply_52(o, self.width(ty), d, none, (x, y));
            }
            return;
        }
        if matches!(o, DigestOp::ExtractBits | DigestOp::DepositBits) {
            let (d, x) = (self.reg(r), self.reg(a));
            let mask = self.rm(b);
            return self.bmi3(if o == DigestOp::ExtractBits { vop::PEXT } else { vop::PDEP }, ty.bytes() as u8, d, x, mask);
        }
        let (d, x, y) = (self.reg(r), self.reg(a), self.reg(b));
        let (op, imm) = match o {
            DigestOp::ExtractBits | DigestOp::DepositBits | DigestOp::MulLow52 | DigestOp::MulHigh52 => unreachable!(),
            DigestOp::Crc32c => return self.push(MInst::new(Op::Crc32, 8), &[Opnd::tied(d, 1)], &[Opnd::reg(x), Opnd::mem_ok(y)]),
            DigestOp::ShaMsg1 | DigestOp::ShaMsg2 => {
                let i = MInst { sub: 1 + (o == DigestOp::ShaMsg2) as u8, ..MInst::new(Op::Sha, 16) };
                return self.push(i, &[Opnd::tied(d, 1)], &[Opnd::reg(x), Opnd::reg(y).late()]);
            }
            DigestOp::ClmulLow => (vop::VPCLMULQDQ, Some(0x00)),
            DigestOp::ClmulHigh => (vop::VPCLMULQDQ, Some(0x11)),
            DigestOp::AesEnc => (vop::VAESENC, None),
            DigestOp::AesEncLast => (vop::VAESENCLAST, None),
            DigestOp::AesDec => (vop::VAESDEC, None),
            DigestOp::AesDecLast => (vop::VAESDECLAST, None),
            DigestOp::AesKeyed | DigestOp::AesKeyedLast | DigestOp::AesUnkeyed | DigestOp::AesUnkeyedLast | DigestOp::Sha512Msg1 | DigestOp::PackLanes => panic!("{o} has no instruction on this processor"),
        };
        match imm {
            Some(k) => self.v3i(op, self.width(ty), d, x, y, k),
            None => self.v3(op, self.width(ty), d, x, y),
        }
    }
    pub fn sha_rounds(&mut self, r: Value, a: Value, b: Value, c: Value) {
        let (d, x, y, z) = (self.reg(r), self.reg(a), self.reg(b), self.reg(c));
        self.push(MInst::new(Op::Sha, 16), &[Opnd::tied(d, 1)], &[Opnd::reg(x), Opnd::reg(y).late(), Opnd::fixed(z, dream_x64::Reg::v(0)).late()]);
    }

    pub fn reduce(&mut self, r: Value, o: RedOp, a: Value) {
        let ty = self.ty(a);
        let mut parts: Vec<VReg> = (0..self.parts_of(ty)).map(|k| self.part(a, k)).collect();
        while parts.len() > 1 {
            let h = parts.len() / 2;
            for k in 0..h {
                let t = self.vec(32);
                self.reduce_step(o, ty.scalar(), 32, t, parts[k], parts[k + h]);
                parts[k] = t;
            }
            parts.truncate(h);
        }
        self.reduce_reg(r, o, ty, parts[0]);
    }
    pub fn reduce_step(&mut self, o: RedOp, st: Type, w: u8, d: VReg, x: VReg, y: VReg) {
        let bin = if st == Type::B1 { b1_op(o.bin()).unwrap() } else { o.bin() };
        if bin.is_float() {
            self.v3(float_op(bin, st.vec(2)), w, d, x, y);
        } else {
            self.lanes_any(bin, st.scalar_bytes(), w, d, x, y);
        }
    }
    pub fn reduce_reg(&mut self, r: Value, o: RedOp, ty: Type, mut x: VReg) {
        let (sb, st) = (ty.scalar_bytes(), ty.scalar());
        let mut n = ty.bytes().min(32);
        if n == 32 {
            let h = self.high_half(x);
            let t = self.vec(16);
            self.reduce_step(o, st, 16, t, x, h);
            x = t;
            n = 16;
        }
        let d = self.reg(r);
        if o.bin() == BinOp::Add && st == Type::I8 && n >= 8 {
            let z = self.constant(Remat::Zero, 16);
            let t = self.vec(16);
            self.v3(vop::VPSADBW, 16, t, x, z);
            let mut s = t;
            if n == 16 {
                let (h, u) = (self.vec(16), self.vec(16));
                self.v2i(vop::VPSHUFD, 16, h, t, 0xee);
                self.v3(vop::VPADDD, 16, u, t, h);
                s = u;
            }
            return self.vstore_reg(vop::VMOVD_ST, 16, d, s);
        }
        while n > sb {
            n /= 2;
            let h = self.vec(16);
            match n {
                8 => self.v2i(vop::VPSHUFD, 16, h, x, 0xee),
                4 => self.v2i(vop::VPSHUFD, 16, h, x, 0x55),
                2 => self.vshift(VShift::Drl, 16, h, x, 16),
                _ => self.vshift(VShift::Wrl, 16, h, x, 8),
            }
            let t = if n == sb && ty.is_float() { d } else { self.vec(16) };
            self.reduce_step(o, st, 16, t, x, h);
            x = t;
        }
        if !ty.is_float() {
            self.extract_low(d, x, 0, st);
        }
    }
    fn lanes_any(&mut self, o: BinOp, sb: u32, w: u8, d: VReg, x: VReg, y: VReg) {
        if sb == 8 && !self.has(vop::VPMINSQ) && matches!(o, BinOp::SMin | BinOp::SMax | BinOp::UMin | BinOp::UMax) {
            let k = match o {
                BinOp::SMin => Cc::Slt,
                BinOp::SMax => Cc::Sgt,
                BinOp::UMin => Cc::Ult,
                _ => Cc::Ugt,
            };
            let m = self.vec(w);
            self.cmp_part(k, sb, w, m, x, y);
            return self.v4(vop::VBLENDVPD, w, d, y, x, m);
        }
        self.lanes(o, sb, w, d, x, y);
    }

    pub fn float_cast(&mut self, r: Value, o: CastOp, to: Type, a: Value) {
        let from = self.ty(a);
        let d = self.reg(r);
        match o {
            CastOp::Bitcast => {
                if from.is_gpr() == to.is_gpr() {
                    let x = self.reg(a);
                    return self.copy(d, x);
                }
                if to.is_gpr() {
                    let x = self.reg(a);
                    self.vstore_reg(if to.bytes() == 8 { vop::VMOVQ_GPR_ST } else { vop::VMOVD_ST }, 16, d, x);
                } else {
                    let x = self.reg(a);
                    self.v2(if to.bytes() == 8 { vop::VMOVQ_GPR } else { vop::VMOVD }, 16, d, x);
                }
            }
            CastOp::FpExt | CastOp::FpTrunc => {
                let x = self.reg(a);
                self.v3(if o == CastOp::FpExt { vop::VCVTSS2SD } else { vop::VCVTSD2SS }, 16, d, x, x);
            }
            CastOp::SiToFp => {
                let size = if from.bytes() == 8 { 8 } else { 4 };
                let x = if from.bytes() >= 4 { self.rm(a) } else { Src::R(if from == Type::B1 { let t = self.gpr(); self.sext_to(a, 4, t); t } else { self.ext(a, true) }) };
                self.int_to_float(d, x, size, to);
            }
            CastOp::UiToFp => self.uint_to_float(d, a, from, to),
            CastOp::FpToSi | CastOp::FpToUi => self.float_to_int(d, a, from, to, o == CastOp::FpToSi),
            _ => unreachable!(),
        }
    }
    fn int_to_float(&mut self, d: VReg, x: Src, size: u8, to: Type) {
        let z = self.constant(Remat::Zero, 16);
        let op = if to == Type::F64 { vop::VCVTSI2SD } else { vop::VCVTSI2SS }.wide_if(size == 8);
        let i = MInst { vop: op, ..MInst::new(Op::V3, 16) };
        match x {
            Src::R(x) if self.is_before_avx() => self.push(i, &[Opnd::tied(d, 1)], &[Opnd::reg(z), Opnd::mem_ok(x)]),
            Src::M(m) if self.is_before_avx() => self.push_mem(MInst { flags: MInst::READS, ..i }, &[Opnd::tied(d, 1)], &[Opnd::reg(z)], m),
            Src::R(x) => self.push(i, &[Opnd::reg(d)], &[Opnd::reg(z), Opnd::mem_ok(x)]),
            Src::M(m) => self.push_mem(MInst { flags: MInst::READS, ..i }, &[Opnd::reg(d)], &[Opnd::reg(z)], m),
            Src::I(_) => unreachable!(),
        }
    }
    fn uint_to_float(&mut self, d: VReg, a: Value, from: Type, to: Type) {
        if from.bytes() < 8 {
            let x = if from.bytes() == 4 {
                if self.upper_zero(a) {
                    self.reg(a)
                } else {
                    let (x, t) = (self.reg(a), self.gpr());
                    self.mov32(t, x);
                    t
                }
            } else {
                self.ext(a, false)
            };
            return self.int_to_float(d, Src::R(x), 8, to);
        }
        let x = self.reg(a);
        if to == Type::F64 {
            let magic: Vec<u8> = [0x4330_0000u32, 0x4530_0000, 0, 0].iter().flat_map(|v| v.to_le_bytes()).collect();
            let magic = self.rodata(&magic);
            let bias: Vec<u8> = [0x4330_0000_0000_0000u64, 0x4530_0000_0000_0000].iter().flat_map(|v| v.to_le_bytes()).collect();
            let bias = self.rodata(&bias);
            let t: [VReg; 4] = std::array::from_fn(|_| self.vec(16));
            self.v2(vop::VMOVQ_GPR, 16, t[0], x);
            self.v3(vop::VPUNPCKLDQ, 16, t[1], t[0], magic);
            self.v3(vop::VSUBPD, 16, t[2], t[1], bias);
            self.v2i(vop::VPERMILPD, 16, t[3], t[2], 1);
            return self.v3(vop::VADDSD, 16, d, t[3], t[2]);
        }
        let (f, halves, odd) = (self.vec(4), self.gpr(), self.gpr());
        self.int_to_float(f, Src::R(x), 8, to);
        self.push(MInst::new(Op::TwiceTheHalf, 16), &[Opnd::tied(d, 1), Opnd::reg(halves).early(), Opnd::reg(odd).early()], &[Opnd::reg(f), Opnd::reg(x).late()]);
    }
    fn fconst(&mut self, ty: Type, v: f64) -> VReg {
        if ty == Type::F32 { self.rodata(&(v as f32).to_le_bytes()) } else { self.rodata(&v.to_le_bytes()) }
    }
    fn float_to_int(&mut self, d: VReg, a: Value, from: Type, to: Type, signed: bool) {
        let mut x = self.reg(a);
        let mut from = from;
        let bits = to.scalar_bits();
        let direct = converts_directly(self.f, a, to, signed);
        if from == Type::F32 && bits == 32 && !direct {
            let t = self.vec(8);
            self.v3(vop::VCVTSS2SD, 16, t, x, x);
            x = t;
            from = Type::F64;
        }
        let f64_ = from == Type::F64;
        let pick = |a: Vop, b: Vop| if f64_ { b } else { a };
        let fb = from.bytes() as u8;
        let cvtt = pick(vop::VCVTTSS2SI, vop::VCVTTSD2SI);
        if bits == 1 {
            let hi = self.fconst(from, 1.0);
            if signed {
                let lo = self.fconst(from, -1.0);
                self.push_vrm(MInst { vop: pick(vop::VUCOMISS, vop::VUCOMISD), ..MInst::new(Op::VCmp, 16) }, &[], &[Opnd::reg(lo)], Src::R(x));
            } else {
                self.push_vrm(MInst { vop: pick(vop::VUCOMISS, vop::VUCOMISD), ..MInst::new(Op::VCmp, 16) }, &[], &[Opnd::reg(x)], Src::R(hi));
            }
            return self.setcc(Cond::Ae as u8, d);
        }
        if direct {
            return self.v2(cvtt.wide_if(bits == 64 || !signed && bits == 32), 16, d, x);
        }
        if !signed {
            let z = self.constant(Remat::Zero, 16);
            let t = self.vec(fb);
            self.v3(pick(vop::VMAXSS, vop::VMAXSD), 16, t, x, z);
            x = t;
        } else {
            let (m, t) = (self.vec(16), self.vec(fb));
            self.push_vrm(MInst { vop: pick(vop::VCMPSS, vop::VCMPSD), imm: 7, flags: MInst::HAS_IMM, ..MInst::new(Op::V3, 16) }, &[Opnd::reg(m)], &[Opnd::reg(x)], Src::R(x));
            self.v3(vop::VANDPS, 16, t, m, x);
            x = t;
        }
        if bits < 64 {
            let max = if signed { (1u64 << (bits - 1)) - 1 } else { (1u64 << bits) - 1 } as f64;
            let hi = self.fconst(from, max);
            let t = self.vec(fb);
            self.v3(pick(vop::VMINSS, vop::VMINSD), 16, t, x, hi);
            x = t;
            if signed && bits < 32 {
                let lo = self.fconst(from, -((1u64 << (bits - 1)) as f64));
                let t = self.vec(fb);
                self.v3(pick(vop::VMAXSS, vop::VMAXSD), 16, t, x, lo);
                x = t;
            }
            let wide = !signed && bits == 32;
            return self.v2(cvtt.wide_if(wide), 16, d, x);
        }
        let two63 = self.fconst(from, 9223372036854775808.0);
        let ucomi = pick(vop::VUCOMISS, vop::VUCOMISD);
        let lo = self.gpr();
        self.v2(cvtt.wide(), 16, lo, x);
        if signed {
            let max = self.int(i64::MAX);
            self.push_vrm(MInst { vop: ucomi, ..MInst::new(Op::VCmp, 16) }, &[], &[Opnd::reg(x)], Src::R(two63));
            return self.cmov(Cond::Ae as u8, 8, d, lo, max);
        }
        let y = self.vec(fb);
        self.v3(pick(vop::VSUBSS, vop::VSUBSD), 16, y, x, two63);
        let (hi, s, m, o) = (self.gpr(), self.gpr(), self.gpr(), self.gpr());
        self.v2(cvtt.wide(), 16, hi, y);
        self.shift_imm(dream_x64::Shift::Sar, 8, s, lo, 63);
        self.alu_rr(Alu::And, 8, m, s, hi);
        self.alu_rr(Alu::Or, 8, o, lo, m);
        let two64 = self.fconst(from, 18446744073709551616.0);
        let max = self.int(-1);
        self.push_vrm(MInst { vop: ucomi, ..MInst::new(Op::VCmp, 16) }, &[], &[Opnd::reg(x)], Src::R(two64));
        self.cmov(Cond::Ae as u8, 8, d, o, max);
    }

    fn lanes_at(&mut self, a: Value, off: u32) -> VReg {
        let x = self.part(a, off / 32);
        let mut o = off % 32;
        let mut x = x;
        if o >= 16 {
            x = self.high_half(x);
            o -= 16;
        }
        if o == 0 {
            return x;
        }
        let d = self.vec(16);
        self.vshift(VShift::BytesRight, 16, d, x, o as u8);
        d
    }
    pub fn vec_cast(&mut self, r: Value, o: CastOp, to: Type, a: Value) {
        let from = self.ty(a);
        let (fb, tb) = (from.scalar_bytes(), to.scalar_bytes());
        let parts = self.parts_of(to);
        let per = (32 / tb).min(to.lanes());
        let w = self.width(to);
        match o {
            CastOp::Bitcast => {
                if from.is_gpr() || to.is_gpr() || !to.is_vector() || !from.is_vector() {
                    return self.float_cast(r, o, to, a);
                }
                for k in 0..parts {
                    let (d, x) = (self.part(r, k), self.part(a, k));
                    self.as_one(d, x);
                }
            }
            CastOp::Zext | CastOp::Sext if fb == tb => {
                for k in 0..parts {
                    let (d, x) = (self.part(r, k), self.part(a, k));
                    if o == CastOp::Zext {
                        self.copy(d, x);
                    } else {
                        let z = self.constant(Remat::Zero, w);
                        self.v3(vop::VPSUBB, w, d, z, x);
                    }
                }
            }
            CastOp::Zext | CastOp::Sext => {
                let op = |f: u32, t: u32, s: bool| {
                    let i = match (f, t) {
                        (1, 2) => 0,
                        (1, 4) => 1,
                        (1, 8) => 2,
                        (2, 4) => 3,
                        (2, 8) => 4,
                        _ => 5,
                    };
                    if s {
                        [vop::VPMOVSXBW, vop::VPMOVSXBD, vop::VPMOVSXBQ, vop::VPMOVSXWD, vop::VPMOVSXWQ, vop::VPMOVSXDQ][i]
                    } else {
                        [vop::VPMOVZXBW, vop::VPMOVZXBD, vop::VPMOVZXBQ, vop::VPMOVZXWD, vop::VPMOVZXWQ, vop::VPMOVZXDQ][i]
                    }
                };
                let b1_sext = from.scalar() == Type::B1 && o == CastOp::Sext;
                let v = op(fb, tb, o == CastOp::Sext && !b1_sext);
                let source = if to.bytes() >= 16 { self.fold_load(a) } else { None };
                for k in 0..parts {
                    let d = self.part(r, k);
                    let t = if b1_sext { self.vec(w) } else { d };
                    if let Some(m) = source {
                        self.v2m(v, w, t, Src::M(m.offset((k * per * fb) as i32)));
                    } else {
                        let x = self.lanes_at(a, k * per * fb);
                        self.v2(v, w, t, x);
                    }
                    if b1_sext {
                        let z = self.constant(Remat::Zero, w);
                        self.v3(lane_op(VSUB, tb), w, d, z, t);
                    }
                }
            }
            CastOp::Trunc if self.narrow_in_one(r, to, a) => {}
            CastOp::Trunc => {
                let mask: Vec<u32> = (0..to.lanes()).flat_map(|l| (0..tb).map(move |b| l * fb + b)).collect();
                let b1 = to.scalar() == Type::B1;
                for k in 0..parts {
                    let d = self.part(r, k);
                    let t = if b1 { self.vec(w) } else { d };
                    let n = to.bytes().min(32) as usize;
                    let m = &mask[k as usize * 32..][..n];
                    let m: Vec<Option<(VReg, u8)>> = m.iter().map(|&i| Some((self.part(a, i / 32), (i % 32) as u8))).collect();
                    self.shuffle_part(t, &m);
                    if b1 {
                        let one = self.splat_bytes(&[1], w);
                        self.v3(vop::VPAND, w, d, t, one);
                    }
                }
            }
            CastOp::SiToFp if from.scalar() == Type::I32 && tb == 4 => {
                for k in 0..parts {
                    let d = self.part(r, k);
                    let x = self.vrm_part(a, k);
                    self.v2m(vop::VCVTDQ2PS, w, d, x);
                }
            }
            CastOp::SiToFp if from.scalar() == Type::I32 => {
                let source = self.fold_load(a);
                for k in 0..parts {
                    let d = self.part(r, k);
                    if let Some(m) = source {
                        self.v2m(vop::VCVTDQ2PD, w, d, Src::M(m.offset((k * per * 4) as i32)));
                        continue;
                    }
                    let x = self.lanes_at(a, k * per * 4);
                    self.v2(vop::VCVTDQ2PD, w, d, x);
                }
            }
            CastOp::UiToFp if from.scalar() == Type::I32 && tb == 8 => {
                let magic = self.splat_bytes(&0x4330_0000_0000_0000u64.to_le_bytes(), w);
                for k in 0..parts {
                    let d = self.part(r, k);
                    let x = self.lanes_at(a, k * per * 4);
                    let (t, u) = (self.vec(w), self.vec(w));
                    self.v2(vop::VPMOVZXDQ, w, t, x);
                    self.v3(vop::VPOR, w, u, t, magic);
                    self.v3(vop::VSUBPD, w, d, u, magic);
                }
            }
            CastOp::FpExt => {
                let source = self.fold_load(a);
                for k in 0..parts {
                    let d = self.part(r, k);
                    if let Some(m) = source {
                        self.v2m(vop::VCVTPS2PD, w, d, Src::M(m.offset((k * per * 4) as i32)));
                    } else {
                        let x = self.lanes_at(a, k * per * 4);
                        self.v2(vop::VCVTPS2PD, w, d, x);
                    }
                }
            }
            CastOp::FpTrunc => self.narrow(r, to, a, vop::VCVTPD2PS),
            CastOp::FpToSi if to.scalar() == Type::I32 && floats::span(self.f, a).below(32) => self.convert_or_least(r, a),
            CastOp::FpToSi if from.scalar() == Type::F32 && to.scalar() == Type::I32 => {
                let lim = self.splat_bytes(&2147483648f32.to_le_bytes(), w);
                for k in 0..parts {
                    let d = self.part(r, k);
                    let x = self.part(a, k);
                    let t: [VReg; 4] = std::array::from_fn(|_| self.vec(w));
                    self.v2(vop::VCVTTPS2DQ, w, t[0], x);
                    if self.is_before_avx() {
                        self.v3i(vop::VCMPPS, w, t[1], lim, x, 2);
                    } else {
                        self.v3i(vop::VCMPPS, w, t[1], x, lim, 29);
                    }
                    self.v3(vop::VPXOR, w, t[2], t[0], t[1]);
                    self.v3i(vop::VCMPPS, w, t[3], x, x, 7);
                    self.v3(vop::VPAND, w, d, t[2], t[3]);
                }
            }
            CastOp::FpToSi if from.scalar() == Type::F64 && to.scalar() == Type::I32 => self.narrow_halves(r, to, a, |s, w, d, x| {
                let hi = s.splat_bytes(&2147483647f64.to_le_bytes(), w);
                let (m, t, u) = (s.vec(w), s.vec(w), s.vec(w));
                s.v3i(vop::VCMPPD, w, m, x, x, 7);
                s.v3(vop::VPAND, w, t, m, x);
                s.v3(vop::VMINPD, w, u, t, hi);
                s.v2(vop::VCVTTPD2DQ, w, d, u);
            }),
            _ => panic!("vector {o} {from} to {to} must be expanded"),
        }
    }
    fn narrow(&mut self, r: Value, to: Type, a: Value, op: Vop) {
        if self.is_whole(self.ty(a)) {
            let (d, x) = (self.reg(r), self.rm(a));
            return self.v2m(op, self.width(self.ty(a)), d, x);
        }
        self.narrow_halves(r, to, a, |s, w, d, x| s.v2(op, w, d, x));
    }

    fn narrow_halves(&mut self, r: Value, to: Type, a: Value, f: impl Fn(&mut Self, u8, VReg, VReg)) {
        let from = self.ty(a);
        if self.parts_of(from) == 1 {
            let (d, x) = (self.reg(r), self.reg(a));
            return f(self, self.width(from), d, x);
        }
        for k in 0..self.parts_of(to) {
            let d = self.part(r, k);
            let (x, y) = (self.part(a, 2 * k), self.part(a, 2 * k + 1));
            let (l, h) = (self.vec(16), self.vec(16));
            f(self, 32, l, x);
            f(self, 32, h, y);
            self.v3i(vop::VINSERTI128, 32, d, l, h, 1);
        }
    }
}
