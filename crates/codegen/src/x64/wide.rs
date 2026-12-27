use crate::expand::b1_op;
use crate::isel::*;
use super::{MInst, Op, X64};
use crate::x64::vector::*;
use crate::mir::*;
use dream_base::BitSet;
use dream_cpu::{Cpu, Feature, Features};
use dream_ir::*;
use dream_x64::asm::{Cond, L, VShift, Vop, vop, vop::*};

pub const MASKS: Features = Features::of(&[Feature::Avx512f, Feature::Avx512dq, Feature::Avx512bw, Feature::Avx512vl]);
pub fn has_masks(cpu: &Cpu) -> bool {
    MASKS.minus(cpu.features).is_empty()
}

const BLEND: [Vop; 4] = [VPBLENDMB, VPBLENDMW, VPBLENDMD, VPBLENDMQ];
const MOVE: [Vop; 4] = [VMOVDQU8, VMOVDQU16, VMOVDQU32, VMOVDQU64];
const MOVE_TO_MEMORY: [Vop; 4] = [VMOVDQU8_ST, VMOVDQU16_ST, VMOVDQU32_ST, VMOVDQU64_ST];
const COMPARE: [Vop; 4] = [VPCMPB_K, VPCMPW_K, VPCMPD_K, VPCMPQ_K];
const COMPARE_UNSIGNED: [Vop; 4] = [VPCMPUB_K, VPCMPUW_K, VPCMPUD_K, VPCMPUQ_K];
const ANY_BIT: [Vop; 4] = [VPTESTMB, VPTESTMW, VPTESTMD, VPTESTMQ];
const NO_BIT: [Vop; 4] = [VPTESTNMB, VPTESTNMW, VPTESTNMD, VPTESTNMQ];
const TO_VECTOR: [Vop; 4] = [VPMOVM2B, VPMOVM2W, VPMOVM2D, VPMOVM2Q];
const FROM_VECTOR: [Vop; 4] = [VPMOVB2M, VPMOVW2M, VPMOVD2M, VPMOVQ2M];
const SPLAT_GPR: [Vop; 4] = [VPBROADCASTB_GPR, VPBROADCASTW_GPR, VPBROADCASTD_GPR, VPBROADCASTQ_GPR];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Logic {
    And,
    AndNot,
    Or,
    Xor,
    Xnor,
}

fn by_lanes(ops: [Vop; 4], lanes: u32) -> Vop {
    ops[(lanes.max(8) / 8).trailing_zeros() as usize]
}
fn ones(lanes: u32) -> u64 {
    u64::MAX >> (64 - lanes)
}

fn constant_mask(f: &Function, v: Value) -> Option<u64> {
    let ty = f.ty(v);
    if !ty.is_vector() || ty.lanes() > 64 || ty.is_float() {
        return None;
    }
    let boolean = ty.scalar() == Type::B1;
    match f.def_inst(v)? {
        Inst::Splat(_, x) => match f.as_iconst(x)? {
            0 => Some(0),
            c if boolean && c & 1 != 0 || !boolean && c << (64 - ty.scalar_bits()) >> (64 - ty.scalar_bits()) == -1 => Some(ones(ty.lanes())),
            c if boolean && c & 1 == 0 => Some(0),
            _ => None,
        },
        Inst::Vconst(_, c) => {
            let on = if boolean { 1 } else { 0xff };
            f.consts[c].chunks(ty.scalar_bytes() as usize).enumerate().try_fold(0u64, |m, (k, l)| {
                if l.iter().all(|b| *b == on) {
                    Some(m | 1 << k)
                } else if l.iter().all(|b| *b == 0) {
                    Some(m)
                } else {
                    None
                }
            })
        }
        _ => None,
    }
}

#[derive(Clone, Copy)]
enum Taken {
    Lanes(Value, u32),
    Halves(Value, Value),
}

fn taken(f: &Function, a: Value, b: Value, picks: &[u8]) -> Option<Taken> {
    let n = f.ty(a).lanes() as usize;
    let whole = |p: &[u8]| {
        let (first, last) = (p[0] as usize, p[0] as usize + p.len() - 1);
        let row = p.iter().enumerate().all(|(k, x)| *x as usize == first + k);
        (row && first / n == last / n).then_some((if first < n { a } else { b }, (first % n) as u32))
    };
    if let Some((v, at)) = whole(picks) {
        return Some(Taken::Lanes(v, at));
    }
    if picks.len() != 2 * n {
        return None;
    }
    let (low, high) = (whole(&picks[..n])?, whole(&picks[n..])?);
    Some(Taken::Halves(low.0, high.0))
}

pub fn mask_values(f: &Function) -> BitSet {
    let n = f.values.len();
    let mut incoming: Vec<Vec<Value>> = vec![vec![]; n];
    let mut fixed = BitSet::new(n);
    f.blocks[Function::ENTRY].params.iter().for_each(|p| _ = fixed.insert(p.0 as usize));
    for b in f.blocks.ids() {
        f.successors(b, |t| {
            let params = &f.blocks[t.block].params;
            let lead = params.len() - t.args.len();
            params[..lead].iter().for_each(|p| _ = fixed.insert(p.0 as usize));
            params[lead..].iter().zip(&f.vals[t.args]).for_each(|(p, a)| incoming[p.0 as usize].push(*a));
        });
    }
    let mut set = BitSet::new(n);
    let maskable = |ty: Type| ty.is_vector() && ty.is_int() && ty.lanes() <= 64;
    let mut list: Vec<Value> = f.values.ids().filter(|v| maskable(f.ty(*v)) && !fixed.contains(v.0 as usize)).collect();
    list.iter().for_each(|v| _ = set.insert(v.0 as usize));
    let holds = |v: Value, set: &BitSet| {
        let is = |v: Value| set.contains(v.0 as usize);
        let boolean = f.ty(v).scalar() == Type::B1;
        let Some(op) = f.def_inst(v) else { return incoming[v.0 as usize].iter().all(|a| is(*a)) };
        match op {
            Inst::Vconst(..) | Inst::Splat(..) => constant_mask(f, v).is_some(),
            Inst::Cmp(_, a, _) | Inst::Fcmp(_, a, _) => f.ty(a).is_vector(),
            Inst::Bin(o, a, b) => is(a) && is(b) && if boolean { b1_op(o).is_some() } else { matches!(o, BinOp::And | BinOp::Or | BinOp::Xor | BinOp::AndNot) },
            Inst::Un(UnOp::Not, a) => is(a),
            Inst::Select(k, a, b) => f.ty(k).is_vector() && is(a) && is(b),
            Inst::Cast(CastOp::Sext, _, a) => is(a),
            Inst::Cast(CastOp::Trunc, _, a) => boolean || is(a),
            Inst::Shuffle(a, b, m) => match taken(f, a, b, &f.consts[m]) {
                Some(Taken::Lanes(v, _)) => is(v),
                Some(Taken::Halves(x, y)) => is(x) && is(y),
                None => false,
            },
            _ => false,
        }
    };
    loop {
        let before = list.len();
        list.retain(|v| {
            let keep = holds(*v, &set);
            if !keep {
                set.remove(v.0 as usize);
            }
            keep
        });
        if list.len() == before {
            return set;
        }
    }
}

pub fn unclean_masks(f: &Function, masks: &BitSet) -> BitSet {
    let mut unclean = BitSet::new(f.values.len());
    for n in f.insts.iter().filter(|n| matches!(n.op, Inst::Shuffle(..)) && masks.contains(n.first.0 as usize) && f.ty(n.first).lanes() < 8) {
        unclean.insert(n.first.0 as usize);
    }
    let mut left = unclean.clone();
    let mut cleaned = |v: Value| _ = left.remove(v.0 as usize);
    for b in f.blocks.ids() {
        for i in &f.blocks[b].insts {
            match f.insts[*i].op {
                Inst::Select(_, x, y) if f.ty(x).bytes() >= 16 && !masks.contains(f.insts[*i].first.0 as usize) => [x, y].into_iter().for_each(&mut cleaned),
                Inst::Bin(BinOp::And, x, y) if masks.contains(f.insts[*i].first.0 as usize) && [x, y].iter().any(|v| !unclean.contains(v.0 as usize)) => {}
                op => f.operands(&op, &mut cleaned),
            }
        }
        f.term_operands(&f.blocks[b].term, &mut cleaned);
    }
    left
}

pub fn changes_lanes_of_masks(f: &Function) -> bool {
    let chooses = |n: &InstNode| matches!(n.op, Inst::Select(k, a, _) if f.ty(k).is_vector() && f.ty(a).is_vector());
    let resizes = |n: &InstNode| matches!(n.op, Inst::Cast(CastOp::Sext | CastOp::Trunc, _, a) if f.ty(a).is_vector() && f.ty(a).is_int());
    if !f.insts.iter().any(chooses) || !f.insts.iter().any(resizes) {
        return false;
    }
    let masks = mask_values(f);
    f.insts.iter().any(|n| resizes(n) && matches!(n.op, Inst::Cast(_, _, a) if masks.contains(a.0 as usize) && f.ty(a).scalar() != Type::B1) && masks.contains(n.first.0 as usize))
}

fn masked_form(i: &MInst, sb: u32) -> Option<Vop> {
    if i.op == Op::VShift {
        let lane = match i.sub & 15 {
            1 => 2,
            2 => 4,
            _ => 8,
        };
        let bytes = i.sub == VShift::BytesLeft as u8 || i.sub == VShift::BytesRight as u8;
        let quad = i.sub == VShift::RotateQ as u8 || i.sub == VShift::Qra as u8;
        let lane = if quad { 8 } else { lane };
        return (!bytes && lane == sb).then_some(i.vop);
    }
    if i.op == Op::Fma {
        return (i.sub & 4 == 0 && sb == if i.sub & 8 != 0 { 8 } else { 4 }).then_some(i.vop);
    }
    if !matches!(i.op, Op::V2 | Op::V3 | Op::VTernary | Op::VStore) || i.op == Op::VStore && i.ndefs == 0 {
        return None;
    }
    let lane = match i.vop {
        VPAND | VPOR | VPXOR | VPANDN if sb == 4 => 4,
        VPAND => return (sb == 8).then_some(VPANDQ),
        VPOR => return (sb == 8).then_some(VPORQ),
        VPXOR => return (sb == 8).then_some(VPXORQ),
        VPANDN => return (sb == 8).then_some(VPANDNQ),
        VPTERNLOGD if sb >= 4 => return Some(if sb == 8 { VPTERNLOGQ } else { i.vop }),
        VMOVUPS if i.size >= 16 && i.has(MInst::HAS_MEM) => return Some(lane_op(MOVE, sb)),
        VPADDB | VPSUBB | VPADDSB | VPADDUSB | VPSUBSB | VPSUBUSB | VPMINSB | VPMINUB | VPMAXSB | VPMAXUB | VPABSB | VPSHUFB | VGF2P8AFFINEQB | VPOPCNTB | VPBROADCASTB | VPBROADCASTB_GPR | VPERMB | VPERMT2B | VPUNPCKLBW
        | VPUNPCKHBW | VPACKSSWB | VPACKUSWB | VPALIGNR | VPMOVWB_ST | VPMOVDB_ST | VPMOVQB_ST | VPMOVUSWB_ST | VPMOVUSDB_ST | VPMOVSWB_ST | VPMOVSDB_ST => 1,
        VPADDW | VPSUBW | VPADDSW | VPADDUSW | VPSUBSW | VPSUBUSW | VPMINSW | VPMINUW | VPMAXSW | VPMAXUW | VPABSW | VPMULLW | VPMULHW | VPMULHUW | VPSLLVW | VPSRLVW | VPSRAVW | VPOPCNTW | VPBROADCASTW
        | VPBROADCASTW_GPR | VPERMW | VPERMT2W | VPUNPCKLWD | VPUNPCKHWD | VPACKSSDW | VPACKUSDW | VPMADDUBSW | VPMOVSXBW | VPMOVZXBW | VPMOVDW_ST | VPMOVQW_ST | VPMOVUSDW_ST | VPMOVSDW_ST => 2,
        VPADDD | VPSUBD | VPMINSD | VPMINUD | VPMAXSD | VPMAXUD | VPABSD | VPMULLD | VPSLLVD | VPSRLVD | VPSRAVD | VPROLVD | VPRORVD | VPOPCNTD | VPLZCNTD | VPBROADCASTD | VPBROADCASTD_GPR | VBROADCASTSS
        | VPERMD | VPERMT2D | VALIGND | VPSHUFD | VPUNPCKLDQ | VPUNPCKHDQ | VPMADDWD | VPMOVSXBD | VPMOVSXWD | VPMOVZXBD | VPMOVZXWD | VPMOVQD_ST | VADDPS | VSUBPS | VMULPS | VDIVPS | VMINPS | VMAXPS
        | VSQRTPS | VROUNDPS | VANDPS | VANDNPS | VORPS | VXORPS | VSHUFPS | VCVTDQ2PS | VCVTUDQ2PS | VCVTTPS2DQ => 4,
        VPADDQ | VPSUBQ | VPMINSQ | VPMINUQ | VPMAXSQ | VPMAXUQ | VPABSQ | VPMULLQ | VPMULDQ | VPMULUDQ | VPSLLVQ | VPSRLVQ | VPSRAVQ | VPROLVQ | VPRORVQ | VPOPCNTQ | VPLZCNTQ | VPBROADCASTQ
        | VPBROADCASTQ_GPR | VPERMQ | VPERMQV | VPERMT2Q | VALIGNQ | VPUNPCKLQDQ | VPUNPCKHQDQ | VPMOVSXBQ | VPMOVSXWQ | VPMOVSXDQ | VPMOVZXBQ | VPMOVZXWQ | VPMOVZXDQ | VADDPD | VSUBPD | VMULPD | VDIVPD
        | VMINPD | VMAXPD | VSQRTPD | VROUNDPD | VSHUFPD | VCVTQQ2PD | VCVTUQQ2PD | VCVTDQ2PD | VCVTUDQ2PD | VCVTPS2PD | VBROADCASTSD => 8,
        _ => return None,
    };
    (lane == sb).then_some(i.vop)
}

const MOST_IN_A_CHAIN: usize = 3;

impl Isel<'_, X64> {
    pub fn knew(&mut self) -> VReg {
        self.out.vreg(Class::Mask, 8)
    }
    fn mask_const(&mut self, bits: u64, lanes: u32) -> VReg {
        if bits == 0 {
            return self.constant(Remat::Lanes(0), 8);
        }
        if lanes >= 8 && bits == ones(lanes) {
            return self.constant(Remat::Lanes(lanes as u8), 8);
        }
        let off = self.out.rodata.add(&bits.to_le_bytes());
        self.constant(Remat::Rodata { off, load: ConstLoad::Mask }, 8)
    }
    pub fn is_mask(&self, v: Value) -> bool {
        self.masks.contains(v.0 as usize)
    }
    pub fn mask(&mut self, v: Value) -> VReg {
        let known = self.kmap[v.0 as usize];
        if known.is_some() {
            return known;
        }
        let r = match constant_mask(self.f, v) {
            Some(bits) => self.mask_const(bits, self.ty(v).lanes()),
            None => match self.same_mask(v) {
                Some(x) => self.mask(x),
                None => self.knew(),
            },
        };
        self.kmap[v.0 as usize] = r;
        r
    }
    fn same_mask(&self, v: Value) -> Option<Value> {
        let x = match self.def(v).filter(|_| self.is_mask(v))? {
            Inst::Cast(_, _, a) => a,
            Inst::Shuffle(a, b, m) if self.ty(v).lanes() >= 8 => match taken(self.f, a, b, &self.f.consts[m])? {
                Taken::Lanes(x, 0) => x,
                _ => return None,
            },
            _ => return None,
        };
        self.is_mask(x).then_some(x)
    }
    fn mask_of_access(&mut self, m: Value, ty: Type) -> VReg {
        let k = self.mask(m);
        if ty.bytes() >= 16 || ty.lanes() < 8 {
            return k;
        }
        let (d, all) = (self.knew(), self.mask_const(ones(ty.lanes()), ty.lanes()));
        self.k3(Logic::And, ty.lanes(), d, k, all);
        d
    }
    fn k3(&mut self, o: Logic, lanes: u32, d: VReg, a: VReg, b: VReg) {
        let ops = match o {
            Logic::And => [KANDB, KANDW, KANDD, KANDQ],
            Logic::AndNot => [KANDNB, KANDNW, KANDND, KANDNQ],
            Logic::Or => [KORB, KORW, KORD, KORQ],
            Logic::Xor => [KXORB, KXORW, KXORD, KXORQ],
            Logic::Xnor => [KXNORB, KXNORW, KXNORD, KXNORQ],
        };
        let (a, b) = if o == Logic::AndNot { (b, a) } else { (a, b) };
        self.push(MInst { vop: by_lanes(ops, lanes), ..MInst::new(Op::V3, 32) }, &[Opnd::reg(d)], &[Opnd::reg(a), Opnd::reg(b)]);
    }
    fn knot(&mut self, lanes: u32, d: VReg, a: VReg) {
        if lanes < 8 {
            let all = self.mask_const(ones(lanes), lanes);
            return self.k3(Logic::AndNot, lanes, d, all, a);
        }
        self.v2(by_lanes([KNOTB, KNOTW, KNOTD, KNOTQ], lanes), 16, d, a);
    }
    fn take_lanes(&mut self, d: VReg, k: VReg, from: u32, at: u32, lanes: u32) {
        if lanes >= 8 || at + lanes == from {
            return self.v2i(by_lanes([KSHIFTRB, KSHIFTRW, KSHIFTRD, KSHIFTRQ], from), 16, d, k, at as u8);
        }
        let all = self.mask_const(ones(lanes), lanes);
        if at == 0 {
            return self.k3(Logic::And, lanes, d, k, all);
        }
        let t = self.knew();
        self.v2i(by_lanes([KSHIFTRB, KSHIFTRW, KSHIFTRD, KSHIFTRQ], from), 16, t, k, at as u8);
        self.k3(Logic::And, lanes, d, t, all);
    }
    fn within(&mut self, ty: Type) -> Option<VReg> {
        (ty.bytes() < 16).then(|| self.mask_const(ones(ty.lanes()), ty.lanes()))
    }

    fn push_masked(&mut self, i: MInst, d: VReg, uses: &[Opnd], src: Src, k: VReg, pass: Option<VReg>) {
        let mut all = uses.to_vec();
        let mut i = MInst { mmask: NO_OPND, ..i };
        match src {
            Src::R(r) => all.push(Opnd::reg(r)),
            Src::M(am) => {
                if let Some(b) = am.base {
                    i.mbase = 1 + all.len() as u8;
                    all.push(Opnd::reg(b));
                }
                if let Some(x) = am.index {
                    i.mindex = 1 + all.len() as u8;
                    all.push(Opnd::reg(x));
                }
                i.mscale = am.scale;
                i.msym = am.sym;
                i.mtarget = am.target;
                i.disp = am.disp;
                i.alias = am.alias;
                i.flags |= MInst::HAS_MEM | MInst::READS | if am.each { MInst::EACH } else { 0 };
            }
            Src::I(_) => unreachable!(),
        }
        self.push(i, &[Opnd::reg(d)], &all);
        self.mask_last(k, pass);
    }
    fn mask_last(&mut self, k: VReg, pass: Option<VReg>) {
        let i = self.group.last_mut().unwrap();
        debug_assert_eq!(i.range().end, self.out.ops.len());
        i.mmask = i.n() as u8;
        self.out.ops.push(Opnd::reg(k));
        i.nuses += 1;
        let first = i.ops as usize;
        let defs = i.ndefs as usize;
        if self.out.vregs[self.out.ops[first].v].class == Class::Mask {
            return;
        }
        let Some(p) = pass else {
            i.flags |= MInst::ZERO;
            return;
        };
        let n = i.n();
        let d = self.out.ops[first];
        if d.con == Con::Tied {
            let at = (0..n - defs).find(|j| d.arg >> j & 1 != 0 && self.out.ops[first + defs + j].v == p).unwrap();
            self.out.ops[first] = Opnd::tied(d.v, 1 << at);
            self.out.ops[first + defs + at].flags &= !Opnd::MEM_OK;
        } else {
            self.out.ops[first] = Opnd::tied(d.v, 1 << (n - defs));
            self.out.ops.push(Opnd::reg(p));
            i.nuses += 1;
        }
        let end = i.range().end;
        for o in &mut self.out.ops[first + defs..end] {
            if o.v != p && self.out.vregs[o.v].class == Class::Vec {
                *o = o.late();
            }
        }
    }
    fn patch_last(&mut self, t: VReg, d: VReg, k: VReg, pass: Option<VReg>, sb: u32) -> bool {
        let Some(i) = self.group.last().copied() else { return false };
        if i.ndefs != 1 || i.mmask != NO_OPND || self.out.ops[i.ops as usize].v != t || i.range().end != self.out.ops.len() || i.nuses > 6 {
            return false;
        }
        let Some(vop) = masked_form(&i, sb) else { return false };
        if i.has(MInst::EACH) && i.op != Op::Fma && vop.lane_for_each() != i.vop.lane_for_each() {
            return false;
        }
        let def = self.out.ops[i.ops as usize];
        if def.con == Con::Tied
            && let Some(p) = pass
            && !(0..i.nuses as usize).any(|j| def.arg >> j & 1 != 0 && self.out.ops[i.ops as usize + 1 + j].v == p)
        {
            return false;
        }
        self.group.last_mut().unwrap().vop = vop;
        self.out.ops[i.ops as usize].v = d;
        self.mask_last(k, pass);
        true
    }
    fn masks_with_its_source(&self, a: Value) -> bool {
        self.single(a) && !self.needed(a) && !self.is_mask(a) && !self.load_foldable(a) && matches!(self.def(a), Some(Inst::Bin(..) | Inst::Un(..) | Inst::Fma(..) | Inst::Cast(..) | Inst::Splat(..) | Inst::Shuffle(..)))
    }
    fn beneath_bitcast(&self, a: Value) -> Option<Value> {
        match self.def(a) {
            Some(Inst::Cast(CastOp::Bitcast, _, x)) if self.ty(x).is_vector() && self.masks_with_its_source(a) => Some(x),
            _ => None,
        }
    }
    fn beneath_bitcasts(&mut self, a: Value) -> Value {
        let before = self.folding.len();
        let mut from = a;
        while let Some(x) = self.beneath_bitcast(from) {
            self.mark_folding(from);
            from = x;
        }
        if self.masks_with_its_source(from) && self.can_sink_value(from) {
            return from;
        }
        self.folding.truncate(before);
        a
    }
    fn masked_into(&mut self, d: VReg, a: Value, k: VReg, pass: Option<VReg>) {
        let ty = self.ty(a);
        let (w, sb) = (self.width(ty), ty.scalar_bytes());
        let from = self.beneath_bitcasts(a);
        if self.masks_with_its_source(from) {
            let t = self.reg(from);
            if !self.out.vregs[t].is_remat() && self.try_sink(from) {
                if !self.patch_last(t, d, k, pass, sb) {
                    self.blend_by(sb, w, d, k, pass, Src::R(t));
                }
                return;
            }
        }
        let s = self.vrm_part(a, 0);
        self.blend_by(sb, w, d, k, pass, s);
    }
    fn blend_by(&mut self, sb: u32, w: u8, d: VReg, k: VReg, pass: Option<VReg>, s: Src) {
        match pass {
            None => self.push_masked(MInst { vop: lane_op(MOVE, sb), ..MInst::new(Op::V2, w) }, d, &[], s, k, None),
            Some(p) => {
                let mut uses = vec![Opnd::reg(p)];
                let i = MInst { vop: lane_op(BLEND, sb), ..MInst::new(Op::V3, w) };
                match s {
                    Src::R(r) => {
                        uses.extend([Opnd::reg(r), Opnd::reg(k)]);
                        self.push(MInst { mmask: 3, ..i }, &[Opnd::reg(d)], &uses);
                    }
                    Src::M(am) => {
                        self.push_mem(MInst { flags: MInst::READS, ..i }, &[Opnd::reg(d)], &uses, am);
                        let last = self.group.last_mut().unwrap();
                        last.mmask = last.n() as u8;
                        last.nuses += 1;
                        self.out.ops.push(Opnd::reg(k));
                    }
                    Src::I(_) => unreachable!(),
                }
            }
        }
    }
    pub fn v3_where(&mut self, op: Vop, w: u8, d: VReg, a: VReg, b: VReg, kept: u64, lanes: u32) {
        let k = self.mask_const(kept, lanes);
        self.v3(op, w, d, a, b);
        self.mask_last(k, None);
    }
    pub fn v3_where_no_bit(&mut self, i: MInst, d: Opnd, uses: &[Opnd], at: VReg, bits: u8) {
        let (k, bits) = (self.knew(), self.splat_bytes(&[bits], i.size));
        self.v3(VPTESTNMB, i.size, k, at, bits);
        self.push(i, &[d], uses);
        self.mask_last(k, None);
    }
    pub fn shift_const_over(&mut self, o: BinOp, sb: u32, w: u8, d: VReg, x: VReg, n: u8, bits: u64, under: VReg) {
        let k = self.mask_const(bits, w as u32 / sb);
        self.shift_const(o, sb, w, d, x, n);
        self.mask_last(k, Some(under));
    }
    pub fn odd_words_over(&mut self, w: u8, d: VReg, x: VReg, odd: VReg) {
        let even = self.mask_const(0x5555 & (1 << (w / 4)) - 1, w as u32 / 4);
        self.odd_words(w, d, x);
        self.mask_last(even, Some(odd));
    }
    pub fn blend_const(&mut self, sb: u32, w: u8, d: VReg, a: VReg, b: VReg, bits: u64) {
        let k = self.mask_const(bits, w as u32 / sb);
        self.blend_by(sb, w, d, k, Some(a), Src::R(b));
    }

    fn to_vector(&mut self, ty: Type, d: VReg, k: VReg) {
        let w = self.width(ty);
        if ty.scalar() == Type::B1 {
            let one = self.splat_bytes(&[1], w);
            return self.blend_by(1, w, d, k, None, Src::R(one));
        }
        self.v2(lane_op(TO_VECTOR, ty.scalar_bytes()), w, d, k);
    }
    fn from_vector(&mut self, ty: Type, d: VReg, x: VReg) {
        let w = self.width(ty);
        let limit = self.within(ty);
        if ty.scalar() == Type::B1 {
            self.v3(VPTESTMB, w, d, x, x);
            if let Some(k) = limit {
                self.mask_last(k, None);
            }
            return;
        }
        let t = if limit.is_some() { self.knew() } else { d };
        self.v2(lane_op(FROM_VECTOR, ty.scalar_bytes()), w, t, x);
        if let Some(k) = limit {
            self.k3(Logic::And, ty.lanes(), d, t, k);
        }
    }
    pub fn convert_params(&mut self, b: Block) {
        for k in 0..self.f.blocks[b].params.len() {
            let p = self.f.blocks[b].params[k];
            if self.is_mask(p) && self.in_vector(p) {
                self.mask(p);
            } else if !self.is_mask(p) && self.in_mask(p) {
                self.reg(p);
            }
            self.convert(p);
        }
    }
    fn convert(&mut self, v: Value) {
        if self.in_vector(v) && self.in_mask(v) {
            let (x, k) = (self.reg(v), self.mask(v));
            if self.is_mask(v) { self.to_vector(self.ty(v), x, k) } else { self.from_vector(self.ty(v), k, x) }
        }
    }

    pub fn wide_inst(&mut self, i: InstId) {
        let node = &self.f.insts[i];
        let r = node.first;
        let results: Vec<Value> = node.results().collect();
        if results.len() == 1 && self.is_mask(r) {
            if constant_mask(self.f, r).is_none() {
                let d = self.mask(r);
                if self.same_mask(r).is_none() {
                    self.mask_inst(d, r, node.op);
                }
                self.convert(r);
            }
            return;
        }
        if results.len() == 1 && self.in_mask(r) && !self.in_vector(r) && self.tested_bit(r, node.op) {
            return;
        }
        for v in &results {
            if self.in_mask(*v) {
                self.reg(*v);
            }
        }
        if !self.wide_vector_inst(r, node.op) {
            self.plain_inst(i);
        }
        results.into_iter().for_each(|v| self.convert(v));
    }

    fn tested_bit(&mut self, v: Value, op: Inst) -> bool {
        let ty = self.ty(v);
        if ty.scalar() == Type::B1 || !ty.is_vector() {
            return false;
        }
        let Some((x, n)) = self.shifted_left(op) else { return false };
        let (w, sb) = (self.width(ty), ty.scalar_bytes());
        let (d, within) = (self.mask(v), self.within(ty));
        let x = self.reg(x);
        let bit = self.splat_bytes(&(1u64 << (8 * sb - 1 - n)).to_le_bytes()[..sb as usize], w);
        self.compare_op(d, MInst { vop: lane_op(ANY_BIT, sb), ..MInst::new(Op::V3, w) }, x, Src::R(bit), within);
        true
    }
    pub fn mask_store(&mut self, v: Value, p: Value, off: i32, m: Mem, size: u8) -> bool {
        let Some(Inst::Un(UnOp::MoveMask, a)) = self.def(v) else { return false };
        if !self.wide || self.needed(v) || !self.single(v) || size < 4 || self.ty(v).bytes() != size as u32 || self.ty(a).lanes() != 8 * size as u32 {
            return false;
        }
        let k = self.mask(a);
        let am = self.amode(p, off).within(m);
        let vop = if size == 8 { KMOVQ_ST } else { KMOVD_ST };
        self.push_mem(MInst { vop, flags: MInst::WRITES, ..MInst::new(Op::VStore, 16) }, &[], &[Opnd::reg(k)], am);
        true
    }

    fn comparison(&self, v: Value) -> bool {
        self.is_mask(v) && self.single(v) && !self.needed(v) && self.def_block(v) == self.cur && matches!(self.def(v), Some(Inst::Cmp(_, a, _) | Inst::Fcmp(_, a, _)) if self.ty(a).scalar() != Type::B1)
    }
    fn negated(&mut self, v: Value) -> VReg {
        let d = self.knew();
        self.negated_into(d, v);
        d
    }
    fn negated_into(&mut self, d: VReg, v: Value) {
        if self.comparison(v) {
            return self.compare(d, v, None, true);
        }
        let k = self.mask(v);
        self.knot(self.ty(v).lanes(), d, k);
    }
    fn compare(&mut self, d: VReg, v: Value, within: Option<VReg>, negated: bool) {
        match self.def(v).unwrap() {
            Inst::Cmp(c, a, b) => self.compare_ints(d, if negated { c.negate() } else { c }, a, b, within),
            Inst::Fcmp(c, a, b) => {
                let ty = self.ty(a);
                let within = within.or_else(|| self.within(ty));
                let x = self.reg(a);
                let vop = if ty.scalar() == Type::F64 { VCMPPD_K } else { VCMPPS_K };
                let (vop, y) = self.vrm_of(vop, b, 0);
                let imm = Self::fpred(c) as i32 ^ if negated { 4 } else { 0 };
                self.compare_op(d, MInst { vop, imm, flags: MInst::HAS_IMM, ..MInst::new(Op::V3, self.width(ty)) }, x, y, within);
            }
            _ => unreachable!(),
        }
    }
    fn compare_op(&mut self, d: VReg, i: MInst, x: VReg, y: Src, within: Option<VReg>) {
        self.push_vrm(i, &[Opnd::reg(d)], &[Opnd::reg(x)], y);
        if let Some(k) = within {
            self.mask_last(k, None);
        }
    }
    fn compare_ints(&mut self, d: VReg, c: Cc, a: Value, b: Value, within: Option<VReg>) {
        let ty = self.ty(a);
        let (w, sb) = (self.width(ty), ty.scalar_bytes());
        let (c, a, b) = if self.memory_foldable(a) && !self.memory_foldable(b) || self.is_zero(a) { (c.swap(), b, a) } else { (c, a, b) };
        if within.is_none() && self.counted(d, c, a, b) {
            return;
        }
        let within = within.or_else(|| self.within(ty));
        if self.is_zero(b) {
            if matches!(c, Cc::Eq | Cc::Ne) {
                let vop = lane_op(if c == Cc::Eq { NO_BIT } else { ANY_BIT }, sb);
                let inner = self.def(a).filter(|_| self.single(a) && !self.needed(a) && self.def_block(a) == self.cur && !self.is_mask(a));
                if let Some(Inst::Bin(BinOp::LShr, x, n)) = inner
                    && let Some(n) = self.splat_const(n).filter(|n| (0..8 * sb as i64).contains(n))
                {
                    let above = self.splat_bytes(&(u64::MAX << n).to_le_bytes()[..sb as usize], w);
                    let x = self.reg(x);
                    return self.compare_op(d, MInst { vop, ..MInst::new(Op::V3, w) }, x, Src::R(above), within);
                }
                let (x, y) = match inner {
                    Some(Inst::Bin(BinOp::And, x, y)) => (x, y),
                    _ => (a, a),
                };
                let x = self.reg(x);
                let (vop, y) = self.vrm_of(vop, y, 0);
                return self.compare_op(d, MInst { vop, ..MInst::new(Op::V3, w) }, x, y, within);
            }
            if c == Cc::Slt && within.is_none() {
                let x = self.reg(a);
                return self.v2(lane_op(FROM_VECTOR, sb), w, d, x);
            }
        }
        let (imm, ops) = match c {
            Cc::Eq => (0, COMPARE),
            Cc::Ne => (4, COMPARE),
            Cc::Slt => (1, COMPARE),
            Cc::Sle => (2, COMPARE),
            Cc::Sge => (5, COMPARE),
            Cc::Sgt => (6, COMPARE),
            Cc::Ult => (1, COMPARE_UNSIGNED),
            Cc::Ule => (2, COMPARE_UNSIGNED),
            Cc::Uge => (5, COMPARE_UNSIGNED),
            Cc::Ugt => (6, COMPARE_UNSIGNED),
        };
        let vop = lane_op(ops, sb);
        let x = self.reg(a);
        let (vop, y) = self.vrm_of(vop, b, 0);
        self.compare_op(d, MInst { vop, imm, flags: MInst::HAS_IMM, ..MInst::new(Op::V3, w) }, x, y, within);
    }
    fn fits_byte(&self, v: Value, depth: u32) -> bool {
        if self.ty(v).scalar_bits() <= 8 {
            return true;
        }
        let small = |c: Value| self.iconst(c).is_some_and(|c| (0..256).contains(&c));
        match self.def(v) {
            Some(Inst::Iconst(..)) => small(v),
            Some(Inst::Bin(BinOp::UMin | BinOp::And, a, b)) => small(a) || small(b),
            Some(Inst::Cast(CastOp::Zext | CastOp::Trunc, _, x)) if depth < 4 => self.fits_byte(x, depth + 1),
            _ => false,
        }
    }
    fn counted(&mut self, d: VReg, c: Cc, a: Value, b: Value) -> bool {
        let (steps, n) = match c {
            Cc::Ult => (a, b),
            Cc::Ugt => (b, a),
            _ => return false,
        };
        let ty = self.ty(a);
        let (lanes, sb) = (ty.lanes(), ty.scalar_bytes() as usize);
        let (Some(Inst::Vconst(_, data)), Some(Inst::Splat(_, n))) = (self.def(steps), self.def(n)) else { return false };
        if lanes < 8 || !self.fits_byte(n, 0) || !self.f.consts[data].chunks(sb).enumerate().all(|(k, l)| l[0] as usize == k && l[1..].iter().all(|b| *b == 0)) {
            return false;
        }
        let size = if lanes == 64 { 8 } else { 4 };
        let (all, n, t) = (self.int(-1), self.reg(n), self.gpr());
        self.push(MInst { vop: BZHI, ..MInst::new(Op::BmiShift, size) }, &[Opnd::reg(t)], &[Opnd::reg(n), Opnd::reg(all)]);
        self.v2(by_lanes([KMOVB_GPR, KMOVW_GPR, KMOVD_GPR, KMOVQ_GPR], lanes), 16, d, t);
        true
    }

    fn mask_inst(&mut self, d: VReg, r: Value, op: Inst) {
        let lanes = self.ty(r).lanes();
        match op {
            Inst::Cmp(c, a, b) if self.ty(a).scalar() == Type::B1 => {
                let (x, y) = (self.mask(a), self.mask(b));
                let (o, x, y, not) = match c {
                    Cc::Eq => (Logic::Xor, x, y, true),
                    Cc::Ne => (Logic::Xor, x, y, false),
                    Cc::Ult | Cc::Sgt => (Logic::AndNot, y, x, false),
                    Cc::Ugt | Cc::Slt => (Logic::AndNot, x, y, false),
                    Cc::Uge | Cc::Sle => (Logic::AndNot, y, x, true),
                    Cc::Ule | Cc::Sge => (Logic::AndNot, x, y, true),
                };
                if o == Logic::Xor && not && lanes >= 8 {
                    return self.k3(Logic::Xnor, lanes, d, x, y);
                }
                let t = if not { self.knew() } else { d };
                self.k3(o, lanes, t, x, y);
                if not {
                    self.knot(lanes, d, t);
                }
            }
            Inst::Cmp(..) | Inst::Fcmp(..) => self.compare(d, r, None, false),
            Inst::Un(UnOp::Not, a) => self.negated_into(d, a),
            Inst::Bin(o, a, b) => {
                let o = if self.ty(r).scalar() == Type::B1 { b1_op(o).unwrap() } else { o };
                match o {
                    BinOp::And if self.comparison(b) => {
                        let k = self.mask(a);
                        self.compare(d, b, Some(k), false);
                    }
                    BinOp::And if self.comparison(a) => {
                        let k = self.mask(b);
                        self.compare(d, a, Some(k), false);
                    }
                    BinOp::AndNot if self.comparison(b) => {
                        let k = self.mask(a);
                        self.compare(d, b, Some(k), true);
                    }
                    _ => {
                        let (x, y) = (self.mask(a), self.mask(b));
                        let o = match o {
                            BinOp::And => Logic::And,
                            BinOp::AndNot => Logic::AndNot,
                            BinOp::Or => Logic::Or,
                            _ => Logic::Xor,
                        };
                        self.k3(o, lanes, d, x, y);
                    }
                }
            }
            Inst::Select(k, a, b) => {
                let k = self.mask(k);
                let (a_bits, b_bits) = (constant_mask(self.f, a), constant_mask(self.f, b));
                let x = self.mask(a);
                if b_bits == Some(0) {
                    return self.k3(Logic::And, lanes, d, k, x);
                }
                let y = self.mask(b);
                if a_bits == Some(ones(lanes)) {
                    return self.k3(Logic::Or, lanes, d, k, y);
                }
                if a_bits == Some(0) {
                    return self.k3(Logic::AndNot, lanes, d, y, k);
                }
                let (s, t) = (self.knew(), self.knew());
                self.k3(Logic::And, lanes, s, k, x);
                self.k3(Logic::AndNot, lanes, t, y, k);
                self.k3(Logic::Or, lanes, d, s, t);
            }
            Inst::Cast(CastOp::Trunc, _, a) => {
                let ty = self.ty(a);
                let (w, sb) = (self.width(ty), ty.scalar_bytes());
                let x = self.reg(a);
                let one = self.splat_bytes(&1u64.to_le_bytes()[..sb as usize], w);
                let within = self.within(ty);
                self.compare_op(d, MInst { vop: lane_op(ANY_BIT, sb), ..MInst::new(Op::V3, w) }, x, Src::R(one), within);
            }
            Inst::Shuffle(a, b, m) => match taken(self.f, a, b, &self.f.consts[m]).unwrap() {
                Taken::Lanes(v, at) => {
                    let k = self.mask(v);
                    if at == 0 && self.unclean.contains(r.0 as usize) {
                        return self.copy(d, k);
                    }
                    self.take_lanes(d, k, self.ty(v).lanes(), at, lanes);
                }
                Taken::Halves(x, y) => {
                    let (x, y) = (self.mask(x), self.mask(y));
                    if lanes > 8 {
                        let vop = by_lanes([KUNPCKBW, KUNPCKBW, KUNPCKWD, KUNPCKDQ], lanes);
                        return self.push(MInst { vop, ..MInst::new(Op::V3, 32) }, &[Opnd::reg(d)], &[Opnd::reg(y), Opnd::reg(x)]);
                    }
                    let t = self.knew();
                    self.v2i(KSHIFTLB, 16, t, y, lanes as u8 / 2);
                    self.k3(Logic::Or, lanes, d, x, t);
                }
            },
            op => unreachable!("{op:?} is not a mask"),
        }
    }

    fn none_holds(&mut self, any: Value) -> Option<VReg> {
        let mut parts = vec![any];
        let mut at = 0;
        while at < parts.len() {
            let v = parts[at];
            if self.comparison(v) {
                at += 1;
                continue;
            }
            match self.def(v) {
                Some(Inst::Bin(BinOp::Or, a, b)) if self.single(v) && !self.needed(v) && self.def_block(v) == self.cur => {
                    parts[at] = a;
                    parts.insert(at + 1, b);
                }
                _ => return None,
            }
        }
        if parts.len() < 2 {
            return None;
        }
        let chains = parts.len().div_ceil(MOST_IN_A_CHAIN);
        let mut found: Vec<VReg> = vec![];
        for (at, v) in parts.into_iter().enumerate() {
            let k = self.knew();
            self.compare(k, v, at.checked_sub(chains).map(|before| found[before]), true);
            found.push(k);
        }
        let mut ends = found.split_off(found.len() - chains);
        while ends.len() > 1 {
            let rest = ends.split_off(2);
            let k = self.knew();
            self.k3(Logic::And, self.ty(any).lanes(), k, ends[0], ends[1]);
            ends = rest;
            ends.push(k);
        }
        ends.pop()
    }

    pub fn mask_test(&mut self, c: Cc, a: Value, b: Value) -> Option<u8> {
        if !matches!(c, Cc::Eq | Cc::Ne) {
            return None;
        }
        let Some(Inst::Un(UnOp::MoveMask, m)) = self.def(a) else { return None };
        let lanes = self.ty(m).lanes();
        let bits = self.iconst(b)? as u64 & ones(self.ty(a).scalar_bits());
        let full = lanes >= 8 && bits == ones(lanes);
        if !self.single(a) || self.needed(a) || bits != 0 && !full {
            return None;
        }
        let none = if lanes >= 8 && !full { self.none_holds(m) } else { None };
        let full = full || none.is_some();
        let k = none.unwrap_or_else(|| self.mask(m));
        let vop = by_lanes([KORTESTB, KORTESTW, KORTESTD, KORTESTQ], lanes);
        self.push(MInst { vop, ..MInst::new(Op::VCmp, 16) }, &[], &[Opnd::reg(k), Opnd::reg(k)]);
        Some(match (full, c) {
            (false, Cc::Eq) => Cond::E,
            (false, _) => Cond::Ne,
            (true, Cc::Eq) => Cond::B,
            (true, _) => Cond::Ae,
        } as u8)
    }

    fn wide_vector_inst(&mut self, r: Value, op: Inst) -> bool {
        match op {
            Inst::MaskLoad(ty, m, p, off, mem) => {
                let d = self.reg(r);
                let k = self.mask_of_access(m, ty);
                let am = self.amode(p, off).within(mem);
                self.blend_by(ty.scalar_bytes(), self.width(ty), d, k, None, Src::M(am));
            }
            Inst::MaskStore(v, m, p, off, mem) => {
                let ty = self.ty(v);
                let x = self.reg(v);
                let k = self.mask_of_access(m, ty);
                let am = self.amode(p, off).within(mem);
                let i = MInst { vop: lane_op(MOVE_TO_MEMORY, ty.scalar_bytes()), flags: MInst::WRITES, ..MInst::new(Op::VStore, self.width(ty)) };
                self.push_mem(i, &[], &[Opnd::reg(x)], am);
                let last = self.group.last_mut().unwrap();
                last.mmask = last.n() as u8;
                last.nuses += 1;
                self.out.ops.push(Opnd::reg(k));
            }
            Inst::Digest(DigestOp::PackLanes, x, m) => {
                let ty = self.ty(x);
                let (d, x) = (self.reg(r), self.reg(x));
                let k = self.mask_of_access(m, ty);
                let i = MInst { vop: if ty.scalar_bytes() == 8 { VPCOMPRESSQ_ST } else { VPCOMPRESSD_ST }, ..MInst::new(Op::V2, self.width(ty)) };
                self.push_masked(i, d, &[], Src::R(x), k, None);
            }
            Inst::Select(k, a, b) if let Some(x) = self.converted_or_least(k, a, b) => {
                let (w, double) = (self.width(self.ty(x)), self.ty(x).scalar_bytes() == 8);
                let (d, x) = (self.reg(r), self.reg(x));
                self.v2(if double { VCVTTPD2DQ } else { VCVTTPS2DQ }, w, d, x);
            }
            Inst::Select(k, a, b) if self.ty(k).is_vector() => self.wide_select(r, k, a, b),
            Inst::Select(k, a, b) if self.ty(a).is_float() && !self.ty(a).is_vector() => return self.select_scalar(r, k, a, b),
            Inst::Un(UnOp::MoveMask, a) => {
                let lanes = self.ty(a).lanes();
                let d = self.reg(r);
                let k = self.mask(a);
                self.v2(by_lanes([KMOVB_TO_GPR, KMOVW_TO_GPR, KMOVD_TO_GPR, KMOVQ_TO_GPR], lanes), 16, d, k);
            }
            Inst::Un(UnOp::Clz, a) if self.ty(a).is_vector() => {
                let ty = self.ty(a);
                let (d, x) = (self.reg(r), self.reg(a));
                self.v2(if ty.scalar_bytes() == 8 { VPLZCNTQ } else { VPLZCNTD }, self.width(ty), d, x);
            }
            Inst::Bin(o, a, b) if self.ty(a).is_vector() && self.ty(a).is_int() && self.ty(a).scalar() != Type::B1 => return self.bin_with_mask(r, o, a, b),
            Inst::Splat(ty, a) if !ty.is_float() && self.constant_bytes(a).is_none() && !self.load_foldable(a) => {
                let d = self.reg(r);
                let x = self.reg(a);
                self.v2(lane_op(SPLAT_GPR, ty.scalar_bytes()), self.width(ty), d, x);
            }
            Inst::Extract(a, lane) => {
                let ty = self.ty(a);
                let at = lane as u32 * ty.scalar_bytes();
                let d = self.reg(r);
                let x = self.reg(a);
                let x = self.quarter(x, at / 16);
                self.extract_low(d, x, at % 16 / ty.scalar_bytes(), ty.scalar());
            }
            Inst::Insert(a, v, lane) => self.wide_insert(r, a, v, lane as u32),
            Inst::Shuffle(a, b, m) => self.wide_shuffle(r, a, b, m),
            Inst::Reduce(o, a) if self.ty(a).bytes() == 64 => self.wide_reduce(r, o, a),
            Inst::Cast(o, to, a) if to.is_vector() && self.ty(a).is_vector() => return self.wide_cast(r, o, to, a),
            _ => return false,
        }
        true
    }

    fn wide_select(&mut self, r: Value, c: Value, a: Value, b: Value) {
        if let Some((o, x, y)) = self.min_max_pattern(c, a, b) {
            return self.vec_bin(r, o, x, y);
        }
        let d = self.reg(r);
        if self.is_zero(b) {
            let k = self.mask(c);
            return self.masked_into(d, a, k, None);
        }
        let computed = |s: &Self, v: Value| {
            let v = std::iter::successors(Some(v), |v| s.beneath_bitcast(*v)).last().unwrap();
            s.single(v) && !s.needed(v) && s.def_block(v) == s.cur && matches!(s.def(v), Some(Inst::Bin(..) | Inst::Un(..) | Inst::Fma(..)))
        };
        if self.is_zero(a) || self.comparison(c) && computed(self, b) && !computed(self, a) {
            let k = self.negated(c);
            let pass = if self.is_zero(a) { None } else { Some(self.reg(a)) };
            return self.masked_into(d, b, k, pass);
        }
        let (k, pass) = (self.mask(c), self.reg(b));
        self.masked_into(d, a, k, Some(pass));
    }
    fn select_scalar(&mut self, r: Value, k: Value, a: Value, b: Value) -> bool {
        let ty = self.ty(a);
        if self.min_max_pattern(k, a, b).is_some() || self.needed(k) || !self.single(k) {
            return false;
        }
        let Some(Inst::Fcmp(c, x, y)) = self.def(k) else { return false };
        if self.ty(x) != ty {
            return false;
        }
        let sb = ty.scalar_bytes();
        let d = self.reg(r);
        let m = self.knew();
        let (x, y) = (self.reg(x), self.reg(y));
        let vop = if sb == 8 { VCMPPD_K } else { VCMPPS_K };
        self.push(MInst { vop, imm: Self::fpred(c) as i32, flags: MInst::HAS_IMM, ..MInst::new(Op::V3, 16) }, &[Opnd::reg(m)], &[Opnd::reg(x), Opnd::reg(y)]);
        let t = self.reg(a);
        let pass = if self.is_zero(b) { None } else { Some(self.reg(b)) };
        self.blend_by(sb, 16, d, m, pass, Src::R(t));
        true
    }

    fn bin_with_mask(&mut self, r: Value, o: BinOp, a: Value, b: Value) -> bool {
        let ty = self.ty(a);
        let (w, sb) = (self.width(ty), ty.scalar_bytes());
        let constant = |s: &Self, v: Value| constant_mask(s.f, v).is_some();
        let (a, b) = if o.commutative() && self.is_mask(a) && !self.is_mask(b) { (b, a) } else { (a, b) };
        if o == BinOp::Sub && self.is_zero(a) && self.is_mask(b) && !constant(self, b) {
            let d = self.reg(r);
            let k = self.mask(b);
            let one = self.splat_bytes(&1u64.to_le_bytes()[..sb as usize], w);
            self.blend_by(sb, w, d, k, None, Src::R(one));
            return true;
        }
        if self.is_mask(a) || !self.is_mask(b) || constant(self, b) {
            return false;
        }
        match o {
            BinOp::And => {
                let d = self.reg(r);
                let k = self.mask(b);
                self.masked_into(d, a, k, None);
            }
            BinOp::AndNot => {
                let d = self.reg(r);
                let k = self.negated(b);
                self.masked_into(d, a, k, None);
            }
            BinOp::Add | BinOp::Sub => {
                let d = self.reg(r);
                let k = self.mask(b);
                let x = self.reg(a);
                let one = self.constant(Remat::Ones, w);
                let i = MInst { vop: lane_op(if o == BinOp::Add { VADD } else { VSUB }, sb), ..MInst::new(Op::V3, w) };
                self.push_masked(i, d, &[Opnd::reg(x)], Src::R(one), k, Some(x));
            }
            _ => return false,
        }
        true
    }

    fn quarter(&mut self, x: VReg, k: u32) -> VReg {
        if k == 0 {
            return x;
        }
        let d = self.vec(16);
        let w = if self.out.vregs[x].bytes > 32 { 64 } else { 32 };
        self.vextract(VEXTRACTI128_ST, w, d, x, k as u8);
        d
    }
    fn upper_half(&mut self, x: VReg) -> VReg {
        let d = self.vec(32);
        self.vextract(VEXTRACTI64X4_ST, 64, d, x, 1);
        d
    }
    fn wide_insert(&mut self, r: Value, a: Value, v: Value, lane: u32) {
        if self.insert_apart(r, a, v, lane) {
            return;
        }
        let ty = self.ty(a);
        let (w, sb) = (self.width(ty), ty.scalar_bytes());
        let d = self.reg(r);
        let x = self.reg(a);
        if w == 16 {
            if ty.scalar() == Type::F64 && lane == 0 {
                let y = self.reg(v);
                return self.v3(VMOVSD, 16, d, x, y);
            }
            return self.insert_low(d, x, v, lane, ty.scalar());
        }
        let k = self.mask_const(1 << lane, ty.lanes());
        let vop = match ty.scalar() {
            Type::F32 => VBROADCASTSS,
            Type::F64 => VBROADCASTSD,
            _ => lane_op(SPLAT_GPR, sb),
        };
        let y = self.reg(v);
        self.push_masked(MInst { vop, ..MInst::new(Op::V2, w) }, d, &[], Src::R(y), k, Some(x));
    }
    fn wide_reduce(&mut self, r: Value, o: RedOp, a: Value) {
        let ty = self.ty(a);
        let half = ty.scalar().vec(ty.lanes() / 2);
        let x = self.reg(a);
        let h = self.upper_half(x);
        let t = self.vec(32);
        self.reduce_step(o, ty.scalar(), 32, t, x, h);
        self.reduce_reg(r, o, half, t);
    }

    fn wide_cast(&mut self, r: Value, o: CastOp, to: Type, a: Value) -> bool {
        let from = self.ty(a);
        assert!(from.bytes().max(to.bytes()) <= 64, "{from} becomes {to} in one register");
        let (fb, tb) = (from.scalar_bytes(), to.scalar_bytes());
        let (fw, w) = (self.width(from), self.width(to));
        let converted = |s: &mut Self, op: Vop, w: u8| {
            let d = s.reg(r);
            let n = op.folds(L::of_bytes(w as u32)) as u32;
            let x = if n == from.bytes() { s.rm(a) } else { Src::R(s.reg(a)) };
            s.v2m(op, w, d, x);
        };
        match (o, from.scalar(), to.scalar()) {
            (CastOp::Zext, Type::B1, _) if self.is_mask(a) => {
                let d = self.reg(r);
                let k = self.mask(a);
                let one = self.splat_bytes(&1u64.to_le_bytes()[..tb as usize], w);
                self.blend_by(tb, w, d, k, None, Src::R(one));
            }
            (CastOp::Sext, Type::B1, _) => {
                let d = self.reg(r);
                let k = self.mask(a);
                self.to_vector(to, d, k);
            }
            (CastOp::Zext | CastOp::Sext, ..) if fb == tb => return false,
            (CastOp::Zext | CastOp::Sext, ..) => {
                const SIGNED: [[Vop; 3]; 3] = [[VPMOVSXBW, VPMOVSXBD, VPMOVSXBQ], [VPMOVSXWD, VPMOVSXWQ, VPMOVSXWQ], [VPMOVSXDQ; 3]];
                const UNSIGNED: [[Vop; 3]; 3] = [[VPMOVZXBW, VPMOVZXBD, VPMOVZXBQ], [VPMOVZXWD, VPMOVZXWQ, VPMOVZXWQ], [VPMOVZXDQ; 3]];
                let step = (tb / fb).trailing_zeros() as usize - 1;
                let op = if o == CastOp::Sext { SIGNED } else { UNSIGNED }[fb.trailing_zeros() as usize][step];
                converted(self, op, w);
            }
            (CastOp::Trunc, ..) => {
                let d = self.reg(r);
                if from.bytes() > 16 && let Some((op, x)) = self.clamped(a, tb) {
                    self.vstore_reg(op, fw, d, x);
                    return true;
                }
                let x = self.reg(a);
                if from.bytes() <= 16 {
                    let picks: Vec<Option<(VReg, u8)>> = (0..to.lanes()).flat_map(|l| (0..tb).map(move |b| Some((x, (l * fb + b) as u8)))).collect();
                    self.wide_shuffle_part(d, &picks);
                } else {
                    let op = match (fb, tb) {
                        (2, _) => VPMOVWB_ST,
                        (4, 1) => VPMOVDB_ST,
                        (4, _) => VPMOVDW_ST,
                        (_, 1) => VPMOVQB_ST,
                        (_, 2) => VPMOVQW_ST,
                        _ => VPMOVQD_ST,
                    };
                    self.vstore_reg(op, fw, d, x);
                }
            }
            (CastOp::SiToFp, Type::I32, Type::F32) => converted(self, VCVTDQ2PS, w),
            (CastOp::SiToFp, Type::I32, _) => converted(self, VCVTDQ2PD, w),
            (CastOp::SiToFp, Type::I64, Type::F64) => converted(self, VCVTQQ2PD, w),
            (CastOp::UiToFp, Type::I32, Type::F32) => converted(self, VCVTUDQ2PS, w),
            (CastOp::UiToFp, Type::I32, _) => converted(self, VCVTUDQ2PD, w),
            (CastOp::UiToFp, Type::I64, Type::F64) => converted(self, VCVTUQQ2PD, w),
            (CastOp::FpExt, ..) => converted(self, VCVTPS2PD, w),
            (CastOp::FpTrunc, ..) => converted(self, VCVTPD2PS, fw),
            (CastOp::FpToSi, Type::F32, Type::I32) if let Some(x) = self.kept_above_zero(a) => {
                let (d, x) = (self.reg(r), self.reg(x));
                self.converted_above_zero(fw, d, x);
            }
            (CastOp::FpToSi, _, Type::I32) if floats::span(self.f, a).below(32) => {
                let (d, x) = (self.reg(r), self.reg(a));
                self.v2(if fb == 8 { VCVTTPD2DQ } else { VCVTTPS2DQ }, fw, d, x);
            }
            (CastOp::FpToSi, _, Type::I32) => {
                let double = fb == 8;
                let (d, x) = (self.reg(r), self.reg(a));
                let known = self.knew();
                let compare = MInst { flags: MInst::HAS_IMM, ..MInst::new(Op::V3, fw) };
                self.compare_op(known, MInst { vop: if double { VCMPPD_K } else { VCMPPS_K }, imm: 7, ..compare }, x, Src::R(x), None);
                let nothing_above = floats::Span { nan: false, ..floats::span(self.f, a) }.below(32);
                if nothing_above {
                    self.push_masked(MInst { vop: if double { VCVTTPD2DQ } else { VCVTTPS2DQ }, ..MInst::new(Op::V2, fw) }, d, &[], Src::R(x), known, None);
                } else if double {
                    let hi = self.splat_bytes(&2147483647f64.to_le_bytes(), fw);
                    let t = self.vec(fw);
                    self.push_masked(MInst { vop: VMINPD, ..MInst::new(Op::V3, fw) }, t, &[Opnd::reg(x)], Src::R(hi), known, None);
                    self.v2(VCVTTPD2DQ, fw, d, t);
                } else {
                    let lim = self.splat_bytes(&2147483648f32.to_le_bytes(), fw);
                    let (above, t, all) = (self.knew(), self.vec(fw), self.constant(Remat::Ones, fw));
                    self.compare_op(above, MInst { vop: VCMPPS_K, imm: 29, ..compare }, x, Src::R(lim), None);
                    self.push_masked(MInst { vop: VCVTTPS2DQ, ..MInst::new(Op::V2, fw) }, t, &[], Src::R(x), known, None);
                    self.push_masked(MInst { vop: VPXOR, ..MInst::new(Op::V3, fw) }, d, &[Opnd::reg(t)], Src::R(all), above, Some(t));
                }
            }
            _ => return false,
        }
        true
    }

    pub fn shift_bytes(&mut self, o: BinOp, w: u8, d: VReg, x: VReg, y: VReg) {
        let low = self.splat_bytes(&[7, 0], w);
        let (m, n, hi) = (self.splat_bytes(&[7], w), self.vec(w), self.vec(w));
        self.v3(vop::VPAND, w, n, y, m);
        self.vshift(VShift::Wrl, w, hi, n, 8);
        let lo = self.vec(w);
        self.v3(vop::VPAND, w, lo, y, low);
        let (even, odd) = (self.vec(w), self.vec(w));
        let odd_lanes = 0xaaaa_aaaa_aaaa_aaaa & ones(w as u32);
        match o {
            BinOp::Shl => {
                self.v3(VPSLLVW, w, even, x, lo);
                let (keep, t) = (self.splat_bytes(&[0, 0xff], w), self.vec(w));
                self.v3(vop::VPAND, w, t, x, keep);
                self.v3(VPSLLVW, w, odd, t, hi);
            }
            BinOp::LShr => {
                let (keep, t) = (self.splat_bytes(&[0xff, 0], w), self.vec(w));
                self.v3(vop::VPAND, w, t, x, keep);
                self.v3(VPSRLVW, w, even, t, lo);
                self.v3(VPSRLVW, w, odd, x, hi);
            }
            _ => {
                let (t, u) = (self.vec(w), self.vec(w));
                self.vshift(VShift::Wll, w, t, x, 8);
                self.v3(VPSRAVW, w, u, t, lo);
                self.vshift(VShift::Wrl, w, even, u, 8);
                self.v3(VPSRAVW, w, odd, x, hi);
            }
        }
        self.blend_const(1, w, d, even, odd, odd_lanes);
    }
    pub fn high_bytes(&mut self, signed: bool, w: u8, d: VReg, x: VReg, y: VReg) {
        let zero = self.constant(Remat::Zero, w);
        let mut half = |unpack: Vop| {
            let mut wide = |v: VReg| {
                let t = self.vec(w);
                if !signed {
                    self.v3(unpack, w, t, v, zero);
                    return t;
                }
                let u = self.vec(w);
                self.v3(unpack, w, t, v, v);
                self.vshift(VShift::Wra, w, u, t, 8);
                u
            };
            let (a, b) = (wide(x), wide(y));
            let (p, h) = (self.vec(w), self.vec(w));
            self.v3(VPMULLW, w, p, a, b);
            self.vshift(VShift::Wrl, w, h, p, 8);
            h
        };
        let (l, h) = (half(VPUNPCKLBW), half(VPUNPCKHBW));
        self.v3(VPACKUSWB, w, d, l, h);
    }
}
