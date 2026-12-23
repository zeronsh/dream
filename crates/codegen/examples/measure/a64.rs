use crate::measure::Cycles;
use crate::{COPIES, ROUNDS, Timing};
use dream_a64::op::*;
use dream_a64::{Asm, Encode, Reg};
use dream_cpu::{Kind, Width as Bytes};
use dream_fast::jit::Jit;
use dream_ir::parse::parse_module;
use dream_ir::FuncId;

type Emit = fn(&mut Asm, Reg, Reg);

fn general() -> Vec<(Kind, Emit)> {
    vec![
        (Kind::Alu, |a, d, s| a.alu(ADD, Width::X, d, d, s)),
        (Kind::AluImm, |a, d, _| a.alu_imm12(ADD, Width::X, d, d, 3)),
        (Kind::Extend, |a, d, _| a.field(UBFM, Width::W, d, d, 0, 8)),
        (Kind::SignExtend, |a, d, _| a.field(SBFM, Width::X, d, d, 0, 32)),
        (Kind::Lea2, |a, d, s| a.alu_shift(ADD, Width::X, d, s, d, Shift::Lsl, 3)),
        (Kind::LeaS2, |a, d, s| a.alu_extend(ADD, Width::X, d, s, d, Extend::Sxtw, 3)),
        (Kind::Pdep, |a, d, s| a.bits(BFM, Width::X, d, s, 3, 9)),
        (Kind::MulWide, |a, d, s| a.wide3(UMULH, d, d, s)),
        (Kind::LeaS, |a, d, s| a.alu_shift(ADD, Width::X, d, s, d, Shift::Lsr, 7)),
        (Kind::Shift, |a, d, _| a.field(UBFM, Width::X, d, d, 3, 60)),
        (Kind::ShiftX, |a, d, s| a.alu(LSLV, Width::X, d, d, s)),
        (Kind::Rotate, |a, d, _| a.extr(Width::X, d, d, d, 5)),
        (Kind::Mul, |a, d, s| a.mul4(MADD, Width::X, d, d, s, Reg::ZR)),
        (Kind::Mulx, |a, d, s| a.mul4(MADD, Width::X, d, d, s, s)),
        (Kind::Div32, |a, d, s| a.alu(UDIV, Width::W, d, d, s)),
        (Kind::Div64, |a, d, s| a.alu(UDIV, Width::X, d, d, s)),
        (Kind::Lzcnt, |a, d, _| a.alu2(CLZ, Width::X, d, d)),
        (Kind::Bzhi, |a, d, _| a.field(UBFM, Width::X, d, d, 0, 40)),
        (Kind::Bswap, |a, d, _| a.rev(Width::X, d, d)),
        (Kind::Cmov, |a, d, s| a.sel(CSEL, Width::X, d, d, s, Cond::Ne)),
        (Kind::Load, |a, d, s| a.load(LDR_X, d, Mem::Index(s, d, Extend::Uxtx, false))),
    ]
}

fn vector() -> Vec<(Kind, Emit)> {
    vec![
        (Kind::VLogic, |a, d, s| a.v3(AND_V, Arr::B16, d, d, s)),
        (Kind::VAdd, |a, d, s| a.v3(ADD_V, Arr::S4, d, d, s)),
        (Kind::VAddSat, |a, d, s| a.v3(SQADD, Arr::B16, d, d, s)),
        (Kind::VMinMax, |a, d, s| a.v3(SMIN, Arr::S4, d, d, s)),
        (Kind::VAbs, |a, d, _| a.v2(ABS, Arr::S4, d, d)),
        (Kind::VCmpEq, |a, d, s| a.v3(CMEQ, Arr::S4, d, d, s)),
        (Kind::VMul32, |a, d, s| a.v3(MUL_V, Arr::S4, d, d, s)),
        (Kind::VMulWide, |a, d, s| a.long3(UMULL_V, Arr::S2, d, d, s)),
        (Kind::VMadd, |a, d, s| a.v3(MLA, Arr::S4, d, s, s)),
        (Kind::VSad, |a, d, _| a.across(ADDV, Arr::S4, d, d)),
        (Kind::VShiftImm, |a, d, _| a.v_shl(SHL, Arr::S4, d, d, 3)),
        (Kind::VShiftVar, |a, d, s| a.v3(USHL, Arr::S4, d, d, s)),
        (Kind::VShuffle, |a, d, _| a.v2(REV64, Arr::S4, d, d)),
        (Kind::VShufB, |a, d, s| a.tbl(true, false, d, d, 1, s)),
        (Kind::VUnpack, |a, d, s| a.permute(ZIP1, Arr::S4, d, d, s)),
        (Kind::VPack, |a, d, _| a.v2(XTN, Arr::S2, d, d)),
        (Kind::VAlign, |a, d, s| a.ext(true, d, d, s, 3)),
        (Kind::VBroadcast, |a, d, _| a.dup_lane(Arr::S4, d, d, 1)),
        (Kind::VBlendVar, |a, d, s| a.v3(BSL, Arr::B16, d, s, s)),
        (Kind::VExtend, |a, d, _| a.v_shl(USHLL, Arr::H4, d, d, 0)),
        (Kind::VPopcntB, |a, d, _| a.v2(CNT, Arr::B16, d, d)),
        (Kind::VLzcnt, |a, d, _| a.v2(CLZ_V, Arr::S4, d, d)),
        (Kind::FLogic, |a, d, _| a.v2(FNEG, Arr::D2, d, d)),
        (Kind::FAdd, |a, d, s| a.v3(FADD, Arr::D2, d, d, s)),
        (Kind::FMul, |a, d, s| a.v3(FMUL, Arr::D2, d, d, s)),
        (Kind::Fma, |a, d, s| a.v3(FMLA, Arr::D2, d, s, s)),
        (Kind::FCmp, |a, d, s| a.v3(FCMGT, Arr::D2, d, d, s)),
        (Kind::VBlendImm, |a, d, s| a.fcsel(true, d, d, s, Cond::Ne)),
        (Kind::FDiv32, |a, d, s| a.v3(FDIV, Arr::S4, d, d, s)),
        (Kind::FDiv64, |a, d, s| a.v3(FDIV, Arr::D2, d, d, s)),
        (Kind::FSqrt32, |a, d, _| a.v2(FSQRT, Arr::S4, d, d)),
        (Kind::FSqrt64, |a, d, _| a.v2(FSQRT, Arr::D2, d, d)),
        (Kind::FRound, |a, d, _| a.v2(FRINTM, Arr::D2, d, d)),
        (Kind::FConvert, |a, d, _| a.v2(SCVTF, Arr::S4, d, d)),
    ]
}

fn across() -> Vec<(&'static [Kind], Emit)> {
    vec![
        (&[Kind::GprToV, Kind::VToGpr], |a, d, _| {
            a.fmov(Width::X, Reg::v(d.0), d);
            a.fmov(Width::X, d, Reg::v(d.0));
        }),
        (&[Kind::VInsertLane, Kind::VToGpr], |a, d, _| {
            a.ins(2, Reg::v(d.0), 1, d);
            a.fmov(Width::X, d, Reg::v(d.0));
        }),
        (&[Kind::VBroadcastGpr, Kind::VToGpr], |a, d, _| {
            a.dup(Arr::S4, Reg::v(d.0), d);
            a.fmov(Width::X, d, Reg::v(d.0));
        }),
        (&[Kind::GprToV, Kind::VExtractLane], |a, d, _| {
            a.fmov(Width::X, Reg::v(d.0), d);
            a.umov(2, d, Reg::v(d.0), 1);
        }),
        (&[Kind::IntToFloat, Kind::FloatToInt], |a, d, _| {
            a.from_int(SCVTF_G, Width::X, true, Reg::v(d.0), d);
            a.to_int(FCVTZS_G, Width::X, true, d, Reg::v(d.0));
        }),
    ]
}

fn cycles(counter: &mut Cycles, cells: &[u64; 512], body: impl Fn(&mut Asm, usize)) -> f64 {
    let mut a = Asm::new();
    for k in 0..16 {
        a.load(LDR_Q, Reg::v(k), Mem::Off(Reg::X0, 16));
    }
    a.mov(Width::X, Reg::X15, Reg::X0);
    for k in 0..15 {
        a.mov_imm(Reg(k), 0);
    }
    a.mov_imm(Reg::X16, ROUNDS as u64);
    a.align(5);
    let top = a.label();
    a.bind(top);
    (0..COPIES).for_each(|i| body(&mut a, i));
    a.alu_imm12(SUB, Width::X, Reg::X16, Reg::X16, 1);
    a.cbnz(Width::X, Reg::X16, top);
    a.ret();
    let m = parse_module("func @body(v0: ptr) {\nb0:\n  ret\n}\n").unwrap();
    let jit = Jit::link(&m, &[Some(a.finish())]);
    let run: extern "C" fn(*const u64) = unsafe { std::mem::transmute(jit.address(FuncId(0)) as usize) };
    counter.fewest(20, || run(cells.as_ptr())) as f64 / (ROUNDS as usize * COPIES) as f64
}

fn placed() -> Vec<(Kind, fn(&mut Asm, usize))> {
    vec![
        (Kind::GprToV, |a, i| a.fmov(Width::X, Reg::v(i as u8 % 15), Reg::X15)),
        (Kind::VInsertLane, |a, i| a.ins(2, Reg::v(i as u8 % 15), 1, Reg::X15)),
        (Kind::VBroadcastGpr, |a, i| a.dup(Arr::S4, Reg::v(i as u8 % 15), Reg::X15)),
        (Kind::VToGpr, |a, i| a.fmov(Width::X, Reg(i as u8 % 15), Reg::v(15))),
        (Kind::VExtractLane, |a, i| a.umov(2, Reg(i as u8 % 15), Reg::v(15), 1)),
        (Kind::IntToFloat, |a, i| a.from_int(SCVTF_G, Width::X, true, Reg::v(i as u8 % 15), Reg::X15)),
        (Kind::FloatToInt, |a, i| a.to_int(FCVTZS_G, Width::X, true, Reg(i as u8 % 15), Reg::v(15))),
        (Kind::Store, |a, i| a.store(STR_X, Reg::ZR, Mem::Off(Reg::X15, 256 + 8 * (i as i32 % 16)))),
        (Kind::VLoad, |a, i| a.load(LDR_Q, Reg::v(i as u8 % 15), Mem::Off(Reg::X15, 256 + 16 * (i as i32 % 16)))),
        (Kind::VStore, |a, i| a.store(STR_Q, Reg::v(i as u8 % 15), Mem::Off(Reg::X15, 256 + 16 * (i as i32 % 16)))),
    ]
}

pub fn timings(counter: &mut Cycles) -> Vec<Timing> {
    let mut cells = [0u64; 512];
    cells[2..4].fill(0x3f80_0000_3f80_0000);
    let general = general().into_iter().map(|(k, e)| (k, e, false));
    let vector = vector().into_iter().map(|(k, e)| (k, e, true));
    let measured = general.chain(vector).map(|(kind, emit, is_vector)| {
        let (chains, other) = if is_vector { (15, Reg::v(15)) } else { (15, Reg::X15) };
        let reg = |i: usize| if is_vector { Reg::v((i % chains) as u8) } else { Reg((i % chains) as u8) };
        let latency = cycles(counter, &cells, |a, _| emit(a, reg(0), other));
        let rate = cycles(counter, &cells, |a, i| emit(a, reg(i), other));
        Timing { kinds: vec![kind], width: Bytes::B16, latency: Some(latency), rate, chains }
    });
    let mut all: Vec<Timing> = measured.collect();
    for (kinds, emit) in across() {
        let latency = cycles(counter, &cells, |a, _| emit(a, Reg(0), Reg::X15));
        let rate = cycles(counter, &cells, |a, i| emit(a, Reg((i % 15) as u8), Reg::X15));
        all.push(Timing { kinds: kinds.to_vec(), width: Bytes::B16, latency: Some(latency), rate, chains: 15 });
    }
    for (kind, emit) in placed() {
        all.push(Timing { kinds: vec![kind], width: Bytes::B16, latency: None, rate: cycles(counter, &cells, emit), chains: 1 });
    }
    all
}
