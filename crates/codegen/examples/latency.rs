mod measure;

use dream_cpu::{Cpu, Kind, Width};
use dream_x64::Reg;
use dream_x64::asm::{Alu, Asm, Bls, Cond, L, Mem, Shift, Sz, VShift, vop};
use measure::{Cycles, executable};

type Emit = fn(&mut Asm, L, Reg, Reg);
const COPIES: usize = 48;
const ROUNDS: i64 = 2000;

fn general() -> Vec<(Kind, Emit)> {
    vec![
        (Kind::Alu, |a, _, d, s| a.alu(Alu::Add, Sz::Q, d, s)),
        (Kind::AluImm, |a, _, d, _| a.alu_imm(Alu::Add, Sz::Q, d, 3)),
        (Kind::Extend, |a, _, d, _| a.movzx(Sz::B, d, d)),
        (Kind::SignExtend, |a, _, d, _| a.movsx(Sz::D, Sz::Q, d, d)),
        (Kind::Lea, |a, _, d, s| a.lea(Sz::Q, d, Mem::base_index(d, s, 1, 8))),
        (Kind::Lea2, |a, _, d, s| a.lea(Sz::Q, d, Mem::base_index(d, s, 1, 0))),
        (Kind::LeaS, |a, _, d, s| a.lea(Sz::Q, d, Mem::base_index(d, s, 4, 8))),
        (Kind::LeaS2, |a, _, d, s| a.lea(Sz::Q, d, Mem::base_index(d, s, 4, 0))),
        (Kind::Shift, |a, _, d, _| a.shift_imm(Shift::Shl, Sz::Q, d, 3)),
        (Kind::ShiftX, |a, _, d, s| a.bmi_shift(vop::SHLX, Sz::Q, d, d, s)),
        (Kind::Rotate, |a, _, d, _| a.rorx(Sz::Q, d, d, 5)),
        (Kind::Mul, |a, _, d, s| a.imul(Sz::Q, d, s)),
        (Kind::MulImm, |a, _, d, _| a.imul_imm(Sz::Q, d, d, 77)),
        (Kind::Popcnt, |a, _, d, _| a.popcnt(Sz::Q, d, d)),
        (Kind::Lzcnt, |a, _, d, _| a.lzcnt(Sz::Q, d, d)),
        (Kind::Tzcnt, |a, _, d, _| a.tzcnt(Sz::Q, d, d)),
        (Kind::Bls, |a, _, d, _| a.bls(Bls::R, Sz::Q, d, d)),
        (Kind::Andn, |a, _, d, s| a.bmi3(vop::ANDN, Sz::Q, d, d, s)),
        (Kind::Bzhi, |a, _, d, s| a.bmi_shift(vop::BZHI, Sz::Q, d, d, s)),
        (Kind::Pdep, |a, _, d, s| a.bmi3(vop::PDEP, Sz::Q, d, d, s)),
        (Kind::Bswap, |a, _, d, _| a.bswap(Sz::Q, d)),
        (Kind::Cmov, |a, _, d, s| a.cmov(Cond::E, Sz::Q, d, s)),
        (Kind::CmovA, |a, _, d, s| a.cmov(Cond::A, Sz::Q, d, s)),
    ]
}

fn vector() -> Vec<(Kind, Emit)> {
    vec![
        (Kind::VLogic, |a, l, d, s| a.v3(vop::VPAND, l, d, d, s)),
        (Kind::FLogic, |a, l, d, s| a.v3(vop::VANDPS, l, d, d, s)),
        (Kind::VAdd, |a, l, d, s| a.v3(vop::VPADDD, l, d, d, s)),
        (Kind::VAddSat, |a, l, d, s| a.v3(vop::VPADDSB, l, d, d, s)),
        (Kind::VMinMax, |a, l, d, s| a.v3(vop::VPMINSD, l, d, d, s)),
        (Kind::VAbs, |a, l, d, _| a.v2(vop::VPABSD, l, d, d)),
        (Kind::VCmpEq, |a, l, d, s| a.v3(vop::VPCMPEQD, l, d, d, s)),
        (Kind::VCmpGt64, |a, l, d, s| a.v3(vop::VPCMPGTQ, l, d, d, s)),
        (Kind::VMul16, |a, l, d, s| a.v3(vop::VPMULLW, l, d, d, s)),
        (Kind::VMul32, |a, l, d, s| a.v3(vop::VPMULLD, l, d, d, s)),
        (Kind::VMulWide, |a, l, d, s| a.v3(vop::VPMULUDQ, l, d, d, s)),
        (Kind::VMadd, |a, l, d, s| a.v3(vop::VPMADDWD, l, d, d, s)),
        (Kind::VSad, |a, l, d, s| a.v3(vop::VPSADBW, l, d, d, s)),
        (Kind::VShiftImm, |a, l, d, _| a.v_shift(VShift::Dll, l, d, d, 3)),
        (Kind::VShiftVar, |a, l, d, s| a.v3(vop::VPSLLVD, l, d, d, s)),
        (Kind::VByteShift, |a, l, d, _| a.v_shift(VShift::BytesRight, l, d, d, 3)),
        (Kind::VShuffle, |a, l, d, _| a.v2i(vop::VPSHUFD, l, d, d, 0x1b)),
        (Kind::VShufB, |a, l, d, s| a.v3(vop::VPSHUFB, l, d, d, s)),
        (Kind::VUnpack, |a, l, d, s| a.v3(vop::VPUNPCKLDQ, l, d, d, s)),
        (Kind::VPack, |a, l, d, s| a.v3(vop::VPACKSSWB, l, d, d, s)),
        (Kind::VAlign, |a, l, d, s| a.v3i(vop::VPALIGNR, l, d, d, s, 3)),
        (Kind::VPermQ, |a, _, d, _| a.v2i(vop::VPERMQ, L::Y, d, d, 0x1b)),
        (Kind::VPermD, |a, _, d, s| a.v3(vop::VPERMD, L::Y, d, s, d)),
        (Kind::VPerm2x128, |a, _, d, s| a.v3i(vop::VPERM2I128, L::Y, d, d, s, 0x21)),
        (Kind::VInsert128, |a, _, d, s| a.v3i(vop::VINSERTI128, L::Y, d, d, s, 1)),
        (Kind::VExtract128, |a, _, d, _| a.v_st_imm(vop::VEXTRACTI128_ST, L::Y, d, d, 1)),
        (Kind::VBroadcast, |a, l, d, _| a.v2(vop::VPBROADCASTD, l, d, d)),
        (Kind::VBlendImm, |a, l, d, s| a.v3i(vop::VPBLENDD, l, d, d, s, 5)),
        (Kind::VBlendVar, |a, l, d, s| a.v4(vop::VPBLENDVB, l, d, d, s, s)),
        (Kind::VExtend, |a, l, d, _| a.v2(vop::VPMOVZXWD, l, d, d)),
        (Kind::FAdd, |a, l, d, s| a.v3(vop::VADDPD, l, d, d, s)),
        (Kind::FMul, |a, l, d, s| a.v3(vop::VMULPD, l, d, d, s)),
        (Kind::Fma, |a, l, d, s| a.v3(vop::VFMADD231PD, l, d, s, s)),
        (Kind::FMinMax, |a, l, d, s| a.v3(vop::VMINPD, l, d, d, s)),
        (Kind::FCmp, |a, l, d, s| a.v3i(vop::VCMPPD, l, d, d, s, 1)),
        (Kind::FDiv32, |a, l, d, s| a.v3(vop::VDIVPS, l, d, d, s)),
        (Kind::FDiv64, |a, l, d, s| a.v3(vop::VDIVPD, l, d, d, s)),
        (Kind::FSqrt32, |a, l, d, _| a.v2(vop::VSQRTPS, l, d, d)),
        (Kind::FSqrt64, |a, l, d, _| a.v2(vop::VSQRTPD, l, d, d)),
        (Kind::FRound, |a, l, d, _| a.v2i(vop::VROUNDPD, l, d, d, 9)),
        (Kind::FConvert, |a, l, d, _| a.v2(vop::VCVTDQ2PS, l, d, d)),
    ]
}

fn cycles(counter: &mut Cycles, ones: &[f64; 4], body: impl Fn(&mut Asm, usize)) -> f64 {
    let mut a = Asm::new();
    a.push(Reg::RBX);
    a.push(Reg::RBP);
    for r in 0..16 {
        a.v2(vop::VMOVUPS, L::Y, Reg::v(r), Mem::base(Reg::RDI, 0));
    }
    for r in [Reg::RAX, Reg::RDX, Reg::RBX, Reg::RBP, Reg::RSI, Reg::R8, Reg::R9, Reg::R10, Reg::R11] {
        a.mov_imm(r, 0x1234567);
    }
    a.mov_imm(Reg::RCX, ROUNDS);
    a.align(6);
    let top = a.label();
    a.bind(top);
    (0..COPIES).for_each(|i| body(&mut a, i));
    a.dec(Sz::Q, Reg::RCX);
    a.jcc(Cond::Ne, top);
    a.vzeroupper();
    a.pop(Reg::RBP);
    a.pop(Reg::RBX);
    a.ret();
    let at = executable(&a.finish(true).bytes);
    let run: extern "C" fn(*const f64) = unsafe { std::mem::transmute(at) };
    counter.fewest(40, || run(ones.as_ptr())) as f64 / (ROUNDS as usize * COPIES) as f64
}

fn main() {
    let cpu = Cpu::native().expect("this machine cannot run the generated code");
    println!("{:14} {:>5} {:>9} {:>9} {:>9} {:>9}", cpu.name, "width", "latency", "measured", "1/rate", "measured");
    let ones = [f64::from_bits(0x3f80_0000_3f80_0000); 4];
    let mut counter = Cycles::open();
    let (mut checked, mut off) = (0, 0);
    let regs = [Reg::RAX, Reg::RDX, Reg::RBX, Reg::RBP, Reg::RSI, Reg::R8, Reg::R9, Reg::R10];
    let general = general().into_iter().map(|(k, e)| (k, e, L::X, false));
    let vector = [L::X, L::Y].into_iter().flat_map(|l| vector().into_iter().map(move |(k, e)| (k, e, l, true)));
    for (k, emit, l, is_vector) in general.chain(vector) {
        let w = if l == L::Y { Width::B32 } else { Width::B16 };
        let c = cpu.cost(k, w);
        let reg = |i: usize| if is_vector { Reg::v(i as u8 % 12) } else { regs[i % regs.len()] };
        let other = if is_vector { Reg::v(15) } else { Reg::R11 };
        let latency = cycles(&mut counter, &ones, |a, _| emit(a, l, reg(0), other));
        let many = if is_vector { 12 } else { regs.len() };
        let rate = cycles(&mut counter, &ones, |a, i| emit(a, l, reg(i), other));
        let mut p = dream_cpu::Pressure::default();
        p.add(&c, 1.0);
        let bound = p.cycles(cpu).max(c.latency as f64 / many as f64);
        let wrong = (latency - c.latency as f64).abs() > 0.3 + 0.1 * c.latency as f64 || (rate - bound).abs() > 0.12 + 0.12 * bound;
        checked += 1;
        off += wrong as u32;
        println!("{:14} {:>5} {:9} {:9.2} {:9.2} {:9.2}{}", format!("{k:?}"), if l == L::Y { 32 } else { 16 }, c.latency, latency, bound, rate, if wrong { "  differs" } else { "" });
    }
    println!("{checked} checked, {off} differ");
}
