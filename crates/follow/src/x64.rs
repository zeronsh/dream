use crate::act::{Act, CARRY, Callee, Cell, Do, FLAGS, Goes, Spot};
use crate::whole::{Arch, Relocs, table};
use dream_ir::{Conv, FuncDecl, Param, Sym, Type};
use dream_obj::{Code, Os, RelocKind, RelocTarget};
use dream_x64::abi::{self, Place};
use dream_x64::decode::{Address, Arg, Decoded, Op, decode};
use dream_x64::vop::*;
use dream_x64::{Alu, Bls, Bt, Cond, Reg, Shift, Sz, Un1, Vop};

const RAX: u8 = Reg::RAX.0;
const RCX: u8 = Reg::RCX.0;
const RDX: u8 = Reg::RDX.0;
const RBX: u8 = Reg::RBX.0;
const RSP: u8 = Reg::RSP.0;
const RSI: u8 = Reg::RSI.0;
const RDI: u8 = Reg::RDI.0;
const R11: u8 = Reg::R11.0;

pub struct X64;

fn reads_of(c: Cond) -> &'static [u8] {
    match c {
        Cond::B | Cond::Ae => &[CARRY],
        Cond::Be | Cond::A => &[CARRY, FLAGS],
        _ => &[FLAGS],
    }
}
fn cell_of(m: &Address) -> Option<Cell> {
    (m.index.is_none() && !m.fs && !m.rip).then_some(())?;
    Some(Cell { base: m.base?.0, disp: m.disp as i64 })
}

struct Doing(Vec<Do>);
impl Doing {
    fn read(&mut self, r: Reg) {
        self.0.push(Do::Read(r.0));
    }
    fn reads(&mut self, all: &[u8]) {
        self.0.extend(all.iter().map(|r| Do::Read(*r)));
    }
    fn sets(&mut self, all: &[u8]) {
        self.0.extend(all.iter().map(|r| Do::Set(*r)));
    }
    fn flags(&mut self) {
        self.sets(&[FLAGS, CARRY]);
    }
    fn address(&mut self, m: &Address) {
        m.base.into_iter().chain(m.index.map(|x| x.0)).for_each(|r| self.read(r));
    }
    fn take(&mut self, (a, bytes): (Arg, u8)) {
        match a {
            Arg::R(r) | Arg::SecondByte(r) => self.read(r),
            Arg::M(m) => {
                self.address(&m);
                self.0.extend(cell_of(&m).map(|at| Do::Look { at, bytes }));
            }
            Arg::I(_) | Arg::Code(_) => {}
        }
    }
    fn give(&mut self, (a, bytes): (Arg, u8)) {
        match a {
            Arg::R(r) if bytes < 4 && !r.is_vec() && !r.is_mask() => self.0.push(Do::Part(r.0)),
            Arg::R(r) => self.0.push(Do::Set(r.0)),
            Arg::M(m) => self.0.extend(cell_of(&m).map(|at| Do::Fill { at, bytes })),
            _ => {}
        }
    }
    fn change(&mut self, a: (Arg, u8)) {
        self.take(a);
        self.give(a);
    }
    fn moves(&mut self, to: (Arg, u8), from: (Arg, u8), bytes: u8) {
        for a in [to.0, from.0] {
            if let Arg::M(m) = a {
                self.address(&m);
            }
        }
        let spot = |a: Arg| match a {
            Arg::R(r) => Some(Spot::Reg(r.0)),
            Arg::M(m) => cell_of(&m).map(Spot::Cell),
            _ => None,
        };
        match (spot(to.0), spot(from.0)) {
            (Some(to), Some(from)) => self.0.push(Do::Move { to, from, bytes }),
            _ => {
                if let Arg::R(r) = from.0 {
                    self.read(r);
                }
                self.give(to);
            }
        }
    }
}

fn keeps_the_first(o: Vop) -> bool {
    matches!(o, VCVTSI2SS | VCVTSI2SD | VCVTSS2SD | VCVTSD2SS | VSQRTSS | VSQRTSD | VROUNDSS | VROUNDSD)
}
fn is_a_copy(o: Vop) -> bool {
    matches!(
        o,
        VMOVUPS | VMOVUPD | VMOVAPS | VMOVAPD | VMOVDQU | VMOVDQA | VMOVUPS_ST | VMOVUPD_ST | VMOVAPS_ST | VMOVAPD_ST | VMOVDQU_ST | VMOVDQA_ST | VMOVDQU8 | VMOVDQU8_ST | VMOVDQU16 | VMOVDQU16_ST | VMOVDQU32
            | VMOVDQU32_ST | VMOVDQU64 | VMOVDQU64_ST | KMOVQ | KMOVQ_ST | VMOVQ | VMOVQ_ST | VMOVQ_GPR | VMOVQ_GPR_ST | KMOVQ_GPR | KMOVQ_TO_GPR
    )
}
fn is_a_scalar_access(o: Vop) -> bool {
    matches!(o, VMOVSS | VMOVSD | VMOVSS_ST | VMOVSD_ST)
}
fn compares(o: Vop) -> bool {
    matches!(o, VUCOMISS | VUCOMISD | VCOMISS | VCOMISD | VPTEST | VTESTPS | VTESTPD | KORTESTB | KORTESTW | KORTESTD | KORTESTQ)
}
fn chooses(o: Vop) -> bool {
    matches!(o, VPBLENDMB | VPBLENDMW | VPBLENDMD | VPBLENDMQ)
}
fn builds_on_its_result(o: Vop) -> bool {
    let fused = o.0 & 0xf00 == 0x600 && matches!(o.0 & 0xff, 0x96..=0xbf);
    fused || matches!(o, VPTERNLOGD | VPTERNLOGQ | VPERMT2B | VPERMT2W | VPERMT2D | VPERMT2Q | VPMADD52LUQ | VPMADD52HUQ)
}
fn is_the_same_for_any(o: Vop) -> bool {
    matches!(
        o,
        VXORPS | VXORPD | VPXOR | VPXORQ | VANDNPS | VANDNPD | VPANDN | VPANDNQ | VPSUBB | VPSUBW | VPSUBD | VPSUBQ | VPCMPEQB | VPCMPEQW | VPCMPEQD | VPCMPEQQ | VPCMPGTB | VPCMPGTW | VPCMPGTD | VPCMPGTQ | KXORB
            | KXORW | KXORD | KXORQ | KXNORB | KXNORW | KXNORD | KXNORQ | KANDNB | KANDNW | KANDND | KANDNQ
    )
}

fn of_vectors(out: &mut Doing, d: &Decoded, o: Vop) {
    let args = d.args();
    if compares(o) {
        args.iter().for_each(|a| out.take(*a));
        return out.flags();
    }
    if o == MULX {
        out.reads(&[RDX]);
        out.take(args[2]);
        out.give(args[1]);
        return out.give(args[0]);
    }
    let masked = d.how.k != 0;
    if masked {
        out.reads(&[Reg::k(d.how.k).0]);
        if !d.how.zero && !chooses(o) && matches!(args[0].0, Arg::R(_)) && !matches!(args[0].0, Arg::R(r) if r.is_mask()) {
            out.take(args[0]);
        }
    }
    if !masked && args.len() == 2 {
        let bytes = args[0].1.min(args[1].1);
        if is_a_copy(o) || is_a_scalar_access(o) {
            return out.moves(args[0], args[1], if is_a_copy(o) && bytes >= 16 { 16 << d.l as u8 } else { bytes });
        }
    }
    if let [(_, _), (Arg::R(a), _), (Arg::R(b), _), ..] = args
        && a == b
        && !masked
        && is_the_same_for_any(o)
    {
        return out.give(args[0]);
    }
    let ones_or_zeros = matches!(o, VPTERNLOGD | VPTERNLOGQ) && matches!(args.last(), Some((Arg::I(0 | 0xff), _)));
    if ones_or_zeros && !masked {
        return out.give(args[0]);
    }
    if let (Arg::M(m), _) = args[0] {
        out.address(&m);
    }
    if builds_on_its_result(o) {
        out.take(args[0]);
    }
    let loads_a_lane = matches!(o, VPINSRB | VPINSRW | VPINSRD | VPINSRQ) && matches!(args[args.len() - 2..], [(Arg::M(_), _), (Arg::I(0), _)]);
    for (k, a) in args.iter().enumerate().skip(1) {
        match a.0 {
            Arg::R(r) if k == 1 && args.len() > 2 && (keeps_the_first(o) || loads_a_lane) => out.0.push(Do::Merge(r.0)),
            _ => out.take(*a),
        }
    }
    let of_general_registers = matches!(args[0], (Arg::R(r), 1..4) if !r.is_vec() && !r.is_mask());
    out.give(if of_general_registers { (args[0].0, 4) } else { args[0] });
    if matches!(o, ANDN | BZHI | BEXTR) {
        out.flags();
    }
}

pub fn does(d: &Decoded) -> Result<Vec<Do>, String> {
    let mut out = Doing(Vec::with_capacity(6));
    let args = d.args();
    let same = matches!(args, [(Arg::R(a), _), (Arg::R(b), _)] if a == b);
    match d.op {
        Op::Alu(o) => {
            let sp_moves = matches!(args[0].0, Arg::R(Reg::RSP));
            match (o, args) {
                (Alu::Add | Alu::Sub, [(Arg::R(r), 8), (Arg::I(by), _)]) => {
                    out.0.push(Do::Add { to: r.0, from: r.0, by: if o == Alu::Add { *by } else { -*by } });
                    out.sets(&[FLAGS]);
                    out.0.push(if sp_moves { Do::Know(CARRY, 0) } else { Do::Set(CARRY) });
                    return Ok(out.0);
                }
                (Alu::And, [(Arg::R(Reg::RSP), 8), (Arg::I(_), _)]) => {
                    out.0.push(Do::Align { to: RSP, from: RSP });
                    out.flags();
                    return Ok(out.0);
                }
                (Alu::Or, [(Arg::M(m), _), (Arg::I(0), _)]) => {
                    out.address(m);
                    out.flags();
                    return Ok(out.0);
                }
                (Alu::Adc | Alu::Sbb, _) => out.reads(&[CARRY]),
                _ => {}
            }
            if same && matches!(o, Alu::Xor | Alu::Sub | Alu::Sbb) {
                out.give(args[0]);
            } else {
                args.iter().for_each(|a| out.take(*a));
                if o != Alu::Cmp {
                    out.give(args[0]);
                }
            }
            out.sets(&[FLAGS]);
            out.0.push(if matches!(o, Alu::And | Alu::Or) || o == Alu::Xor { Do::Know(CARRY, 0) } else { Do::Set(CARRY) });
        }
        Op::Test => {
            match args {
                [(Arg::M(m), _), (Arg::R(Reg::RSP), _)] => out.address(m),
                _ => args.iter().for_each(|a| out.take(*a)),
            }
            out.sets(&[FLAGS]);
            out.0.push(Do::Know(CARRY, 0));
        }
        Op::Mov | Op::MovAbs if d.sz == Sz::Q => out.moves(args[0], args[1], 8),
        Op::Mov if d.sz == Sz::D => out.moves(args[0], args[1], 4),
        Op::Mov | Op::MovAbs | Op::Movnti | Op::Movbe | Op::Movzx | Op::Movsx | Op::Bsf | Op::Bsr | Op::Popcnt | Op::Lzcnt | Op::Tzcnt => {
            if let Arg::M(m) = args[0].0 {
                out.address(&m);
            }
            out.take(args[1]);
            if !matches!(d.op, Op::Mov | Op::MovAbs | Op::Movnti | Op::Movbe | Op::Movzx | Op::Movsx) {
                if let Arg::R(r) = args[0].0 {
                    out.0.push(Do::Merge(r.0));
                }
                out.flags();
            }
            out.give(args[0]);
        }
        Op::Lea => {
            let (Arg::R(to), Arg::M(m)) = (args[0].0, args[1].0) else { return Err("a strange lea".into()) };
            match cell_of(&m) {
                Some(c) if d.sz == Sz::Q => out.0.push(Do::Add { to: to.0, from: c.base, by: c.disp }),
                _ => {
                    out.address(&m);
                    out.give(args[0]);
                }
            }
        }
        Op::Xchg => match (args[0].0, args[1].0) {
            (Arg::R(a), Arg::R(b)) if d.sz == Sz::Q => out.0.push(Do::Exchange(a.0, b.0)),
            _ => {
                out.change(args[0]);
                out.change(args[1]);
            }
        },
        Op::Xadd => {
            out.change(args[0]);
            out.change(args[1]);
            out.flags();
        }
        Op::Cmpxchg => {
            out.reads(&[RAX]);
            out.change(args[0]);
            out.take(args[1]);
            out.sets(&[RAX]);
            out.flags();
        }
        Op::Cmpxchg16b => {
            out.reads(&[RAX, RDX, RBX, RCX]);
            out.change(args[0]);
            out.sets(&[RAX, RDX]);
            out.flags();
        }
        Op::Imul => {
            if args.len() == 2 {
                out.take(args[0]);
            }
            out.take(args[1]);
            out.give(args[0]);
            out.flags();
        }
        Op::Unary(o) => match o {
            Un1::Not => out.change(args[0]),
            Un1::Neg => {
                out.change(args[0]);
                out.flags();
            }
            Un1::Mul | Un1::Imul => {
                out.reads(&[RAX]);
                out.take(args[0]);
                out.sets(if d.sz == Sz::B { &[RAX] } else { &[RAX, RDX] });
                out.flags();
            }
            Un1::Div | Un1::Idiv => {
                out.reads(if d.sz == Sz::B { &[RAX] } else { &[RAX, RDX] });
                out.take(args[0]);
                out.sets(if d.sz == Sz::B { &[RAX] } else { &[RAX, RDX] });
                out.flags();
            }
        },
        Op::Inc | Op::Dec => {
            out.change(args[0]);
            out.sets(&[FLAGS]);
        }
        Op::Shift(o) => {
            if matches!(o, Shift::Rcl | Shift::Rcr) {
                out.reads(&[CARRY]);
            }
            args.iter().for_each(|a| out.take(*a));
            out.give(args[0]);
            out.flags();
        }
        Op::Shld | Op::Shrd => {
            args.iter().for_each(|a| out.take(*a));
            out.give(args[0]);
            out.flags();
        }
        Op::Bt(o) => {
            args.iter().for_each(|a| out.take(*a));
            if o != Bt::Test {
                out.give(args[0]);
            }
            out.flags();
        }
        Op::Adcx | Op::Adox => {
            out.reads(&[if d.op == Op::Adcx { CARRY } else { FLAGS }]);
            args.iter().for_each(|a| out.take(*a));
            out.give(args[0]);
            out.sets(&[if d.op == Op::Adcx { CARRY } else { FLAGS }]);
        }
        Op::Crc32 | Op::Sha256rnds2 | Op::Sha256msg1 | Op::Sha256msg2 => {
            args.iter().for_each(|a| out.take(*a));
            out.give(args[0]);
        }
        Op::Bswap => out.change(args[0]),
        Op::SignToDx => {
            out.reads(&[RAX]);
            out.sets(&[RDX]);
        }
        Op::Set(c) => {
            out.reads(reads_of(c));
            if let Arg::M(m) = args[0].0 {
                out.address(&m);
            }
            out.give(args[0]);
        }
        Op::Cmov(c) => {
            out.reads(reads_of(c));
            args.iter().for_each(|a| out.take(*a));
            out.give(args[0]);
        }
        Op::Prefetch(_) | Op::Prefetchw => {
            if let Arg::M(m) = args[0].0 {
                out.address(&m);
            }
        }
        Op::Push => {
            let to = Cell { base: RSP, disp: 0 };
            let moves = Do::Add { to: RSP, from: RSP, by: -8 };
            match args[0].0 {
                Arg::R(r) if r.0 != RSP => out.0.extend([moves, Do::Move { to: Spot::Cell(to), from: Spot::Reg(r.0), bytes: 8 }]),
                Arg::M(m) => {
                    out.address(&m);
                    let from = cell_of(&m).map(|c| if c.base == RSP { Cell { disp: c.disp + 8, ..c } } else { c });
                    out.0.extend([moves, from.map_or(Do::Fill { at: to, bytes: 8 }, |c| Do::Move { to: Spot::Cell(to), from: Spot::Cell(c), bytes: 8 })]);
                }
                _ => out.0.extend([moves, Do::Fill { at: to, bytes: 8 }]),
            }
        }
        Op::Pop => {
            let from = Spot::Cell(Cell { base: RSP, disp: 0 });
            match args[0].0 {
                Arg::R(Reg::RSP) => {
                    out.0.push(Do::Move { to: Spot::Reg(RSP), from, bytes: 8 });
                    return Ok(out.0);
                }
                Arg::R(r) => out.0.push(Do::Move { to: Spot::Reg(r.0), from, bytes: 8 }),
                Arg::M(m) => {
                    out.address(&m);
                    let moved = |c: Cell| if c.base == RSP { Cell { disp: c.disp + 8, ..c } } else { c };
                    out.0.push(cell_of(&m).map_or(Do::Look { at: Cell { base: RSP, disp: 0 }, bytes: 8 }, |c| Do::Move { to: Spot::Cell(moved(c)), from, bytes: 8 }));
                }
                _ => return Err("a strange pop".into()),
            }
            out.0.push(Do::Add { to: RSP, from: RSP, by: 8 });
        }
        Op::Stc | Op::Clc => out.0.push(Do::Know(CARRY, (d.op == Op::Stc) as i64)),
        Op::Cmc => {
            out.reads(&[CARRY]);
            out.sets(&[CARRY]);
        }
        Op::Syscall => {
            out.reads(&[RAX]);
            out.sets(&[RAX, RCX, R11]);
            out.flags();
        }
        Op::Rdtsc => out.sets(&[RAX, RDX]),
        Op::Rdtscp => out.sets(&[RAX, RDX, RCX]),
        Op::Cpuid => {
            out.reads(&[RAX, RCX]);
            out.sets(&[RAX, RBX, RCX, RDX]);
        }
        Op::RepMovs => {
            out.reads(&[RSI, RDI, RCX]);
            out.sets(&[RSI, RDI, RCX]);
        }
        Op::RepStos => {
            out.reads(&[RAX, RDI, RCX]);
            out.sets(&[RDI, RCX]);
        }
        Op::Wrfsbase => out.take(args[0]),
        Op::Vzeroupper => out.0.extend((0..16).map(|k| Do::Shorten(Reg::v(k).0))),
        Op::Vzeroall => out.0.extend((0..16).map(|k| Do::Set(Reg::v(k).0))),
        Op::Vec(o) => of_vectors(&mut out, d, o),
        Op::VecShift(_) => {
            if d.how.k != 0 {
                out.reads(&[Reg::k(d.how.k).0]);
                if !d.how.zero {
                    out.take(args[0]);
                }
            }
            out.take(args[1]);
            out.give(args[0]);
        }
        Op::Bls(Bls::R | Bls::Msk | Bls::I) => {
            out.take(args[1]);
            out.give(args[0]);
            out.flags();
        }
        Op::Jcc(c) => out.reads(reads_of(c)),
        Op::Call | Op::Jmp => {
            if let Some(a) = args.first() {
                out.take(*a);
            }
        }
        Op::Ret | Op::Ud2 | Op::Int3 | Op::Mfence | Op::Lfence | Op::Sfence | Op::Pause | Op::Nop => {}
    }
    Ok(out.0)
}

fn if_carry(c: Cond) -> Option<(u8, bool)> {
    match c {
        Cond::B => Some((CARRY, true)),
        Cond::Ae => Some((CARRY, false)),
        _ => None,
    }
}

impl Arch for X64 {
    const COUNT: usize = Reg::COUNT;
    const STACK: u8 = RSP;
    const LINK: Option<u8> = None;
    const KEPT_OF_A_VECTOR: u8 = 16;
    const WHOLE_VECTOR: u8 = 64;
    const FAILED: u8 = CARRY;
    const GIVEN: u128 = 0;
    const KEPT_BY_A_SWITCH: u128 = 0;
    const RESUMES_ABOVE: i64 = 0;
    const CHAIN_STACK: u32 = abi::chain_stack(true);

    fn is_vector(r: u8) -> bool {
        Reg(r).is_vec()
    }
    fn name(r: u8) -> String {
        match r {
            FLAGS => "the flags".into(),
            CARRY => "the carry".into(),
            r => format!("{:?}", Reg(r)),
        }
    }
    fn act(code: &Code, relocs: &Relocs, at: u32) -> Result<Act, String> {
        let d = decode(&code.bytes, at)?;
        let does = does(&d)?;
        let linked = |k: u32| relocs.get(&k).map(|r| r.target);
        let callee = |a: Arg| match a {
            Arg::Code(to) => match linked(d.imm_at) {
                Some(RelocTarget::Sym(Sym::Func(f))) => Ok(Callee::Func(f)),
                Some(_) => Ok(Callee::Unknown),
                None => u32::try_from(to).map(Callee::Here).map_err(|_| "a jump out of the code".to_owned()),
            },
            Arg::M(m) => Ok(match linked(m.at) {
                Some(RelocTarget::Sym(Sym::Func(f))) if m.base.is_none() && m.index.is_none() => Callee::Func(f),
                _ => Callee::Unknown,
            }),
            _ => Ok(Callee::Unknown),
        };
        let goes = match (d.op, d.args().first().map(|a| a.0)) {
            (Op::Call, _) if matches!(linked(d.imm_at), Some(RelocTarget::TrapOfLibrary)) => Goes::End,
            (Op::Call, Some(a)) => Goes::Call(callee(a)?),
            (Op::Jcc(c), Some(a)) => match callee(a)? {
                Callee::Here(to) => Goes::Either { to, when: if_carry(c), only: None },
                to => Goes::LeaveIf { to, when: if_carry(c) },
            },
            (Op::Jmp, Some(a)) => {
                let base = if let Arg::M(m) = a { m.index.zip(relocs.get(&m.at)).filter(|(x, _)| x.1 == 8 && m.base.is_none()).map(|(_, r)| r) } else { None };
                match base.map(|r| (r.target, r.kind, r.addend)) {
                    Some((RelocTarget::Rodata(o), RelocKind::Abs32, add)) => Goes::Table(table(code, (o as i64 + add) as u32)),
                    _ => match callee(a)? {
                        Callee::Here(to) => Goes::To(to),
                        to => Goes::Leave(to),
                    },
                }
            }
            (Op::Ret, _) => Goes::Return,
            (Op::Ud2 | Op::Int3, _) => Goes::End,
            (Op::Syscall, _) => Goes::System,
            (Op::Lea, _) => match d.address().and_then(|(m, _)| Some((m, relocs.get(&m.at)?))) {
                Some((m, r)) if m.rip => match r.target {
                    RelocTarget::Code(to) => Goes::Resume(to),
                    _ => Goes::On,
                },
                _ => Goes::On,
            },
            _ => Goes::On,
        };
        Ok(Act { at, len: d.len, does, goes })
    }
    fn args(conv: Conv, params: &[Param], given: &[u8]) -> (Vec<Place>, u32) {
        let a = abi::args(conv, params);
        let chosen = |k: usize| given.get(k).filter(|r| **r != FuncDecl::BY_ORDER).map(|r| Place::Reg(Reg(*r)));
        (a.places.iter().enumerate().map(|(k, p)| chosen(k).unwrap_or(*p)).collect(), a.stack)
    }
    fn results(conv: Conv, tys: &[Type]) -> Vec<u8> {
        abi::rets(conv, tys).places.iter().filter_map(|p| if let Place::Reg(r) = p { Some(r.0) } else { None }).collect()
    }
    fn told(bits: u64) -> u128 {
        bits as u128
    }
    fn lost(conv: Conv) -> u128 {
        abi::clobbers(conv).bits() as u128
    }
    fn halves_kept(conv: Conv) -> u128 {
        abi::also_saved(conv).inter(abi::RegSet::VECTORS).bits() as u128
    }
    fn lost_in_system(os: Os) -> u128 {
        abi::lost_in_system(os).bits() as u128
    }
}
