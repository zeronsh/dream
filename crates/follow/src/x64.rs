use crate::act::{Act, CARRY, Callee, Cell, Do, FLAGS, Goes, Only, Spot};
use crate::bits::{ADDRESS, After, BELOW, COMPARES, EQUAL, FLAGS_AT, How, In, NEGATIVE, Of, TOO_FAR, Turn, Wide, is_less, mask};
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

fn spot(a: Arg) -> Option<Spot> {
    match a {
        Arg::R(r) => Some(Spot::Reg(r.0)),
        Arg::M(m) => cell_of(&m).map(Spot::Cell),
        _ => None,
    }
}
fn is_short_move(args: &[(Arg, u8)]) -> bool {
    let (to, from) = (spot(args[0].0), spot(args[1].0));
    matches!((to, from), (Some(Spot::Cell(_)), Some(Spot::Reg(_)))) || matches!((to, from), (Some(Spot::Reg(_)), Some(Spot::Cell(_)))) && args[0].1 >= 4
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
fn bytes_of_a_lane(o: Vop) -> Option<u8> {
    Some(match o {
        VMOVDQU8_ST => 1,
        VMOVDQU16_ST => 2,
        VMOVUPS_ST | VMOVAPS_ST | VMOVDQU32_ST | VMOVDQU_ST => 4,
        VMOVUPD_ST | VMOVAPD_ST | VMOVDQU64_ST => 8,
        _ => return None,
    })
}
fn lanes_of_a_mask(o: Vop) -> Option<u32> {
    Some(match o {
        KANDB | KANDNB | KORB | KXNORB | KXORB | KNOTB | KMOVB | KMOVB_GPR | KSHIFTRB | KSHIFTLB => 8,
        KANDW | KANDNW | KORW | KXNORW | KXORW | KNOTW | KMOVW | KMOVW_GPR | KSHIFTRW | KSHIFTLW => 16,
        KANDD | KANDND | KORD | KXNORD | KXORD | KNOTD | KMOVD | KMOVD_GPR | KSHIFTRD | KSHIFTLD => 32,
        _ => return None,
    })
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
    let reads_some_lanes = masked || matches!(o, VPMASKMOVD | VPMASKMOVQ | VMASKMOVPS | VMASKMOVPD);
    for (k, a) in args.iter().enumerate().skip(1) {
        match a.0 {
            Arg::M(m) if reads_some_lanes => out.address(&m),
            Arg::R(r) if k == 1 && args.len() > 2 && (keeps_the_first(o) || loads_a_lane) => out.0.push(Do::Merge(r.0)),
            _ => out.take(*a),
        }
    }
    if let (true, (Arg::M(m), bytes), Some(lane)) = (masked, args[0], bytes_of_a_lane(o)) {
        return out.0.extend(cell_of(&m).map(|at| Do::FillLanes { at, bytes, lane, chosen_by: Reg::k(d.how.k).0 }));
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
        Op::Mov | Op::Movzx | Op::Movsx if is_short_move(args) => {
            for a in [args[0].0, args[1].0] {
                if let Arg::M(m) = a {
                    out.address(&m);
                }
            }
            let (Some(to), Some(from)) = (spot(args[0].0), spot(args[1].0)) else { unreachable!() };
            out.0.push(Do::Short { to, from, bytes: args[1].1.min(args[0].1), signed: if d.op == Op::Movsx { args[0].1 * 8 } else { 0 } });
        }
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

fn wide(d: &Decoded) -> Vec<Wide> {
    let mut out = vec![];
    let args = d.args();
    let operand = |(a, bytes): (Arg, u8)| match a {
        Arg::R(r) if !r.is_vec() && !r.is_mask() => In::reg(r.0),
        Arg::SecondByte(r) => In { turn: Some(Turn::Right(8)), ..In::reg(r.0) },
        Arg::I(n) => In::number(n as u64),
        Arg::M(m) => cell_of(&m).map_or(In { of: Of::Unknown, ..In::number(0) }, |c| In { of: Of::Cell(c, bytes), ..In::number(0) }),
        _ => In { of: Of::Unknown, ..In::number(0) },
    };
    let ask = |out: &mut Vec<Wide>, of: In, bits: u32, what| {
        if let Of::Reg(_) = of.of {
            out.push(Wide::Ask { of, bits: 64, mask: mask(bits), signed: false, what });
        }
    };
    if !matches!(d.op, Op::Lea | Op::Nop) {
        for (a, _) in args {
            if let Arg::M(m) = a {
                m.base.iter().chain(m.index.iter().map(|x| &x.0).filter(|x| !x.is_vec())).for_each(|r| ask(&mut out, In::reg(r.0), 64, ADDRESS));
            }
        }
    }
    let Some(&(first, bytes)) = args.first() else {
        if let Op::SignToDx = d.op {
            let bits = d.sz.bits();
            let turn = Some(Turn::Arithmetic(bits - 1));
            out.push(Wide::Make { to: RDX, how: How::Is, a: In { turn, ..In::reg(RAX) }, b: In::number(0), bits, after: After::Zeroes });
        }
        return out;
    };
    if let (Arg::R(r), Op::Vec(o)) = (first, d.op)
        && let Some(lanes) = lanes_of_a_mask(o).filter(|_| r.is_mask())
    {
        out.push(Wide::Make { to: r.0, how: How::Any, a: In::number(0), b: In::number(0), bits: lanes, after: After::Zeroes });
    }
    let bits = bytes as u32 * 8;
    let to = match first {
        Arg::R(r) if !r.is_vec() && !r.is_mask() => Some(r.0),
        _ => None,
    };
    let after = |to: u8, bits: u32| if bits < 32 { After::Keeps(to) } else { After::Zeroes };
    let x = operand(args[0]);
    let y = args.get(1).map(|a| operand(*a));
    let z = args.get(2).map(|a| operand(*a));
    let none = In::number(0);
    let make = |out: &mut Vec<Wide>, how, a: In, b: In| {
        if let Some(to) = to {
            out.push(Wide::Make { to, how, a, b, bits, after: after(to, bits) });
        } else if let Arg::SecondByte(_) = first {
        } else if let (Arg::M(_), Of::Reg(_)) = (first, b.of) {
            ask(out, b, bits, "gives memory");
        }
    };
    let flags = |out: &mut Vec<Wide>, how, a: In, b: In, bits: u32| out.push(Wide::Make { to: FLAGS_AT, how, a, b, bits, after: After::Signs });
    let by_flags = |out: &mut Vec<Wide>| ask(out, In::reg(FLAGS_AT), 64, "chooses by a comparison of");
    let of_a_shift = |by: In| if let Of::Number(k) = by.of { Some(k as u32 & if bits == 64 { 63 } else { 31 }) } else { None };
    match d.op {
        Op::Alu(o) => {
            let y = y.unwrap();
            let how = match o {
                Alu::Add => How::Sum,
                Alu::Adc | Alu::Sbb | Alu::Sub | Alu::Cmp => How::Minus,
                Alu::And => How::And,
                Alu::Or => How::Or,
                Alu::Xor => How::Xor,
            };
            let is_same = x == y && matches!(o, Alu::Sub | Alu::Xor | Alu::Cmp);
            if matches!(o, Alu::Adc | Alu::Sbb) {
                by_flags(&mut out);
            }
            if o != Alu::Cmp {
                if x == y && o == Alu::Sub { make(&mut out, How::Is, none, none) } else if x == y && o == Alu::Sbb { make(&mut out, How::Any, none, none) } else { make(&mut out, how, x, y) }
            }
            match o {
                _ if is_same => flags(&mut out, How::Any, none, none, bits),
                Alu::And => flags(&mut out, How::AndForFlags, x, y, bits),
                Alu::Sbb if x == y => flags(&mut out, How::Any, none, none, bits),
                _ => flags(&mut out, How::Whole, x, y, bits),
            }
            if matches!(o, Alu::Cmp | Alu::Sub | Alu::And) {
                out.push(Wide::Compare { a: x, b: y, bits, by_and: o == Alu::And });
            }
        }
        Op::Test => {
            flags(&mut out, How::AndForFlags, x, y.unwrap(), bits);
            out.push(Wide::Compare { a: x, b: y.unwrap(), bits, by_and: true });
        }
        Op::Mov | Op::MovAbs => {
            let is_followed = matches!(first, Arg::M(m) if cell_of(&m).is_some()) || matches!(args[1].0, Arg::M(_)) && bits >= 32;
            if !is_followed {
                make(&mut out, How::Is, y.unwrap(), y.unwrap());
            }
        }
        Op::Movnti | Op::Movbe => make(&mut out, How::Any, none, y.unwrap()),
        Op::Movzx | Op::Movsx => make(&mut out, How::Field { at: 0, bits: args[1].1 as u32 * 8, signed: d.op == Op::Movsx, by: 0 }, y.unwrap(), none),
        Op::Lea => {
            let Arg::M(m) = args[1].0 else { return out };
            let base = m.base.map_or(none, |r| In::reg(r.0));
            let index = m.index.map_or(none, |(r, by)| In { turn: Some(Turn::Left(by.trailing_zeros())), ..In::reg(r.0) });
            if m.base.is_some() || m.index.is_some() {
                make(&mut out, How::Sum, base, index);
                if let (Some(to), 1..) = (to, m.disp.unsigned_abs()) {
                    out.push(Wide::More { to, a: In::number(m.disp as i64 as u64), bits, after: After::Zeroes });
                }
            }
        }
        Op::Xchg if matches!(args[1].0, Arg::R(_)) && to.is_some() => {
            let (y, second) = (y.unwrap(), if let Arg::R(r) = args[1].0 { r.0 } else { return out });
            if bits != 64 {
                make(&mut out, How::Is, y, y);
                out.push(Wide::Make { to: second, how: How::Is, a: x, b: x, bits, after: after(second, bits) });
            }
        }
        Op::Xadd | Op::Xchg => {
            ask(&mut out, x, bits, "gives memory");
            ask(&mut out, y.unwrap(), bits, "gives memory");
        }
        Op::Cmpxchg => {
            ask(&mut out, In::reg(RAX), bits, COMPARES);
            ask(&mut out, y.unwrap(), bits, "gives memory");
        }
        Op::Imul => {
            let (a, b) = if let Some(z) = z { (y.unwrap(), z) } else { (x, y.unwrap()) };
            make(&mut out, How::Times, a, b);
            flags(&mut out, How::Whole, a, b, bits);
        }
        Op::Unary(Un1::Not) => make(&mut out, How::Xor, x, In::number(!0)),
        Op::Unary(Un1::Neg) => {
            make(&mut out, How::Minus, none, x);
            flags(&mut out, How::Whole, x, none, bits);
        }
        Op::Unary(Un1::Mul | Un1::Imul) => {
            let rax = In::reg(RAX);
            if bits == 8 {
                out.push(Wide::Make { to: RAX, how: How::Whole, a: rax, b: x, bits: 8, after: After::Zeroes });
            } else {
                out.push(Wide::Make { to: RAX, how: How::Times, a: rax, b: x, bits, after: after(RAX, bits) });
                out.push(Wide::Make { to: RDX, how: if d.op == Op::Unary(Un1::Mul) { How::High } else { How::Whole }, a: rax, b: x, bits, after: after(RDX, bits) });
            }
            flags(&mut out, How::Whole, rax, x, bits);
        }
        Op::Unary(Un1::Div | Un1::Idiv) => {
            ask(&mut out, x, bits, "divides by");
            ask(&mut out, In::reg(RAX), if bits == 8 { 16 } else { bits }, "divides");
            if bits != 8 {
                ask(&mut out, In::reg(RDX), bits, "divides");
                let signed = d.op == Op::Unary(Un1::Idiv);
                out.push(Wide::Make { to: RDX, how: How::Rest { signed, by_zero_ends: true }, a: In { of: Of::Unknown, ..none }, b: x, bits, after: after(RDX, bits) });
                if !signed {
                    out.push(Wide::Make { to: RAX, how: How::Share { of_a_pair: true }, a: In::reg(RAX), b: In::reg(RDX), bits, after: after(RAX, bits) });
                }
            }
        }
        Op::Inc | Op::Dec => {
            make(&mut out, How::Minus, x, In::number(1));
            flags(&mut out, How::Whole, x, none, bits);
        }
        Op::Shift(o) => {
            let y = y.unwrap();
            let turn = of_a_shift(y);
            match (o, turn) {
                (Shift::Shl, Some(k)) => make(&mut out, How::Is, In { turn: Some(Turn::Left(k)), ..x }, x),
                (Shift::Shr, Some(k)) => make(&mut out, How::Is, In { turn: Some(Turn::Right(k)), ..x }, x),
                (Shift::Sar, Some(k)) => make(&mut out, How::Is, In { turn: Some(Turn::Arithmetic(k)), ..x }, x),
                (Shift::Rol, Some(k)) => make(&mut out, How::Is, In { turn: Some(Turn::Around(bits - k % bits)), ..x }, x),
                (Shift::Ror, Some(k)) => make(&mut out, How::Is, In { turn: Some(Turn::Around(k)), ..x }, x),
                (Shift::Shl, None) => make(&mut out, How::ByLeft, x, y),
                (Shift::Shr | Shift::Sar, None) => make(&mut out, How::ByAnother { shrinks: true }, x, y),
                (Shift::Rol | Shift::Ror, None) => make(&mut out, How::ByAnother { shrinks: false }, x, y),
                _ => {}
            }
            flags(&mut out, How::Whole, x, none, bits);
        }
        Op::Shld | Op::Shrd => {
            let (y, z) = (y.unwrap(), z.unwrap());
            match (d.op, of_a_shift(z)) {
                (_, Some(0)) => {}
                (Op::Shld, Some(k)) => make(&mut out, How::Pair(bits - k), x, y),
                (_, Some(k)) => make(&mut out, How::Pair(k), y, x),
                _ => make(&mut out, How::ByAnother { shrinks: false }, x, z),
            }
            flags(&mut out, How::Whole, x, y, bits);
        }
        Op::Bt(o) => {
            let y = y.unwrap();
            if let Of::Number(k) = y.of {
                let k = k as u32 % bits;
                flags(&mut out, How::Field { at: k, bits: 1, signed: false, by: 0 }, x, y, bits);
                match o {
                    Bt::Test => {}
                    Bt::Set => make(&mut out, How::Or, x, In::number(1 << k)),
                    Bt::Reset => make(&mut out, How::And, x, In::number(!(1 << k))),
                    Bt::Flip => make(&mut out, How::Xor, x, In::number(1 << k)),
                }
            } else {
                flags(&mut out, How::ByAnother { shrinks: false }, x, y, bits);
                if o != Bt::Test {
                    make(&mut out, How::ByAnother { shrinks: false }, x, y);
                }
            }
        }
        Op::Popcnt | Op::Lzcnt | Op::Bsr | Op::Tzcnt | Op::Bsf => {
            let how = match d.op {
                Op::Popcnt => How::Count,
                Op::Lzcnt | Op::Bsr => How::Top,
                _ => How::Bottom,
            };
            make(&mut out, how, y.unwrap(), y.unwrap());
            flags(&mut out, how, y.unwrap(), y.unwrap(), bits);
        }
        Op::Bswap => make(&mut out, How::TurnBytes, x, x),
        Op::Crc32 => {
            ask(&mut out, x, 32, "counts in");
            ask(&mut out, y.unwrap(), args[1].1 as u32 * 8, "counts in");
        }
        Op::Set(_) => {
            by_flags(&mut out);
            make(&mut out, How::Truth, none, none);
        }
        Op::Cmov(c) => {
            by_flags(&mut out);
            let how = match c {
                Cond::B | Cond::Be => How::IfBelow,
                Cond::A | Cond::Ae => How::IfAbove,
                _ => How::One,
            };
            make(&mut out, how, x, y.unwrap());
        }
        Op::Jcc(_) => by_flags(&mut out),
        Op::Bls(_) => {
            make(&mut out, How::Minus, y.unwrap(), y.unwrap());
            flags(&mut out, How::Whole, y.unwrap(), none, bits);
        }
        Op::Vec(VCVTSI2SD | VCVTSI2SS) => {
            if let Some(&(a, bytes)) = args.last() {
                ask(&mut out, operand((a, bytes)), bytes as u32 * 8, "makes a float of");
            }
        }
        Op::Vec(MULX) => {
            let (x, by) = (In::reg(RDX), z.unwrap());
            if let (Arg::R(low), _) = args[1] {
                out.push(Wide::Make { to: low.0, how: How::Times, a: x, b: by, bits, after: After::Zeroes });
            }
            make(&mut out, How::High, x, by);
        }
        Op::Vec(o) if to.is_some() && args.len() == 3 => {
            let (y, z) = (y.unwrap(), z.unwrap());
            match o {
                ANDN => {
                    make(&mut out, How::And, In { not: true, ..y }, z);
                    flags(&mut out, How::AndForFlags, In { not: true, ..y }, z, bits);
                }
                SHLX => make(&mut out, How::ByLeft, y, z),
                SHRX | SARX => make(&mut out, How::ByAnother { shrinks: true }, y, z),
                RORX => make(&mut out, How::Is, In { turn: Some(Turn::Around(of_a_shift(z).unwrap_or(0))), ..y }, y),
                BZHI | BEXTR => {
                    make(&mut out, How::Whole, y, none);
                    flags(&mut out, How::Whole, y, none, bits);
                }
                PDEP | PEXT => make(&mut out, How::Whole, y, z),
                _ => {}
            }
        }
        _ => {}
    }
    out
}

fn lane_of(o: Vop) -> u32 {
    match o {
        VPMOVMSKB | VPMOVB2M | VPTESTMB => 1,
        VPMOVW2M | VPTESTMW => 2,
        VMOVMSKPS | VPMOVD2M | VPTESTMD => 4,
        _ => 8,
    }
}
fn of_bytes(d: &Decoded, o: Vop, code: &Code, relocs: &Relocs, out: &mut Vec<Wide>) {
    let args = d.args();
    let Some(&(Arg::R(to), size)) = args.first() else { return };
    let unknown = In { of: Of::Unknown, ..In::number(0) };
    let constant = |m: &Address, bytes: usize| {
        let r = relocs.get(&m.at).filter(|r| m.rip && r.kind == RelocKind::Pc32)?;
        let RelocTarget::Rodata(o) = r.target else { return None };
        relocs.constant(code, o as i64 + r.addend + d.end() as i64 - m.at as i64, bytes)
    };
    let bytes_of = |(a, bytes): (Arg, u8)| match a {
        Arg::R(r) if r.is_vec() => In { of: Of::Bytes(r.0), ..In::number(0) },
        Arg::M(m) => {
            let each = if m.each != 0 { m.each } else { bytes } as usize;
            let Some(all) = constant(&m, each) else { return unknown };
            let which = |b: u8| (0..bytes as usize).fold(0, |r, k| r | ((all[k % each] == b) as u64) << k);
            In { of: Of::Constant { zero: which(0) | !mask(bytes as u32), one: which(0xff) }, ..In::number(0) }
        }
        _ => unknown,
    };
    let of_mask = |(a, bytes): (Arg, u8)| match a {
        Arg::R(r) if !r.is_vec() => In::reg(r.0),
        Arg::M(m) => constant(&m, bytes.min(8) as usize).map_or(unknown, |all| In::number(all.iter().rev().fold(0, |n, b| n << 8 | *b as u64))),
        _ => unknown,
    };
    let none = In::number(0);
    let mut make = |how, a, b, bits| out.push(Wide::Make { to: to.0, how, a, b, bits, after: After::Zeroes });
    let masked = d.how.k != 0;
    if to.is_mask() {
        let bits = lanes_of_a_mask(o).unwrap_or(64);
        let bytes = args.get(1).map_or(0, |a| a.1 as u32);
        return match o {
            KANDB | KANDW | KANDD | KANDQ => make(How::And, of_mask(args[1]), of_mask(args[2]), bits),
            KANDNB | KANDNW | KANDND | KANDNQ => make(How::And, In { not: true, ..of_mask(args[1]) }, of_mask(args[2]), bits),
            KORB | KORW | KORD | KORQ => make(How::Or, of_mask(args[1]), of_mask(args[2]), bits),
            KXORB | KXORW | KXORD | KXORQ => make(How::Xor, of_mask(args[1]), of_mask(args[2]), bits),
            KXNORB | KXNORW | KXNORD | KXNORQ => make(How::Xor, In { not: true, ..of_mask(args[1]) }, of_mask(args[2]), bits),
            KNOTB | KNOTW | KNOTD | KNOTQ => make(How::Is, In { not: true, ..of_mask(args[1]) }, none, bits),
            KMOVB | KMOVW | KMOVD | KMOVQ | KMOVB_GPR | KMOVW_GPR | KMOVD_GPR | KMOVQ_GPR => make(How::Is, of_mask(args[1]), none, bits),
            _ if masked => make(How::Within, none, In::reg(Reg::k(d.how.k).0), 64),
            VPTESTMB | VPTESTMW | VPTESTMD | VPTESTMQ => make(How::LanesOfAnd { lane: lane_of(o), bytes }, bytes_of(args[1]), bytes_of(args[2]), 64),
            VPMOVB2M | VPMOVW2M | VPMOVD2M | VPMOVQ2M => make(How::Signs { lane: lane_of(o), bytes }, bytes_of(args[1]), none, 64),
            _ => {}
        };
    }
    if matches!(o, VPMOVMSKB | VMOVMSKPS | VMOVMSKPD) {
        return make(How::Signs { lane: lane_of(o), bytes: args[1].1 as u32 }, bytes_of(args[1]), none, 32);
    }
    if masked || d.before_avx || !to.is_vec() || args.len() < 2 {
        return;
    }
    let (x, y) = (bytes_of(args[1]), args.get(2).map_or(none, |a| bytes_of(*a)));
    let size = size as u32;
    match o {
        _ if args.len() == 2 && is_a_copy(o) || matches!(args[1].0, Arg::M(_)) && is_a_scalar_access(o) => make(How::Is, x, none, size.min(args[1].1 as u32)),
        VPAND | VPANDQ | VANDPS | VANDPD => make(How::And, x, y, size),
        VPANDN | VPANDNQ | VANDNPS | VANDNPD => make(How::And, In { not: true, ..x }, y, size),
        VPOR | VPORQ | VORPS | VORPD => make(How::Or, x, y, size),
        VPXOR | VPXORQ | VXORPS | VXORPD => make(How::Xor, x, y, size),
        _ => {}
    }
}

fn if_carry(c: Cond) -> Option<(u8, bool)> {
    match c {
        Cond::B => Some((CARRY, true)),
        Cond::Ae => Some((CARRY, false)),
        _ => None,
    }
}

fn only(c: Cond) -> Option<Only> {
    let is: fn(i64) -> bool = match c {
        Cond::E => |f| f & EQUAL != 0,
        Cond::Ne => |f| f & EQUAL == 0,
        Cond::B => |f| f & BELOW != 0,
        Cond::Ae => |f| f & BELOW == 0,
        Cond::Be => |f| f & (BELOW | EQUAL) != 0,
        Cond::A => |f| f & (BELOW | EQUAL) == 0,
        Cond::S => |f| f & NEGATIVE != 0,
        Cond::Ns => |f| f & NEGATIVE == 0,
        Cond::O => |f| f & TOO_FAR != 0,
        Cond::No => |f| f & TOO_FAR == 0,
        Cond::L => |f| is_less(f),
        Cond::Ge => |f| !is_less(f),
        Cond::Le => |f| f & EQUAL != 0 || is_less(f),
        Cond::G => |f| f & EQUAL == 0 && !is_less(f),
        _ => return None,
    };
    Some(Only { of: None, is })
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
                Callee::Here(to) => Goes::Either { to, when: if_carry(c), only: only(c) },
                to => Goes::LeaveIf { to, when: if_carry(c) },
            },
            (Op::Jmp, Some(a)) => {
                let base = if let Arg::M(m) = a { m.index.zip(relocs.get(&m.at)).filter(|(x, _)| x.1 == 8 && m.base.is_none()).map(|(_, r)| r) } else { None };
                match base.map(|r| (r.target, r.kind, r.addend)) {
                    Some((RelocTarget::Rodata(o), RelocKind::Abs32, add)) => Goes::Table(table(relocs, (o as i64 + add) as u32)),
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
        let mut wide = wide(&d);
        if let Op::Vec(o) = d.op {
            of_bytes(&d, o, code, relocs, &mut wide);
        }
        Ok(Act { at, len: d.len, does, wide, goes })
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bits::{Bits, compared, decided};

    #[test]
    fn a_store_by_a_mask_writes_only_the_lanes_of_the_mask() {
        for (prefix, lane) in [(0x7f, 1), (0xff, 2), (0x7e, 4), (0xfe, 8)] {
            let d = decode(&[0x62, 0xf1, prefix, 0x49, 0x7f, 0x4c, 0x24, 0x01], 0).unwrap();
            let writes: Vec<Do> = does(&d).unwrap().into_iter().filter(|d| matches!(d, Do::Fill { .. } | Do::FillLanes { .. })).collect();
            assert!(matches!(writes[..], [Do::FillLanes { at: Cell { base: 4, disp: 64 }, bytes: 64, lane: l, chosen_by: 49 }] if l == lane), "{writes:?}");
        }
    }
    #[test]
    fn a_jump_after_two_known_numbers_goes_where_the_numbers_say() {
        let numbers = [0, 1, 2, 7, 0x7fff_ffff, 0x8000_0000, 0xffff_fffe, 0xffff_ffff, 1 << 32, i64::MAX as u64, 1 << 63, !1, !0];
        for bits in [32, 64] {
            for (a, b) in numbers.iter().flat_map(|a| numbers.map(|b| (*a, b))) {
                let flags = compared(Bits::of(a), Bits::of(b), bits, false);
                let (a, b) = (a & mask(bits), b & mask(bits));
                let signed = |x: u64| (x << (64 - bits)) as i64 >> (64 - bits);
                let (x, y) = (signed(a), signed(b));
                let less = signed(a.wrapping_sub(b));
                let too_far = less as i128 != x as i128 - y as i128;
                for (c, goes) in [
                    (Cond::E, a == b),
                    (Cond::Ne, a != b),
                    (Cond::B, a < b),
                    (Cond::Ae, a >= b),
                    (Cond::Be, a <= b),
                    (Cond::A, a > b),
                    (Cond::S, less < 0),
                    (Cond::Ns, less >= 0),
                    (Cond::O, too_far),
                    (Cond::No, !too_far),
                    (Cond::L, x < y),
                    (Cond::Ge, x >= y),
                    (Cond::Le, x <= y),
                    (Cond::G, x > y),
                ] {
                    assert_eq!(decided(flags, only(c).unwrap().is), Some(goes), "{a:#x} {b:#x} {bits} {c:?}");
                }
            }
        }
    }
}
