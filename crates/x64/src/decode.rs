use crate::abi::Reg;
use crate::asm::{Alu, Bls, Bt, Cond, L, Masking, Prefetch, Shift, Sz, Un1, VShift, Vop, vop};
use crate::shape::{G, K, Order, shape};
use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    Alu(Alu),
    Test,
    Mov,
    MovAbs,
    Movzx,
    Movsx,
    Movbe,
    Movnti,
    Lea,
    Xchg,
    Xadd,
    Cmpxchg,
    Cmpxchg16b,
    Imul,
    Unary(Un1),
    Inc,
    Dec,
    Shift(Shift),
    Shld,
    Shrd,
    Bt(Bt),
    Popcnt,
    Lzcnt,
    Tzcnt,
    Bsf,
    Bsr,
    Adcx,
    Adox,
    Crc32,
    Sha256rnds2,
    Sha256msg1,
    Sha256msg2,
    Bswap,
    SignToDx,
    Set(Cond),
    Cmov(Cond),
    Prefetch(Prefetch),
    Prefetchw,
    Push,
    Pop,
    Ret,
    Call,
    Jmp,
    Jcc(Cond),
    Ud2,
    Int3,
    Stc,
    Clc,
    Cmc,
    Syscall,
    Mfence,
    Lfence,
    Sfence,
    Pause,
    Rdtsc,
    Rdtscp,
    Cpuid,
    RepMovs,
    RepStos,
    Nop,
    Wrfsbase,
    Vzeroupper,
    Vzeroall,
    Vec(Vop),
    VecShift(VShift),
    Bls(Bls),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Address {
    pub base: Option<Reg>,
    pub index: Option<(Reg, u8)>,
    pub disp: i32,
    pub at: u32,
    pub rip: bool,
    pub fs: bool,
    pub each: u8,
    explicit: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arg {
    R(Reg),
    SecondByte(Reg),
    M(Address),
    I(i64),
    Code(i64),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Decoded {
    pub at: u32,
    pub len: u32,
    pub op: Op,
    pub sz: Sz,
    pub l: L,
    pub lock: bool,
    pub imm_at: u32,
    pub evex: bool,
    pub before_avx: bool,
    pub how: Masking,
    args: [(Arg, u8); 4],
    count: u8,
}
impl Decoded {
    pub fn args(&self) -> &[(Arg, u8)] {
        &self.args[..self.count as usize]
    }
    pub fn arg(&self, i: usize) -> Arg {
        self.args()[i].0
    }
    pub fn end(&self) -> u32 {
        self.at + self.len
    }
    pub fn address(&self) -> Option<(Address, u32)> {
        self.args().iter().find_map(|(a, n)| if let Arg::M(m) = a { Some((*m, *n as u32)) } else { None })
    }
}

const NONE: (Arg, u8) = (Arg::I(0), 0);

struct Decoder<'a> {
    code: &'a [u8],
    at: usize,
    pos: usize,
    rex: u8,
    has_rex: bool,
    wide16: bool,
    fs: bool,
}

type Res<T> = Result<T, String>;

impl Decoder<'_> {
    fn bad<T>(&self, what: &str) -> Res<T> {
        let end = (self.at + 15).min(self.code.len());
        Err(format!("{what} at {:#x}: {:02x?}", self.at, &self.code[self.at..end]))
    }
    fn byte(&mut self) -> Res<u8> {
        let Some(b) = self.code.get(self.pos) else { return self.bad("truncated instruction") };
        self.pos += 1;
        Ok(*b)
    }
    fn int(&mut self, n: usize) -> Res<i64> {
        let Some(b) = self.code.get(self.pos..self.pos + n) else { return self.bad("truncated instruction") };
        self.pos += n;
        let v = b.iter().rev().fold(0u64, |v, b| v << 8 | *b as u64);
        let unused = 64 - 8 * n as u32;
        Ok((v << unused) as i64 >> unused)
    }
    fn sz(&self, op: u8) -> Sz {
        if op & 1 == 0 { Sz::B } else { self.word() }
    }
    fn word(&self) -> Sz {
        if self.rex & 8 != 0 {
            Sz::Q
        } else if self.wide16 {
            Sz::W
        } else {
            Sz::D
        }
    }
    fn gpr(&self, n: u8, bytes: u32) -> Res<Arg> {
        if bytes == 1 && !self.has_rex && (4..8).contains(&n) {
            return self.bad("high byte register");
        }
        Ok(Arg::R(Reg(n)))
    }
    fn modrm(&mut self) -> Res<(u8, Arg)> {
        let b = self.byte()?;
        let (md, reg, rm) = (b >> 6, b >> 3 & 7 | (self.rex & 4) << 1, b & 7);
        let high = (self.rex & 1) << 3;
        if md == 3 {
            return Ok((reg, Arg::R(Reg(rm | high))));
        }
        let mut m = Address { base: Some(Reg(rm | high)), index: None, disp: 0, at: 0, rip: false, fs: self.fs, each: 0, explicit: md != 0 };
        if rm == 4 {
            let s = self.byte()?;
            let index = s >> 3 & 7 | (self.rex & 2) << 2;
            if index != 4 {
                m.index = Some((Reg(index), 1 << (s >> 6)));
            }
            m.base = Some(Reg(s & 7 | high));
            if md == 0 && s & 7 == 5 {
                m.base = None;
            }
        } else if rm == 5 && md == 0 {
            m.base = None;
            m.rip = true;
        }
        m.at = self.pos as u32;
        m.explicit |= m.base.is_none();
        m.disp = match md {
            1 => self.int(1)?,
            0 if m.base.is_some() => 0,
            _ => self.int(4)?,
        } as i32;
        Ok((reg, Arg::M(m)))
    }
    fn done(&self, op: Op, sz: Sz, args: &[(Arg, u8)]) -> Decoded {
        let mut all = [NONE; 4];
        all[..args.len()].copy_from_slice(args);
        let args_len = args.len() as u8;
        Decoded { at: self.at as u32, len: (self.pos - self.at) as u32, op, sz, l: L::X, lock: false, imm_at: 0, evex: false, before_avx: false, how: Masking::NONE, args: all, count: args_len }
    }
    fn plain(&self, op: Op) -> Res<Decoded> {
        Ok(self.done(op, Sz::D, &[]))
    }
    fn rm_check(&self, a: Arg, bytes: u32) -> Res<(Arg, u8)> {
        Ok((if let Arg::R(r) = a { self.gpr(r.0, bytes)? } else { a }, bytes as u8))
    }
    fn rm_reg(&mut self, op: Op, sz: Sz) -> Res<Decoded> {
        let (reg, rm) = self.modrm()?;
        let n = sz.bytes();
        Ok(self.done(op, sz, &[self.rm_check(rm, n)?, (self.gpr(reg, n)?, n as u8)]))
    }
    fn reg_rm(&mut self, op: Op, sz: Sz, from: Sz) -> Res<Decoded> {
        let (reg, rm) = self.modrm()?;
        Ok(self.done(op, sz, &[(self.gpr(reg, sz.bytes())?, sz.bytes() as u8), self.rm_check(rm, from.bytes())?]))
    }
    fn with_imm(&mut self, mut d: Decoded, n: usize) -> Res<Decoded> {
        d.imm_at = self.pos as u32;
        let v = self.int(n)?;
        d.args[d.count as usize] = (Arg::I(v), d.sz.bytes() as u8);
        d.count += 1;
        d.len = (self.pos - self.at) as u32;
        Ok(d)
    }
    fn byte_imm(&mut self, d: Decoded) -> Res<Decoded> {
        let mut d = self.with_imm(d, 1)?;
        let last = &mut d.args[d.count as usize - 1];
        if let (Arg::I(v), n) = last {
            *v &= 0xff;
            *n = 1;
        }
        Ok(d)
    }
    fn branch(&mut self, op: Op, n: usize) -> Res<Decoded> {
        let imm_at = self.pos as u32;
        let d = self.int(n)?;
        let mut r = self.done(op, Sz::Q, &[(Arg::Code(self.pos as i64 + d), 8)]);
        r.imm_at = imm_at;
        Ok(r)
    }

    fn one(&mut self) -> Res<Decoded> {
        let (mut rep, mut repne, mut lock) = (false, false, false);
        let mut b = self.byte()?;
        while b == 0x3e {
            b = self.byte()?;
        }
        loop {
            match b {
                0x66 => self.wide16 = true,
                0xf2 => repne = true,
                0xf3 => rep = true,
                0xf0 if !lock => lock = true,
                0x64 => self.fs = true,
                _ => break,
            }
            b = self.byte()?;
        }
        if matches!(b, 0xc4 | 0xc5) {
            if self.wide16 | rep | repne | lock {
                return self.bad("prefix before VEX");
            }
            return self.vex(b);
        }
        if b == 0x62 {
            if self.wide16 | rep | repne | lock {
                return self.bad("prefix before EVEX");
            }
            return self.evex();
        }
        if b & 0xf0 == 0x40 {
            (self.rex, self.has_rex) = (b, true);
            b = self.byte()?;
        }
        let mut d = if b == 0x0f { self.two_byte(rep, repne)? } else { self.legacy(b, rep, repne)? };
        d.lock = lock;
        if lock && !(matches!(d.op, Op::Alu(_) | Op::Xadd | Op::Cmpxchg | Op::Cmpxchg16b | Op::Inc | Op::Dec) && matches!(d.arg(0), Arg::M(_))) {
            return self.bad("lock prefix");
        }
        if self.wide16 && matches!(d.op, Op::Push | Op::Pop | Op::Ret | Op::Call | Op::Jmp | Op::Jcc(_)) {
            return self.bad("size prefix");
        }
        let memory = d.args().iter().find_map(|(a, _)| if let Arg::M(m) = a { Some(*m) } else { None });
        if self.fs && memory.is_none_or(|m| m.base.is_some() || m.index.is_some() || m.rip) {
            return self.bad("segment prefix");
        }
        if matches!(d.op, Op::Movbe | Op::Movnti | Op::Prefetch(_) | Op::Prefetchw) && (memory.is_none() || d.op == Op::Movnti && self.wide16) {
            return self.bad("unknown instruction");
        }
        Ok(d)
    }

    fn legacy(&mut self, b: u8, rep: bool, repne: bool) -> Res<Decoded> {
        if repne || rep && !matches!(b, 0x90 | 0xa4 | 0xa5 | 0xaa | 0xab) {
            return self.bad("repeat prefix");
        }
        let sz = self.sz(b);
        let word = self.word();
        let small = if sz == Sz::Q { 4 } else { sz.bytes() as usize };
        let low = b & 7 | (self.rex & 1) << 3;
        let bytes = sz.bytes();
        match b {
            0..=0x3f if b & 7 < 6 => {
                let op = Op::Alu(ALUS[b as usize >> 3]);
                match b & 7 {
                    0 | 1 => self.rm_reg(op, sz),
                    2 | 3 => self.reg_rm(op, sz, sz),
                    _ => {
                        let d = self.done(op, sz, &[(Arg::R(Reg::RAX), bytes as u8)]);
                        self.with_imm(d, small)
                    }
                }
            }
            0x50..=0x57 => Ok(self.done(Op::Push, Sz::Q, &[(Arg::R(Reg(low)), 8)])),
            0x58..=0x5f => Ok(self.done(Op::Pop, Sz::Q, &[(Arg::R(Reg(low)), 8)])),
            0x63 => self.reg_rm(Op::Movsx, word, Sz::D),
            0x68 | 0x6a => {
                let d = self.done(Op::Push, Sz::Q, &[]);
                self.with_imm(d, if b == 0x68 { 4 } else { 1 })
            }
            0x69 | 0x6b => {
                let d = self.reg_rm(Op::Imul, word, word)?;
                self.with_imm(d, if b == 0x6b { 1 } else if word == Sz::W { 2 } else { 4 })
            }
            0x70..=0x7f => self.branch(Op::Jcc(Cond::ALL[b as usize & 15]), 1),
            0x80 | 0x81 | 0x83 => {
                let (op, rm) = self.modrm()?;
                let d = self.done(Op::Alu(ALUS[op as usize & 7]), sz, &[self.rm_check(rm, bytes)?]);
                self.with_imm(d, if b == 0x81 { small } else { 1 })
            }
            0x84 | 0x85 => self.rm_reg(Op::Test, sz),
            0x86 | 0x87 => self.rm_reg(Op::Xchg, sz),
            0x88 | 0x89 => self.rm_reg(Op::Mov, sz),
            0x8a | 0x8b => self.reg_rm(Op::Mov, sz, sz),
            0x8d => {
                let mut d = self.reg_rm(Op::Lea, word, word)?;
                d.args[1].1 = 0;
                if let Arg::R(_) = d.arg(1) { self.bad("lea of a register") } else { Ok(d) }
            }
            0x8f => {
                let (op, rm) = self.modrm()?;
                if op & 7 != 0 {
                    return self.bad("unknown instruction");
                }
                Ok(self.done(Op::Pop, Sz::Q, &[(rm, 8)]))
            }
            0x90 if rep => self.plain(Op::Pause),
            0x90 if self.wide16 && self.rex & 9 == 0 => Ok(self.done(Op::Nop, Sz::W, &[])),
            0x90 if !self.wide16 && self.rex & 1 == 0 => self.plain(Op::Nop),
            0x99 => Ok(self.done(Op::SignToDx, word, &[])),
            0xa8 | 0xa9 => {
                let d = self.done(Op::Test, sz, &[(Arg::R(Reg::RAX), bytes as u8)]);
                self.with_imm(d, small)
            }
            0xa4 | 0xa5 if rep => Ok(self.done(Op::RepMovs, sz, &[])),
            0xaa | 0xab if rep => Ok(self.done(Op::RepStos, sz, &[])),
            0xb0..=0xb7 => {
                let d = self.done(Op::Mov, Sz::B, &[(self.gpr(low, 1)?, 1)]);
                self.with_imm(d, 1)
            }
            0xb8..=0xbf if word == Sz::Q => {
                let d = self.done(Op::MovAbs, Sz::Q, &[(Arg::R(Reg(low)), 8)]);
                self.with_imm(d, 8)
            }
            0xb8..=0xbf => {
                let d = self.done(Op::Mov, word, &[(Arg::R(Reg(low)), word.bytes() as u8)]);
                self.with_imm(d, word.bytes() as usize)
            }
            0xc0 | 0xc1 | 0xd0..=0xd3 => {
                let (op, rm) = self.modrm()?;
                let op = [Shift::Rol, Shift::Ror, Shift::Rcl, Shift::Rcr, Shift::Shl, Shift::Shr, Shift::Shl, Shift::Sar][op as usize & 7];
                let mut d = self.done(Op::Shift(op), sz, &[self.rm_check(rm, bytes)?]);
                if b < 0xd0 {
                    return self.byte_imm(d);
                }
                d.args[1] = if b & 2 == 0 { (Arg::I(1), 0) } else { (Arg::R(Reg::RCX), 1) };
                d.count = 2;
                Ok(d)
            }
            0xc3 => self.plain(Op::Ret),
            0xc6 | 0xc7 => {
                let (op, rm) = self.modrm()?;
                if op & 7 != 0 {
                    return self.bad("unknown instruction");
                }
                let d = self.done(Op::Mov, sz, &[self.rm_check(rm, bytes)?]);
                self.with_imm(d, small)
            }
            0xcc => self.plain(Op::Int3),
            0xe8 => self.branch(Op::Call, 4),
            0xe9 => self.branch(Op::Jmp, 4),
            0xeb => self.branch(Op::Jmp, 1),
            0xf5 => self.plain(Op::Cmc),
            0xf6 | 0xf7 => {
                let (op, rm) = self.modrm()?;
                let rm = self.rm_check(rm, bytes)?;
                let un = match op & 7 {
                    0 => {
                        let d = self.done(Op::Test, sz, &[rm]);
                        return self.with_imm(d, small);
                    }
                    2 => Un1::Not,
                    3 => Un1::Neg,
                    4 => Un1::Mul,
                    5 => Un1::Imul,
                    6 => Un1::Div,
                    7 => Un1::Idiv,
                    _ => return self.bad("unknown instruction"),
                };
                Ok(self.done(Op::Unary(un), sz, &[rm]))
            }
            0xf8 => self.plain(Op::Clc),
            0xf9 => self.plain(Op::Stc),
            0xfe | 0xff => {
                let (op, rm) = self.modrm()?;
                match (op & 7, b) {
                    (0, _) => Ok(self.done(Op::Inc, sz, &[self.rm_check(rm, bytes)?])),
                    (1, _) => Ok(self.done(Op::Dec, sz, &[self.rm_check(rm, bytes)?])),
                    (2, 0xff) => Ok(self.done(Op::Call, Sz::Q, &[(rm, 8)])),
                    (4, 0xff) => Ok(self.done(Op::Jmp, Sz::Q, &[(rm, 8)])),
                    (6, 0xff) => Ok(self.done(Op::Push, Sz::Q, &[(rm, 8)])),
                    _ => self.bad("unknown instruction"),
                }
            }
            _ => self.bad("unknown instruction"),
        }
    }

    fn before_avx(&mut self, prefix: u32) -> Res<Option<Decoded>> {
        let start = self.pos;
        let first = self.byte()?;
        let (map, op) = match first {
            0x38 => (2, self.byte()?),
            0x3a => (3, self.byte()?),
            _ => (1, first),
        };
        let narrow = Vop(op as u32 | map << 8 | prefix << 10);
        let wide = self.rex & 8 != 0;
        let as_vec = |a: Arg| if let Arg::R(r) = a { Arg::R(Reg::v(r.0)) } else { a };
        if (map, prefix) == (1, 1) && matches!(op, 0x71..=0x73) {
            let (reg, rm) = self.modrm()?;
            let shift = SHIFTS.iter().find(|s| !s.needs_evex() && **s as u8 == op & 15 | (reg & 7) << 4);
            let (Some(s), Arg::R(_)) = (shift, rm) else { return self.bad("unknown instruction") };
            let d = self.done(Op::VecShift(*s), Sz::Q, &[(as_vec(rm), 16), (as_vec(rm), 16)]);
            return self.byte_imm(d).map(|d| Some(Decoded { before_avx: true, ..d }));
        }
        if let Some(blend) = BLENDS.iter().find(|o| o.before_avx() == narrow) {
            let (reg, rm) = self.modrm()?;
            let (reg, mask) = (Arg::R(Reg::v(reg)), Arg::R(Reg::v(0)));
            let d = self.done(Op::Vec(*blend), Sz::D, &[(reg, 16), (reg, 16), (as_vec(rm), 16), (mask, 16)]);
            return Ok(Some(Decoded { before_avx: true, ..d }));
        }
        let o = Vop(narrow.0 | if wide && !sized(narrow) { 1 << 12 } else { 0 });
        if o.name().is_none() || !o.is_before_avx() {
            self.pos = start;
            return Ok(None);
        }
        let (reg, rm) = self.modrm()?;
        let Some((order, widths)) = shape(o, L::X, matches!(rm, Arg::M(_))) else { return self.bad("unknown instruction") };
        let v = if matches!(order, Order::RegVRm) { reg } else { 0 };
        let mut d = self.arranged(o, order, widths, wide, reg, v, rm)?;
        if has_immediate(o) {
            d = self.byte_imm(d)?;
        }
        d.before_avx = true;
        Ok(Some(d))
    }
    fn two_byte(&mut self, rep: bool, repne: bool) -> Res<Decoded> {
        if let Some(d) = self.before_avx(if repne { 3 } else if rep { 2 } else { self.wide16 as u32 })? {
            return Ok(d);
        }
        let b = self.byte()?;
        let sz = self.sz(b);
        let word = self.word();
        let cond = Cond::ALL[b as usize & 15];
        let scalar = matches!(b, 0xae | 0xb8 | 0xbc | 0xbd | 0x38);
        if (rep || repne) && !scalar {
            return self.bad("repeat prefix");
        }
        match b {
            0x01 if self.byte()? == 0xf9 => self.plain(Op::Rdtscp),
            0x05 => self.plain(Op::Syscall),
            0x0b => self.plain(Op::Ud2),
            0x0d | 0x18 => {
                let (k, rm) = self.modrm()?;
                let op = match (b, k & 7) {
                    (0x0d, 1) => Op::Prefetchw,
                    (0x18, 0) => Op::Prefetch(Prefetch::Nta),
                    (0x18, 1) => Op::Prefetch(Prefetch::T0),
                    (0x18, 2) => Op::Prefetch(Prefetch::T1),
                    (0x18, 3) => Op::Prefetch(Prefetch::T2),
                    _ => return self.bad("unknown instruction"),
                };
                Ok(self.done(op, Sz::B, &[(rm, 1)]))
            }
            0x1f => {
                let (_, rm) = self.modrm()?;
                Ok(self.done(Op::Nop, word, &[(rm, word.bytes() as u8)]))
            }
            0x31 => self.plain(Op::Rdtsc),
            0x38 => {
                let b = self.byte()?;
                match b {
                    0xf0 | 0xf1 if repne => {
                        let from = self.sz(b);
                        let to = if self.rex & 8 != 0 { Sz::Q } else { Sz::D };
                        self.reg_rm(Op::Crc32, to, from)
                    }
                    0xcb..=0xcd if !rep && !repne && !self.wide16 => {
                        let (reg, rm) = self.modrm()?;
                        let rm = if let Arg::R(r) = rm { Arg::R(Reg::v(r.0)) } else { rm };
                        let args = [(Arg::R(Reg::v(reg)), 16), (rm, 16), (Arg::R(Reg::v(0)), 16)];
                        let op = [Op::Sha256rnds2, Op::Sha256msg1, Op::Sha256msg2][b as usize - 0xcb];
                        Ok(self.done(op, Sz::D, if b == 0xcb { &args } else { &args[..2] }))
                    }
                    0xf0 if !rep => self.reg_rm(Op::Movbe, word, word),
                    0xf1 if !rep => self.rm_reg(Op::Movbe, word),
                    0xf6 if rep || self.wide16 => {
                        let sz = if self.rex & 8 != 0 { Sz::Q } else { Sz::D };
                        self.reg_rm(if rep { Op::Adox } else { Op::Adcx }, sz, sz)
                    }
                    _ => self.bad("unknown instruction"),
                }
            }
            0x40..=0x4f => self.reg_rm(Op::Cmov(cond), word, word),
            0x80..=0x8f => self.branch(Op::Jcc(cond), 4),
            0x90..=0x9f => {
                let (_, rm) = self.modrm()?;
                Ok(self.done(Op::Set(cond), Sz::B, &[self.rm_check(rm, 1)?]))
            }
            0xa2 => self.plain(Op::Cpuid),
            0xa3 | 0xab | 0xb3 | 0xbb => self.rm_reg(Op::Bt(BTS[b as usize >> 3 & 3]), word),
            0xa4 | 0xac => {
                let d = self.rm_reg(if b == 0xa4 { Op::Shld } else { Op::Shrd }, word)?;
                self.byte_imm(d)
            }
            0xa5 | 0xad => {
                let mut d = self.rm_reg(if b == 0xa5 { Op::Shld } else { Op::Shrd }, word)?;
                d.args[2] = (Arg::R(Reg::RCX), 1);
                d.count = 3;
                Ok(d)
            }
            0xae => {
                let (k, rm) = self.modrm()?;
                match (k & 7, rm) {
                    (2, Arg::R(_)) if rep && self.rex & 8 != 0 => Ok(self.done(Op::Wrfsbase, Sz::Q, &[(rm, 8)])),
                    (5, Arg::R(Reg(0))) if !rep => self.plain(Op::Lfence),
                    (6, Arg::R(Reg(0))) if !rep => self.plain(Op::Mfence),
                    (7, Arg::R(Reg(0))) if !rep => self.plain(Op::Sfence),
                    _ => self.bad("unknown instruction"),
                }
            }
            0xaf => self.reg_rm(Op::Imul, word, word),
            0xb0 | 0xb1 => self.rm_reg(Op::Cmpxchg, sz),
            0xb6 if !self.has_rex && self.code.get(self.pos).is_some_and(|m| m & 0xc4 == 0xc4) => {
                let (reg, rm) = self.modrm()?;
                let Arg::R(rm) = rm else { unreachable!() };
                Ok(self.done(Op::Movzx, word, &[(self.gpr(reg, word.bytes())?, word.bytes() as u8), (Arg::SecondByte(Reg(rm.0 - 4)), 1)]))
            }
            0xb6 | 0xb7 | 0xbe | 0xbf => self.reg_rm(if b < 0xb8 { Op::Movzx } else { Op::Movsx }, word, if b & 1 == 0 { Sz::B } else { Sz::W }),
            0xb8 | 0xbc | 0xbd if rep => self.reg_rm([Op::Popcnt, Op::Tzcnt, Op::Lzcnt][(b as usize & 7).saturating_sub(3)], word, word),
            0xbc | 0xbd if !rep && !repne => self.reg_rm(if b == 0xbc { Op::Bsf } else { Op::Bsr }, word, word),
            0xba if !rep => {
                let (k, rm) = self.modrm()?;
                if k & 7 < 4 {
                    return self.bad("unknown instruction");
                }
                let d = self.done(Op::Bt(BTS[k as usize & 3]), word, &[(rm, word.bytes() as u8)]);
                self.byte_imm(d)
            }
            0xc0 | 0xc1 => self.rm_reg(Op::Xadd, sz),
            0xc3 => self.rm_reg(Op::Movnti, word),
            0xc7 => match self.modrm()? {
                (k, m @ Arg::M(_)) if k & 7 == 1 && word == Sz::Q => Ok(self.done(Op::Cmpxchg16b, Sz::Q, &[(m, 16)])),
                _ => self.bad("unknown instruction"),
            },
            0xc8..=0xcf => Ok(self.done(Op::Bswap, word, &[(Arg::R(Reg(b & 7 | (self.rex & 1) << 3)), word.bytes() as u8)])),
            _ => self.bad("unknown instruction"),
        }
    }

    fn evex(&mut self) -> Res<Decoded> {
        let (p0, p1, p2) = (self.byte()?, self.byte()?, self.byte()?);
        let l = match p2 >> 5 & 3 {
            0 => L::X,
            1 => L::Y,
            2 => L::Z,
            _ => return self.bad("rounding control"),
        };
        if p0 & 0x0c != 0 || p0 & 3 == 0 || p1 & 4 == 0 {
            return self.bad("a form of EVEX that is not emitted");
        }
        let each = p2 & 0x10 != 0;
        let how = Masking { k: p2 & 7, zero: p2 & 0x80 != 0 };
        self.rex = (!p0 >> 7) << 2 | (!p0 >> 6 & 1) << 1 | !p0 >> 5 & 1;
        let v = !p1 >> 3 & 15 | (!p2 & 8) << 1;
        let op = self.byte()?;
        let key = op as u32 | (p0 as u32 & 3) << 8 | (p1 as u32 & 3) << 10 | (p1 as u32 >> 7) << 12;
        let start = self.pos;
        let (reg, rm) = self.modrm()?;
        let reg = reg | (!p0 & 0x10);
        let rm = match rm {
            Arg::R(r) => Arg::R(Reg(r.0 | (!p0 & 0x40) >> 2)),
            rm => rm,
        };
        if how.zero && how.k == 0 || each && matches!(rm, Arg::R(_)) {
            return self.bad("a form of EVEX that is not emitted");
        }
        let full = 16 << l as u8;
        if matches!(key & 0xfff, 0x571..=0x573) {
            let quad = key >> 12 != 0;
            let shift = SHIFTS.iter().find(|s| {
                let own = **s as u8;
                let w = own >> 7 != 0 || matches!(s, VShift::Qrl | VShift::Qll);
                own & 0x7f == op & 15 | (reg & 7) << 4 && (w == quad)
            });
            let (Some(s), Arg::R(rm)) = (shift, rm) else { return self.bad("unknown instruction") };
            if how.k != 0 && matches!(s, VShift::BytesRight | VShift::BytesLeft) {
                return self.bad("unknown instruction");
            }
            let mut d = self.done(Op::VecShift(*s), Sz::Q, &[(Arg::R(Reg::v(v)), full), (Arg::R(Reg::v(rm.0)), full)]);
            (d.l, d.evex, d.how) = (l, true, how);
            return self.byte_imm(d);
        }
        let Some(o) = Vop::from_evex(key).or_else(|| Vop::from_evex(key & 0xfff).filter(|o| sized(*o))) else { return self.bad("unknown instruction") };
        let wide = key >> 12 != 0;
        let Some((order, widths)) = shape(o, l, matches!(rm, Arg::M(_))) else { return self.bad("unknown instruction") };
        let kept = matches!(rm, Arg::M(_)) && matches!(order, Order::RmReg) || widths[0] == K;
        if how.zero && kept || how.k != 0 && !o.takes_mask() {
            return self.bad("a form of EVEX that is not emitted");
        }
        let lane = 4 << wide as u8;
        if each && o.lane_for_each() != Some(lane) {
            return self.bad("a form of EVEX that is not emitted");
        }
        let mut d = self.arranged(o, order, widths, wide, reg, v, rm)?;
        if let Some((Arg::M(m), n)) = d.args.iter_mut().find(|a| matches!(a.0, Arg::M(_))) {
            m.each = if each { lane } else { 0 };
            if self.code[start] >> 6 == 1 {
                m.disp *= if each { lane } else { *n } as i32;
            }
        }
        (d.l, d.evex, d.how) = (l, true, how);
        if has_immediate(o) { self.byte_imm(d) } else { Ok(d) }
    }
    #[allow(clippy::too_many_arguments)]
    fn arranged(&mut self, o: Vop, order: Order, widths: [i8; 3], wide: bool, reg: u8, v: u8, rm: Arg) -> Res<Decoded> {
        let sz = if wide { Sz::Q } else { Sz::D };
        let place = |a: Arg, w: i8| match (a, w) {
            (Arg::R(r), K) => (Arg::R(Reg::k(r.0 & 7)), 8),
            (Arg::R(r), 0..) => (Arg::R(Reg::v(r.0)), w as u8),
            (a, G) => (a, sz.bytes() as u8),
            (a, w) => (a, w.unsigned_abs()),
        };
        let r = place(Arg::R(Reg(reg)), widths[0]);
        let vv = place(Arg::R(Reg(v)), widths[1]);
        let m = place(rm, widths[2]);
        let general = |a: (Arg, u8), w: i8| w < 0 && matches!(a.0, Arg::R(r) if r.is_vec());
        if v != 0 && matches!(order, Order::RegRm | Order::RmReg) || general(r, widths[0]) || general(m, widths[2]) {
            return self.bad("unused operand is set");
        }
        let args: &[_] = match order {
            Order::RegRm => &[r, m],
            Order::RmReg => &[m, r],
            Order::RegVRm => &[r, vv, m],
            Order::RmVReg => &[m, vv, r],
            Order::RegRmV => &[r, m, vv],
        };
        Ok(self.done(Op::Vec(o), sz, args))
    }

    fn vex(&mut self, first: u8) -> Res<Decoded> {
        let mut map = 1;
        let mut tail = self.byte()?;
        self.rex = (!tail >> 7) << 2;
        if first == 0xc4 {
            map = tail & 31;
            self.rex |= (!tail >> 6 & 1) << 1 | !tail >> 5 & 1;
            tail = self.byte()?;
        }
        let wide = first == 0xc4 && tail >> 7 != 0;
        let l = if tail & 4 != 0 { L::Y } else { L::X };
        let v = !tail >> 3 & 15;
        let op = self.byte()?;
        if !(1..=3).contains(&map) || (map, op) == (1, 0x77) && (tail & 3 != 0 || v != 0) {
            return self.bad("unknown instruction");
        }
        if (map, op) == (1, 0x77) {
            return self.plain(if l == L::Y { Op::Vzeroall } else { Op::Vzeroupper });
        }
        let (reg, rm) = self.modrm()?;
        let narrow = Vop(op as u32 | (map as u32) << 8 | (tail as u32 & 3) << 10);
        let as_vec = |a: Arg| if let Arg::R(r) = a { Arg::R(Reg::v(r.0)) } else { a };
        if map == 1 && matches!(op, 0x71..=0x73) {
            let shift = SHIFTS.iter().find(|s| !s.needs_evex() && **s as u8 == op & 15 | (reg & 7) << 4);
            let (Some(s), Arg::R(_), 1) = (shift, rm, tail & 3) else { return self.bad("unknown instruction") };
            let n = 16 << l as u8;
            let mut d = self.done(Op::VecShift(*s), Sz::Q, &[(Arg::R(Reg::v(v)), n), (as_vec(rm), n)]);
            d.l = l;
            return self.byte_imm(d);
        }
        if narrow == vop::BLS {
            if l != L::X {
                return self.bad("unknown instruction");
            }
            let sz = if wide { Sz::Q } else { Sz::D };
            let kind = match reg & 7 {
                1 => Bls::R,
                2 => Bls::Msk,
                3 => Bls::I,
                _ => return self.bad("unknown instruction"),
            };
            return Ok(self.done(Op::Bls(kind), sz, &[(Arg::R(Reg(v)), sz.bytes() as u8), (rm, sz.bytes() as u8)]));
        }
        let o = Vop(narrow.0 | if wide && !sized(narrow) { 1 << 12 } else { 0 });
        let Some((order, widths)) = shape(o, l, matches!(rm, Arg::M(_))) else { return self.bad("unknown instruction") };
        let mut d = self.arranged(o, order, widths, wide, reg, v, rm)?;
        d.l = l;
        if has_immediate(o) {
            d = self.byte_imm(d)?;
            if let (vop::VBLENDVPS | vop::VBLENDVPD | vop::VPBLENDVB, Arg::I(m)) = (o, d.args[3].0) {
                d.args[3] = (Arg::R(Reg::v(m as u8 >> 4)), 16 << l as u8);
            }
        }
        Ok(d)
    }
}

const ALUS: [Alu; 8] = [Alu::Add, Alu::Or, Alu::Adc, Alu::Sbb, Alu::And, Alu::Sub, Alu::Xor, Alu::Cmp];
const BTS: [Bt; 4] = [Bt::Test, Bt::Set, Bt::Reset, Bt::Flip];
const BLENDS: [Vop; 3] = [vop::VPBLENDVB, vop::VBLENDVPS, vop::VBLENDVPD];
const SHIFTS: [VShift; 13] = VShift::ALL;

fn sized(o: Vop) -> bool {
    use vop::*;
    matches!(o, VCVTSI2SS | VCVTSI2SD | VCVTTSS2SI | VCVTTSD2SI | VCVTSS2SI | VCVTSD2SI | ANDN | PDEP | PEXT | MULX | BZHI | BEXTR | SHLX | SARX | SHRX | RORX)
}
pub fn has_immediate(o: Vop) -> bool {
    o.0 >> 8 & 3 == 3 || matches!(o.0 & 0x3ff, 0x170 | 0x1c2 | 0x1c4 | 0x1c6)
}

pub fn decode(code: &[u8], at: u32) -> Result<Decoded, String> {
    if at as usize >= code.len() {
        return Err(format!("no code at {at:#x}"));
    }
    Decoder { code, at: at as usize, pos: at as usize, rex: 0, has_rex: false, wide16: false, fs: false }.one()
}

pub fn disassemble(code: &[u8]) -> Result<Vec<Decoded>, String> {
    let mut v = vec![];
    let mut at = 0;
    while (at as usize) < code.len() {
        let d = decode(code, at)?;
        at = d.end();
        v.push(d);
    }
    Ok(v)
}

fn register(r: Reg, bytes: u8) -> String {
    let n = r.enc() as usize;
    if r.is_mask() {
        return format!("k{n}");
    }
    if r.is_vec() {
        return format!("{}mm{n}", ["x", "y", "z"][(bytes / 16).max(1).ilog2() as usize]);
    }
    if n >= 8 {
        return format!("r{n}{}", ["b", "w", "d", ""][bytes.trailing_zeros().min(3) as usize]);
    }
    let base = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"][n];
    match bytes {
        1 => ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"][n].into(),
        2 => base.into(),
        4 => format!("e{base}"),
        _ => format!("r{base}"),
    }
}

fn pointer(bytes: u8) -> &'static str {
    match bytes {
        0 => "",
        1 => "BYTE PTR ",
        2 => "WORD PTR ",
        4 => "DWORD PTR ",
        8 => "QWORD PTR ",
        16 => "XMMWORD PTR ",
        32 => "YMMWORD PTR ",
        _ => "ZMMWORD PTR ",
    }
}

fn hex(d: i32) -> String {
    if d < 0 { format!("-{:#x}", d.unsigned_abs()) } else { format!("+{d:#x}") }
}

impl fmt::Display for Address {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.fs {
            return write!(f, "fs:{:#x}", self.disp);
        }
        if self.base.is_none() && self.index.is_none() && !self.rip {
            return write!(f, "ds:{:#x}", self.disp);
        }
        let mut parts = vec![];
        if self.rip {
            parts.push("rip".to_string());
        }
        parts.extend(self.base.map(|b| register(b, 8)));
        parts.extend(self.index.map(|(i, s)| format!("{}*{s}", register(i, 8))));
        write!(f, "[{}{}]", parts.join("+"), if self.explicit { hex(self.disp) } else { String::new() })
    }
}

impl Decoded {
    fn mnemonic(&self) -> String {
        let cond = |c: Cond| format!("{c:?}").to_lowercase();
        match self.op {
            Op::Alu(o) => format!("{o:?}").to_lowercase(),
            Op::Unary(o) => format!("{o:?}").to_lowercase(),
            Op::Shift(o) => format!("{o:?}").to_lowercase(),
            Op::Bt(o) => ["bt", "bts", "btr", "btc"][o as usize & 3].into(),
            Op::Bls(Bls::R) => "blsr".into(),
            Op::Bls(Bls::Msk) => "blsmsk".into(),
            Op::Bls(Bls::I) => "blsi".into(),
            Op::SignToDx => ["", "cwd", "cdq", "cqo"][self.sz as usize].into(),
            Op::Set(c) => format!("set{}", cond(c)),
            Op::Cmov(c) => format!("cmov{}", cond(c)),
            Op::Jcc(c) => format!("j{}", cond(c)),
            Op::Prefetch(k) => format!("prefetch{}", format!("{k:?}").to_lowercase()),
            Op::Movsx if self.args[1].1 == 4 => "movsxd".into(),
            Op::Nop if self.count == 0 && self.sz == Sz::W => "xchg".into(),
            Op::RepMovs => "rep movs".into(),
            Op::RepStos => "rep stos".into(),
            Op::VecShift(s) => ["vpsrlw", "vpsraw", "vpsllw", "vpsrld", "vpsrad", "vpslld", "vpsrlq", "vpsllq", "vpsrldq", "vpslldq", "vprold", "vprolq", "vpsraq"][SHIFTS.iter().position(|x| *x == s).unwrap()].into(),
            Op::Vec(vop::VPERMILPSV) => "vpermilps".into(),
            Op::Vec(vop::VPERMILPDV) => "vpermilpd".into(),
            Op::Vec(vop::VPCLMULQDQ) if matches!(self.args[3].0, Arg::I(0 | 1 | 16 | 17)) => {
                let half = |k: i64| if matches!(self.args[3].0, Arg::I(i) if i & k != 0) { 'h' } else { 'l' };
                format!("vpclmul{}q{}qdq", half(1), half(16))
            }
            Op::Vec(o) => {
                let n = format!("{o:?}").to_lowercase();
                let n = n.trim_end_matches("_st").trim_end_matches("_to_gpr").trim_end_matches("_gpr").trim_end_matches("_k");
                if self.evex {
                    return self.evex_name(n);
                }
                match (n.strip_prefix("vcmp"), self.args.get(3)) {
                    (Some(kind), Some((Arg::I(p @ 0..8), _))) => format!("vcmp{}{kind}", PREDICATES[*p as usize]),
                    _ => n.into(),
                }
            }
            o => format!("{o:?}").to_lowercase(),
        }
    }
}

const PREDICATES: [&str; 8] = ["eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord"];

impl Decoded {
    fn evex_name(&self, n: &str) -> String {
        let n = match n {
            "vpand" => "vpandd",
            "vpandn" => "vpandnd",
            "vpor" => "vpord",
            "vpxor" => "vpxord",
            "vmovdqu" => "vmovdqu32",
            "vmovdqa" => "vmovdqa32",
            "vinserti128" => "vinserti32x4",
            "vinsertf128" => "vinsertf32x4",
            "vextracti128" => "vextracti32x4",
            "vextractf128" => "vextractf32x4",
            "vbroadcasti128" => "vbroadcasti32x4",
            "vbroadcastf128" => "vbroadcastf32x4",
            "vpermqv" => "vpermq",
            n => n,
        };
        if let Some(kind) = n.strip_prefix("vround") {
            return format!("vrndscale{kind}");
        }
        let imm = self.args().last().and_then(|a| if let (Arg::I(v), _) = a { Some(*v as usize) } else { None });
        match (n.strip_prefix("vpcmp"), n.strip_prefix("vcmp"), imm) {
            (Some(kind), _, Some(p @ (0 | 1 | 2 | 4 | 5 | 6))) => format!("vpcmp{}{kind}", PREDICATES[p]),
            (_, Some(kind), Some(p @ 0..8)) => format!("vcmp{}{kind}", PREDICATES[p]),
            _ => n.into(),
        }
    }
    fn hides_immediate(&self, name: &str) -> bool {
        let raw = matches!(self.op, Op::Vec(o) if o.name().is_some_and(|n| name.to_uppercase() == n.trim_end_matches("_K")));
        name.starts_with("vcmp") || name.starts_with("vpclmul") && name != "vpclmulqdq" || name.starts_with("vpcmp") && !raw && self.evex
    }
}

impl fmt::Display for Decoded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut name = self.mnemonic();
        if self.before_avx {
            name.remove(0);
        }
        write!(f, "{}{name}", if self.lock { "lock " } else { "" })?;
        let (p, a) = (pointer(self.sz.bytes() as u8), register(Reg::RAX, self.sz.bytes() as u8));
        match self.op {
            Op::Nop if name == "xchg" => return write!(f, " ax,ax"),
            Op::RepMovs => return write!(f, " {p}es:[rdi],{p}ds:[rsi]"),
            Op::RepStos => return write!(f, " {p}es:[rdi],{a}"),
            _ => {}
        }
        let count = if self.hides_immediate(&name) || self.before_avx && self.hides_immediate(&format!("v{name}")) { 3 } else { self.count as usize };
        let twice = self.before_avx
            && count > 2
            && match self.op {
                Op::Vec(o) => matches!(shape(o, L::X, matches!(self.args[2].0, Arg::M(_))), Some((Order::RegVRm, _))),
                Op::VecShift(_) => true,
                _ => false,
            };
        for (i, (a, n)) in self.args[..count].iter().enumerate().filter(|(i, _)| !twice || *i != 1) {
            f.write_str(if i == 0 { " " } else { "," })?;
            match a {
                Arg::R(r) => f.write_str(&register(*r, *n))?,
                Arg::SecondByte(r) => f.write_str(["ah", "ch", "dh", "bh"][r.0 as usize])?,
                Arg::M(m) if self.op == Op::Cmpxchg16b => write!(f, "OWORD PTR {m}")?,
                Arg::M(m) if m.each != 0 => write!(f, "{} BCST {m}", if m.each == 8 { "QWORD" } else { "DWORD" })?,
                Arg::M(m) => write!(f, "{}{m}", pointer(*n))?,
                Arg::I(v) if *n == 0 => write!(f, "{v}")?,
                Arg::I(v) if *n < 8 => write!(f, "{:#x}", *v as u64 & ((1 << (8 * n)) - 1))?,
                Arg::I(v) => write!(f, "{v:#x}")?,
                Arg::Code(t) => write!(f, "{t:#x}")?,
            }
            if i == 0 && self.how.k != 0 {
                write!(f, "{{k{}}}{}", self.how.k, if self.how.zero { "{z}" } else { "" })?;
            }
        }
        Ok(())
    }
}
