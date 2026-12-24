use crate::Reg;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Width {
    W = 0,
    X = 1,
}
impl Width {
    #[inline]
    pub const fn sf(self) -> u32 {
        (self as u32) << 31
    }
    #[inline]
    pub const fn bits(self) -> u32 {
        32 << self as u32
    }
    #[inline]
    pub const fn of_bits(bits: u32) -> Width {
        if bits > 32 { Width::X } else { Width::W }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Shift {
    Lsl,
    Lsr,
    Asr,
    Ror,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Extend {
    Uxtb,
    Uxth,
    Uxtw,
    Uxtx,
    Sxtb,
    Sxth,
    Sxtw,
    Sxtx,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Debug)]
#[repr(u8)]
pub enum Cond {
    Eq,
    Ne,
    Hs,
    Lo,
    Mi,
    Pl,
    Vs,
    Vc,
    Hi,
    Ls,
    Ge,
    Lt,
    Gt,
    Le,
    Al,
    Nv,
}
impl Cond {
    #[inline]
    pub fn negate(self) -> Cond {
        debug_assert!(self < Cond::Al);
        unsafe { std::mem::transmute(self as u8 ^ 1) }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Arr {
    B8,
    B16,
    H4,
    H8,
    S2,
    S4,
    D1,
    D2,
}
impl Arr {
    #[inline]
    pub const fn new(lane_log2: u32, full: bool) -> Arr {
        const ALL: [Arr; 8] = [Arr::B8, Arr::B16, Arr::H4, Arr::H8, Arr::S2, Arr::S4, Arr::D1, Arr::D2];
        ALL[(lane_log2 * 2 + full as u32) as usize]
    }
    #[inline]
    pub const fn size(self) -> u32 {
        self as u32 >> 1
    }
    #[inline]
    pub const fn q(self) -> u32 {
        (self as u32 & 1) << 30
    }
    #[inline]
    pub const fn full(self) -> Arr {
        Arr::new(self.size(), true)
    }
    #[inline]
    pub const fn wider(self) -> Arr {
        Arr::new(self.size() + 1, true)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mem {
    Off(Reg, i32),
    Index(Reg, Reg, Extend, bool),
    Pre(Reg, i32),
    Post(Reg, i32),
}
impl Mem {
    pub const fn base(r: Reg) -> Mem {
        Mem::Off(r, 0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Access(pub u32);
impl Access {
    #[inline]
    pub const fn log2(self) -> u32 {
        if self.0 & 0x0480_0000 == 0x0480_0000 { 4 } else { self.0 >> 30 }
    }
    #[inline]
    pub const fn scaled(self, off: i64) -> bool {
        off >= 0 && off & ((1 << self.log2()) - 1) == 0 && off >> self.log2() < 4096
    }
    #[inline]
    pub const fn reaches(self, off: i64) -> bool {
        self.scaled(off) || -256 <= off && off < 256
    }
}
macro_rules! accesses { ($($n:ident = $size:expr, $v:expr, $opc:expr;)*) => { $(pub const $n: Access = Access($size << 30 | $v << 26 | $opc << 22);)* pub(crate) const ACCESSES: &[(&str, Access)] = &[$((stringify!($n), $n)),*]; } }
accesses! {
    STRB = 0, 0, 0; LDRB = 0, 0, 1; LDRSB_X = 0, 0, 2; LDRSB_W = 0, 0, 3;
    STRH = 1, 0, 0; LDRH = 1, 0, 1; LDRSH_X = 1, 0, 2; LDRSH_W = 1, 0, 3;
    STR_W = 2, 0, 0; LDR_W = 2, 0, 1; LDRSW = 2, 0, 2;
    STR_X = 3, 0, 0; LDR_X = 3, 0, 1; PRFM = 3, 0, 2;
    STR_B = 0, 1, 0; LDR_B = 0, 1, 1; STR_Q = 0, 1, 2; LDR_Q = 0, 1, 3;
    STR_H = 1, 1, 0; LDR_H = 1, 1, 1; STR_S = 2, 1, 0; LDR_S = 2, 1, 1; STR_D = 3, 1, 0; LDR_D = 3, 1, 1;
}

impl Pair {
    #[inline]
    pub const fn log2(self) -> u32 {
        if self.0 >> 26 & 1 != 0 { 2 + (self.0 >> 30) } else { 2 + (self.0 >> 31) }
    }
}

macro_rules! family { ($ty:ident; $($n:ident = $v:expr;)*) => { #[derive(Clone, Copy, PartialEq, Eq, Debug)] pub struct $ty(pub u32); impl $ty { #[allow(dead_code)] pub(crate) const ALL: &[(&str, u32)] = &[$((stringify!($n), $v)),*]; } $(pub const $n: $ty = $ty($v);)* } }

family! { Pair;
    STP_W = 0x2800_0000; STP_X = 0xa800_0000; STP_S = 0x2c00_0000; STP_D = 0x6c00_0000; STP_Q = 0xac00_0000;
    LDP_W = 0x2840_0000; LDP_X = 0xa840_0000; LDPSW = 0x6840_0000; LDP_S = 0x2c40_0000; LDP_D = 0x6c40_0000; LDP_Q = 0xac40_0000;
}
family! { Alu;
    ADD = 0x0b00_0000; ADDS = 0x2b00_0000; SUB = 0x4b00_0000; SUBS = 0x6b00_0000;
    AND = 0x0a00_0000; BIC = 0x0a20_0000; ORR = 0x2a00_0000; ORN = 0x2a20_0000; EOR = 0x4a00_0000; EON = 0x4a20_0000; ANDS = 0x6a00_0000; BICS = 0x6a20_0000;
    ADC = 0x1a00_0000; ADCS = 0x3a00_0000; SBC = 0x5a00_0000; SBCS = 0x7a00_0000;
    UDIV = 0x1ac0_0800; SDIV = 0x1ac0_0c00; LSLV = 0x1ac0_2000; LSRV = 0x1ac0_2400; ASRV = 0x1ac0_2800; RORV = 0x1ac0_2c00;
    MUL = 0x1b00_7c00; MNEG = 0x1b00_fc00;
}
family! { Wide3;
    SMULH = 0x9b40_7c00; UMULH = 0x9bc0_7c00; SMULL = 0x9b20_7c00; UMULL = 0x9ba0_7c00;
    CRC32B = 0x1ac0_4000; CRC32H = 0x1ac0_4400; CRC32W = 0x1ac0_4800; CRC32X = 0x9ac0_4c00;
    CRC32CB = 0x1ac0_5000; CRC32CH = 0x1ac0_5400; CRC32CW = 0x1ac0_5800; CRC32CX = 0x9ac0_5c00;
}
family! { Mul4; MADD = 0x1b00_0000; MSUB = 0x1b00_8000; SMADDL = 0x9b20_0000; SMSUBL = 0x9b20_8000; UMADDL = 0x9ba0_0000; UMSUBL = 0x9ba0_8000; }
family! { Alu2; RBIT = 0x5ac0_0000; REV16 = 0x5ac0_0400; REV32 = 0xdac0_0800; CLZ = 0x5ac0_1000; CLS = 0x5ac0_1400; }
family! { Bits; SBFM = 0x1300_0000; BFM = 0x3300_0000; UBFM = 0x5300_0000; }
family! { Sel; CSEL = 0x1a80_0000; CSINC = 0x1a80_0400; CSINV = 0x5a80_0000; CSNEG = 0x5a80_0400; FCSEL = 0x1e20_0c00; }
family! { Ccmp; CCMN = 0x3a40_0000; CCMP = 0x7a40_0000; }

family! { Rmw;
    LDADD = 0x3820_0000; LDCLR = 0x3820_1000; LDEOR = 0x3820_2000; LDSET = 0x3820_3000;
    LDSMAX = 0x3820_4000; LDSMIN = 0x3820_5000; LDUMAX = 0x3820_6000; LDUMIN = 0x3820_7000; SWP = 0x3820_8000;
}
family! { Sync; LDAR = 0x08df_fc00; STLR = 0x089f_fc00; LDAPR = 0x38bf_c000; LDXR = 0x085f_7c00; LDAXR = 0x085f_fc00; }
family! { StoreX; STXR = 0x0800_7c00; STLXR = 0x0800_fc00; }
family! { Barrier; DMB_ISHLD = 0xd503_39bf; DMB_ISHST = 0xd503_3abf; DMB_ISH = 0xd503_3bbf; DSB_ISH = 0xd503_3b9f; ISB = 0xd503_3fdf; }
family! { SysReg; NZCV = 0x001b_4200; FPCR = 0x001b_4400; FPSR = 0x001b_4420; TPIDR_EL0 = 0x001b_d040; TPIDRRO_EL0 = 0x001b_d060; DCZID_EL0 = 0x001b_00e0; CNTFRQ_EL0 = 0x001b_e000; CNTVCT_EL0 = 0x001b_e040; }

family! { Fp3;
    FMUL_S = 0x1e20_0800; FDIV_S = 0x1e20_1800; FADD_S = 0x1e20_2800; FSUB_S = 0x1e20_3800; FMAX_S = 0x1e20_4800; FMIN_S = 0x1e20_5800;
    FMAXNM_S = 0x1e20_6800; FMINNM_S = 0x1e20_7800; FNMUL_S = 0x1e20_8800;
}
family! { Fp2;
    FMOV_S = 0x1e20_4000; FABS_S = 0x1e20_c000; FNEG_S = 0x1e21_4000; FSQRT_S = 0x1e21_c000;
    FCVT_TO_S = 0x1e22_4000; FCVT_TO_D = 0x1e22_c000; FCVT_TO_H = 0x1e23_c000;
    FRINTN_S = 0x1e24_4000; FRINTP_S = 0x1e24_c000; FRINTM_S = 0x1e25_4000; FRINTZ_S = 0x1e25_c000; FRINTA_S = 0x1e26_4000; FRINTX_S = 0x1e27_4000; FRINTI_S = 0x1e27_c000;
}
family! { Fp4; FMADD = 0x1f00_0000; FMSUB = 0x1f00_8000; FNMADD = 0x1f20_0000; FNMSUB = 0x1f20_8000; }
family! { ToInt;
    FCVTNS_G = 0x1e20_0000; FCVTNU_G = 0x1e21_0000; FCVTAS_G = 0x1e24_0000; FCVTAU_G = 0x1e25_0000; FCVTPS_G = 0x1e28_0000; FCVTPU_G = 0x1e29_0000;
    FCVTMS_G = 0x1e30_0000; FCVTMU_G = 0x1e31_0000; FCVTZS_G = 0x1e38_0000; FCVTZU_G = 0x1e39_0000;
}
family! { FromInt; SCVTF_G = 0x1e22_0000; UCVTF_G = 0x1e23_0000; }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lanes {
    Int,
    Bits,
    Float,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Vec3(pub u32, pub Lanes);
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Vec2(pub u32, pub Lanes);

macro_rules! same { ($($n:ident = $u:expr, $op:expr;)*) => { $(pub const $n: Vec3 = Vec3(0x0e20_0400 | $u << 29 | $op << 11, Lanes::Int);)* pub(crate) const SAME: &[(&str, u32)] = &[$((stringify!($n), $n.0)),*]; } }
same! {
    SHADD = 0, 0; SQADD = 0, 1; SRHADD = 0, 2; SHSUB = 0, 4; SQSUB = 0, 5; CMGT = 0, 6; CMGE = 0, 7; SSHL = 0, 8; SQSHL_V = 0, 9; SRSHL = 0, 10; SQRSHL = 0, 11;
    SMAX = 0, 12; SMIN = 0, 13; SABD = 0, 14; SABA = 0, 15; ADD_V = 0, 16; CMTST = 0, 17; MLA = 0, 18; MUL_V = 0, 19; SMAXP = 0, 20; SMINP = 0, 21; SQDMULH = 0, 22; ADDP = 0, 23;
    UHADD = 1, 0; UQADD = 1, 1; URHADD = 1, 2; UHSUB = 1, 4; UQSUB = 1, 5; CMHI = 1, 6; CMHS = 1, 7; USHL = 1, 8; UQSHL_V = 1, 9; URSHL = 1, 10; UQRSHL = 1, 11;
    UMAX = 1, 12; UMIN = 1, 13; UABD = 1, 14; UABA = 1, 15; SUB_V = 1, 16; CMEQ = 1, 17; MLS = 1, 18; PMUL = 1, 19; UMAXP = 1, 20; UMINP = 1, 21; SQRDMULH = 1, 22;
}
macro_rules! same_bits { ($($n:ident = $v:expr;)*) => { $(pub const $n: Vec3 = Vec3($v, Lanes::Bits);)* pub(crate) const SAME_BITS: &[(&str, u32)] = &[$((stringify!($n), $v)),*]; } }
same_bits! {
    AND_V = 0x0e20_1c00; BIC_V = 0x0e60_1c00; ORR_V = 0x0ea0_1c00; ORN_V = 0x0ee0_1c00; EOR_V = 0x2e20_1c00; BSL = 0x2e60_1c00; BIT = 0x2ea0_1c00; BIF = 0x2ee0_1c00;
    SDOT = 0x0e80_9400; UDOT = 0x2e80_9400;
}
macro_rules! same_float { ($($n:ident = $u:expr, $a:expr, $op:expr;)*) => { $(pub const $n: Vec3 = Vec3(0x0e20_0400 | $u << 29 | $a << 23 | $op << 11, Lanes::Float);)* pub(crate) const SAME_FLOAT: &[(&str, u32)] = &[$((stringify!($n), $n.0)),*]; } }
same_float! {
    FMAXNM = 0, 0, 24; FMLA = 0, 0, 25; FADD = 0, 0, 26; FMULX = 0, 0, 27; FCMEQ = 0, 0, 28; FMAX = 0, 0, 30; FRECPS = 0, 0, 31;
    FMINNM = 0, 1, 24; FMLS = 0, 1, 25; FSUB = 0, 1, 26; FMIN = 0, 1, 30; FRSQRTS = 0, 1, 31;
    FMAXNMP = 1, 0, 24; FADDP = 1, 0, 26; FMUL = 1, 0, 27; FCMGE = 1, 0, 28; FACGE = 1, 0, 29; FMAXP = 1, 0, 30; FDIV = 1, 0, 31;
    FMINNMP = 1, 1, 24; FABD = 1, 1, 26; FCMGT = 1, 1, 28; FACGT = 1, 1, 29; FMINP = 1, 1, 30;
}
macro_rules! misc { ($($n:ident = $u:expr, $op:expr;)*) => { $(pub const $n: Vec2 = Vec2(0x0e20_0800 | $u << 29 | $op << 12, Lanes::Int);)* pub(crate) const MISC: &[(&str, u32)] = &[$((stringify!($n), $n.0)),*]; } }
misc! {
    REV64 = 0, 0; REV16_V = 0, 1; SADDLP = 0, 2; SUQADD = 0, 3; CLS_V = 0, 4; CNT = 0, 5; SADALP = 0, 6; SQABS = 0, 7; CMGT0 = 0, 8; CMEQ0 = 0, 9; CMLT0 = 0, 10; ABS = 0, 11;
    XTN = 0, 18; SQXTN = 0, 20; REV32_V = 1, 0; UADDLP = 1, 2; USQADD = 1, 3; CLZ_V = 1, 4; UADALP = 1, 6; SQNEG = 1, 7; CMGE0 = 1, 8; CMLE0 = 1, 9; NEG = 1, 11;
    SQXTUN = 1, 18; SHLL = 1, 19; UQXTN = 1, 20;
}
pub const NOT: Vec2 = Vec2(0x2e20_5800, Lanes::Bits);
pub const RBIT_V: Vec2 = Vec2(0x2e60_5800, Lanes::Bits);
macro_rules! misc_float { ($($n:ident = $u:expr, $a:expr, $op:expr;)*) => { $(pub const $n: Vec2 = Vec2(0x0e20_0800 | $u << 29 | $a << 23 | $op << 12, Lanes::Float);)* pub(crate) const MISC_FLOAT: &[(&str, u32)] = &[$((stringify!($n), $n.0)),*]; } }
misc_float! {
    FCVTN = 0, 0, 22; FCVTL = 0, 0, 23; FRINTN = 0, 0, 24; FRINTM = 0, 0, 25; FCVTNS = 0, 0, 26; FCVTMS = 0, 0, 27; FCVTAS = 0, 0, 28; SCVTF = 0, 0, 29;
    FCMGT0 = 0, 1, 12; FCMEQ0 = 0, 1, 13; FCMLT0 = 0, 1, 14; FABS = 0, 1, 15; FRINTP = 0, 1, 24; FRINTZ = 0, 1, 25; FCVTPS = 0, 1, 26; FCVTZS = 0, 1, 27; URECPE = 0, 1, 28; FRECPE = 0, 1, 29;
    FCVTXN = 1, 0, 22; FRINTA = 1, 0, 24; FRINTX = 1, 0, 25; FCVTNU = 1, 0, 26; FCVTMU = 1, 0, 27; FCVTAU = 1, 0, 28; UCVTF = 1, 0, 29;
    FCMGE0 = 1, 1, 12; FCMLE0 = 1, 1, 13; FNEG = 1, 1, 15; FRINTI = 1, 1, 25; FCVTPU = 1, 1, 26; FCVTZU = 1, 1, 27; URSQRTE = 1, 1, 28; FRSQRTE = 1, 1, 29; FSQRT = 1, 1, 31;
}
family! { Across;
    SADDLV = 0x0e30_3800; SMAXV = 0x0e30_a800; SMINV = 0x0e31_a800; ADDV = 0x0e31_b800; UADDLV = 0x2e30_3800; UMAXV = 0x2e30_a800; UMINV = 0x2e31_a800;
}
family! { AcrossFloat; FMAXNMV = 0x2e30_c800; FMAXV = 0x2e30_f800; FMINNMV = 0x2eb0_c800; FMINV = 0x2eb0_f800; }
family! { Long3;
    SADDL = 0x0e20_0000; SADDW = 0x0e20_1000; SSUBL = 0x0e20_2000; SSUBW = 0x0e20_3000; ADDHN = 0x0e20_4000; SABAL = 0x0e20_5000; SUBHN = 0x0e20_6000; SABDL = 0x0e20_7000;
    SMLAL = 0x0e20_8000; SQDMLAL = 0x0e20_9000; SMLSL = 0x0e20_a000; SQDMLSL = 0x0e20_b000; SMULL_V = 0x0e20_c000; SQDMULL = 0x0e20_d000; PMULL = 0x0e20_e000;
    UADDL = 0x2e20_0000; UADDW = 0x2e20_1000; USUBL = 0x2e20_2000; USUBW = 0x2e20_3000; RADDHN = 0x2e20_4000; UABAL = 0x2e20_5000; RSUBHN = 0x2e20_6000; UABDL = 0x2e20_7000;
    UMLAL = 0x2e20_8000; UMLSL = 0x2e20_a000; UMULL_V = 0x2e20_c000;
}
family! { ShiftLeft; SHL = 0x0f00_5400; SQSHL = 0x0f00_7400; SLI = 0x2f00_5400; SQSHLU = 0x2f00_6400; UQSHL = 0x2f00_7400; SSHLL = 0x0f00_a400; USHLL = 0x2f00_a400; }
family! { ShiftRight;
    SSHR = 0x0f00_0400; SSRA = 0x0f00_1400; SRSHR = 0x0f00_2400; SRSRA = 0x0f00_3400; USHR = 0x2f00_0400; USRA = 0x2f00_1400; URSHR = 0x2f00_2400; URSRA = 0x2f00_3400; SRI = 0x2f00_4400;
    SHRN = 0x0f00_8400; RSHRN = 0x0f00_8c00; SQSHRN = 0x0f00_9400; SQRSHRN = 0x0f00_9c00; SQSHRUN = 0x2f00_8400; SQRSHRUN = 0x2f00_8c00; UQSHRN = 0x2f00_9400; UQRSHRN = 0x2f00_9c00;
    SCVTF_FIX = 0x0f00_e400; FCVTZS_FIX = 0x0f00_fc00; UCVTF_FIX = 0x2f00_e400; FCVTZU_FIX = 0x2f00_fc00;
}
family! { Permute; UZP1 = 0x0e00_1800; TRN1 = 0x0e00_2800; ZIP1 = 0x0e00_3800; UZP2 = 0x0e00_5800; TRN2 = 0x0e00_6800; ZIP2 = 0x0e00_7800; }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ByLane(pub u32, pub Lanes);
macro_rules! lane { ($list:ident, $kind:ident; $($n:ident = $v:expr;)*) => { $(pub const $n: ByLane = ByLane($v, Lanes::$kind);)* pub(crate) const $list: &[(&str, u32)] = &[$((stringify!($n), $v)),*]; } }
lane! { LANE_INT, Int;
    MLA_LANE = 0x2f00_0000; MLS_LANE = 0x2f00_4000; MUL_LANE = 0x0f00_8000; SQDMULH_LANE = 0x0f00_c000; SQRDMULH_LANE = 0x0f00_d000;
    SMLAL_LANE = 0x0f00_2000; SMLSL_LANE = 0x0f00_6000; SMULL_LANE = 0x0f00_a000; SQDMLAL_LANE = 0x0f00_3000; SQDMLSL_LANE = 0x0f00_7000; SQDMULL_LANE = 0x0f00_b000;
    UMLAL_LANE = 0x2f00_2000; UMLSL_LANE = 0x2f00_6000; UMULL_LANE = 0x2f00_a000; SDOT_LANE = 0x0f00_e000; UDOT_LANE = 0x2f00_e000;
}
lane! { LANE_FLOAT, Float; FMLA_LANE = 0x0f00_1000; FMLS_LANE = 0x0f00_5000; FMUL_LANE = 0x0f00_9000; FMULX_LANE = 0x2f00_9000; }
family! { Crypto2; AESE = 0x4e28_4800; AESD = 0x4e28_5800; AESMC = 0x4e28_6800; AESIMC = 0x4e28_7800; SHA1H = 0x5e28_0800; SHA1SU1 = 0x5e28_1800; SHA256SU0 = 0x5e28_2800; SHA512SU0 = 0xcec0_8000; }
family! { Crypto3;
    SHA1C = 0x5e00_0000; SHA1P = 0x5e00_1000; SHA1M = 0x5e00_2000; SHA1SU0 = 0x5e00_3000; SHA256H = 0x5e00_4000; SHA256H2 = 0x5e00_5000; SHA256SU1 = 0x5e00_6000;
    SHA512H = 0xce60_8000; SHA512H2 = 0xce60_8400; SHA512SU1 = 0xce60_8800;
}
family! { Logic4; EOR3 = 0xce00_0000; BCAX = 0xce20_0000; }
family! { Multi;
    LD1_1 = 0x0c40_7000; LD1_2 = 0x0c40_a000; LD1_3 = 0x0c40_6000; LD1_4 = 0x0c40_2000; LD2 = 0x0c40_8000; LD3 = 0x0c40_4000; LD4 = 0x0c40_0000;
    ST1_1 = 0x0c00_7000; ST1_2 = 0x0c00_a000; ST1_3 = 0x0c00_6000; ST1_4 = 0x0c00_2000; ST2 = 0x0c00_8000; ST3 = 0x0c00_4000; ST4 = 0x0c00_0000;
    LD1R = 0x0d40_c000; LD2R = 0x0d60_c000; LD3R = 0x0d40_e000; LD4R = 0x0d60_e000;
}
family! { OneLane; ST1_LANE = 0x0d00_0000; LD1_LANE = 0x0d40_0000; }
