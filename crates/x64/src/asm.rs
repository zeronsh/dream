use crate::abi::Reg;
use crate::obj::{Arch, Code, Form, Os, Reloc, RelocKind, RelocTarget, THREAD_SLOT, Target};
use crate::obj::{End, Endings, Height, Jump, cut_heights, put_height};
pub use crate::obj::{Label, Tail};
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::{FuncId, PrivilegedOp, Sym, TrapCode, Type};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Sz {
    B = 0,
    W = 1,
    D = 2,
    Q = 3,
}
impl Sz {
    #[inline]
    pub const fn of_bytes(n: u32) -> Sz {
        match n {
            1 => Sz::B,
            2 => Sz::W,
            4 => Sz::D,
            _ => Sz::Q,
        }
    }
    #[inline]
    pub const fn of(ty: Type) -> Sz {
        Sz::of_bytes(ty.scalar_bytes())
    }
    #[inline]
    pub const fn bytes(self) -> u32 {
        1 << self as u32
    }
    #[inline]
    pub const fn bits(self) -> u32 {
        8 << self as u32
    }
    #[inline]
    pub const fn at_least_d(self) -> Sz {
        if self as u8 == 3 { Sz::Q } else { Sz::D }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum L {
    X = 0,
    Y = 1,
    Z = 2,
}
impl L {
    #[inline]
    pub const fn of(ty: Type) -> L {
        L::of_bytes(ty.bytes())
    }
    #[inline]
    pub const fn of_bytes(n: u32) -> L {
        match n {
            0..=16 => L::X,
            17..=32 => L::Y,
            _ => L::Z,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Alu {
    Add = 0,
    Or = 1,
    Adc = 2,
    Sbb = 3,
    And = 4,
    Sub = 5,
    Xor = 6,
    Cmp = 7,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Shift {
    Rol = 0,
    Ror = 1,
    Rcl = 2,
    Rcr = 3,
    Shl = 4,
    Shr = 5,
    Sar = 7,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Un1 {
    Not = 2,
    Neg = 3,
    Mul = 4,
    Imul = 5,
    Div = 6,
    Idiv = 7,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Bt {
    Test = 4,
    Set = 5,
    Reset = 6,
    Flip = 7,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Prefetch {
    Nta = 0,
    T0 = 1,
    T1 = 2,
    T2 = 3,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Cond {
    O = 0,
    No = 1,
    B = 2,
    Ae = 3,
    E = 4,
    Ne = 5,
    Be = 6,
    A = 7,
    S = 8,
    Ns = 9,
    P = 10,
    Np = 11,
    L = 12,
    Ge = 13,
    Le = 14,
    G = 15,
}
impl Cond {
    pub const C: Cond = Cond::B;
    pub const NC: Cond = Cond::Ae;
    pub const ALL: [Cond; 16] =
        [Cond::O, Cond::No, Cond::B, Cond::Ae, Cond::E, Cond::Ne, Cond::Be, Cond::A, Cond::S, Cond::Ns, Cond::P, Cond::Np, Cond::L, Cond::Ge, Cond::Le, Cond::G];
    #[inline]
    pub const fn negate(self) -> Cond {
        Cond::ALL[(self as u8 ^ 1) as usize]
    }
    #[inline]
    pub const fn of(cc: dream_ir::Cc) -> Cond {
        use dream_ir::Cc::*;
        match cc {
            Eq => Cond::E,
            Ne => Cond::Ne,
            Slt => Cond::L,
            Sle => Cond::Le,
            Sgt => Cond::G,
            Sge => Cond::Ge,
            Ult => Cond::B,
            Ule => Cond::Be,
            Ugt => Cond::A,
            Uge => Cond::Ae,
        }
    }
}

const FAILURE_BELOW_ZERO: [u8; 5] = [0x73, 0x03, 0x48, 0xf7, 0xd8];
const STACK_PAGE: i32 = 4096;
const UNROLLED_PROBES: i32 = 4;
pub const LOOP_OF_PROBES: u32 = 27;
const NO_REG: u8 = 0xff;
const RIP: u8 = 0xfe;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
enum Link {
    None,
    Func,
    Global,
    Rodata,
    Label,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Mem {
    base: u8,
    index: u8,
    scale_log2: u8,
    link: Link,
    each: bool,
    pub disp: i32,
    target: u32,
}
impl Mem {
    const fn new(base: u8, index: u8, scale_log2: u8, disp: i32) -> Mem {
        Mem { base, index, scale_log2, link: Link::None, each: false, disp, target: 0 }
    }
    #[inline]
    pub const fn base(base: Reg, disp: i32) -> Mem {
        Mem::new(base.0, NO_REG, 0, disp)
    }
    #[inline]
    pub const fn base_index(base: Reg, index: Reg, scale: u8, disp: i32) -> Mem {
        debug_assert!(index.0 != 4 && scale.is_power_of_two() && scale <= 8);
        Mem::new(base.0, index.0, scale.trailing_zeros() as u8, disp)
    }
    #[inline]
    pub const fn index(index: Reg, scale: u8, disp: i32) -> Mem {
        debug_assert!(index.0 != 4 && scale.is_power_of_two() && scale <= 8);
        Mem::new(NO_REG, index.0, scale.trailing_zeros() as u8, disp)
    }
    #[inline]
    pub const fn abs(disp: i32) -> Mem {
        Mem::new(NO_REG, NO_REG, 0, disp)
    }
    #[inline]
    pub const fn sym(s: Sym, disp: i32) -> Mem {
        Mem::new(RIP, NO_REG, 0, disp).linked_sym(s)
    }
    #[inline]
    pub const fn rodata(off: u32) -> Mem {
        Mem::new(RIP, NO_REG, 0, 0).linked_rodata(off)
    }
    #[inline]
    pub const fn label(l: Label) -> Mem {
        let mut m = Mem::new(RIP, NO_REG, 0, 0);
        m.link = Link::Label;
        m.target = l.0;
        m
    }
    #[inline]
    pub const fn linked_sym(mut self, s: Sym) -> Mem {
        (self.link, self.target) = match s {
            Sym::Func(f) => (Link::Func, f.0),
            Sym::Global(g) => (Link::Global, g.0),
        };
        self
    }
    #[inline]
    pub const fn linked_rodata(mut self, off: u32) -> Mem {
        self.link = Link::Rodata;
        self.target = off;
        self
    }
    #[inline]
    pub const fn to_each_lane(mut self) -> Mem {
        self.each = true;
        self
    }
    #[inline]
    pub const fn offset(mut self, by: i32) -> Mem {
        self.disp += by;
        self
    }
    #[inline]
    pub const fn uses(&self, r: Reg) -> bool {
        self.base == r.0 || self.index == r.0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Masking {
    pub k: u8,
    pub zero: bool,
}
impl Masking {
    pub const NONE: Masking = Masking { k: 0, zero: false };
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rm {
    R(Reg),
    M(Mem),
}
impl From<Reg> for Rm {
    #[inline(always)]
    fn from(r: Reg) -> Rm {
        Rm::R(r)
    }
}
impl From<Mem> for Rm {
    #[inline(always)]
    fn from(m: Mem) -> Rm {
        Rm::M(m)
    }
}

const M1: u32 = 0;
const M0F: u32 = 1;
const M38: u32 = 2;
const M3A: u32 = 3;
const NP: u32 = 0;
const P66: u32 = 1;
const PF3: u32 = 2;
const PF2: u32 = 3;

const fn op(pp: u32, map: u32, opcode: u32) -> u32 {
    opcode | map << 8 | pp << 10
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Vop(pub u32);
const fn changes_flags(o: u32, reg: u8) -> bool {
    let code = o & 0xff;
    match o >> 8 & 3 {
        M1 if code == 0xff => reg <= 3,
        M1 if code | 1 == 0xf7 => reg != 2,
        M1 => !matches!(code, 0x63 | 0x86..=0x8d | 0x8f | 0xc6 | 0xc7),
        M0F if matches!(code, 0x90..=0x9f) => false,
        M0F if matches!(code, 0xa3..=0xa5 | 0xab..=0xad | 0xaf..=0xb1 | 0xb3 | 0xb8 | 0xba..=0xbd | 0xc0 | 0xc1 | 0xc7) => true,
        _ => compares_into_flags(o),
    }
}

const fn compares_into_flags(o: u32) -> bool {
    use vop::*;
    matches!(Vop(o & 0xfff), VUCOMISS | VUCOMISD | VCOMISS | VCOMISD | VPTEST | VTESTPS | VTESTPD | KORTESTB | KORTESTW | ANDN | BLS | BZHI | BEXTR)
}

impl Vop {
    const fn new(pp: u32, map: u32, w: u32, opcode: u32) -> Vop {
        Vop(op(pp, map, opcode) | w << 12)
    }
    const EVEX: u32 = 1 << 13;
    pub(crate) const fn evex(self) -> Vop {
        Vop(self.0 | Vop::EVEX)
    }
    pub const fn needs_evex(self) -> bool {
        self.0 & Vop::EVEX != 0
    }
    pub const fn wide(self) -> Vop {
        Vop(self.0 | 1 << 12)
    }
    pub const fn wide_if(self, w: bool) -> Vop {
        Vop(self.0 | (w as u32) << 12)
    }
}

macro_rules! vops {
    ($($name:ident = $pp:ident $map:ident $w:literal $op:literal $($evex:ident)?;)*) => {
        #[allow(clippy::unusual_byte_groupings)]
        pub mod vop {
            use super::{Vop, NP, P66, PF2, PF3, M0F, M38, M3A};
            $(pub const $name: Vop = Vop::new($pp, $map, $w, $op)$(.$evex())?;)*
        }
        impl Vop {
            pub const ALL: &'static [Vop] = &[$(vop::$name),*];
            pub fn name(self) -> Option<&'static str> {
                match self {
                    $(vop::$name => Some(stringify!($name)),)*
                    _ => None,
                }
            }
        }
        impl std::fmt::Debug for Vop {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                match self.name() {
                    Some(name) => f.write_str(name),
                    None => write!(f, "Vop({:#x})", self.0),
                }
            }
        }
    };
}
vops! {
    VMOVUPS = NP M0F 0 0x10; VMOVUPD = P66 M0F 0 0x10; VMOVUPS_ST = NP M0F 0 0x11; VMOVUPD_ST = P66 M0F 0 0x11;
    VMOVAPS = NP M0F 0 0x28; VMOVAPD = P66 M0F 0 0x28; VMOVAPS_ST = NP M0F 0 0x29; VMOVAPD_ST = P66 M0F 0 0x29;
    VMOVDQU = PF3 M0F 0 0x6f; VMOVDQU_ST = PF3 M0F 0 0x7f; VMOVDQA = P66 M0F 0 0x6f; VMOVDQA_ST = P66 M0F 0 0x7f;
    VMOVSS = PF3 M0F 0 0x10; VMOVSS_ST = PF3 M0F 0 0x11; VMOVSD = PF2 M0F 0 0x10; VMOVSD_ST = PF2 M0F 0 0x11;
    VMOVD = P66 M0F 0 0x6e; VMOVD_ST = P66 M0F 0 0x7e; VMOVQ = PF3 M0F 0 0x7e; VMOVQ_ST = P66 M0F 0 0xd6;
    VMOVQ_GPR = P66 M0F 1 0x6e; VMOVQ_GPR_ST = P66 M0F 1 0x7e;
    VMOVHLPS = NP M0F 0 0x12; VMOVLHPS = NP M0F 0 0x16; VMOVLPD = P66 M0F 0 0x12; VMOVHPD = P66 M0F 0 0x16;
    VMOVLPD_ST = P66 M0F 0 0x13; VMOVHPD_ST = P66 M0F 0 0x17;
    VMOVNTPS_ST = NP M0F 0 0x2b; VMOVNTDQ_ST = P66 M0F 0 0xe7;
    VMOVDDUP = PF2 M0F 0 0x12; VMOVSHDUP = PF3 M0F 0 0x16; VMOVSLDUP = PF3 M0F 0 0x12;

    VADDPS = NP M0F 0 0x58; VADDPD = P66 M0F 0 0x58; VADDSS = PF3 M0F 0 0x58; VADDSD = PF2 M0F 0 0x58;
    VMULPS = NP M0F 0 0x59; VMULPD = P66 M0F 0 0x59; VMULSS = PF3 M0F 0 0x59; VMULSD = PF2 M0F 0 0x59;
    VSUBPS = NP M0F 0 0x5c; VSUBPD = P66 M0F 0 0x5c; VSUBSS = PF3 M0F 0 0x5c; VSUBSD = PF2 M0F 0 0x5c;
    VMINPS = NP M0F 0 0x5d; VMINPD = P66 M0F 0 0x5d; VMINSS = PF3 M0F 0 0x5d; VMINSD = PF2 M0F 0 0x5d;
    VDIVPS = NP M0F 0 0x5e; VDIVPD = P66 M0F 0 0x5e; VDIVSS = PF3 M0F 0 0x5e; VDIVSD = PF2 M0F 0 0x5e;
    VMAXPS = NP M0F 0 0x5f; VMAXPD = P66 M0F 0 0x5f; VMAXSS = PF3 M0F 0 0x5f; VMAXSD = PF2 M0F 0 0x5f;
    VSQRTPS = NP M0F 0 0x51; VSQRTPD = P66 M0F 0 0x51; VSQRTSS = PF3 M0F 0 0x51; VSQRTSD = PF2 M0F 0 0x51;
    VRSQRTPS = NP M0F 0 0x52; VRCPPS = NP M0F 0 0x53;
    VANDPS = NP M0F 0 0x54; VANDPD = P66 M0F 0 0x54; VANDNPS = NP M0F 0 0x55; VANDNPD = P66 M0F 0 0x55;
    VORPS = NP M0F 0 0x56; VORPD = P66 M0F 0 0x56; VXORPS = NP M0F 0 0x57; VXORPD = P66 M0F 0 0x57;
    VHADDPS = PF2 M0F 0 0x7c; VHADDPD = P66 M0F 0 0x7c; VADDSUBPS = PF2 M0F 0 0xd0; VADDSUBPD = P66 M0F 0 0xd0;
    VROUNDPS = P66 M3A 0 0x08; VROUNDPD = P66 M3A 0 0x09; VROUNDSS = P66 M3A 0 0x0a; VROUNDSD = P66 M3A 0 0x0b;

    VUCOMISS = NP M0F 0 0x2e; VUCOMISD = P66 M0F 0 0x2e; VCOMISS = NP M0F 0 0x2f; VCOMISD = P66 M0F 0 0x2f;
    VCMPPS = NP M0F 0 0xc2; VCMPPD = P66 M0F 0 0xc2; VCMPSS = PF3 M0F 0 0xc2; VCMPSD = PF2 M0F 0 0xc2;
    VPTEST = P66 M38 0 0x17; VTESTPS = P66 M38 0 0x0e; VTESTPD = P66 M38 0 0x0f;

    VCVTSI2SS = PF3 M0F 0 0x2a; VCVTSI2SD = PF2 M0F 0 0x2a; VCVTTSS2SI = PF3 M0F 0 0x2c; VCVTTSD2SI = PF2 M0F 0 0x2c;
    VCVTSS2SI = PF3 M0F 0 0x2d; VCVTSD2SI = PF2 M0F 0 0x2d; VCVTSS2SD = PF3 M0F 0 0x5a; VCVTSD2SS = PF2 M0F 0 0x5a;
    VCVTPS2PD = NP M0F 0 0x5a; VCVTPD2PS = P66 M0F 0 0x5a; VCVTDQ2PS = NP M0F 0 0x5b; VCVTTPS2DQ = PF3 M0F 0 0x5b;
    VCVTPS2DQ = P66 M0F 0 0x5b; VCVTDQ2PD = PF3 M0F 0 0xe6; VCVTTPD2DQ = P66 M0F 0 0xe6; VCVTPD2DQ = PF2 M0F 0 0xe6;
    VCVTPH2PS = P66 M38 0 0x13; VCVTPS2PH_ST = P66 M3A 0 0x1d;

    VPADDB = P66 M0F 0 0xfc; VPADDW = P66 M0F 0 0xfd; VPADDD = P66 M0F 0 0xfe; VPADDQ = P66 M0F 0 0xd4;
    VPSUBB = P66 M0F 0 0xf8; VPSUBW = P66 M0F 0 0xf9; VPSUBD = P66 M0F 0 0xfa; VPSUBQ = P66 M0F 0 0xfb;
    VPADDSB = P66 M0F 0 0xec; VPADDSW = P66 M0F 0 0xed; VPADDUSB = P66 M0F 0 0xdc; VPADDUSW = P66 M0F 0 0xdd;
    VPSUBSB = P66 M0F 0 0xe8; VPSUBSW = P66 M0F 0 0xe9; VPSUBUSB = P66 M0F 0 0xd8; VPSUBUSW = P66 M0F 0 0xd9;
    VPHADDW = P66 M38 0 0x01; VPHADDD = P66 M38 0 0x02;
    VPMULLW = P66 M0F 0 0xd5; VPMULLD = P66 M38 0 0x40; VPMULHW = P66 M0F 0 0xe5; VPMULHUW = P66 M0F 0 0xe4;
    VPMULUDQ = P66 M0F 0 0xf4; VPMULDQ = P66 M38 0 0x28; VPMADDWD = P66 M0F 0 0xf5; VPMADDUBSW = P66 M38 0 0x04;
    VPMULHRSW = P66 M38 0 0x0b; VPAVGB = P66 M0F 0 0xe0; VPAVGW = P66 M0F 0 0xe3; VPSADBW = P66 M0F 0 0xf6;
    VPMINUB = P66 M0F 0 0xda; VPMINSW = P66 M0F 0 0xea; VPMAXUB = P66 M0F 0 0xde; VPMAXSW = P66 M0F 0 0xee;
    VPMINSB = P66 M38 0 0x38; VPMINSD = P66 M38 0 0x39; VPMINUW = P66 M38 0 0x3a; VPMINUD = P66 M38 0 0x3b;
    VPMAXSB = P66 M38 0 0x3c; VPMAXSD = P66 M38 0 0x3d; VPMAXUW = P66 M38 0 0x3e; VPMAXUD = P66 M38 0 0x3f;
    VPHMINPOSUW = P66 M38 0 0x41;
    VPABSB = P66 M38 0 0x1c; VPABSW = P66 M38 0 0x1d; VPABSD = P66 M38 0 0x1e;
    VPSIGNB = P66 M38 0 0x08; VPSIGNW = P66 M38 0 0x09; VPSIGND = P66 M38 0 0x0a;
    VPAND = P66 M0F 0 0xdb; VPANDN = P66 M0F 0 0xdf; VPOR = P66 M0F 0 0xeb; VPXOR = P66 M0F 0 0xef;
    VPCMPEQB = P66 M0F 0 0x74; VPCMPEQW = P66 M0F 0 0x75; VPCMPEQD = P66 M0F 0 0x76; VPCMPEQQ = P66 M38 0 0x29;
    VPCMPGTB = P66 M0F 0 0x64; VPCMPGTW = P66 M0F 0 0x65; VPCMPGTD = P66 M0F 0 0x66; VPCMPGTQ = P66 M38 0 0x37;

    VPSLLW = P66 M0F 0 0xf1; VPSLLD = P66 M0F 0 0xf2; VPSLLQ = P66 M0F 0 0xf3;
    VPSRLW = P66 M0F 0 0xd1; VPSRLD = P66 M0F 0 0xd2; VPSRLQ = P66 M0F 0 0xd3;
    VPSRAW = P66 M0F 0 0xe1; VPSRAD = P66 M0F 0 0xe2;
    VPSLLVD = P66 M38 0 0x47; VPSLLVQ = P66 M38 1 0x47; VPSRLVD = P66 M38 0 0x45; VPSRLVQ = P66 M38 1 0x45; VPSRAVD = P66 M38 0 0x46;

    VAESENC = P66 M38 0 0xdc; VAESENCLAST = P66 M38 0 0xdd; VAESDEC = P66 M38 0 0xde; VAESDECLAST = P66 M38 0 0xdf; VPCLMULQDQ = P66 M3A 0 0x44; VGF2P8AFFINEQB = P66 M3A 1 0xce;
    VPSHUFB = P66 M38 0 0x00; VPSHUFD = P66 M0F 0 0x70; VPSHUFHW = PF3 M0F 0 0x70; VPSHUFLW = PF2 M0F 0 0x70;
    VSHUFPS = NP M0F 0 0xc6; VSHUFPD = P66 M0F 0 0xc6; VPALIGNR = P66 M3A 0 0x0f;
    VUNPCKLPS = NP M0F 0 0x14; VUNPCKLPD = P66 M0F 0 0x14; VUNPCKHPS = NP M0F 0 0x15; VUNPCKHPD = P66 M0F 0 0x15;
    VPUNPCKLBW = P66 M0F 0 0x60; VPUNPCKLWD = P66 M0F 0 0x61; VPUNPCKLDQ = P66 M0F 0 0x62; VPUNPCKLQDQ = P66 M0F 0 0x6c;
    VPUNPCKHBW = P66 M0F 0 0x68; VPUNPCKHWD = P66 M0F 0 0x69; VPUNPCKHDQ = P66 M0F 0 0x6a; VPUNPCKHQDQ = P66 M0F 0 0x6d;
    VPACKSSWB = P66 M0F 0 0x63; VPACKSSDW = P66 M0F 0 0x6b; VPACKUSWB = P66 M0F 0 0x67; VPACKUSDW = P66 M38 0 0x2b;
    VPERMD = P66 M38 0 0x36; VPERMPS = P66 M38 0 0x16; VPERMQ = P66 M3A 1 0x00; VPERMPD = P66 M3A 1 0x01;
    VPERM2F128 = P66 M3A 0 0x06; VPERM2I128 = P66 M3A 0 0x46;
    VPERMILPSV = P66 M38 0 0x0c; VPERMILPDV = P66 M38 0 0x0d; VPERMILPS = P66 M3A 0 0x04; VPERMILPD = P66 M3A 0 0x05;
    VBLENDPS = P66 M3A 0 0x0c; VBLENDPD = P66 M3A 0 0x0d; VPBLENDW = P66 M3A 0 0x0e; VPBLENDD = P66 M3A 0 0x02;
    VBLENDVPS = P66 M3A 0 0x4a; VBLENDVPD = P66 M3A 0 0x4b; VPBLENDVB = P66 M3A 0 0x4c;

    VBROADCASTSS = P66 M38 0 0x18; VBROADCASTSD = P66 M38 0 0x19; VBROADCASTF128 = P66 M38 0 0x1a; VBROADCASTI128 = P66 M38 0 0x5a;
    VPBROADCASTB = P66 M38 0 0x78; VPBROADCASTW = P66 M38 0 0x79; VPBROADCASTD = P66 M38 0 0x58; VPBROADCASTQ = P66 M38 0 0x59;
    VINSERTF128 = P66 M3A 0 0x18; VEXTRACTF128_ST = P66 M3A 0 0x19; VINSERTI128 = P66 M3A 0 0x38; VEXTRACTI128_ST = P66 M3A 0 0x39;
    VPINSRB = P66 M3A 0 0x20; VPINSRW = P66 M0F 0 0xc4; VPINSRD = P66 M3A 0 0x22; VPINSRQ = P66 M3A 1 0x22;
    VPEXTRB_ST = P66 M3A 0 0x14; VPEXTRW_ST = P66 M3A 0 0x15; VPEXTRD_ST = P66 M3A 0 0x16; VPEXTRQ_ST = P66 M3A 1 0x16;
    VINSERTPS = P66 M3A 0 0x21; VEXTRACTPS_ST = P66 M3A 0 0x17;
    VPMOVSXBW = P66 M38 0 0x20; VPMOVSXBD = P66 M38 0 0x21; VPMOVSXBQ = P66 M38 0 0x22;
    VPMOVSXWD = P66 M38 0 0x23; VPMOVSXWQ = P66 M38 0 0x24; VPMOVSXDQ = P66 M38 0 0x25;
    VPMOVZXBW = P66 M38 0 0x30; VPMOVZXBD = P66 M38 0 0x31; VPMOVZXBQ = P66 M38 0 0x32;
    VPMOVZXWD = P66 M38 0 0x33; VPMOVZXWQ = P66 M38 0 0x34; VPMOVZXDQ = P66 M38 0 0x35;
    VPMOVMSKB = P66 M0F 0 0xd7; VMOVMSKPS = NP M0F 0 0x50; VMOVMSKPD = P66 M0F 0 0x50;
    VPMASKMOVD = P66 M38 0 0x8c; VPMASKMOVD_ST = P66 M38 0 0x8e; VPMASKMOVQ = P66 M38 1 0x8c; VPMASKMOVQ_ST = P66 M38 1 0x8e;
    VMASKMOVPS = P66 M38 0 0x2c; VMASKMOVPS_ST = P66 M38 0 0x2e; VMASKMOVPD = P66 M38 0 0x2d; VMASKMOVPD_ST = P66 M38 0 0x2f;
    VPGATHERDD = P66 M38 0 0x90; VPGATHERDQ = P66 M38 1 0x90; VPGATHERQD = P66 M38 0 0x91; VPGATHERQQ = P66 M38 1 0x91;
    VGATHERDPS = P66 M38 0 0x92; VGATHERDPD = P66 M38 1 0x92; VGATHERQPS = P66 M38 0 0x93; VGATHERQPD = P66 M38 1 0x93;

    VFMADD132PS = P66 M38 0 0x98; VFMADD132PD = P66 M38 1 0x98; VFMADD132SS = P66 M38 0 0x99; VFMADD132SD = P66 M38 1 0x99;
    VFMADD213PS = P66 M38 0 0xa8; VFMADD213PD = P66 M38 1 0xa8; VFMADD213SS = P66 M38 0 0xa9; VFMADD213SD = P66 M38 1 0xa9;
    VFMADD231PS = P66 M38 0 0xb8; VFMADD231PD = P66 M38 1 0xb8; VFMADD231SS = P66 M38 0 0xb9; VFMADD231SD = P66 M38 1 0xb9;
    VFMSUB132PS = P66 M38 0 0x9a; VFMSUB132PD = P66 M38 1 0x9a; VFMSUB132SS = P66 M38 0 0x9b; VFMSUB132SD = P66 M38 1 0x9b;
    VFMSUB213PS = P66 M38 0 0xaa; VFMSUB213PD = P66 M38 1 0xaa; VFMSUB213SS = P66 M38 0 0xab; VFMSUB213SD = P66 M38 1 0xab;
    VFMSUB231PS = P66 M38 0 0xba; VFMSUB231PD = P66 M38 1 0xba; VFMSUB231SS = P66 M38 0 0xbb; VFMSUB231SD = P66 M38 1 0xbb;
    VFNMADD132PS = P66 M38 0 0x9c; VFNMADD132PD = P66 M38 1 0x9c; VFNMADD132SS = P66 M38 0 0x9d; VFNMADD132SD = P66 M38 1 0x9d;
    VFNMADD213PS = P66 M38 0 0xac; VFNMADD213PD = P66 M38 1 0xac; VFNMADD213SS = P66 M38 0 0xad; VFNMADD213SD = P66 M38 1 0xad;
    VFNMADD231PS = P66 M38 0 0xbc; VFNMADD231PD = P66 M38 1 0xbc; VFNMADD231SS = P66 M38 0 0xbd; VFNMADD231SD = P66 M38 1 0xbd;
    VFNMSUB132PS = P66 M38 0 0x9e; VFNMSUB132PD = P66 M38 1 0x9e; VFNMSUB132SS = P66 M38 0 0x9f; VFNMSUB132SD = P66 M38 1 0x9f;
    VFNMSUB213PS = P66 M38 0 0xae; VFNMSUB213PD = P66 M38 1 0xae; VFNMSUB213SS = P66 M38 0 0xaf; VFNMSUB213SD = P66 M38 1 0xaf;
    VFNMSUB231PS = P66 M38 0 0xbe; VFNMSUB231PD = P66 M38 1 0xbe; VFNMSUB231SS = P66 M38 0 0xbf; VFNMSUB231SD = P66 M38 1 0xbf;
    VFMADDSUB213PS = P66 M38 0 0xa6; VFMADDSUB213PD = P66 M38 1 0xa6; VFMSUBADD213PS = P66 M38 0 0xa7; VFMSUBADD213PD = P66 M38 1 0xa7;

    ANDN = NP M38 0 0xf2; PDEP = PF2 M38 0 0xf5; PEXT = PF3 M38 0 0xf5; MULX = PF2 M38 0 0xf6;
    BZHI = NP M38 0 0xf5; BEXTR = NP M38 0 0xf7; SHLX = P66 M38 0 0xf7; SARX = PF3 M38 0 0xf7; SHRX = PF2 M38 0 0xf7;
    RORX = PF2 M3A 0 0xf0; BLS = NP M38 0 0xf3;

    VPMULLQ = P66 M38 1 0x40 evex; VPSRAVQ = P66 M38 1 0x46 evex; VPABSQ = P66 M38 1 0x1f evex;
    VPMINSQ = P66 M38 1 0x39 evex; VPMAXSQ = P66 M38 1 0x3d evex; VPMINUQ = P66 M38 1 0x3b evex; VPMAXUQ = P66 M38 1 0x3f evex;
    VPSLLVW = P66 M38 1 0x12 evex; VPSRLVW = P66 M38 1 0x10 evex; VPSRAVW = P66 M38 1 0x11 evex;
    VPROLVD = P66 M38 0 0x15 evex; VPROLVQ = P66 M38 1 0x15 evex; VPRORVD = P66 M38 0 0x14 evex; VPRORVQ = P66 M38 1 0x14 evex;
    VPOPCNTB = P66 M38 0 0x54 evex; VPOPCNTW = P66 M38 1 0x54 evex; VPOPCNTD = P66 M38 0 0x55 evex; VPOPCNTQ = P66 M38 1 0x55 evex;
    VPANDQ = P66 M0F 1 0xdb evex; VPANDNQ = P66 M0F 1 0xdf evex; VPORQ = P66 M0F 1 0xeb evex; VPXORQ = P66 M0F 1 0xef evex;
    VPTERNLOGD = P66 M3A 0 0x25 evex; VPTERNLOGQ = P66 M3A 1 0x25 evex;
    VMOVDQU8 = PF2 M0F 0 0x6f evex; VMOVDQU8_ST = PF2 M0F 0 0x7f evex; VMOVDQU16 = PF2 M0F 1 0x6f evex; VMOVDQU16_ST = PF2 M0F 1 0x7f evex;
    VMOVDQU32 = PF3 M0F 0 0x6f evex; VMOVDQU32_ST = PF3 M0F 0 0x7f evex; VMOVDQU64 = PF3 M0F 1 0x6f evex; VMOVDQU64_ST = PF3 M0F 1 0x7f evex;
    VPCMPB_K = P66 M3A 0 0x3f evex; VPCMPW_K = P66 M3A 1 0x3f evex; VPCMPD_K = P66 M3A 0 0x1f evex; VPCMPQ_K = P66 M3A 1 0x1f evex;
    VPCMPUB_K = P66 M3A 0 0x3e evex; VPCMPUW_K = P66 M3A 1 0x3e evex; VPCMPUD_K = P66 M3A 0 0x1e evex; VPCMPUQ_K = P66 M3A 1 0x1e evex;
    VCMPPS_K = NP M0F 0 0xc2 evex; VCMPPD_K = P66 M0F 1 0xc2 evex;
    VPTESTMB = P66 M38 0 0x26 evex; VPTESTMW = P66 M38 1 0x26 evex; VPTESTMD = P66 M38 0 0x27 evex; VPTESTMQ = P66 M38 1 0x27 evex;
    VPTESTNMB = PF3 M38 0 0x26 evex; VPTESTNMW = PF3 M38 1 0x26 evex; VPTESTNMD = PF3 M38 0 0x27 evex; VPTESTNMQ = PF3 M38 1 0x27 evex;
    VPMOVM2B = PF3 M38 0 0x28 evex; VPMOVM2W = PF3 M38 1 0x28 evex; VPMOVM2D = PF3 M38 0 0x38 evex; VPMOVM2Q = PF3 M38 1 0x38 evex;
    VPMOVB2M = PF3 M38 0 0x29 evex; VPMOVW2M = PF3 M38 1 0x29 evex; VPMOVD2M = PF3 M38 0 0x39 evex; VPMOVQ2M = PF3 M38 1 0x39 evex;
    VPBLENDMB = P66 M38 0 0x66 evex; VPBLENDMW = P66 M38 1 0x66 evex; VPBLENDMD = P66 M38 0 0x64 evex; VPBLENDMQ = P66 M38 1 0x64 evex;
    VPMOVWB_ST = PF3 M38 0 0x30 evex; VPMOVDB_ST = PF3 M38 0 0x31 evex; VPMOVQB_ST = PF3 M38 0 0x32 evex;
    VPMOVDW_ST = PF3 M38 0 0x33 evex; VPMOVQW_ST = PF3 M38 0 0x34 evex; VPMOVQD_ST = PF3 M38 0 0x35 evex;
    VPMOVUSWB_ST = PF3 M38 0 0x10 evex; VPMOVUSDB_ST = PF3 M38 0 0x11 evex; VPMOVUSDW_ST = PF3 M38 0 0x13 evex; VPMOVUSQD_ST = PF3 M38 0 0x15 evex;
    VPMOVSWB_ST = PF3 M38 0 0x20 evex; VPMOVSDB_ST = PF3 M38 0 0x21 evex; VPMOVSDW_ST = PF3 M38 0 0x23 evex; VPMOVSQD_ST = PF3 M38 0 0x25 evex;
    VPERMB = P66 M38 0 0x8d evex; VPERMW = P66 M38 1 0x8d evex; VPERMQV = P66 M38 1 0x36 evex;
    VPCOMPRESSD_ST = P66 M38 0 0x8b evex; VPCOMPRESSQ_ST = P66 M38 1 0x8b evex;
    VPMADD52LUQ = P66 M38 1 0xb4 evex; VPMADD52HUQ = P66 M38 1 0xb5 evex;
    VPERMT2B = P66 M38 0 0x7d evex; VPERMT2W = P66 M38 1 0x7d evex; VPERMT2D = P66 M38 0 0x7e evex; VPERMT2Q = P66 M38 1 0x7e evex;
    VSHUFI32X4 = P66 M3A 0 0x43 evex; VSHUFI64X2 = P66 M3A 1 0x43 evex; VALIGND = P66 M3A 0 0x03 evex; VALIGNQ = P66 M3A 1 0x03 evex;
    VINSERTI64X4 = P66 M3A 1 0x3a evex; VEXTRACTI64X4_ST = P66 M3A 1 0x3b evex;
    VPBROADCASTB_GPR = P66 M38 0 0x7a evex; VPBROADCASTW_GPR = P66 M38 0 0x7b evex; VPBROADCASTD_GPR = P66 M38 0 0x7c evex; VPBROADCASTQ_GPR = P66 M38 1 0x7c evex;
    VCVTUDQ2PS = PF2 M0F 0 0x7a evex; VCVTUDQ2PD = PF3 M0F 0 0x7a evex; VCVTQQ2PD = PF3 M0F 1 0xe6 evex; VCVTUQQ2PD = PF3 M0F 1 0x7a evex;
    VPLZCNTD = P66 M38 0 0x44 evex; VPLZCNTQ = P66 M38 1 0x44 evex;

    KANDB = P66 M0F 0 0x41; KANDW = NP M0F 0 0x41; KANDD = P66 M0F 1 0x41; KANDQ = NP M0F 1 0x41;
    KANDNB = P66 M0F 0 0x42; KANDNW = NP M0F 0 0x42; KANDND = P66 M0F 1 0x42; KANDNQ = NP M0F 1 0x42;
    KORB = P66 M0F 0 0x45; KORW = NP M0F 0 0x45; KORD = P66 M0F 1 0x45; KORQ = NP M0F 1 0x45;
    KXNORB = P66 M0F 0 0x46; KXNORW = NP M0F 0 0x46; KXNORD = P66 M0F 1 0x46; KXNORQ = NP M0F 1 0x46;
    KXORB = P66 M0F 0 0x47; KXORW = NP M0F 0 0x47; KXORD = P66 M0F 1 0x47; KXORQ = NP M0F 1 0x47;
    KNOTB = P66 M0F 0 0x44; KNOTW = NP M0F 0 0x44; KNOTD = P66 M0F 1 0x44; KNOTQ = NP M0F 1 0x44;
    KUNPCKBW = P66 M0F 0 0x4b; KUNPCKWD = NP M0F 0 0x4b; KUNPCKDQ = NP M0F 1 0x4b;
    KMOVB = P66 M0F 0 0x90; KMOVW = NP M0F 0 0x90; KMOVD = P66 M0F 1 0x90; KMOVQ = NP M0F 1 0x90;
    KMOVB_ST = P66 M0F 0 0x91; KMOVW_ST = NP M0F 0 0x91; KMOVD_ST = P66 M0F 1 0x91; KMOVQ_ST = NP M0F 1 0x91;
    KMOVB_GPR = P66 M0F 0 0x92; KMOVW_GPR = NP M0F 0 0x92; KMOVD_GPR = PF2 M0F 0 0x92; KMOVQ_GPR = PF2 M0F 1 0x92;
    KMOVB_TO_GPR = P66 M0F 0 0x93; KMOVW_TO_GPR = NP M0F 0 0x93; KMOVD_TO_GPR = PF2 M0F 0 0x93; KMOVQ_TO_GPR = PF2 M0F 1 0x93;
    KORTESTB = P66 M0F 0 0x98; KORTESTW = NP M0F 0 0x98; KORTESTD = P66 M0F 1 0x98; KORTESTQ = NP M0F 1 0x98;
    KSHIFTRB = P66 M3A 0 0x30; KSHIFTRW = P66 M3A 1 0x30; KSHIFTRD = P66 M3A 0 0x31; KSHIFTRQ = P66 M3A 1 0x31;
    KSHIFTLB = P66 M3A 0 0x32; KSHIFTLW = P66 M3A 1 0x32; KSHIFTLD = P66 M3A 0 0x33; KSHIFTLQ = P66 M3A 1 0x33;
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum VShift {
    Wrl = 0x71 & 15 | 2 << 4,
    Wra = 0x71 & 15 | 4 << 4,
    Wll = 0x71 & 15 | 6 << 4,
    Drl = 0x72 & 15 | 2 << 4,
    Dra = 0x72 & 15 | 4 << 4,
    Dll = 0x72 & 15 | 6 << 4,
    Qrl = 0x73 & 15 | 2 << 4,
    Qll = 0x73 & 15 | 6 << 4,
    BytesRight = 0x73 & 15 | 3 << 4,
    BytesLeft = 0x73 & 15 | 7 << 4,
    RotateD = 0x72 & 15 | 1 << 4,
    RotateQ = 0x72 & 15 | 1 << 4 | 1 << 7,
    Qra = 0x72 & 15 | 4 << 4 | 1 << 7,
}
impl VShift {
    pub const ALL: [VShift; 13] =
        [VShift::Wrl, VShift::Wra, VShift::Wll, VShift::Drl, VShift::Dra, VShift::Dll, VShift::Qrl, VShift::Qll, VShift::BytesRight, VShift::BytesLeft, VShift::RotateD, VShift::RotateQ, VShift::Qra];
    pub const fn needs_evex(self) -> bool {
        matches!(self, VShift::RotateD | VShift::RotateQ | VShift::Qra)
    }
    const fn form(self, evex: bool) -> Vop {
        let quad = self.needs_evex() && self as u32 >> 7 != 0 || evex && matches!(self, VShift::Qrl | VShift::Qll);
        let o = Vop::new(P66, M0F, quad as u32, 0x70 | self as u32 & 15);
        if evex || self.needs_evex() { o.evex() } else { o }
    }
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Bls {
    R = 1,
    Msk = 2,
    I = 3,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
enum FixKind {
    Jmp,
    Jcc,
    ShortBack,
    Rel32,
    Align,
    Cut,
}
#[derive(Clone, Copy, Debug)]
struct Fix {
    at: u32,
    label: u32,
    kind: FixKind,
    extra: i8,
    saved: i8,
}
impl Fix {
    fn less(&self) -> usize {
        if self.kind == FixKind::Cut { self.label as usize } else { self.saved as usize }
    }
}

#[derive(Clone, Copy, Debug)]
struct LoopAlign {
    fix: u32,
    end: Label,
    log2: u8,
}

#[derive(Clone, Copy, Debug)]
struct ApartJump {
    last: u32,
    kinds: u8,
    lengthens: bool,
}

const AHEAD: i8 = -1;
const APART: i8 = -2;
const MOST_APART: i8 = 12;
const BLOCKS_OF_THREAD: i32 = 0x58;
const FROM_SLOT_TO_PLACE_AMONG_THOSE_OF_HOST: i64 = 16;
const LIMITS_OF_STACK: [i32; 3] = [0x08, 0x10, 0x1478];
const LINE_LOG2: u8 = 6;
const LINE: usize = 1 << LINE_LOG2;
const MAX_LINES: usize = 4;
const SCRAP: usize = 16;
const BRIEF: usize = 32;
const PLACES: usize = 4;
const READ_AT_ONCE: u8 = 12;
const JUMP: u32 = 5;
const NEAR: u32 = 120;
const MOST_KEPT: usize = 8;
const LONGEST_ENDING: u32 = 96;

fn badly_placed(start: usize, size: usize) -> bool {
    let end = (start % LINE).saturating_add(size);
    if size <= LINE { end > LINE } else { size <= MAX_LINES * LINE && (1..=SCRAP).contains(&(end % LINE)) }
}

#[derive(Clone, Copy)]
struct Placement {
    log2: u8,
    size: usize,
    waits: [u8; PLACES],
}
impl Placement {
    fn cost(&self, start: usize) -> u32 {
        2 * self.waits[start % LINE / (LINE / PLACES)] as u32 + badly_placed(start, self.size) as u32
    }
}

fn waits(starts: impl Iterator<Item = usize>, size: usize, first: usize) -> u8 {
    let mut lines = [0u8; MAX_LINES + 1];
    starts.for_each(|at| lines[(first + at) / LINE] += 1);
    if first + size <= LINE {
        return 0;
    }
    let full = lines.iter().filter(|n| **n > READ_AT_ONCE).count() as u8;
    2 * full + (lines[0] > READ_AT_ONCE) as u8
}

#[derive(Default)]
pub struct Asm {
    pub os: Os,
    pub form: Form,
    pub into_host: bool,
    pub before_avx: Option<Reg>,
    pub buf: Vec<u8>,
    pub rodata: Vec<u8>,
    pub rodata_align: u32,
    pub relocs: Vec<Reloc>,
    pub traps: Vec<(u32, TrapCode, Span)>,
    pub lines: Vec<(u32, Span)>,
    labels: Vec<u32>,
    fixes: Vec<Fix>,
    label_relocs: Vec<u32>,
    tables: Vec<(u32, Label)>,
    consts: Vec<(u32, u32)>,
    slack: Vec<i32>,
    pub prologue: Option<Label>,
    pub unframed: Vec<Label>,
    pub heights: Vec<(u32, Height)>,
    align_log2: u8,
    last_align: u32,
    loops: Vec<LoopAlign>,
    starts: Vec<u32>,
    after_prefix: u32,
    fixed: u32,
    pub moved: u32,
    pub knows_starts: bool,
    ends: Vec<Label>,
    jumps: Vec<Jump>,
    gap: Option<u32>,
    shared: Vec<(u32, u32)>,
    called: u32,
    apart: Vec<ApartJump>,
    changed_flags: bool,
}

const UNBOUND: u32 = u32::MAX;
const MAX_INST: usize = 32;
const LONGEST: u32 = 15;
const DS: u8 = 0x3e;
const SEGMENTS_AND_SIZES: [u8; 11] = [0x26, 0x2e, 0x36, DS, 0x64, 0x65, 0x66, 0x67, 0xf0, 0xf2, 0xf3];
const CONST_WINDOW: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ByteRegs {
    None,
    Rm,
    Both,
}
impl ByteRegs {
    #[inline(always)]
    fn rm(sz: Sz) -> ByteRegs {
        if sz == Sz::B { ByteRegs::Rm } else { ByteRegs::None }
    }
    #[inline(always)]
    fn both(sz: Sz) -> ByteRegs {
        if sz == Sz::B { ByteRegs::Both } else { ByteRegs::None }
    }
}

struct Cursor(*mut u8);
impl Cursor {
    #[inline(always)]
    unsafe fn byte(&mut self, b: u8) {
        unsafe {
            *self.0 = b;
            self.0 = self.0.add(1);
        }
    }
    #[inline(always)]
    unsafe fn byte_if(&mut self, b: u8, on: bool) {
        unsafe {
            *self.0 = b;
            self.0 = self.0.add(on as usize);
        }
    }
    #[inline(always)]
    unsafe fn imm(&mut self, v: i64, n: usize) {
        unsafe {
            if n <= 4 {
                (self.0 as *mut u32).write_unaligned((v as u32).to_le());
            } else {
                (self.0 as *mut u64).write_unaligned((v as u64).to_le());
            }
            self.0 = self.0.add(n);
        }
    }
}

fn push_nops(buf: &mut Vec<u8>, mut n: usize) {
    const NOPS: [&[u8]; 12] = [
        &[],
        &[0x90],
        &[0x66, 0x90],
        &[0x0f, 0x1f, 0x00],
        &[0x0f, 0x1f, 0x40, 0x00],
        &[0x0f, 0x1f, 0x44, 0x00, 0x00],
        &[0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00],
        &[0x0f, 0x1f, 0x80, 0, 0, 0, 0],
        &[0x0f, 0x1f, 0x84, 0x00, 0, 0, 0, 0],
        &[0x66, 0x0f, 0x1f, 0x84, 0x00, 0, 0, 0, 0],
        &[0x66, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0, 0, 0, 0],
        &[0x66, 0x66, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0, 0, 0, 0],
    ];
    while n > 0 {
        let k = n.min(NOPS.len() - 1);
        buf.extend_from_slice(NOPS[k]);
        n -= k;
    }
}

impl Asm {
    pub fn new() -> Asm {
        Asm::default()
    }
    #[inline]
    pub fn pos(&self) -> u32 {
        self.buf.len() as u32
    }
    #[inline(always)]
    fn begin(&mut self) -> Cursor {
        self.buf.reserve(MAX_INST);
        unsafe { Cursor(self.buf.as_mut_ptr().add(self.buf.len())) }
    }
    #[inline(always)]
    fn end(&mut self, c: Cursor) {
        unsafe {
            let n = c.0.offset_from(self.buf.as_ptr()) as usize;
            debug_assert!(n <= self.buf.capacity());
            if self.knows_starts {
                let at = self.buf.len() as u32;
                self.starts.push(at - (at > 0 && at == self.after_prefix) as u32);
            }
            self.buf.set_len(n);
        }
    }

    #[inline(always)]
    fn modrm(&mut self, c: &mut Cursor, reg: u8, rm: Rm, imm_len: usize) {
        unsafe {
            match rm {
                Rm::R(r) => c.byte(0xc0 | (reg & 7) << 3 | r.0 & 7),
                Rm::M(m) => self.modrm_mem(c, (reg & 7) << 3, m, imm_len),
            }
        }
    }
    #[inline]
    fn modrm_mem(&mut self, c: &mut Cursor, reg: u8, m: Mem, imm_len: usize) {
        unsafe {
            if m.base < 16 && m.link == Link::None {
                let b = m.base & 7;
                let md = if m.disp == 0 && b != 5 {
                    0
                } else if m.disp == m.disp as i8 as i32 {
                    1
                } else {
                    2u8
                };
                if m.index == NO_REG && b != 4 {
                    c.byte(md << 6 | reg | b);
                } else {
                    c.byte(md << 6 | reg | 4);
                    let i = if m.index == NO_REG { 4 } else { m.index & 7 };
                    c.byte(m.scale_log2 << 6 | i << 3 | b);
                }
                c.imm(m.disp as i64, [0, 1, 4][md as usize]);
                return;
            }
            if m.base == RIP {
                c.byte(reg | 5);
                self.link_field(c, m, RelocKind::Pc32, m.disp as i64 - 4 - imm_len as i64);
                return;
            }
            let i = if m.index == NO_REG { 4 } else { m.index & 7 };
            let (md, b) = if m.base == NO_REG { (0, 5) } else { (2, m.base & 7) };
            c.byte(md << 6 | reg | 4);
            c.byte(m.scale_log2 << 6 | i << 3 | b);
            if m.link == Link::None {
                c.imm(m.disp as i64, 4);
            } else {
                self.link_field(c, m, RelocKind::Abs32, m.disp as i64);
            }
        }
    }
    #[cold]
    #[inline(never)]
    fn link_label(&mut self, at: u32, label: u32, kind: RelocKind, addend: i64) {
        if kind == RelocKind::Pc32 {
            debug_assert!(i8::try_from(addend).is_ok(), "a place far from its label");
            self.fixes.push(Fix { at, label, kind: FixKind::Rel32, extra: addend as i8, saved: 0 });
        } else {
            self.label_relocs.push(self.relocs.len() as u32);
            self.relocs.push(Reloc { offset: at, kind, target: RelocTarget::Code(label), addend });
        }
    }
    #[inline]
    unsafe fn link_field(&mut self, c: &mut Cursor, m: Mem, kind: RelocKind, addend: i64) {
        let offset = unsafe { c.0.offset_from(self.buf.as_ptr()) } as u32;
        let target = match m.link {
            Link::Func => RelocTarget::Sym(Sym::Func(dream_ir::FuncId(m.target))),
            Link::Global => RelocTarget::Sym(Sym::Global(dream_ir::GlobalId(m.target))),
            Link::Rodata => RelocTarget::Rodata(m.target),
            Link::Label | Link::None => {
                debug_assert!(m.link == Link::Label);
                self.link_label(offset, m.target, kind, addend);
                unsafe { c.imm(0, 4) };
                return;
            }
        };
        self.relocs.push(Reloc { offset, kind, target, addend });
        unsafe { c.imm(0, 4) };
    }
    #[inline(always)]
    fn rm_bits(rm: Rm) -> (u8, u8) {
        match rm {
            Rm::R(r) => (0, r.0 >> 3 & 1),
            Rm::M(m) => ((m.index < 32) as u8 & m.index >> 3, (m.base < 16) as u8 & m.base >> 3),
        }
    }

    #[inline(always)]
    fn legacy(&mut self, o: u32, sz: Sz, bytes: ByteRegs, reg: u8, rm: Rm, imm: i64, imm_len: usize) {
        self.changed_flags |= changes_flags(o, reg);
        let mut c = self.begin();
        unsafe {
            c.byte_if(0x66, sz == Sz::W);
            let pp = o >> 10 & 3;
            c.byte_if([0, 0x66, 0xf3, 0xf2][pp as usize], pp != 0);
            let (x, b) = Self::rm_bits(rm);
            let rex = 0x40 | ((sz == Sz::Q) as u8) << 3 | (reg >> 3 & 1) << 2 | x << 1 | b;
            let low_byte = bytes != ByteRegs::None && matches!(rm, Rm::R(r) if r.0 & 0xc == 4) || bytes == ByteRegs::Both && reg & 0xc == 4;
            c.byte_if(rex, rex != 0x40 || low_byte);
            let map = o >> 8 & 3;
            c.byte_if(0x0f, map != M1);
            c.byte_if(if map == M38 { 0x38 } else { 0x3a }, map >= M38);
            c.byte(o as u8);
            self.modrm(&mut c, reg, rm, imm_len);
            c.imm(imm, imm_len);
        }
        self.end(c);
    }
    #[inline(always)]
    fn wide_op(sz: Sz) -> u32 {
        (sz != Sz::B) as u32
    }
    #[inline(always)]
    fn imm_size(sz: Sz) -> usize {
        match sz {
            Sz::B => 1,
            Sz::W => 2,
            _ => 4,
        }
    }

    #[inline]
    pub fn alu(&mut self, o: Alu, sz: Sz, dst: Reg, src: impl Into<Rm>) {
        self.legacy((o as u32) << 3 | 2 | Self::wide_op(sz), sz, ByteRegs::both(sz), dst.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn alu_mr(&mut self, o: Alu, sz: Sz, dst: impl Into<Rm>, src: Reg) {
        self.legacy((o as u32) << 3 | Self::wide_op(sz), sz, ByteRegs::both(sz), src.0, dst.into(), 0, 0);
    }
    #[inline]
    pub fn alu_imm(&mut self, o: Alu, sz: Sz, dst: impl Into<Rm>, imm: i32) {
        let dst = dst.into();
        if sz == Sz::B {
            self.legacy(0x80, sz, ByteRegs::Rm, o as u8, dst, imm as i64, 1);
        } else if imm == imm as i8 as i32 {
            self.legacy(0x83, sz, ByteRegs::None, o as u8, dst, imm as i64, 1);
        } else if matches!(dst, Rm::R(Reg::RAX)) {
            self.acc_imm((o as u8) << 3 | 5, sz, imm);
        } else {
            self.legacy(0x81, sz, ByteRegs::None, o as u8, dst, imm as i64, Self::imm_size(sz));
        }
    }
    #[inline]
    fn acc_imm(&mut self, o: u8, sz: Sz, imm: i32) {
        self.changed_flags = true;
        let mut c = self.begin();
        unsafe {
            c.byte_if(0x66, sz == Sz::W);
            c.byte_if(0x48, sz == Sz::Q);
            c.byte(o);
            c.imm(imm as i64, Self::imm_size(sz));
        }
        self.end(c);
    }
    #[inline]
    pub fn test(&mut self, sz: Sz, a: impl Into<Rm>, b: Reg) {
        self.legacy(0x84 | Self::wide_op(sz), sz, ByteRegs::both(sz), b.0, a.into(), 0, 0);
    }
    #[inline]
    pub fn test_imm(&mut self, sz: Sz, a: impl Into<Rm>, imm: i32) {
        let a = a.into();
        if a == Rm::R(Reg::RAX) {
            return self.acc_imm(0xa8 | Self::wide_op(sz) as u8, sz, imm);
        }
        self.legacy(0xf6 | Self::wide_op(sz), sz, ByteRegs::rm(sz), 0, a, imm as i64, Self::imm_size(sz));
    }

    pub fn enter_frame(&mut self, size: i32, below: i32) {
        self.reserve_frame(size, below);
        self.probe_frame(size, below);
    }
    pub fn reserve_frame(&mut self, size: i32, below: i32) {
        if self.os == Os::Windows {
            self.touch_stack(size + below);
        }
        if size != 0 {
            self.alu_imm(Alu::Sub, Sz::Q, Reg::RSP, size);
        }
    }
    pub fn probe_frame(&mut self, size: i32, below: i32) {
        if self.os != Os::Windows {
            self.probe_stack(size, below);
        }
    }
    fn touch_stack(&mut self, below: i32) {
        let pages = below / STACK_PAGE;
        if pages <= UNROLLED_PROBES {
            return self.probe_stack(0, below);
        }
        let start = self.pos();
        self.push(Reg::RAX);
        self.mov_imm(Reg::RAX, -STACK_PAGE as i64);
        let again = self.pos();
        self.test(Sz::D, Mem::base_index(Reg::RSP, Reg::RAX, 1, 8), Reg::RSP);
        self.alu_imm(Alu::Sub, Sz::Q, Reg::RAX, STACK_PAGE);
        self.alu_imm(Alu::Cmp, Sz::Q, Reg::RAX, -pages * STACK_PAGE);
        let back = again as i32 - (self.pos() as i32 + 2);
        self.bytes(&[0x70 | Cond::Ge as u8, back as i8 as u8]);
        self.pop(Reg::RAX);
        debug_assert_eq!(self.pos() - start, LOOP_OF_PROBES);
    }
    pub fn probe_stack(&mut self, reserved: i32, below: i32) {
        let pages = (reserved + below) / STACK_PAGE;
        if pages <= UNROLLED_PROBES {
            for k in 1..=pages {
                self.test(Sz::D, Mem::base(Reg::RSP, reserved - k * STACK_PAGE), Reg::RSP);
            }
            return;
        }
        let kept = Mem::base(Reg::RSP, reserved - 8);
        self.mov_store(Sz::Q, kept, Reg::RAX);
        self.mov_imm(Reg::RAX, (reserved - STACK_PAGE) as i64);
        let again = self.pos();
        self.test(Sz::D, Mem::base_index(Reg::RSP, Reg::RAX, 1, 0), Reg::RSP);
        self.alu_imm(Alu::Sub, Sz::Q, Reg::RAX, STACK_PAGE);
        self.alu_imm(Alu::Cmp, Sz::Q, Reg::RAX, reserved - pages * STACK_PAGE);
        let back = again as i32 - (self.pos() as i32 + 2);
        self.bytes(&[0x70 | Cond::Ge as u8, back as i8 as u8]);
        self.mov(Sz::Q, Reg::RAX, kept);
    }
    #[inline]
    pub fn mov(&mut self, sz: Sz, dst: Reg, src: impl Into<Rm>) {
        self.legacy(0x8a | Self::wide_op(sz), sz, ByteRegs::both(sz), dst.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn mov_store(&mut self, sz: Sz, dst: Mem, src: Reg) {
        self.legacy(0x88 | Self::wide_op(sz), sz, ByteRegs::both(sz), src.0, Rm::M(dst), 0, 0);
    }
    #[inline]
    pub fn mov_store_imm(&mut self, sz: Sz, dst: Mem, imm: i32) {
        self.legacy(0xc6 | Self::wide_op(sz), sz, ByteRegs::None, 0, Rm::M(dst), imm as i64, Self::imm_size(sz));
    }
    #[inline]
    pub fn mov_imm(&mut self, dst: Reg, imm: i64) {
        if imm == imm as u32 as i64 {
            let mut c = self.begin();
            unsafe {
                c.byte_if(0x41, dst.0 >= 8);
                c.byte(0xb8 | dst.0 & 7);
                c.imm(imm, 4);
            }
            self.end(c);
        } else if imm == imm as i32 as i64 {
            self.legacy(0xc7, Sz::Q, ByteRegs::None, 0, Rm::R(dst), imm, 4);
        } else {
            self.movabs(dst, imm);
        }
    }
    #[inline]
    pub fn movabs(&mut self, dst: Reg, imm: i64) {
        let mut c = self.begin();
        unsafe {
            c.byte(0x48 | dst.0 >> 3);
            c.byte(0xb8 | dst.0 & 7);
            c.imm(imm, 8);
        }
        self.end(c);
    }
    #[inline]
    pub fn zero(&mut self, dst: Reg) {
        self.alu(Alu::Xor, Sz::D, dst, dst);
    }
    pub fn lies_anywhere(&self) -> bool {
        Target { arch: Arch::X64, os: self.os, form: self.form, moves_tasks: false, into_host: self.into_host }.lies_anywhere()
    }
    pub fn mov_addr(&mut self, dst: Reg, target: RelocTarget, addend: i64) {
        if self.lies_anywhere() {
            let RelocTarget::Sym(s) = target else { unreachable!() };
            return self.lea(Sz::Q, dst, Mem::sym(s, i32::try_from(addend).expect("addends are near")));
        }
        let mut c = self.begin();
        unsafe {
            c.byte_if(0x41, dst.0 >= 8);
            c.byte(0xb8 | dst.0 & 7);
            let offset = c.0.offset_from(self.buf.as_ptr()) as u32;
            self.relocs.push(Reloc { offset, kind: RelocKind::Abs32, target, addend });
            c.imm(0, 4);
        }
        self.end(c);
    }
    pub fn movabs_addr(&mut self, dst: Reg, target: RelocTarget, addend: i64) {
        self.movabs(dst, 0);
        let offset = self.pos() - 8;
        self.relocs.push(Reloc { offset, kind: RelocKind::Abs64, target, addend });
    }
    #[inline]
    pub fn movzx(&mut self, from: Sz, dst: Reg, src: impl Into<Rm>) {
        match from {
            Sz::B => self.legacy(op(NP, M0F, 0xb6), Sz::D, ByteRegs::Rm, dst.0, src.into(), 0, 0),
            Sz::W => self.legacy(op(NP, M0F, 0xb7), Sz::D, ByteRegs::None, dst.0, src.into(), 0, 0),
            Sz::D => self.legacy(0x8b, Sz::D, ByteRegs::None, dst.0, src.into(), 0, 0),
            Sz::Q => self.legacy(0x8b, Sz::Q, ByteRegs::None, dst.0, src.into(), 0, 0),
        }
    }
    #[inline]
    pub fn has_second_byte(r: Reg) -> bool {
        r.0 < 4
    }
    #[inline]
    pub fn movzx_second_byte(&mut self, dst: Reg, src: Reg) {
        assert!(Self::has_second_byte(src) && dst.0 < 8);
        self.legacy(op(NP, M0F, 0xb6), Sz::D, ByteRegs::None, dst.0, Rm::R(Reg(src.0 + 4)), 0, 0);
    }
    #[inline]
    pub fn movsx(&mut self, from: Sz, to: Sz, dst: Reg, src: impl Into<Rm>) {
        match from {
            Sz::B => self.legacy(op(NP, M0F, 0xbe), to, ByteRegs::Rm, dst.0, src.into(), 0, 0),
            Sz::W => self.legacy(op(NP, M0F, 0xbf), to, ByteRegs::None, dst.0, src.into(), 0, 0),
            Sz::D if to == Sz::Q => self.legacy(0x63, Sz::Q, ByteRegs::None, dst.0, src.into(), 0, 0),
            _ => self.legacy(0x8b, to, ByteRegs::None, dst.0, src.into(), 0, 0),
        }
    }
    #[inline]
    pub fn movbe(&mut self, sz: Sz, dst: Reg, src: Mem) {
        self.legacy(op(NP, M38, 0xf0), sz, ByteRegs::None, dst.0, Rm::M(src), 0, 0);
    }
    #[inline]
    pub fn movbe_store(&mut self, sz: Sz, dst: Mem, src: Reg) {
        self.legacy(op(NP, M38, 0xf1), sz, ByteRegs::None, src.0, Rm::M(dst), 0, 0);
    }
    #[inline]
    pub fn movnti(&mut self, sz: Sz, dst: Mem, src: Reg) {
        self.legacy(op(NP, M0F, 0xc3), sz, ByteRegs::None, src.0, Rm::M(dst), 0, 0);
    }
    pub fn mov_fs(&mut self, dst: Reg, disp: i32) {
        self.prefix(0x64);
        self.mov(Sz::Q, dst, Mem::abs(disp));
    }
    fn beside_thread_slot(&mut self, opcode: u8, dst: Reg, more: i64) {
        self.buf.extend([0x48 | (dst.0 >> 3) << 2, opcode, (dst.0 & 7) << 3 | 5, 0, 0, 0, 0]);
        self.relocs.push(Reloc { offset: self.pos() - 4, kind: RelocKind::Pc32, target: RelocTarget::ThreadSlot, addend: more - 4 });
    }
    fn load_thread_slot(&mut self, dst: Reg) {
        const LOAD: u8 = 0x8b;
        self.beside_thread_slot(LOAD, dst, 0);
    }
    fn place_among_blocks_of_thread(&mut self, dst: Reg) {
        let is_library = self.form == Form::Library;
        if is_library {
            self.load_thread_slot(dst);
        }
        self.prefix(0x65);
        if is_library {
            self.alu(Alu::Add, Sz::Q, dst, Mem::abs(BLOCKS_OF_THREAD));
        } else {
            self.mov(Sz::Q, dst, Mem::abs(BLOCKS_OF_THREAD));
        }
        if self.into_host {
            const ADD: u8 = 0x03;
            self.mov(Sz::Q, dst, Mem::base(dst, 0));
            self.beside_thread_slot(ADD, dst, FROM_SLOT_TO_PLACE_AMONG_THOSE_OF_HOST);
        }
    }
    pub fn thread_ptr(&mut self, dst: Reg) {
        if self.os == Os::Windows {
            self.place_among_blocks_of_thread(dst);
            if self.into_host {
                return self.alu(Alu::Add, Sz::Q, dst, Mem::base(dst, 0));
            }
            return self.mov(Sz::Q, dst, Mem::base(dst, 0));
        }
        match self.form {
            Form::Static => self.mov_fs(dst, 0),
            Form::Hosted => self.mov_fs(dst, THREAD_SLOT),
            Form::Library => {
                self.load_thread_slot(dst);
                self.prefix(0x64);
                self.mov(Sz::Q, dst, Mem::base(dst, 0));
            }
        }
    }
    pub fn set_thread_ptr(&mut self, block: Reg, free: Reg) {
        if self.os == Os::Windows {
            self.place_among_blocks_of_thread(free);
            if self.into_host {
                self.mov_store(Sz::Q, Mem::base(free, 0), block);
                return self.alu_mr(Alu::Sub, Sz::Q, Mem::base(free, 0), free);
            }
            return self.mov_store(Sz::Q, Mem::base(free, 0), block);
        }
        let place = match self.form {
            Form::Static => Mem::abs(0),
            Form::Hosted => Mem::abs(THREAD_SLOT),
            Form::Library => {
                self.load_thread_slot(free);
                Mem::base(free, 0)
            }
        };
        self.byte(0x64);
        self.mov_store(Sz::Q, place, block);
    }
    pub fn bytes_of_switch(&self) -> u32 {
        8 + if self.os == Os::Windows { 8 * LIMITS_OF_STACK.len() as u32 } else { 0 }
    }
    pub fn switch_stack(&mut self, save: Reg, to: Reg, block: Option<Reg>, free: Reg) {
        let resume = self.label();
        let limits: &[i32] = if self.os == Os::Windows { &LIMITS_OF_STACK } else { &[] };
        let mut below = 0;
        for at in limits {
            self.push_gs(*at);
            below += 8;
            self.height(Height::below(below));
        }
        self.lea(Sz::Q, free, Mem::label(resume));
        self.push(free);
        self.height(Height::below(below + 8));
        self.mov_store(Sz::Q, Mem::base(save, 0), Reg::RSP);
        if let Some(block) = block {
            self.set_thread_ptr(block, free);
        }
        self.mov(Sz::Q, Reg::RSP, to);
        self.height(Height::UNKNOWN);
        self.pop(free);
        limits.iter().rev().for_each(|at| self.pop_gs(*at));
        self.jmp_rm(free);
        self.bind(resume);
        self.height(Height::BODY);
    }
    fn push_gs(&mut self, disp: i32) {
        self.prefix(0x65);
        self.legacy(0xff, Sz::D, ByteRegs::None, 6, Rm::M(Mem::abs(disp)), 0, 0);
    }
    fn pop_gs(&mut self, disp: i32) {
        self.prefix(0x65);
        self.legacy(0x8f, Sz::D, ByteRegs::None, 0, Rm::M(Mem::abs(disp)), 0, 0);
    }
    pub fn call_import(&mut self, f: FuncId) {
        self.call_rm(Mem::sym(Sym::Func(f), 0));
    }
    pub fn wrfsbase(&mut self, src: Reg) {
        self.legacy(op(PF3, M0F, 0xae), Sz::Q, ByteRegs::None, 2, Rm::R(src), 0, 0);
    }
    #[inline]
    pub fn lea(&mut self, sz: Sz, dst: Reg, m: Mem) {
        self.legacy(0x8d, sz, ByteRegs::None, dst.0, Rm::M(m), 0, 0);
    }
    #[inline]
    pub fn xchg(&mut self, sz: Sz, m: impl Into<Rm>, r: Reg) {
        self.legacy(0x86 | Self::wide_op(sz), sz, ByteRegs::both(sz), r.0, m.into(), 0, 0);
    }

    #[inline]
    pub fn imul(&mut self, sz: Sz, dst: Reg, src: impl Into<Rm>) {
        self.legacy(op(NP, M0F, 0xaf), sz, ByteRegs::None, dst.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn imul_imm(&mut self, sz: Sz, dst: Reg, src: impl Into<Rm>, imm: i32) {
        if imm == imm as i8 as i32 {
            self.legacy(0x6b, sz, ByteRegs::None, dst.0, src.into(), imm as i64, 1);
        } else {
            self.legacy(0x69, sz, ByteRegs::None, dst.0, src.into(), imm as i64, Self::imm_size(sz));
        }
    }
    #[inline]
    pub fn unary(&mut self, o: Un1, sz: Sz, rm: impl Into<Rm>) {
        self.legacy(0xf6 | Self::wide_op(sz), sz, ByteRegs::rm(sz), o as u8, rm.into(), 0, 0);
    }
    #[inline]
    pub fn inc(&mut self, sz: Sz, rm: impl Into<Rm>) {
        self.legacy(0xfe | Self::wide_op(sz), sz, ByteRegs::rm(sz), 0, rm.into(), 0, 0);
    }
    #[inline]
    pub fn dec(&mut self, sz: Sz, rm: impl Into<Rm>) {
        self.legacy(0xfe | Self::wide_op(sz), sz, ByteRegs::rm(sz), 1, rm.into(), 0, 0);
    }
    #[inline]
    pub fn sign_extend_acc(&mut self, sz: Sz) {
        match sz {
            Sz::Q => self.leaving_flags(&[0x48, 0x99]),
            Sz::W => self.leaving_flags(&[0x66, 0x99]),
            _ => self.leaving_flags(&[0x99]),
        }
    }
    #[inline]
    pub fn shift_imm(&mut self, o: Shift, sz: Sz, rm: impl Into<Rm>, imm: u8) {
        if imm == 1 {
            self.legacy(0xd0 | Self::wide_op(sz), sz, ByteRegs::rm(sz), o as u8, rm.into(), 0, 0);
        } else {
            self.legacy(0xc0 | Self::wide_op(sz), sz, ByteRegs::rm(sz), o as u8, rm.into(), imm as i64, 1);
        }
    }
    #[inline]
    pub fn shift_cl(&mut self, o: Shift, sz: Sz, rm: impl Into<Rm>) {
        self.legacy(0xd2 | Self::wide_op(sz), sz, ByteRegs::rm(sz), o as u8, rm.into(), 0, 0);
    }
    #[inline]
    pub fn shld_imm(&mut self, sz: Sz, dst: impl Into<Rm>, src: Reg, imm: u8) {
        self.legacy(op(NP, M0F, 0xa4), sz, ByteRegs::None, src.0, dst.into(), imm as i64, 1);
    }
    #[inline]
    pub fn shrd_imm(&mut self, sz: Sz, dst: impl Into<Rm>, src: Reg, imm: u8) {
        self.legacy(op(NP, M0F, 0xac), sz, ByteRegs::None, src.0, dst.into(), imm as i64, 1);
    }
    #[inline]
    pub fn shld_cl(&mut self, sz: Sz, dst: impl Into<Rm>, src: Reg) {
        self.legacy(op(NP, M0F, 0xa5), sz, ByteRegs::None, src.0, dst.into(), 0, 0);
    }
    #[inline]
    pub fn shrd_cl(&mut self, sz: Sz, dst: impl Into<Rm>, src: Reg) {
        self.legacy(op(NP, M0F, 0xad), sz, ByteRegs::None, src.0, dst.into(), 0, 0);
    }
    #[inline]
    pub fn bt(&mut self, o: Bt, sz: Sz, rm: impl Into<Rm>, bit: Reg) {
        self.legacy(op(NP, M0F, 0x83 | (o as u32) << 3), sz, ByteRegs::None, bit.0, rm.into(), 0, 0);
    }
    #[inline]
    pub fn bt_imm(&mut self, o: Bt, sz: Sz, rm: impl Into<Rm>, bit: u8) {
        self.legacy(op(NP, M0F, 0xba), sz, ByteRegs::None, o as u8, rm.into(), bit as i64, 1);
    }
    #[inline]
    pub fn popcnt(&mut self, sz: Sz, dst: Reg, src: impl Into<Rm>) {
        self.legacy(op(PF3, M0F, 0xb8), sz, ByteRegs::None, dst.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn lzcnt(&mut self, sz: Sz, dst: Reg, src: impl Into<Rm>) {
        self.legacy(op(PF3, M0F, 0xbd), sz, ByteRegs::None, dst.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn tzcnt(&mut self, sz: Sz, dst: Reg, src: impl Into<Rm>) {
        self.legacy(op(PF3, M0F, 0xbc), sz, ByteRegs::None, dst.0, src.into(), 0, 0);
    }
    pub fn bit_search(&mut self, down: bool, sz: Sz, dst: Reg, src: impl Into<Rm>) {
        self.legacy(op(0, M0F, 0xbc | down as u32), sz, ByteRegs::None, dst.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn adcx(&mut self, sz: Sz, dst: Reg, src: impl Into<Rm>) {
        self.changed_flags = true;
        self.legacy(op(P66, M38, 0xf6), sz.at_least_d(), ByteRegs::None, dst.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn adox(&mut self, sz: Sz, dst: Reg, src: impl Into<Rm>) {
        self.changed_flags = true;
        self.legacy(op(PF3, M38, 0xf6), sz.at_least_d(), ByteRegs::None, dst.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn crc32(&mut self, from: Sz, dst: Reg, src: impl Into<Rm>) {
        self.legacy(op(PF2, M38, 0xf0 | Self::wide_op(from)), from, ByteRegs::rm(from), dst.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn sha256rnds2(&mut self, dst: Reg, src: Reg) {
        self.legacy(op(NP, M38, 0xcb), Sz::D, ByteRegs::None, dst.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn sha256msg1(&mut self, dst: Reg, src: Reg) {
        self.legacy(op(NP, M38, 0xcc), Sz::D, ByteRegs::None, dst.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn sha256msg2(&mut self, dst: Reg, src: Reg) {
        self.legacy(op(NP, M38, 0xcd), Sz::D, ByteRegs::None, dst.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn bswap(&mut self, sz: Sz, r: Reg) {
        let mut c = self.begin();
        unsafe {
            let rex = 0x40 | ((sz == Sz::Q) as u8) << 3 | r.0 >> 3;
            c.byte_if(rex, rex != 0x40);
            c.byte(0x0f);
            c.byte(0xc8 | r.0 & 7);
        }
        self.end(c);
    }
    #[inline]
    pub fn setcc(&mut self, cc: Cond, dst: impl Into<Rm>) {
        self.legacy(op(NP, M0F, 0x90 | cc as u32), Sz::D, ByteRegs::Rm, 0, dst.into(), 0, 0);
    }
    #[inline]
    pub fn cmov(&mut self, cc: Cond, sz: Sz, dst: Reg, src: impl Into<Rm>) {
        self.legacy(op(NP, M0F, 0x40 | cc as u32), sz.at_least_d(), ByteRegs::None, dst.0, src.into(), 0, 0);
    }

    #[inline]
    pub fn lock(&mut self) {
        self.prefix(0xf0);
    }
    #[inline]
    pub fn cmpxchg(&mut self, sz: Sz, m: impl Into<Rm>, new: Reg) {
        self.legacy(op(NP, M0F, 0xb0 | Self::wide_op(sz)), sz, ByteRegs::both(sz), new.0, m.into(), 0, 0);
    }
    #[inline]
    pub fn cmpxchg16b(&mut self, m: Mem) {
        self.legacy(op(NP, M0F, 0xc7), Sz::Q, ByteRegs::None, 1, Rm::M(m), 0, 0);
    }
    #[inline]
    pub fn xadd(&mut self, sz: Sz, m: impl Into<Rm>, r: Reg) {
        self.legacy(op(NP, M0F, 0xc0 | Self::wide_op(sz)), sz, ByteRegs::both(sz), r.0, m.into(), 0, 0);
    }
    pub fn prefetch(&mut self, kind: Prefetch, m: Mem) {
        self.legacy(op(NP, M0F, 0x18), Sz::D, ByteRegs::None, kind as u8, Rm::M(m), 0, 0);
    }
    pub fn prefetchw(&mut self, m: Mem) {
        self.legacy(op(NP, M0F, 0x0d), Sz::D, ByteRegs::None, 1, Rm::M(m), 0, 0);
    }

    fn prefix(&mut self, b: u8) {
        self.leaving_flags(&[b]);
        self.after_prefix = self.buf.len() as u32;
    }
    #[inline]
    pub fn byte(&mut self, b: u8) {
        self.changed_flags = true;
        self.buf.push(b);
    }
    #[inline]
    pub fn bytes(&mut self, b: &[u8]) {
        self.changed_flags = true;
        self.leaving_flags(b);
    }
    #[inline]
    fn leaving_flags(&mut self, b: &[u8]) {
        self.buf.extend_from_slice(b);
    }
    #[inline]
    pub fn has_changed_flags(&mut self) -> bool {
        std::mem::take(&mut self.changed_flags)
    }
    #[inline]
    pub fn push(&mut self, r: Reg) {
        let mut c = self.begin();
        unsafe {
            c.byte_if(0x41, r.0 >= 8);
            c.byte(0x50 | r.0 & 7);
        }
        self.end(c);
    }
    #[inline]
    pub fn pop(&mut self, r: Reg) {
        let mut c = self.begin();
        unsafe {
            c.byte_if(0x41, r.0 >= 8);
            c.byte(0x58 | r.0 & 7);
        }
        self.end(c);
    }
    #[inline]
    pub fn push_rm(&mut self, rm: impl Into<Rm>) {
        self.legacy(0xff, Sz::D, ByteRegs::None, 6, rm.into(), 0, 0);
    }
    #[inline]
    pub fn pop_rm(&mut self, rm: impl Into<Rm>) {
        self.legacy(0x8f, Sz::D, ByteRegs::None, 0, rm.into(), 0, 0);
    }
    pub fn push_imm(&mut self, imm: i32) {
        let mut c = self.begin();
        unsafe {
            if imm == imm as i8 as i32 {
                c.byte(0x6a);
                c.imm(imm as i64, 1);
            } else {
                c.byte(0x68);
                c.imm(imm as i64, 4);
            }
        }
        self.end(c);
    }
    #[inline]
    pub fn ret(&mut self) {
        self.leaving_flags(&[0xc3]);
    }
    #[inline]
    pub fn ud2(&mut self) {
        self.leaving_flags(&[0x0f, 0x0b]);
    }
    pub fn trap(&mut self, code: TrapCode, span: Span) {
        if !span.is_none() {
            self.line(span);
        }
        self.traps.push((self.pos(), code, span));
        if self.form == Form::Library {
            return self.branch_to(0xe8, RelocTarget::TrapOfLibrary);
        }
        self.ud2();
    }
    pub fn int3(&mut self) {
        self.byte(0xcc);
    }
    #[inline]
    pub fn stc(&mut self) {
        self.byte(0xf9);
    }
    #[inline]
    pub fn clc(&mut self) {
        self.byte(0xf8);
    }
    pub fn cmc(&mut self) {
        self.byte(0xf5);
    }
    pub fn syscall(&mut self) {
        self.bytes(&[0x0f, 0x05]);
        if self.os == Os::FreeBsd {
            self.bytes(&FAILURE_BELOW_ZERO);
        }
    }
    pub fn syscall_with_last_on_stack(&mut self, last: Reg) {
        self.push(last);
        self.height(Height::below(8));
        self.push(last);
        self.height(Height::below(16));
        self.syscall();
        self.pop(Reg::RCX);
        self.height(Height::below(8));
        self.pop(Reg::RCX);
        self.height(Height::BODY);
    }
    pub fn mfence(&mut self) {
        self.bytes(&[0x0f, 0xae, 0xf0]);
    }
    pub fn lfence(&mut self) {
        self.leaving_flags(&[0x0f, 0xae, 0xe8]);
    }
    pub fn sfence(&mut self) {
        self.leaving_flags(&[0x0f, 0xae, 0xf8]);
    }
    pub fn pause(&mut self) {
        self.leaving_flags(&[0xf3, 0x90]);
    }
    pub fn privileged(&mut self, op: PrivilegedOp, n: u32) {
        use PrivilegedOp::*;
        let code: &[u8] = match op {
            In8 => &[0xec, 0x0f, 0xb6, 0xc0],
            In16 => &[0x66, 0xed, 0x0f, 0xb7, 0xc0],
            In32 => &[0xed],
            Out8 => &[0x89, 0xc8, 0xee],
            Out16 => &[0x89, 0xc8, 0x66, 0xef],
            Out32 => &[0x89, 0xc8, 0xef],
            ReadControl => &[0x0f, 0x20, 0xc0 | (n as u8 & 7) << 3],
            WriteControl => &[0x0f, 0x22, 0xc2 | (n as u8 & 7) << 3],
            ReadSpecific => &[0x89, 0xd1, 0x0f, 0x32, 0x48, 0xc1, 0xe2, 0x20, 0x48, 0x09, 0xd0],
            WriteSpecific => &[0x48, 0x89, 0xc8, 0x89, 0xd1, 0x48, 0x89, 0xc2, 0x48, 0xc1, 0xea, 0x20, 0x0f, 0x30],
            LoadInterrupts => &[0x0f, 0x01, 0x1a],
            LoadSegments => &[0x0f, 0x01, 0x12],
            LoadTask => &[0x0f, 0x00, 0xda],
            ForgetPage => &[0x0f, 0x01, 0x3a],
            CpuId => &[0x89, 0xd0, 0x48, 0x89, 0xde, 0x0f, 0xa2, 0x89, [0xc0, 0xd8, 0xc8, 0xd0][n as usize & 3], 0x48, 0x89, 0xf3],
            Allow => &[0xfb],
            Forbid => &[0xfa],
            ReadFlags => &[0x9c, 0x58],
            Halt => &[0xf4],
            AllowAndHalt => &[0xfb, 0xf4],
            _ => panic!("`{op}` is no instruction of x86-64"),
        };
        self.bytes(code);
    }
    pub fn iretq(&mut self) {
        self.bytes(&[0x48, 0xcf]);
    }
    pub fn rdtsc(&mut self) {
        self.leaving_flags(&[0x0f, 0x31]);
    }
    pub fn rdtscp(&mut self) {
        self.leaving_flags(&[0x0f, 0x01, 0xf9]);
    }
    pub fn cpuid(&mut self) {
        self.bytes(&[0x0f, 0xa2]);
    }
    pub fn rep_movs(&mut self, sz: Sz) {
        self.string_op(0xa4, sz);
    }
    pub fn rep_stos(&mut self, sz: Sz) {
        self.string_op(0xaa, sz);
    }
    fn string_op(&mut self, o: u8, sz: Sz) {
        self.byte(0xf3);
        match sz {
            Sz::B => {}
            Sz::W => self.byte(0x66),
            Sz::D => {}
            Sz::Q => self.byte(0x48),
        }
        self.byte(o | (sz != Sz::B) as u8);
    }
    pub fn nops(&mut self, n: usize) {
        push_nops(&mut self.buf, n);
    }

    #[inline]
    pub fn jmp_rm(&mut self, rm: impl Into<Rm>) {
        self.legacy(0xff, Sz::D, ByteRegs::None, 4, rm.into(), 0, 0);
    }
    #[inline]
    pub fn call_rm(&mut self, rm: impl Into<Rm>) {
        self.legacy(0xff, Sz::D, ByteRegs::None, 2, rm.into(), 0, 0);
    }
    #[inline]
    pub fn call(&mut self, s: Sym) {
        self.branch_sym(0xe8, s);
    }
    #[inline]
    pub fn jmp_sym(&mut self, s: Sym) {
        self.branch_sym(0xe9, s);
    }
    #[inline]
    fn branch_sym(&mut self, o: u8, s: Sym) {
        self.branch_to(o, RelocTarget::Sym(s));
    }
    fn branch_to(&mut self, o: u8, target: RelocTarget) {
        self.changed_flags |= o == 0xe8;
        let mut c = self.begin();
        unsafe {
            c.byte(o);
            c.imm(0, 4);
        }
        self.relocs.push(Reloc { offset: self.pos() + 1, kind: RelocKind::Pc32, target, addend: -4 });
        self.end(c);
    }
    pub fn call_label(&mut self, l: Label) {
        self.bytes(&[0xe8, 0, 0, 0, 0]);
        self.fixes.push(Fix { at: self.pos() - 4, label: l.0, kind: FixKind::Rel32, extra: -4, saved: 0 });
    }
    pub fn jcc_sym(&mut self, cc: Cond, s: Sym) {
        self.leaving_flags(&[0x0f, 0x80 | cc as u8, 0, 0, 0, 0]);
        self.relocs.push(Reloc { offset: self.pos() - 4, kind: RelocKind::Pc32, target: RelocTarget::Sym(s), addend: -4 });
    }

    #[inline]
    pub fn label(&mut self) -> Label {
        self.labels.push(UNBOUND);
        Label(self.labels.len() as u32 - 1)
    }
    pub fn labels(&mut self, n: usize) -> Label {
        let first = self.labels.len() as u32;
        self.labels.resize(first as usize + n, UNBOUND);
        Label(first)
    }
    #[inline]
    pub fn bind(&mut self, l: Label) {
        debug_assert_eq!(self.labels[l.0 as usize], UNBOUND, "label bound twice");
        self.labels[l.0 as usize] = self.buf.len() as u32;
        self.hold();
    }
    #[inline]
    pub fn hold(&mut self) {
        self.fixed = self.buf.len() as u32;
    }
    pub fn starts_in_half(&mut self, odd: bool) -> bool {
        let at = self.pos();
        if (at ^ at >> 1) & 1 == odd as u32 {
            return true;
        }
        let more = 1 + (at & 1);
        let Some(before) = self.starts.last().copied().filter(|s| *s >= self.fixed && at - s + more <= LONGEST) else { return false };
        let names_it = [self.fixes.last().map(|f| f.at), self.relocs.last().map(|r| r.offset), self.traps.last().map(|t| t.0)].into_iter().flatten().any(|x| x >= before);
        if names_it || SEGMENTS_AND_SIZES.contains(&self.buf[before as usize]) {
            return false;
        }
        self.buf.splice(before as usize..before as usize, std::iter::repeat_n(DS, more as usize));
        self.moved += more;
        self.lines.iter_mut().rev().take_while(|l| l.0 > before).for_each(|l| l.0 += more);
        true
    }
    #[inline]
    pub fn bound(&self, l: Label) -> Option<u32> {
        let p = self.labels[l.0 as usize];
        if p == UNBOUND { None } else { Some(p) }
    }
    #[inline]
    pub fn jmp(&mut self, l: Label) {
        self.branch(l, FixKind::Jmp, 0xeb, 0xe9, 0);
    }
    #[inline]
    pub fn jcc(&mut self, cc: Cond, l: Label) {
        self.branch(l, FixKind::Jcc, 0x70 | cc as u8, 0x0f, 0x80 | cc as u8);
    }
    #[inline]
    fn branch(&mut self, l: Label, kind: FixKind, short: u8, near0: u8, near1: u8) {
        let at = self.buf.len() as u32;
        let to = self.labels[l.0 as usize];
        let mut c = self.begin();
        let back = !self.knows_starts && to != UNBOUND && to >= self.last_align && at - to <= 126;
        unsafe {
            if back {
                c.byte(short);
                c.byte((to as i32 - at as i32 - 2) as u8);
            } else {
                c.byte(near0);
                c.byte_if(near1, kind == FixKind::Jcc);
                c.imm(0, 4);
            }
        }
        self.end(c);
        if kind == FixKind::Jcc && self.knows_starts {
            self.starts.pop();
        }
        self.fixes.push(Fix { at, label: l.0, kind: if back { FixKind::ShortBack } else { kind }, extra: 0, saved: 0 });
    }
    pub fn align(&mut self, log2: u8) {
        let at = self.buf.len();
        let pad = at.wrapping_neg() & ((1 << log2) - 1);
        self.nops(pad);
        self.gap = None;
        self.last_align = self.pos();
        self.align_log2 = self.align_log2.max(log2);
        self.fixes.push(Fix { at: at as u32, label: pad as u32, kind: FixKind::Align, extra: log2 as i8, saved: (1i32 << log2) as i8 - 1 });
    }

    pub fn gap(&mut self) {
        self.last_align = self.pos();
        self.gap = Some(self.fixes.len() as u32);
        self.fixes.push(Fix { at: self.pos(), label: 0, kind: FixKind::Align, extra: 0, saved: 0 });
    }
    pub fn before_apart(&mut self) {
        if self.gap.is_none() {
            self.gap();
        }
    }
    pub fn set_apart(&mut self, kinds: u8) {
        let gap = self.gap.take().expect("there is room before a jump that is told apart");
        let last = self.pos() - 1;
        let f = &mut self.fixes[gap as usize];
        f.extra = APART;
        f.saved = MOST_APART;
        let alone = &self.buf[f.at as usize..];
        let lengthens = matches!(alone, [0xff, form, ..] | [0x40..=0x4f, 0xff, form, ..] if form >> 3 & 7 == 4);
        self.apart.push(ApartJump { last, kinds, lengthens });
    }

    pub fn align_ahead(&mut self) {
        self.gap = None;
        self.last_align = self.pos();
        self.fixes.push(Fix { at: self.pos(), label: 0, kind: FixKind::Align, extra: AHEAD, saved: LINE as i8 - 1 });
    }
    pub fn align_loop(&mut self, log2: u8, end: Label) {
        self.align(log2);
        if log2 < LINE_LOG2 {
            let fix = self.fixes.len() - 1;
            self.fixes[fix].saved = LINE as i8 - 1;
            self.loops.push(LoopAlign { fix: fix as u32, end, log2 });
            self.knows_starts |= log2 != 0;
        }
    }
    pub fn const_data(&mut self, bytes: &[u8], align: u32) -> u32 {
        let recent = self.consts.len().saturating_sub(CONST_WINDOW);
        for &(off, len) in &self.consts[recent..] {
            if len as usize >= bytes.len() && off & (align - 1) == 0 && self.rodata[off as usize..][..bytes.len()] == *bytes {
                return off;
            }
        }
        self.rodata.resize(self.rodata.len().next_multiple_of(align as usize), 0);
        self.rodata_align = self.rodata_align.max(align);
        let off = self.rodata.len() as u32;
        self.rodata.extend_from_slice(bytes);
        self.consts.push((off, bytes.len() as u32));
        off
    }
    pub fn jump_table(&mut self, targets: impl IntoIterator<Item = Label>) -> u32 {
        self.rodata.resize(self.rodata.len().next_multiple_of(8), 0);
        self.rodata_align = self.rodata_align.max(8);
        let off = self.rodata.len() as u32;
        for l in targets {
            self.tables.push((self.rodata.len() as u32, l));
            self.rodata.extend_from_slice(&[0; 8]);
        }
        off
    }
    #[inline]
    pub fn height(&mut self, height: Height) {
        self.heights.push((self.pos(), height));
    }
    pub fn line(&mut self, span: Span) {
        let p = self.pos();
        match self.lines.last_mut() {
            Some(l) if l.1 == span => {}
            Some(l) if l.0 == p => l.1 = span,
            _ => self.lines.push((p, span)),
        }
    }

    #[inline(always)]
    fn vex(&mut self, o: Vop, l: L, reg: u8, v: u8, rm: Rm, imm: u8, imm_len: usize) {
        if let Some(spare) = self.before_avx {
            return self.sse(o, l, Reg(reg), Reg(v), rm, imm, imm_len, spare);
        }
        let high = |r: u8| r & 0x30 == 0x20;
        if o.needs_evex() || l == L::Z || high(reg) || high(v) || matches!(rm, Rm::R(r) if r.is_high()) || matches!(rm, Rm::M(m) if m.each) {
            return self.evex(o, l, reg, v, rm, imm, imm_len, Masking::NONE);
        }
        self.changed_flags |= compares_into_flags(o.0);
        let mut c = self.begin();
        let (x, b) = Self::rm_bits(rm);
        let map = o.0 >> 8 & 3;
        let w = (o.0 >> 12 & 1) as u8;
        let tail = (!v & 15) << 3 | (l as u8) << 2 | (o.0 >> 10 & 3) as u8;
        let r = (!reg >> 3 & 1) << 7;
        unsafe {
            if map == M0F && x | b | w == 0 {
                c.byte(0xc5);
                c.byte(r | tail);
            } else {
                c.byte(0xc4);
                c.byte(r | (x ^ 1) << 6 | (b ^ 1) << 5 | map as u8);
                c.byte(w << 7 | tail);
            }
            c.byte(o.0 as u8);
            self.modrm(&mut c, reg, rm, imm_len);
            c.byte_if(imm, imm_len != 0);
        }
        self.end(c);
    }
    #[cold]
    #[allow(clippy::too_many_arguments)]
    fn evex(&mut self, o: Vop, l: L, reg: u8, v: u8, rm: Rm, imm: u8, imm_len: usize, how: Masking) {
        let Some(o) = o.evex_form() else { panic!("{o:?} has no form with 64 bytes, registers above 15 or masks") };
        let fourth = |r: u8| (r & 0x30 == 0x20) as u8;
        let (mut x, b) = Self::rm_bits(rm);
        if let Rm::R(r) = rm {
            x = fourth(r.0);
        }
        let each = matches!(rm, Rm::M(m) if m.each);
        assert!(!each || o.lane_for_each().is_some(), "{o:?} gives no lane of memory to each");
        self.changed_flags |= compares_into_flags(o.0);
        let mut c = self.begin();
        unsafe {
            c.byte(0x62);
            c.byte((!reg >> 3 & 1) << 7 | (x ^ 1) << 6 | (b ^ 1) << 5 | (fourth(reg) ^ 1) << 4 | (o.0 >> 8 & 3) as u8);
            c.byte((o.0 >> 12 & 1) as u8 * 0x80 | (!v & 15) << 3 | 4 | (o.0 >> 10 & 3) as u8);
            c.byte((how.zero as u8) << 7 | (l as u8) << 5 | (each as u8) << 4 | (fourth(v) ^ 1) << 3 | how.k);
            c.byte(o.0 as u8);
            match rm {
                Rm::M(m) if m.base < 16 && m.link == Link::None => {
                    let n = if each { 4 << (o.0 >> 12 & 1) } else { o.memory_bytes(l) as i32 };
                    Self::modrm_compressed(&mut c, (reg & 7) << 3, m, n);
                }
                _ => self.modrm(&mut c, reg, rm, imm_len),
            }
            c.byte_if(imm, imm_len != 0);
        }
        self.end(c);
    }
    unsafe fn modrm_compressed(c: &mut Cursor, reg: u8, m: Mem, n: i32) {
        let b = m.base & 7;
        let short = m.disp % n == 0 && (-128..128).contains(&(m.disp / n));
        let (md, disp) = match m.disp {
            0 if b != 5 => (0u8, 0),
            d if short => (1, d / n),
            d => (2, d),
        };
        unsafe {
            if m.index == NO_REG && b != 4 {
                c.byte(md << 6 | reg | b);
            } else {
                c.byte(md << 6 | reg | 4);
                let i = if m.index == NO_REG { 4 } else { m.index & 7 };
                c.byte(m.scale_log2 << 6 | i << 3 | b);
            }
            c.imm(disp as i64, [0, 1, 4][md as usize]);
        }
    }
    pub fn v_masked(&mut self, o: Vop, l: L, dst: Rm, a: Option<Reg>, src: Rm, imm: Option<u8>, how: Masking) {
        let (reg, rm) = match (dst, src) {
            (Rm::M(_), Rm::R(s)) => (s, dst),
            (Rm::R(d), Rm::R(s)) if o.stores() => (s, Rm::R(d)),
            (Rm::R(d), _) => (d, src),
            (Rm::M(_), Rm::M(_)) => panic!("two memory operands"),
        };
        self.evex(o, l, reg.0, a.map_or(0, |a| a.0), rm, imm.unwrap_or(0), imm.is_some() as usize, how);
    }
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn sse(&mut self, o: Vop, l: L, reg: Reg, first: Reg, rm: Rm, imm: u8, imm_len: usize, spare: Reg) {
        use vop::*;
        assert!(l == L::X && !o.needs_evex() && !o.is_mask_op(), "{o:?} with {l:?} needs AVX");
        if o.0 & 0xfff >= VShift::Wrl.form(false).0 && o.0 & 0xfff <= VShift::Qrl.form(false).0 {
            let Rm::R(src) = rm else { unreachable!() };
            self.sse_copy(first, src);
            return self.sse_op(o, reg, Rm::R(first), imm, imm_len);
        }
        match o {
            VPBROADCASTD | VBROADCASTSS => {
                if let Rm::M(_) = rm {
                    self.sse_op(if o == VBROADCASTSS { VMOVSS } else { VMOVD }, reg, rm, 0, 0);
                }
                let from = if let Rm::R(r) = rm { r } else { reg };
                return self.sse_op(VPSHUFD, reg, Rm::R(from), 0, 1);
            }
            VPBROADCASTQ | VBROADCASTSD | VMOVDDUP => return self.sse_op(VMOVDDUP, reg, rm, 0, 0),
            VPBROADCASTW => {
                if let Rm::M(_) = rm {
                    self.sse_op(VPINSRW, reg, rm, 0, 1);
                }
                let from = if let Rm::R(r) = rm { r } else { reg };
                self.sse_op(VPSHUFLW, reg, Rm::R(from), 0, 1);
                return self.sse_op(VPUNPCKLQDQ, reg, Rm::R(reg), 0, 0);
            }
            VPBROADCASTB => {
                match rm {
                    Rm::M(_) => self.sse_op(VPINSRB, reg, rm, 0, 1),
                    Rm::R(r) => self.sse_copy(reg, r),
                }
                self.sse_op(VPXOR, spare, Rm::R(spare), 0, 0);
                return self.sse_op(VPSHUFB, reg, Rm::R(spare), 0, 0);
            }
            VPERMILPS | VPERMILPD => {
                let from = match rm {
                    Rm::M(_) => {
                        self.sse_op(VMOVUPS, reg, rm, 0, 0);
                        reg
                    }
                    Rm::R(r) => r,
                };
                let pair = |bit: u8| if imm >> bit & 1 != 0 { 0b1110 } else { 0b0100 };
                let lanes = if o == VPERMILPS { imm } else { pair(0) | pair(1) << 4 };
                return self.sse_op(VPSHUFD, reg, Rm::R(from), lanes, 1);
            }
            VPBLENDD => {
                let twice = (0..4).fold(0, |all, k| all | (imm >> k & 1) * 3 << (2 * k));
                return self.sse(VPBLENDW, l, reg, first, rm, twice, 1, spare);
            }
            VCMPPS | VCMPPD | VCMPSS | VCMPSD if imm >= 8 => {
                let turned = [(17, 1), (18, 2), (29, 2), (30, 1)].iter().find(|p| p.0 == imm).unwrap_or_else(|| panic!("{o:?} has no predicate {imm} before AVX")).1;
                if imm < 29 {
                    return self.sse(o, l, reg, first, rm, turned, 1, spare);
                }
                let Rm::R(second) = rm else {
                    let scalar = if o == VCMPSS { VMOVSS } else { VMOVSD };
                    self.sse_op(if matches!(o, VCMPSS | VCMPSD) { scalar } else { VMOVUPS }, spare, rm, 0, 0);
                    self.sse_op(o, spare, Rm::R(first), turned, 1);
                    return self.sse_copy(reg, spare);
                };
                return self.sse(o, l, reg, second, Rm::R(first), turned, 1, spare);
            }
            _ => {}
        }
        assert!(o.is_before_avx(), "{o:?} has no form before AVX");
        let rm = match rm {
            Rm::M(m) if o.wants_alignment() && !self.is_aligned(m) => {
                if first.is_vec() && first != reg && o.commutes() {
                    self.sse_op(VMOVUPS, reg, rm, 0, 0);
                    return self.sse_op(o, reg, Rm::R(first), imm, imm_len);
                }
                let through = if first.is_vec() || matches!(o, VPTEST) { spare } else { reg };
                self.sse_op(VMOVUPS, through, rm, 0, 0);
                Rm::R(through)
            }
            rm => rm,
        };
        if !first.is_vec() {
            return self.sse_op(o, reg, rm, imm, imm_len);
        }
        if rm == Rm::R(first) && matches!(o, VSQRTSS | VSQRTSD | VCVTSS2SD | VCVTSD2SS | VROUNDSS | VROUNDSD) {
            if first != reg {
                self.sse_op(VXORPS, reg, Rm::R(reg), 0, 0);
            }
            return self.sse_op(o, reg, rm, imm, imm_len);
        }
        if rm == Rm::R(reg) && first != reg {
            if o.commutes() {
                return self.sse_op(o, reg, Rm::R(first), imm, imm_len);
            }
            self.sse_copy(spare, reg);
            self.sse_copy(reg, first);
            return self.sse_op(o, reg, Rm::R(spare), imm, imm_len);
        }
        self.sse_copy(reg, first);
        self.sse_op(o, reg, rm, imm, imm_len);
    }
    pub fn is_aligned(&self, m: Mem) -> bool {
        m.link == Link::Rodata && m.base == RIP && self.rodata_align >= 16 && (m.target as i32 + m.disp) % 16 == 0
    }
    fn sse_copy(&mut self, dst: Reg, src: Reg) {
        if dst != src {
            self.sse_op(vop::VMOVAPS, dst, Rm::R(src), 0, 0);
        }
    }
    fn sse_op(&mut self, o: Vop, reg: Reg, rm: Rm, imm: u8, imm_len: usize) {
        let sz = if o.0 >> 12 & 1 != 0 { Sz::Q } else { Sz::D };
        self.legacy(o.0 & 0xfff, sz, ByteRegs::None, reg.0, rm, imm as i64, imm_len);
    }
    pub fn blend_by_first(&mut self, o: Vop, dst: Reg, other: impl Into<Rm>) {
        self.sse_op(Vop::before_avx(o), dst, other.into(), 0, 0);
    }
    #[inline]
    pub fn v2(&mut self, o: Vop, l: L, dst: Reg, src: impl Into<Rm>) {
        self.vex(o, l, dst.0, 0, src.into(), 0, 0);
    }
    #[inline]
    pub fn v2i(&mut self, o: Vop, l: L, dst: Reg, src: impl Into<Rm>, imm: u8) {
        self.vex(o, l, dst.0, 0, src.into(), imm, 1);
    }
    #[inline]
    pub fn v_st(&mut self, o: Vop, l: L, dst: impl Into<Rm>, src: Reg) {
        self.vex(o, l, src.0, 0, dst.into(), 0, 0);
    }
    #[inline]
    pub fn v_st_imm(&mut self, o: Vop, l: L, dst: impl Into<Rm>, src: Reg, imm: u8) {
        self.vex(o, l, src.0, 0, dst.into(), imm, 1);
    }
    #[inline]
    pub fn v3(&mut self, o: Vop, l: L, dst: Reg, a: Reg, b: impl Into<Rm>) {
        self.vex(o, l, dst.0, a.0, b.into(), 0, 0);
    }
    #[inline]
    pub fn v3i(&mut self, o: Vop, l: L, dst: Reg, a: Reg, b: impl Into<Rm>, imm: u8) {
        self.vex(o, l, dst.0, a.0, b.into(), imm, 1);
    }
    #[inline]
    pub fn v4(&mut self, o: Vop, l: L, dst: Reg, a: Reg, b: impl Into<Rm>, mask: Reg) {
        assert!(self.before_avx.is_none(), "{o:?} takes its mask from the first register before AVX");
        self.vex(o, l, dst.0, a.0, b.into(), mask.0 << 4, 1);
    }
    #[inline]
    pub fn v_mask_st(&mut self, o: Vop, l: L, dst: Mem, mask: Reg, src: Reg) {
        self.vex(o, l, src.0, mask.0, Rm::M(dst), 0, 0);
    }
    #[inline]
    pub fn v_gather(&mut self, o: Vop, l: L, dst: Reg, m: Mem, mask: Reg) {
        debug_assert!(m.index != NO_REG);
        self.vex(o, l, dst.0, mask.0, Rm::M(m), 0, 0);
    }
    #[inline]
    pub fn v_shift(&mut self, s: VShift, l: L, dst: Reg, src: Reg, imm: u8) {
        let wide = l == L::Z || dst.is_high() || src.is_high();
        self.vex(s.form(wide), l, s as u8 >> 4 & 7, dst.0, Rm::R(src), imm, 1);
    }
    pub fn v_shift_masked(&mut self, s: VShift, l: L, dst: Reg, src: Reg, imm: u8, how: Masking) {
        self.evex(s.form(true), l, s as u8 >> 4 & 7, dst.0, Rm::R(src), imm, 1, how);
    }
    pub fn vzeroupper(&mut self) {
        if self.before_avx.is_some() {
            return;
        }
        self.leaving_flags(&[0xc5, 0xf8, 0x77]);
    }
    pub fn vzeroall(&mut self) {
        self.leaving_flags(&[0xc5, 0xfc, 0x77]);
    }
    #[inline]
    pub fn vmov(&mut self, l: L, dst: Reg, src: Reg) {
        if src.0 & 8 != 0 && dst.0 & 8 == 0 && !src.is_high() {
            self.v_st(vop::VMOVAPS_ST, l, dst, src);
        } else {
            self.v2(vop::VMOVAPS, l, dst, src);
        }
    }

    #[inline]
    pub fn bmi3(&mut self, o: Vop, sz: Sz, dst: Reg, a: Reg, b: impl Into<Rm>) {
        self.vex(o.wide_if(sz == Sz::Q), L::X, dst.0, a.0, b.into(), 0, 0);
    }
    #[inline]
    pub fn bmi_shift(&mut self, o: Vop, sz: Sz, dst: Reg, src: impl Into<Rm>, count: Reg) {
        self.vex(o.wide_if(sz == Sz::Q), L::X, dst.0, count.0, src.into(), 0, 0);
    }
    #[inline]
    pub fn rorx(&mut self, sz: Sz, dst: Reg, src: impl Into<Rm>, imm: u8) {
        self.vex(vop::RORX.wide_if(sz == Sz::Q), L::X, dst.0, 0, src.into(), imm, 1);
    }
    #[inline]
    pub fn bls(&mut self, o: Bls, sz: Sz, dst: Reg, src: impl Into<Rm>) {
        self.vex(vop::BLS.wide_if(sz == Sz::Q), L::X, o as u8, dst.0, src.into(), 0, 0);
    }

    pub fn clear(&mut self) {
        self.buf.clear();
        self.rodata.clear();
        self.rodata_align = 0;
        self.relocs.clear();
        self.traps.clear();
        self.lines.clear();
        self.labels.clear();
        self.fixes.clear();
        self.label_relocs.clear();
        self.tables.clear();
        self.consts.clear();
        self.prologue = None;
        self.unframed.clear();
        self.align_log2 = 0;
        self.last_align = 0;
        self.loops.clear();
        self.starts.clear();
        self.heights.clear();
        self.knows_starts = false;
        self.after_prefix = 0;
        self.fixed = 0;
        self.moved = 0;
        self.ends.clear();
        self.jumps.clear();
        self.gap = None;
        self.apart.clear();
        self.shared.clear();
        self.changed_flags = false;
        self.called = 0;
    }

    pub fn share_end(&mut self, own: Label, alone: bool, _: Label) -> bool {
        let (start, end) = (self.labels[own.0 as usize], self.pos());
        let plain = self.plain_from(end).max(self.called);
        let inside = self.ends.last().filter(|l| self.labels[l.0 as usize] == end).is_some() as usize;
        if start == end {
            return false;
        }
        let own_bytes = &self.buf[start as usize..end as usize];
        let same = |e: &&(u32, u32)| self.buf[e.0 as usize..e.1 as usize].ends_with(own_bytes) && self.starts.binary_search(&(e.1 - (end - start))).is_ok();
        let found = if plain <= start && (alone || end - start > JUMP) { self.shared.iter().find(same) } else { None };
        let Some(&(_, to)) = found else {
            self.shared.push((plain, end));
            return false;
        };
        let to = to - (end - start);
        if alone {
            self.unalign(start);
        }
        self.ends.truncate(self.ends.len() - inside);
        self.buf.truncate(start as usize);
        self.starts.truncate(self.starts.partition_point(|s| *s < start));
        self.lines.truncate(self.lines.partition_point(|l| l.0 < start));
        if alone {
            self.labels[own.0 as usize] = to;
        } else {
            let shared = self.label();
            self.labels[shared.0 as usize] = to;
            self.jmp(shared);
        }
        let now = self.pos();
        cut_heights(&mut self.heights, start, now);
        let labels = &mut self.labels;
        self.unframed.iter().rev().take(2).for_each(|l| labels[l.0 as usize] = labels[l.0 as usize].min(now));
        self.last_align = start;
        false
    }
    pub fn wall(&mut self) {
        self.called = self.pos();
        let l = self.label();
        self.bind(l);
    }
    pub fn ends_here(&mut self) {
        let l = self.label();
        self.bind(l);
        self.ends.push(l);
    }
    fn endings(&self) -> Option<Box<Endings>> {
        if self.ends.is_empty() || !self.apart.is_empty() {
            return None;
        }
        let own = |r: &&Reloc| matches!(r.target, RelocTarget::Rodata(_) | RelocTarget::Code(_));
        let inside = self.jumps.iter().map(|j| j.field).chain(self.relocs.iter().filter(own).map(|r| r.offset)).chain(self.traps.iter().map(|t| t.0));
        let mut walls: Vec<u32> = self.labels.iter().copied().filter(|l| *l != UNBOUND).chain(inside.map(|at| at + 1)).collect();
        walls.sort_unstable();
        let steps = |at: u32| {
            let wall = walls[..walls.partition_point(|w| *w < at)].last().copied().unwrap_or(0).max(at.saturating_sub(LONGEST_ENDING));
            let starts = &self.starts[self.starts.partition_point(|s| *s < wall)..self.starts.partition_point(|s| *s < at)];
            starts.iter().rev().scan(at, |end, start| Some((std::mem::replace(end, *start) - start) as u8)).collect()
        };
        let ends = self.ends.iter().map(|l| self.labels[l.0 as usize]).map(|at| End { at, steps: steps(at) }).collect();
        let mut jumps = self.jumps.clone();
        jumps.sort_unstable_by_key(|j| (j.target, j.field));
        Some(Box::new(Endings { jumps, ends }))
    }

    fn plain_from(&self, end: u32) -> u32 {
        let last = |n: usize, at: &dyn Fn(usize) -> u32| if n == 0 { 0 } else { at(n - 1) + 1 };
        let fix = last(self.fixes.partition_point(|f| f.at < end), &|k| self.fixes[k].at);
        let reloc = last(self.relocs.partition_point(|r| r.offset < end), &|k| self.relocs[k].offset);
        let trap = last(self.traps.partition_point(|t| t.0 < end), &|k| self.traps[k].0);
        fix.max(reloc).max(trap)
    }
    fn alike(&self, a: (u32, u32), b: (u32, u32)) -> u32 {
        let most = (a.1 - a.0).min(b.1 - b.0) as usize;
        let ending = |x: u32| self.buf[..x as usize].iter().rev().take(most);
        let same = ending(a.1).zip(ending(b.1)).take_while(|(x, y)| x == y).count() as u32;
        let starts = |end: u32| &self.starts[self.starts.partition_point(|s| *s < end - same)..self.starts.partition_point(|s| *s < end)];
        let (x, y) = (starts(a.1), starts(b.1));
        x.iter().find(|s| y.binary_search(&(*s + b.1 - a.1)).is_ok()).map_or(0, |s| a.1 - s)
    }
    fn places_that_stay(&self) -> FxHashSet<u32> {
        let read = self.label_relocs.iter().filter_map(|r| if let RelocTarget::Code(l) = self.relocs[*r as usize].target { Some(l) } else { None });
        self.fixes.iter().filter(|f| f.kind == FixKind::ShortBack).map(|f| f.label).chain(read).collect()
    }
    fn unalign(&mut self, at: u32) {
        let Some(from) = self.fixes.partition_point(|f| f.at < at).checked_sub(1) else { return };
        let own = |f: &Fix| f.kind == FixKind::Align && f.extra >= 0 && f.at + f.label == at;
        let Some(k) = self.fixes[from..].iter().take_while(|f| f.at <= at).position(own) else { return };
        self.fixes[from + k].kind = FixKind::Cut;
        self.loops.retain(|x| x.fix != (from + k) as u32);
    }
    fn jump_at(&self, at: u32) -> usize {
        let first = self.fixes.partition_point(|f| f.at < at);
        first + self.fixes[first..].iter().take_while(|f| f.at == at && matches!(f.kind, FixKind::Align | FixKind::Cut) && f.label == 0).count()
    }
    fn past_cuts(&self, mut at: u32, mut k: usize) -> (u32, usize) {
        while let Some(f) = self.fixes.get(k).filter(|f| f.kind == FixKind::Cut && f.at == at) {
            at += f.label;
            k += 1;
        }
        (at, k)
    }
    fn skip_empty(&mut self, tails: &[Tail], gone: &mut Vec<(u32, u32)>) {
        let stays = self.places_that_stay();
        let mut moved: FxHashMap<u32, u32> = FxHashMap::default();
        let last = |moved: &FxHashMap<u32, u32>, mut l: u32| {
            while let Some(to) = moved.get(&l) {
                l = *to;
            }
            l
        };
        for t in tails.iter().filter(|t| t.jumps) {
            let Some(l) = t.alone.filter(|l| self.labels[l.0 as usize] == t.end && !stays.contains(&l.0)) else { continue };
            let jump = self.jump_at(t.end);
            let to = last(&moved, self.fixes[jump].label);
            if self.fixes[jump].kind != FixKind::Jmp || to == l.0 {
                continue;
            }
            moved.insert(l.0, to);
            self.unalign(t.end);
            self.fixes[jump] = Fix { at: t.end, label: JUMP, kind: FixKind::Cut, extra: 0, saved: 0 };
            gone.push((t.end, JUMP));
        }
        if moved.is_empty() {
            return;
        }
        for f in self.fixes.iter_mut().filter(|f| matches!(f.kind, FixKind::Jmp | FixKind::Jcc | FixKind::Rel32)) {
            f.label = last(&moved, f.label);
        }
        self.tables.iter_mut().for_each(|x| x.1 = Label(last(&moved, x.1.0)));
    }
    pub fn join_tails(&mut self, tails: &mut [Tail]) {
        tails.sort_by_key(|t| (t.target, t.jumps, t.end));
        let mut labels: Vec<u32> = self.labels.iter().copied().filter(|l| *l != UNBOUND).collect();
        labels.sort_unstable();
        let mut cuts: Vec<(u32, u32)> = vec![];
        let mut gone: Vec<(u32, u32)> = vec![];
        self.skip_empty(tails, &mut gone);
        let stays = self.places_that_stay();
        for same in tails.chunk_by(|a, b| a.target == b.target).filter(|s| s.len() > 1) {
            let mut kept: Vec<(u32, u32, bool)> = vec![];
            for t in same {
                let plain = self.plain_from(t.end);
                if plain >= t.end {
                    continue;
                }
                let jump = self.jump_at(t.end);
                if t.jumps && self.fixes[jump].kind == FixKind::Cut {
                    continue;
                }
                let may_go = t.jumps && self.fixes[jump].kind == FixKind::Jmp;
                let entered = labels.partition_point(|l| *l <= t.end).checked_sub(1).map_or(0, |k| labels[k]);
                let own = (plain.max(entered), t.end);
                let best = kept.iter().filter(|k| may_go && (!k.2 || t.rare)).map(|k| (self.alike(own, (k.0, k.1)), k.1)).max_by_key(|k| (k.0, std::cmp::Reverse(k.1)));
                match best {
                    Some((n, end)) if n > 0 => {
                        cuts.push((t.end - n, n));
                        if let Some(l) = t.alone.filter(|l| self.labels[l.0 as usize] == t.end - n && !stays.contains(&l.0)) {
                            self.unalign(t.end - n);
                            self.labels[l.0 as usize] = end - n;
                            self.fixes[jump] = Fix { at: t.end, label: JUMP, kind: FixKind::Cut, extra: 0, saved: 0 };
                            gone.push((t.end - n, n + JUMP));
                            continue;
                        }
                        gone.push((t.end - n, n));
                        let to = self.label();
                        self.labels[to.0 as usize] = end - n;
                        self.fixes[jump].label = to.0;
                    }
                    _ if kept.len() < MOST_KEPT => kept.push((plain, t.end, t.jumps)),
                    _ => {}
                }
            }
        }
        if gone.is_empty() {
            return;
        }
        cuts.sort_unstable();
        gone.sort_unstable();
        let within = |p: u32| gone.partition_point(|c| c.0 <= p).checked_sub(1).map(|k| gone[k]).filter(|c| p < c.0 + c.1);
        self.starts.retain(|s| within(*s).is_none());
        for h in &mut self.heights {
            if let Some((at, n)) = within(h.0) {
                h.0 = at + n;
            }
        }
        for l in &mut self.lines {
            if let Some((at, n)) = within(l.0).filter(|c| c.0 != l.0) {
                l.0 = at + n;
            }
        }
        self.lines.dedup_by(|next, l| next.0 == l.0 && { *l = *next; true });
        let mut k = 0;
        for x in &mut self.loops {
            while k < cuts.len() && cuts[k].0 < self.fixes[x.fix as usize].at {
                k += 1;
            }
            x.fix += k as u32;
        }
        self.fixes.extend(cuts.iter().map(|&(at, n)| Fix { at, label: n, kind: FixKind::Cut, extra: 0, saved: 0 }));
        self.fixes.sort_by_key(|f| f.at);
    }
    pub fn go_straight(&mut self, far: bool) {
        let from = |x: &Self, l: u32| {
            let p = x.labels[l as usize];
            let (at, k) = x.past_cuts(p, x.fixes.partition_point(|f| f.at < p));
            x.fixes.get(k).filter(|f| f.kind == FixKind::Jmp && f.at == at).map(|f| f.label)
        };
        for k in 0..self.fixes.len() {
            if !matches!(self.fixes[k].kind, FixKind::Jmp | FixKind::Jcc) {
                continue;
            }
            for _ in 0..4 {
                match from(self, self.fixes[k].label) {
                    Some(to) if to != self.fixes[k].label && (far || self.labels[to as usize].abs_diff(self.fixes[k].at) < NEAR) => self.fixes[k].label = to,
                    _ => break,
                }
            }
        }
    }
    fn turn(&mut self) {
        let over = |x: &Self, k: usize| {
            let f = x.fixes[k];
            let (at, jump) = x.past_cuts(f.at + 6, k + 1);
            let is_over = f.kind == FixKind::Jcc && x.fixes.get(jump).is_some_and(|b| b.kind == FixKind::Jmp && b.at == at) && x.labels[f.label as usize] >= at + JUMP;
            (is_over && x.past_cuts(x.labels[f.label as usize], x.fixes.partition_point(|b| b.at < x.labels[f.label as usize])).0 == x.past_cuts(at + JUMP, jump + 1).0).then_some((k, jump))
        };
        let all: Vec<(usize, usize)> = (0..self.fixes.len()).filter_map(|k| over(self, k)).collect();
        if all.is_empty() {
            return;
        }
        let read = self.label_relocs.iter().filter_map(|r| if let RelocTarget::Code(l) = self.relocs[*r as usize].target { Some(l) } else { None });
        let branches = self.fixes.iter().filter(|f| !matches!(f.kind, FixKind::Align | FixKind::Cut)).map(|f| f.label);
        let entered: FxHashSet<u32> = branches.chain(self.tables.iter().map(|x| x.1.0)).chain(read).map(|l| self.labels[l as usize]).collect();
        for (k, j) in all {
            let jump = self.fixes[j];
            if self.fixes[k + 1..=j].iter().any(|f| entered.contains(&f.at)) {
                continue;
            }
            self.buf[self.fixes[k].at as usize + 1] ^= 1;
            self.fixes[k].label = jump.label;
            self.fixes[j] = Fix { at: jump.at, label: JUMP, kind: FixKind::Cut, extra: 0, saved: 0 };
        }
    }
    pub fn finish(&mut self, relax: bool) -> Code {
        let bytes = if relax { self.turn(); self.relaxed() } else { self.patched(0) };
        self.package(bytes)
    }
    pub fn finish_from(&mut self, skip: u32) -> Code {
        let bytes = self.patched(skip as usize);
        if !(self.label_relocs.is_empty() && self.tables.is_empty()) {
            self.labels.iter_mut().filter(|l| **l != UNBOUND).for_each(|l| *l -= skip.min(*l));
        }
        self.relocs.iter_mut().for_each(|r| r.offset -= skip);
        self.traps.iter_mut().for_each(|t| t.0 -= skip);
        self.lines.iter_mut().for_each(|t| t.0 -= skip.min(t.0));
        self.heights.sort_by_key(|h| h.0);
        self.heights.iter_mut().for_each(|h| h.0 -= skip.min(h.0));
        self.package(bytes)
    }
    fn package(&mut self, bytes: Vec<u8>) -> Code {
        let code_target = |l: Label, labels: &[u32]| {
            let p = labels[l.0 as usize];
            assert!(p != UNBOUND, "label {} was never bound", l.0);
            RelocTarget::Code(p)
        };
        for &i in &self.label_relocs {
            let r = &mut self.relocs[i as usize];
            let RelocTarget::Code(l) = r.target else { unreachable!() };
            r.target = code_target(Label(l), &self.labels);
        }
        let rodata_relocs = self.tables.iter().map(|&(offset, l)| Reloc { offset, kind: RelocKind::Abs64, target: code_target(l, &self.labels), addend: 0 }).collect();
        let end = bytes.len() as u32;
        let at = |l: &Label| self.labels[l.0 as usize];
        let prologue = self.prologue.as_ref().map_or(0, at);
        let unframed = self.unframed.chunks(2).map(|p| (at(&p[0]), p.get(1).map_or(end, at))).filter(|r| r.0 < r.1).collect();
        let mut heights = Vec::with_capacity(self.heights.len());
        self.heights.iter().for_each(|h| put_height(&mut heights, h.0, h.1));
        heights.pop_if(|h| h.0 >= end);
        let code = Code {
            prologue,
            unframed,
            heights,
            bytes,
            rodata: self.rodata.as_slice().into(),
            rodata_align: self.rodata_align.max(1),
            rodata_relocs,
            align_log2: self.align_log2,
            relocs: self.relocs.as_slice().into(),
            traps: self.traps.as_slice().into(),
            lines: self.lines.as_slice().into(),
            endings: self.endings(),
            ..Default::default()
        };
        self.clear();
        code
    }

    fn patched(&mut self, skip: usize) -> Vec<u8> {
        for f in &self.fixes {
            let field = match f.kind {
                FixKind::Jmp => f.at + 1,
                FixKind::Jcc => f.at + 2,
                FixKind::Rel32 => f.at,
                FixKind::ShortBack | FixKind::Align | FixKind::Cut => continue,
            };
            let to = self.labels[f.label as usize];
            assert!(to != UNBOUND, "label {} was never bound", f.label);
            let addend = if f.kind == FixKind::Rel32 { f.extra as i32 } else { -4 };
            let v = to as i32 - field as i32 + addend;
            self.buf[field as usize..field as usize + 4].copy_from_slice(&v.to_le_bytes());
        }
        self.buf[skip..].into()
    }

    fn relaxed(&mut self) -> Vec<u8> {
        let Asm { buf, fixes, labels, slack, loops, starts, align_log2, apart, .. } = self;
        let n = fixes.len();
        let first_at = |fixes: &[Fix], p: u32| fixes.partition_point(|f| f.at < p || f.at == p && f.kind == FixKind::Align && f.label == 0);
        let mut ahead: FxHashMap<u32, u32> = FxHashMap::default();
        for x in loops.iter() {
            let f = &mut fixes[x.fix as usize];
            if x.log2 == 0 {
                f.saved = labels[x.end.0 as usize].saturating_sub(f.at).clamp(1, BRIEF as u32) as i8 - 1;
            }
            let saved = f.saved;
            if let Some(k) = fixes[..x.fix as usize].iter().rposition(|f| f.kind == FixKind::Align).filter(|k| fixes[*k].extra == AHEAD) {
                fixes[k].saved = saved;
                ahead.insert(k as u32, x.fix);
            }
        }
        slack.clear();
        slack.resize(n + 1, 0);
        for _ in 0..4 {
            let mut sum = 0;
            for (i, f) in fixes.iter().enumerate() {
                slack[i] = sum;
                sum += if f.kind == FixKind::Align { f.label as i32 - f.saved as i32 } else { f.less() as i32 };
            }
            slack[n] = sum;
            let mut changed = false;
            for i in 0..n {
                let f = fixes[i];
                let (near, save) = match f.kind {
                    FixKind::Jmp => (5, 3),
                    FixKind::Jcc => (6, 4),
                    _ => continue,
                };
                if f.saved != 0 {
                    continue;
                }
                let to = labels[f.label as usize];
                assert!(to != UNBOUND, "label {} was never bound", f.label);
                let end = f.at + near;
                let j = first_at(fixes, to);
                let (fits, is_next) = if to >= end {
                    let between = (to - end) as i32 - (slack[j] - slack[i + 1]);
                    (between <= 127, between == 0)
                } else {
                    ((end - to) as i32 - (slack[i] - slack[j]) - save <= 128, false)
                };
                if fits {
                    fixes[i].saved = if is_next { near as i8 } else { save as i8 };
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut tight: FxHashMap<u32, Placement> = FxHashMap::default();
        for x in loops.iter() {
            let f = fixes[x.fix as usize];
            let end = labels[x.end.0 as usize];
            assert!(end != UNBOUND, "label {} was never bound", x.end.0);
            let within = fixes[x.fix as usize + 1..].iter().take_while(|f| f.at < end);
            let size = match end.checked_sub(f.at + f.label) {
                Some(size) if within.clone().all(|f| f.kind != FixKind::Align || f.saved == 0) => size as usize - within.map(Fix::less).sum::<usize>(),
                _ => usize::MAX,
            };
            let mut p = Placement { log2: x.log2, size, waits: [0; PLACES] };
            if x.log2 == 0 {
                if size <= BRIEF {
                    *align_log2 = (size.next_power_of_two().trailing_zeros() as u8).max(*align_log2);
                }
            } else {
                let first = f.at + f.label;
                if size < MAX_LINES * LINE {
                    let own = &starts[starts.partition_point(|s| *s < first)..starts.partition_point(|s| *s < end)];
                    let mut shorter = fixes[x.fix as usize + 1..].iter().take_while(|f| f.at < end).peekable();
                    let mut less = 0;
                    let own: Vec<usize> = own
                        .iter()
                        .map(|s| {
                            while let Some(f) = shorter.next_if(|f| f.at < *s) {
                                less += f.less();
                            }
                            (s - first) as usize - less
                        })
                        .collect();
                    p.waits = std::array::from_fn(|k| waits(own.iter().copied(), size, k * LINE / PLACES));
                }
                let costs = (0..LINE).step_by(1 << x.log2).map(|start| p.cost(start));
                if costs.clone().min() != costs.max() {
                    *align_log2 = LINE_LOG2.max(*align_log2);
                }
            }
            tight.insert(x.fix, p);
        }
        let ahead: FxHashMap<u32, (Placement, usize)> = ahead
            .into_iter()
            .map(|(k, to)| {
                let between = &fixes[k as usize + 1..to as usize];
                let size = (fixes[to as usize].at - fixes[k as usize].at) as usize - between.iter().map(Fix::less).sum::<usize>();
                (k, (tight[&to], size))
            })
            .collect();
        let line = 1 << (*align_log2).clamp(4, LINE_LOG2);
        let padding = |at: usize, log2: u8, small: Option<Placement>| {
            let pad = at.wrapping_neg() & ((1 << log2) - 1);
            match small {
                Some(Placement { log2: 0, size, .. }) => Some(line - at % line).filter(|left| *left < size && size <= BRIEF).unwrap_or(0),
                Some(p) => (pad..pad + LINE).step_by(1 << log2).min_by_key(|k| p.cost(at + k)).unwrap(),
                None => pad,
            }
        };
        let mut out: Vec<u8> = Vec::with_capacity(buf.len());
        let mut src = 0;
        let shift = slack;
        let mut apart = apart.iter();
        let mut before = None;
        for i in 0..n {
            let f = fixes[i];
            let at = f.at as usize;
            out.extend_from_slice(&buf[src..at]);
            shift[i] = at as i32 - out.len() as i32;
            src = at;
            match f.kind {
                FixKind::Jmp | FixKind::Jcc => {
                    let near = if f.kind == FixKind::Jmp { 5 } else { 6 };
                    if f.saved == 0 {
                        out.extend_from_slice(&buf[at..at + near]);
                    } else if f.saved as usize != near {
                        out.extend_from_slice(&[if f.kind == FixKind::Jmp { 0xeb } else { buf[at + 1] - 0x10 }, 0]);
                    }
                    src = at + near;
                }
                FixKind::Align => {
                    if f.extra == APART {
                        let jump = apart.next().expect("every gap that is used has its jump");
                        let less: usize = fixes[i + 1..].iter().take_while(|x| x.at < jump.last).map(Fix::less).sum();
                        let size = (jump.last - f.at) as usize - less + 1;
                        let own = (out.len() + size - 1) >> 2 & 3;
                        let may = |kind: usize| jump.kinds >> kind & 1 != 0;
                        let more = (0..4).find(|k| may((own + k) % 4) && before != Some((own + k) % 4)).or_else(|| (0..4).find(|k| may((own + k) % 4))).unwrap_or(0);
                        before = Some((own + more) % 4);
                        let pad = more * 4;
                        let within = if jump.lengthens { pad.min(LONGEST as usize - size) } else { 0 };
                        push_nops(&mut out, pad - within);
                        out.extend(std::iter::repeat_n(DS, within));
                        src = at;
                        continue;
                    }
                    let pad = if f.extra == AHEAD {
                        ahead.get(&(i as u32)).map_or(0, |(p, between)| padding(out.len() + between, p.log2, Some(*p)))
                    } else {
                        padding(out.len(), tight.get(&(i as u32)).map_or(f.extra as u8, |x| x.log2), tight.get(&(i as u32)).copied())
                    };
                    push_nops(&mut out, pad);
                    src = at + f.label as usize;
                }
                FixKind::Cut => src = at + f.label as usize,
                FixKind::ShortBack => {
                    out.extend_from_slice(&buf[at..at + 2]);
                    src = at + 2;
                }
                FixKind::Rel32 => {}
            }
        }
        out.extend_from_slice(&buf[src..]);
        shift[n] = buf.len() as i32 - out.len() as i32;

        let moved = |p: u32| (p as i32 - shift[first_at(fixes, p)]) as u32;
        for l in labels.iter_mut().filter(|l| **l != UNBOUND) {
            *l = moved(*l);
        }
        for r in &mut self.relocs {
            r.offset = moved(r.offset);
        }
        for t in &mut self.traps {
            t.0 = moved(t.0);
        }
        for t in &mut self.lines {
            t.0 = moved(t.0);
        }
        for h in &mut self.heights {
            h.0 = moved(h.0);
        }
        if !self.ends.is_empty() {
            starts.iter_mut().for_each(|s| *s = moved(*s));
        }
        for (i, f) in fixes.iter().enumerate() {
            if matches!(f.kind, FixKind::Align | FixKind::Cut) {
                continue;
            }
            let at = (f.at as i32 - shift[i]) as usize;
            let to = labels[f.label as usize] as i32;
            let (field, wide, addend) = match f.kind {
                FixKind::Rel32 => (at, true, f.extra as i32),
                FixKind::ShortBack => (at + 1, false, -1),
                FixKind::Jmp if f.saved == 0 => (at + 1, true, -4),
                FixKind::Jcc if f.saved == 0 => (at + 2, true, -4),
                FixKind::Jmp if f.saved == 5 => continue,
                FixKind::Jcc if f.saved == 6 => continue,
                _ => (at + 1, false, -1),
            };
            let v = to - field as i32 + addend;
            if !self.ends.is_empty() {
                self.jumps.push(Jump { field: field as u32, target: to as u32, is_wide: wide });
            }
            if wide {
                out[field..field + 4].copy_from_slice(&v.to_le_bytes());
            } else {
                assert!(v == v as i8 as i32, "short branch out of range");
                out[field] = v as u8;
            }
        }
        out
    }
}
