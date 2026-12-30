use crate::Features;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Arch {
    #[default]
    X64,
    A64,
    Wasm32,
    Rv64,
}
impl Arch {
    pub const fn is_narrow(self) -> bool {
        matches!(self, Arch::Wasm32)
    }
    pub const fn has_fixed_words(self) -> bool {
        matches!(self, Arch::A64 | Arch::Rv64)
    }
}

macro_rules! kinds {
    ($($name:ident),* $(,)?) => {
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        #[repr(u8)]
        pub enum Kind { $($name),* }
        impl Kind {
            pub const ALL: &'static [Kind] = &[$(Kind::$name),*];
            pub const NAMES: &'static [&'static str] = &[$(stringify!($name)),*];
        }
    };
}
kinds! {
    Alu, AluImm, MovImm, Move, Extend, SignExtend, Adc, Lea, Lea2, LeaS, LeaS2, Shift, ShiftCl, ShiftX, Rotate, Mul, MulImm, MulWide, Mulx, Div32,
    Div64, IDiv32, IDiv64, Popcnt, Lzcnt, Tzcnt, Bls, Andn, Bzhi, Pdep, Bswap, Setcc, Cmov, CmovA, Bt, Xchg, Load, Store, Jcc, Jmp, VMove, VLoad,
    VStore, VLogic, FLogic, VAdd, VAddSat, VMinMax, VAbs, VCmpEq, VCmpGt64, VMul16, VMul32, VMul64, VMulWide, VMadd, VSad, VShiftImm, VShiftVar,
    VShiftVar16, VRotate, VRotateVar, VByteShift, VShuffle, VShufB, VUnpack, VPack, VAlign, VPermQ, VPermD, VPermB, VPermT2D, VPerm2x128, VInsert128,
    VExtract128, VBroadcast, VBroadcastB, VBroadcastGpr, VBlendImm, VBlendVar, VBlendMask, VExtend, VTrunc, VMoveMask, VToGpr, GprToV, VExtractLane,
    VInsertLane, VPopcnt, VPopcntB, VLzcnt, VTernary, VDot, FAdd, FMul, Fma, FMinMax, FCmp, FComi, FDiv32, FDiv64, FDivS32, FDivS64, FSqrt32, FSqrt64,
    FSqrtS64, FRound, FConvert, FConvertWiden, FConvertNarrow, IntToFloat, FloatToInt, VCmpMask, FCmpMask, VTestMask, MaskToV, VToMask, KLogic,
    KLogic64, KShift, KUnpack, KToGpr, GprToK, KTest, Gather,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Width {
    B16,
    B32,
    B64,
}
impl Width {
    pub fn bytes(self) -> u32 {
        16 << self as u32
    }
    pub fn of_bytes(n: u32) -> Width {
        match n {
            0..=16 => Width::B16,
            17..=32 => Width::B32,
            _ => Width::B64,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Use {
    pub ports: u32,
    pub times: u8,
    pub busy: u8,
}

pub const MAX_USES: usize = 6;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Cost {
    pub latency: u8,
    pub slots: u8,
    pub(crate) uses: [Use; MAX_USES],
    pub(crate) count: u8,
}
impl Cost {
    pub fn delayed(mut self, latency: u8) -> Cost {
        self.latency = latency;
        self
    }
    pub fn uses(&self) -> &[Use] {
        &self.uses[..self.count as usize]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum FlagSetter {
    Cmp,
    Test,
    Add,
    Sub,
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct ReadsResult {
    pub popcnt: bool,
    pub lzcnt: bool,
    pub tzcnt: bool,
    pub lowest_bit: bool,
    pub ones: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Cpu {
    pub name: &'static str,
    pub arch: Arch,
    pub features: Features,
    pub dispatch: u32,
    pub retire: u32,
    pub window: u32,
    pub scheduler: [u32; 2],
    pub op_cache: u32,
    pub fetch: u32,
    pub decode: u32,
    pub mispredict: u32,
    pub load_gpr: u32,
    pub load_vector: [u32; 3],
    pub store_forward: [u32; 2],
    pub l1_kib: u32,
    pub l2_kib: u32,
    pub(crate) vector: u32,
    pub rmw_slots: u32,
    pub align_loop: u32,
    pub loop_ops: u32,
    pub unlaminates_indexed: bool,
    pub spreads_forwards: bool,
    pub reads_result: ReadsResult,
    pub(crate) fuses: u8,
    pub(crate) costs: &'static [[Option<u16>; 3]],
}
