mod detect;
mod features;
pub mod pipeline;
mod pressure;
mod table;

pub use features::{Feature, Features, Leaf};
pub use pressure::Pressure;

use std::sync::OnceLock;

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
    uses: [Use; MAX_USES],
    count: u8,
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
impl FlagSetter {
    const NAMES: [&'static str; 7] = ["cmp", "test", "add", "sub", "and", "or", "xor"];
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
    pub name: String,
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
    vector: u32,
    pub rmw_slots: u32,
    pub align_loop: u32,
    pub loop_ops: u32,
    pub unlaminates_indexed: bool,
    pub spreads_forwards: bool,
    pub reads_result: ReadsResult,
    fuses: u8,
    costs: Vec<[Option<Cost>; 3]>,
}

const TABLES: [(&str, &str); 23] = [
    ("x86-64-v3", include_str!("../tables/x86-64-v3.cost")),
    (WASM, include_str!("../tables/wasm.cost")),
    ("znver3", include_str!("../tables/znver3.cost")),
    ("znver4", include_str!("../tables/znver4.cost")),
    ("znver5", include_str!("../tables/znver5.cost")),
    ("skylake", include_str!("../tables/skylake.cost")),
    ("cascadelake", include_str!("../tables/cascadelake.cost")),
    ("alderlake", include_str!("../tables/alderlake.cost")),
    ("sapphirerapids", include_str!("../tables/sapphirerapids.cost")),
    (ARMV8, include_str!("../tables/armv8-a.cost")),
    (APPLE_M1, include_str!("../tables/apple-m1.cost")),
    ("cortex-a72", include_str!("../tables/cortex-a72.cost")),
    ("cortex-a76", include_str!("../tables/cortex-a76.cost")),
    ("neoverse-n1", include_str!("../tables/neoverse-n1.cost")),
    ("neoverse-v1", include_str!("../tables/neoverse-v1.cost")),
    ("neoverse-v2", include_str!("../tables/neoverse-v2.cost")),
    ("wasm-relaxed", include_str!("../tables/wasm-relaxed.cost")),
    ("wasm-wide", include_str!("../tables/wasm-wide.cost")),
    (ICELAKE, include_str!("../tables/icelake.cost")),
    (APPLE_A12, include_str!("../tables/apple-a12.cost")),
    (RV64GC, include_str!("../tables/rv64gc.cost")),
    (RVA23, include_str!("../tables/rva23.cost")),
    (X86_64_V2, include_str!("../tables/x86-64-v2.cost")),
];
const ICELAKE: &str = "icelake";
pub const X86_64_V2: &str = "x86-64-v2";
pub const ARMV8: &str = "armv8-a";
pub const WASM: &str = "wasm";
pub const APPLE_A12: &str = "apple-a12";
pub const APPLE_M1: &str = "apple-m1";
pub const RV64GC: &str = "rv64gc";
pub const RVA23: &str = "rva23";
static PARSED: [OnceLock<Cpu>; TABLES.len()] = [const { OnceLock::new() }; TABLES.len()];

const fn are_equal(a: &[u8], b: &[u8]) -> bool {
    match (a, b) {
        ([], []) => true,
        ([x, a @ ..], [y, b @ ..]) => *x == *y && are_equal(a, b),
        _ => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CpuName(u8);
impl CpuName {
    pub const BASELINE: CpuName = CpuName::at("x86-64-v3");
    const X86_64_V2: CpuName = CpuName::at(X86_64_V2);
    pub const WASM: CpuName = CpuName::at(WASM);
    pub const ARMV8: CpuName = CpuName::at(ARMV8);
    pub const APPLE_M1: CpuName = CpuName::at(APPLE_M1);
    pub const APPLE_A12: CpuName = CpuName::at(APPLE_A12);
    pub const RV64GC: CpuName = CpuName::at(RV64GC);
    pub const RVA23: CpuName = CpuName::at(RVA23);
    const fn at(name: &str) -> CpuName {
        let mut i = 0;
        while !are_equal(TABLES[i].0.as_bytes(), name.as_bytes()) {
            i += 1;
        }
        CpuName(i as u8)
    }
    pub fn of(cpu: &Cpu) -> CpuName {
        CpuName(TABLES.iter().position(|t| t.0 == cpu.name).unwrap() as u8)
    }
    pub fn is_before_avx(self) -> bool {
        self == CpuName::X86_64_V2
    }
    pub fn as_str(self) -> &'static str {
        TABLES[self.0 as usize].0
    }
    pub fn features(self) -> Features {
        let table = |name: &str| TABLES.iter().find(|t| t.0 == name).unwrap().1;
        let mut text = TABLES[self.0 as usize].1;
        loop {
            let said = |what: &str| text.lines().find_map(|l| l.strip_prefix(what));
            match (said("features "), said("like ")) {
                (Some(line), _) => return Features::parse(line).expect("a table says what the CPU can do"),
                (None, other) => text = table(other.expect("a table says what the CPU can do")),
            }
        }
    }
    pub fn get(self) -> &'static Cpu {
        Cpu::named(self.as_str()).unwrap()
    }
}

impl PartialEq for Cpu {
    fn eq(&self, o: &Cpu) -> bool {
        self.name == o.name
    }
}
impl Cpu {
    pub fn names(arch: Arch) -> impl Iterator<Item = &'static str> {
        Cpu::all(arch).map(|c| c.name.as_str())
    }
    pub fn all(arch: Arch) -> impl Iterator<Item = &'static Cpu> {
        TABLES.iter().filter_map(|t| Cpu::named(t.0)).filter(move |c| c.arch == arch)
    }
    pub fn named(name: &str) -> Option<&'static Cpu> {
        if name == "native" {
            return Cpu::native().ok();
        }
        let i = TABLES.iter().position(|t| t.0 == name)?;
        Some(PARSED[i].get_or_init(|| table::parse(&table::whole(TABLES[i].1, |other| TABLES.iter().find(|t| t.0 == other).unwrap().1)).unwrap_or_else(|e| panic!("machine description of {name}: {e}"))))
    }
    pub fn baseline() -> &'static Cpu {
        Cpu::named(TABLES[0].0).unwrap()
    }
    pub fn native() -> Result<&'static Cpu, Features> {
        let have = Features::of_this_machine();
        let model = detect::model();
        let base = Cpu::named(detect::BASELINE).unwrap();
        let missing = base.features.minus(have);
        if !missing.is_empty() && cfg!(target_arch = "x86_64") && Features::V2.minus(have).is_empty() {
            return Ok(Cpu::named(X86_64_V2).unwrap());
        }
        if !missing.is_empty() {
            return Err(missing);
        }
        let cpu = Cpu::named(model).unwrap();
        Ok(if cpu.features.minus(have).is_empty() { cpu } else { base })
    }

    pub fn has_avx(&self) -> bool {
        self.features.has(Feature::Avx)
    }
    pub fn newer(&self) -> &Cpu {
        let newer = Cpu::named(ICELAKE).unwrap();
        if self.arch != newer.arch || !self.has_avx() || newer.features.minus(self.features).is_empty() { self } else { newer }
    }

    pub fn vector_bytes(&self) -> u32 {
        if self.has_vectors() { self.vector } else { 0 }
    }
    pub fn cost(&self, k: Kind, w: Width) -> Cost {
        let row = &self.costs[k as usize];
        row[w as usize].unwrap_or_else(|| panic!("{} has no {k:?} for {w:?}", self.name))
    }
    pub fn supports(&self, k: Kind, w: Width) -> bool {
        self.costs[k as usize][w as usize].is_some()
    }
    pub fn has_vectors(&self) -> bool {
        self.supports(Kind::VAdd, Width::B16)
    }
    pub fn load(&self, vector: Option<Width>) -> (Cost, u32) {
        match vector {
            Some(w) => (self.cost(Kind::VLoad, w), self.load_vector[w as usize]),
            None => (self.cost(Kind::Load, Width::B16), self.load_gpr),
        }
    }
    pub fn vector_width(&self) -> Width {
        if self.arch == Arch::X64 && self.has_avx() { Width::B32 } else { Width::B16 }
    }
    pub fn registers_of_a_loop(&self) -> (usize, usize) {
        if matches!(self.arch, Arch::A64 | Arch::Rv64) { (24, 30) } else { (13, 15) }
    }
    pub fn busy(&self, k: Kind, w: Width) -> u32 {
        self.cost(k, w).uses().iter().map(|u| u.times as u32 * u.busy as u32).max().unwrap_or(1).max(1)
    }
    pub fn latency(&self, k: Kind, w: Width) -> u32 {
        self.cost(k, w).latency as u32
    }
    pub fn fuses(&self, f: FlagSetter) -> bool {
        self.fuses >> f as u8 & 1 != 0
    }
}

#[cfg(test)]
mod tests;
