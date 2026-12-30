mod detect;
mod features;
mod machine;
pub mod pipeline;
mod pressure;

pub use features::{Feature, Features, Leaf};
pub use machine::{Arch, Cost, Cpu, FlagSetter, Kind, MAX_USES, ReadsResult, Use, Width};
pub use pressure::Pressure;

include!(concat!(env!("OUT_DIR"), "/machines.rs"));

const ICELAKE: &str = "icelake";
pub const X86_64_V2: &str = "x86-64-v2";
pub const ARMV8: &str = "armv8-a";
pub const WASM: &str = "wasm";
pub const APPLE_A12: &str = "apple-a12";
pub const APPLE_M1: &str = "apple-m1";
pub const RV64GC: &str = "rv64gc";
pub const RVA23: &str = "rva23";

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
        while !are_equal(NAMES[i].as_bytes(), name.as_bytes()) {
            i += 1;
        }
        CpuName(i as u8)
    }
    pub fn of(cpu: &Cpu) -> CpuName {
        CpuName(NAMES.iter().position(|n| *n == cpu.name).unwrap() as u8)
    }
    pub fn is_before_avx(self) -> bool {
        self == CpuName::X86_64_V2
    }
    pub fn as_str(self) -> &'static str {
        NAMES[self.0 as usize]
    }
    pub fn features(self) -> Features {
        self.get().features
    }
    pub fn get(self) -> &'static Cpu {
        &MACHINES[self.0 as usize]
    }
}

impl Features {
    pub fn of_this_machine() -> Features {
        detect::features()
    }
}

impl PartialEq for Cpu {
    fn eq(&self, o: &Cpu) -> bool {
        self.name == o.name
    }
}
impl Cpu {
    pub fn names(arch: Arch) -> impl Iterator<Item = &'static str> {
        Cpu::all(arch).map(|c| c.name)
    }
    pub fn all(arch: Arch) -> impl Iterator<Item = &'static Cpu> {
        MACHINES.iter().filter(move |c| c.arch == arch)
    }
    pub fn named(name: &str) -> Option<&'static Cpu> {
        if name == "native" {
            return Cpu::native().ok();
        }
        MACHINES.iter().find(|c| c.name == name)
    }
    pub fn baseline() -> &'static Cpu {
        CpuName::BASELINE.get()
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
        self.known_cost(k, w).unwrap_or_else(|| panic!("{} has no {k:?} for {w:?}", self.name))
    }
    fn known_cost(&self, k: Kind, w: Width) -> Option<Cost> {
        Some(COSTS[self.costs[k as usize][w as usize]? as usize])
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
