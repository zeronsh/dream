use dream_cpu::{Cpu, CpuName};
use std::fmt;

pub use dream_cpu::Arch;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Os {
    Linux,
    MacOs,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Target {
    pub arch: Arch,
    pub os: Os,
}

impl Target {
    pub const X64_LINUX: Target = Target { arch: Arch::X64, os: Os::Linux };
    pub const A64_LINUX: Target = Target { arch: Arch::A64, os: Os::Linux };
    pub const A64_MACOS: Target = Target { arch: Arch::A64, os: Os::MacOs };
    pub const ALL: [Target; 3] = [Target::X64_LINUX, Target::A64_MACOS, Target::A64_LINUX];

    pub const fn host() -> Target {
        Target {
            arch: if cfg!(target_arch = "aarch64") { Arch::A64 } else { Arch::X64 },
            os: if cfg!(target_os = "macos") { Os::MacOs } else { Os::Linux },
        }
    }
    pub fn baseline(self) -> &'static Cpu {
        self.baseline_name().get()
    }
    pub fn baseline_name(self) -> CpuName {
        match (self.arch, self.os) {
            (Arch::X64, _) => CpuName::BASELINE,
            (Arch::A64, Os::Linux) => CpuName::ARMV8,
            (Arch::A64, Os::MacOs) => CpuName::APPLE_M1,
        }
    }
    pub fn name(self) -> &'static str {
        match (self.arch, self.os) {
            (Arch::X64, Os::Linux) => "x86_64-linux",
            (Arch::X64, Os::MacOs) => "x86_64-macos",
            (Arch::A64, Os::Linux) => "aarch64-linux",
            (Arch::A64, Os::MacOs) => "aarch64-macos",
        }
    }
    pub fn from_name(name: &str) -> Option<Target> {
        Target::ALL.into_iter().find(|t| t.name() == name)
    }
}
impl fmt::Display for Target {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}
