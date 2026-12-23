use dream_cpu::{Cpu, CpuName};
use std::fmt;

pub use dream_cpu::Arch;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Os {
    #[default]
    Linux,
    MacOs,
    Windows,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Form {
    #[default]
    Static,
    Hosted,
    Library,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Target {
    pub arch: Arch,
    pub os: Os,
    pub form: Form,
}

impl Target {
    pub const X64_LINUX: Target = Target { arch: Arch::X64, os: Os::Linux, form: Form::Static };
    pub const A64_LINUX: Target = Target { arch: Arch::A64, os: Os::Linux, form: Form::Static };
    pub const A64_MACOS: Target = Target { arch: Arch::A64, os: Os::MacOs, form: Form::Static };
    pub const X64_WINDOWS: Target = Target { arch: Arch::X64, os: Os::Windows, form: Form::Static };
    pub const ALL: [Target; 4] = [Target::X64_LINUX, Target::A64_MACOS, Target::A64_LINUX, Target::X64_WINDOWS];

    pub const fn host() -> Target {
        Target {
            arch: if cfg!(target_arch = "aarch64") { Arch::A64 } else { Arch::X64 },
            os: if cfg!(target_os = "macos") {
                Os::MacOs
            } else if cfg!(windows) {
                Os::Windows
            } else {
                Os::Linux
            },
            form: Form::Static,
        }
    }
    pub const fn with(self, form: Form) -> Target {
        Target { form, ..self }
    }
    pub fn has_tables(self) -> bool {
        self.arch == Arch::A64 || self.form != Form::Library
    }
    pub fn has_libc(self) -> bool {
        self.os != Os::Linux || self.form != Form::Static
    }
    pub fn calls_through_slots(self) -> bool {
        self.os == Os::Windows
    }
    pub fn baseline(self) -> &'static Cpu {
        self.baseline_name().get()
    }
    pub fn baseline_name(self) -> CpuName {
        match (self.arch, self.os) {
            (Arch::X64, _) => CpuName::BASELINE,
            (Arch::A64, Os::Linux | Os::Windows) => CpuName::ARMV8,
            (Arch::A64, Os::MacOs) => CpuName::APPLE_M1,
        }
    }
    pub fn name(self) -> &'static str {
        match (self.arch, self.os) {
            (Arch::X64, Os::Linux) => "x86_64-linux",
            (Arch::X64, Os::MacOs) => "x86_64-macos",
            (Arch::X64, Os::Windows) => "x86_64-windows",
            (Arch::A64, Os::Linux) => "aarch64-linux",
            (Arch::A64, Os::MacOs) => "aarch64-macos",
            (Arch::A64, Os::Windows) => "aarch64-windows",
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
