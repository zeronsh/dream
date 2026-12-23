use dream_cpu::{Cpu, CpuName};
use std::fmt;

pub use dream_cpu::Arch;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Os {
    #[default]
    Linux,
    MacOs,
    Windows,
    Web,
    Wasi,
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
    pub const WASM32_WEB: Target = Target { arch: Arch::Wasm32, os: Os::Web, form: Form::Static };
    pub const WASM32_WASI: Target = Target { arch: Arch::Wasm32, os: Os::Wasi, form: Form::Static };
    pub const MACHINES: [Target; 4] = [Target::X64_LINUX, Target::A64_MACOS, Target::A64_LINUX, Target::X64_WINDOWS];
    pub const ALL: [Target; 6] = [Target::X64_LINUX, Target::A64_MACOS, Target::A64_LINUX, Target::X64_WINDOWS, Target::WASM32_WEB, Target::WASM32_WASI];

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
    pub const fn is_wasm(self) -> bool {
        matches!(self.arch, Arch::Wasm32)
    }
    pub const fn is_narrow(self) -> bool {
        self.arch.is_narrow()
    }
    pub fn has_tables(self) -> bool {
        self.arch == Arch::A64 || self.form != Form::Library
    }
    pub fn has_libc(self) -> bool {
        !self.is_wasm() && (self.os != Os::Linux || self.form != Form::Static)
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
            (Arch::Wasm32, _) => CpuName::WASM,
            (Arch::A64, Os::MacOs) => CpuName::APPLE_M1,
            (Arch::A64, _) => CpuName::ARMV8,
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
            (Arch::Wasm32, Os::Wasi) => "wasm32-wasi",
            (Arch::Wasm32, _) => "wasm32-web",
            (_, Os::Web | Os::Wasi) => "unknown",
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
