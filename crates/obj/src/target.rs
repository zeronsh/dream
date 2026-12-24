use dream_cpu::{Cpu, CpuName};
use std::fmt;

pub use dream_cpu::Arch;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Os {
    #[default]
    Linux,
    Android,
    MacOs,
    Ios,
    IosSimulator,
    Windows,
    Web,
    Wasi,
    None,
    FreeBsd,
}
impl Os {
    pub fn name(self) -> &'static str {
        match self {
            Os::Linux => "linux",
            Os::Android => "android",
            Os::MacOs => "macos",
            Os::Ios | Os::IosSimulator => "ios",
            Os::Windows => "windows",
            Os::FreeBsd => "freebsd",
            Os::Web => "web",
            Os::Wasi => "wasi",
            Os::None => "none",
        }
    }
    pub fn is_bsd(self) -> bool {
        self.is_apple() || self == Os::FreeBsd
    }
    pub fn has_static_programs(self) -> bool {
        matches!(self, Os::Linux | Os::FreeBsd)
    }
    pub fn is_apple(self) -> bool {
        matches!(self, Os::MacOs | Os::Ios | Os::IosSimulator)
    }
    pub fn has_elf_programs(self) -> bool {
        matches!(self, Os::Linux | Os::Android | Os::FreeBsd)
    }
    pub fn is_ios(self) -> bool {
        matches!(self, Os::Ios | Os::IosSimulator)
    }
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
    pub moves_tasks: bool,
}

const PROC: (&str, &str) = ("Proc", "WebAssembly starts no processes");
const SIGNALS: (&str, &str) = ("Signals", "WebAssembly has no signals");
const USERS: (&str, &str) = ("Users", "WebAssembly knows no users");
const CHANGES: (&str, &str) = ("Changes", "nobody tells WebAssembly about changed files");
const WITHOUT_SYSTEM: &[(&str, &str)] = &[
    ("Alloc", "without a system the program gives the memory, `provide Alloc = Heap {}` takes it from what `std.bare.lend_all` finds"),
    ("Io", "without a system the program provides it, `provide Io = TaskIo.new()` waits with what `std.bare.keep_time` was given"),
    ("Fs", "without a system there are no files"),
    ("Net", "without a system there are no connections"),
    ("In", "without a system there is no standard input"),
    ("Out", "without a system there is no standard output, the program writes to a device of its own"),
    ("Err", "without a system there is no standard error, the program writes to a device of its own"),
    ("Env", "without a system there are no variables of an environment"),
    ("Clock", "without a system the program reads a clock of its own"),
    ("Rand", "without a system nobody gives random numbers, the program provides a source of its own"),
    ("Proc", "without a system there are no processes"),
    ("Signals", "without a system there are no signals"),
    ("Users", "without a system there are no users"),
    ("Foreign", "without a system there are no libraries of C, `asm fn` holds instructions of the processor"),
    ("Changes", "without a system nobody tells about changed files"),
];

impl Target {
    pub const X64_LINUX: Target = Target { arch: Arch::X64, os: Os::Linux, form: Form::Static, moves_tasks: false };
    pub const A64_LINUX: Target = Target { arch: Arch::A64, os: Os::Linux, form: Form::Static, moves_tasks: false };
    pub const A64_MACOS: Target = Target { arch: Arch::A64, os: Os::MacOs, form: Form::Static, moves_tasks: false };
    pub const A64_IOS: Target = Target { arch: Arch::A64, os: Os::Ios, form: Form::Static, moves_tasks: false };
    pub const A64_IOS_SIMULATOR: Target = Target { arch: Arch::A64, os: Os::IosSimulator, form: Form::Static, moves_tasks: false };
    pub const A64_ANDROID: Target = Target { arch: Arch::A64, os: Os::Android, form: Form::Static, moves_tasks: false };
    pub const X64_ANDROID: Target = Target { arch: Arch::X64, os: Os::Android, form: Form::Static, moves_tasks: false };
    pub const X64_WINDOWS: Target = Target { arch: Arch::X64, os: Os::Windows, form: Form::Static, moves_tasks: false };
    pub const X64_FREEBSD: Target = Target { arch: Arch::X64, os: Os::FreeBsd, form: Form::Static, moves_tasks: false };
    pub const A64_FREEBSD: Target = Target { arch: Arch::A64, os: Os::FreeBsd, form: Form::Static, moves_tasks: false };
    pub const WASM32_WEB: Target = Target { arch: Arch::Wasm32, os: Os::Web, form: Form::Static, moves_tasks: false };
    pub const WASM32_WASI: Target = Target { arch: Arch::Wasm32, os: Os::Wasi, form: Form::Static, moves_tasks: false };
    pub const X64_NONE: Target = Target { arch: Arch::X64, os: Os::None, form: Form::Static, moves_tasks: false };
    pub const A64_NONE: Target = Target { arch: Arch::A64, os: Os::None, form: Form::Static, moves_tasks: false };
    pub const RV64_LINUX: Target = Target { arch: Arch::Rv64, os: Os::Linux, form: Form::Static, moves_tasks: false };
    pub const MACHINES: [Target; 11] = [Target::X64_LINUX, Target::A64_MACOS, Target::A64_LINUX, Target::X64_WINDOWS, Target::A64_IOS, Target::A64_IOS_SIMULATOR, Target::RV64_LINUX, Target { form: Form::Hosted, ..Target::A64_ANDROID }, Target { form: Form::Hosted, ..Target::X64_ANDROID }, Target::X64_FREEBSD, Target::A64_FREEBSD];
    pub const ALL: [Target; 15] = [Target::X64_LINUX, Target::A64_MACOS, Target::A64_LINUX, Target::X64_WINDOWS, Target::A64_IOS, Target::A64_IOS_SIMULATOR, Target::RV64_LINUX, Target::A64_ANDROID, Target::X64_ANDROID, Target::WASM32_WEB, Target::WASM32_WASI, Target::X64_NONE, Target::A64_NONE, Target::X64_FREEBSD, Target::A64_FREEBSD];

    pub const fn host() -> Target {
        Target {
            arch: if cfg!(target_arch = "aarch64") {
                Arch::A64
            } else if cfg!(target_arch = "riscv64") {
                Arch::Rv64
            } else {
                Arch::X64
            },
            os: if cfg!(target_os = "macos") {
                Os::MacOs
            } else if cfg!(windows) {
                Os::Windows
            } else if cfg!(target_os = "freebsd") {
                Os::FreeBsd
            } else {
                Os::Linux
            },
            form: Form::Static,
            moves_tasks: false,
        }
    }
    pub const fn for_comptime(narrow: bool) -> Target {
        if narrow { Target::WASM32_WEB } else { Target::X64_LINUX }
    }
    pub const fn with(self, form: Form) -> Target {
        Target { form, ..self }
    }
    pub const fn lacks(self) -> &'static [(&'static str, &'static str)] {
        match self.os {
            Os::Web => &[
                ("Fs", "a page has no files"),
                ("In", "a page has no standard input"),
                PROC,
                SIGNALS,
                USERS,
                CHANGES,
            ],
            Os::Wasi => &[("Net", "WASI preview 1 opens no connections"), PROC, SIGNALS, USERS, CHANGES],
            Os::None => WITHOUT_SYSTEM,
            _ => &[],
        }
    }
    pub const fn plain(self) -> Target {
        Target { form: Form::Static, moves_tasks: false, ..self }
    }
    pub const fn can_move_tasks(self) -> bool {
        matches!((self.arch, self.os), (Arch::X64 | Arch::A64 | Arch::Rv64, Os::Linux) | (Arch::X64 | Arch::A64, Os::FreeBsd) | (Arch::A64, Os::MacOs) | (Arch::X64, Os::Windows))
    }
    pub const fn is_bare(self) -> bool {
        matches!(self.os, Os::None)
    }
    pub const fn is_wasm(self) -> bool {
        matches!(self.arch, Arch::Wasm32)
    }
    pub const fn is_narrow(self) -> bool {
        self.arch.is_narrow()
    }
    pub fn lies_anywhere(self) -> bool {
        self.form == Form::Library || matches!(self.os, Os::Linux | Os::Android)
    }
    pub fn keeps_addresses(self) -> bool {
        !self.lies_anywhere() || self.os == Os::Linux && self.form != Form::Library
    }
    pub fn asks_for_thread(self) -> bool {
        self.os == Os::Android && self.form == Form::Library && self.arch == Arch::A64
    }
    pub fn has_libc(self) -> bool {
        !self.is_wasm() && !self.is_bare() && (!self.os.has_static_programs() || self.form != Form::Static)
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
            (Arch::A64, Os::Ios | Os::IosSimulator) => CpuName::APPLE_A12,
            (Arch::A64, _) => CpuName::ARMV8,
            (Arch::Rv64, _) => CpuName::RV64GC,
        }
    }
    pub fn name(self) -> &'static str {
        match (self.arch, self.os) {
            (Arch::X64, Os::Linux) => "x86_64-linux",
            (Arch::X64, Os::Android) => "x86_64-android",
            (Arch::X64, Os::MacOs) => "x86_64-macos",
            (Arch::X64, Os::Ios) => "x86_64-ios",
            (Arch::X64, Os::IosSimulator) => "x86_64-ios-sim",
            (Arch::X64, Os::Windows) => "x86_64-windows",
            (Arch::X64, Os::FreeBsd) => "x86_64-freebsd",
            (Arch::A64, Os::Linux) => "aarch64-linux",
            (Arch::A64, Os::Android) => "aarch64-android",
            (Arch::A64, Os::MacOs) => "aarch64-macos",
            (Arch::A64, Os::Ios) => "aarch64-ios",
            (Arch::A64, Os::IosSimulator) => "aarch64-ios-sim",
            (Arch::A64, Os::Windows) => "aarch64-windows",
            (Arch::Rv64, Os::Linux) => "riscv64-linux",
            (Arch::Rv64, _) => "unknown",
            (Arch::X64, Os::None) => "x86_64-none",
            (Arch::A64, Os::None) => "aarch64-none",
            (Arch::A64, Os::FreeBsd) => "aarch64-freebsd",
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
