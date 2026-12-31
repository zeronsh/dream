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
    pub into_host: bool,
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

const NONE: i64 = -1;
const ARGUMENTS_OF_SYSTEM_CALLS: [(i64, i64, usize); 57] = [(0, 63, 3), (1, 64, 3), (3, 57, 1), (5, 80, 2), (8, 62, 3), (10, 226, 3), (11, 215, 2), (13, 134, 4), (14, 135, 4), (24, 124, 0), (25, 216, 5), (27, 232, 3), (28, 233, 3), (39, 172, 0), (41, 198, 3), (48, 210, 2), (50, 201, 2), (60, 93, 1), (61, 260, 4), (62, 129, 2), (63, 160, 1), (74, 82, 1), (75, 83, 1), (77, 46, 2), (79, 17, 2), (82, NONE, 2), (83, NONE, 2), (84, NONE, 1), (87, NONE, 1), (91, 52, 2), (97, NONE, 2), (131, 132, 2), (158, NONE, 2), (186, 178, 0), (204, 123, 3), (217, 61, 3), (228, 113, 2), (231, 94, 1), (233, 21, 4), (234, 131, 3), (257, 56, 4), (262, 79, 4), (263, 35, 3), (265, 37, 5), (266, 36, 3), (267, 78, 4), (268, 53, 3), (269, 48, 3), (271, 73, 5), (280, 88, 4), (285, 47, 4), (290, 19, 2), (291, 20, 1), (293, 59, 2), (302, 261, 4), (318, 278, 3), (332, 291, 5)];

impl Target {
    pub fn arguments_of_system_call(&self, number: i64) -> Option<usize> {
        let is_it = |c: &&(i64, i64, usize)| number >= 0 && number == if self.arch == Arch::X64 { c.0 } else { c.1 };
        matches!(self.os, Os::Linux | Os::Android).then(|| ARGUMENTS_OF_SYSTEM_CALLS.iter().find(is_it))?.map(|c| c.2)
    }
    pub const X64_LINUX: Target = Target { arch: Arch::X64, os: Os::Linux, form: Form::Static, moves_tasks: false, into_host: false };
    pub const A64_LINUX: Target = Target { arch: Arch::A64, os: Os::Linux, form: Form::Static, moves_tasks: false, into_host: false };
    pub const A64_MACOS: Target = Target { arch: Arch::A64, os: Os::MacOs, form: Form::Static, moves_tasks: false, into_host: false };
    pub const A64_IOS: Target = Target { arch: Arch::A64, os: Os::Ios, form: Form::Static, moves_tasks: false, into_host: false };
    pub const A64_IOS_SIMULATOR: Target = Target { arch: Arch::A64, os: Os::IosSimulator, form: Form::Static, moves_tasks: false, into_host: false };
    pub const A64_ANDROID: Target = Target { arch: Arch::A64, os: Os::Android, form: Form::Static, moves_tasks: false, into_host: false };
    pub const X64_ANDROID: Target = Target { arch: Arch::X64, os: Os::Android, form: Form::Static, moves_tasks: false, into_host: false };
    pub const X64_WINDOWS: Target = Target { arch: Arch::X64, os: Os::Windows, form: Form::Static, moves_tasks: false, into_host: false };
    pub const X64_FREEBSD: Target = Target { arch: Arch::X64, os: Os::FreeBsd, form: Form::Static, moves_tasks: false, into_host: false };
    pub const A64_FREEBSD: Target = Target { arch: Arch::A64, os: Os::FreeBsd, form: Form::Static, moves_tasks: false, into_host: false };
    pub const WASM32_WEB: Target = Target { arch: Arch::Wasm32, os: Os::Web, form: Form::Static, moves_tasks: false, into_host: false };
    pub const WASM32_WASI: Target = Target { arch: Arch::Wasm32, os: Os::Wasi, form: Form::Static, moves_tasks: false, into_host: false };
    pub const X64_NONE: Target = Target { arch: Arch::X64, os: Os::None, form: Form::Static, moves_tasks: false, into_host: false };
    pub const A64_NONE: Target = Target { arch: Arch::A64, os: Os::None, form: Form::Static, moves_tasks: false, into_host: false };
    pub const RV64_LINUX: Target = Target { arch: Arch::Rv64, os: Os::Linux, form: Form::Static, moves_tasks: false, into_host: false };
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
            into_host: false,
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
        Target { form: Form::Static, moves_tasks: false, into_host: false, ..self }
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
    pub fn has_tables(self) -> bool {
        self.arch.has_fixed_words() || !self.lies_anywhere()
    }
    pub fn lies_anywhere(self) -> bool {
        self.form == Form::Library || self.os == Os::Android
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn system_calls_have_the_numbers_that_std_gives_them() {
        let std = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std/sys.dream")).unwrap();
        let given = std.split_once("fn common_number").unwrap().1.split_once("\n}").unwrap().0;
        let given: Vec<(i64, i64)> = given.lines().filter_map(|l| l.trim().split_once(" => ")).filter_map(|(a, b)| Some((a.parse().ok()?, b.parse().ok()?))).collect();
        assert!(given.len() > 60);
        for (number, common, count) in ARGUMENTS_OF_SYSTEM_CALLS {
            let known = given.iter().find(|g| g.0 == number).map(|g| g.1);
            assert!(count <= 6 && known.is_none_or(|k| k == common), "{number}: {common} instead of {known:?}");
            assert_eq!(ARGUMENTS_OF_SYSTEM_CALLS.iter().filter(|c| c.0 == number || common != NONE && c.1 == common).count(), 1, "{number}");
        }
        assert_eq!((Target::X64_LINUX.arguments_of_system_call(231), Target::A64_LINUX.arguments_of_system_call(231), Target::A64_MACOS.arguments_of_system_call(1)), (Some(1), None, None));
    }
}
