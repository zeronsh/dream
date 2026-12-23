use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Language {
    Dream,
    C,
    Rust,
}

pub struct Toolchain {
    pub name: &'static str,
    pub language: Language,
    pub measured: bool,
    flags: &'static [&'static str],
}

const C_CPU: &str = if cfg!(target_arch = "aarch64") { "-mcpu=native" } else if cfg!(target_arch = "riscv64") { "-march=rv64gc" } else { "-march=znver3" };
const RUST_CPU: &str = if cfg!(target_arch = "aarch64") { "-Ctarget-cpu=native" } else if cfg!(target_arch = "riscv64") { "-Ctarget-cpu=generic-rv64" } else { "-Ctarget-cpu=znver3" };

pub const TOOLCHAINS: [Toolchain; 7] = [
    Toolchain { name: "dream", language: Language::Dream, measured: true, flags: &["build", "--release", "--no-cache"] },
    Toolchain { name: "clang-O3", language: Language::C, measured: true, flags: &["-O3", C_CPU, "-ffp-contract=off"] },
    Toolchain { name: "rustc-O", language: Language::Rust, measured: true, flags: &["--edition=2024", "-O", RUST_CPU] },
    Toolchain { name: "dream-debug", language: Language::Dream, measured: false, flags: &["build", "--no-cache"] },
    Toolchain { name: "clang-O0", language: Language::C, measured: false, flags: &["-O0"] },
    Toolchain { name: "clang-O2", language: Language::C, measured: false, flags: &["-O2", C_CPU, "-ffp-contract=off"] },
    Toolchain { name: "rustc-debug", language: Language::Rust, measured: false, flags: &["--edition=2024"] },
];

impl Toolchain {
    pub fn source(&self, programs: &Path, program: &str) -> PathBuf {
        programs.join(program).with_extension(match self.language {
            Language::Dream => "dream",
            Language::C => "c",
            Language::Rust => "rs",
        })
    }
    pub fn compile(&self, dream: &Path, source: &Path, output: &Path) -> Command {
        let mut command = Command::new(match self.language {
            Language::Dream => dream,
            Language::C => Path::new("clang"),
            Language::Rust => Path::new("rustc"),
        });
        command.args(self.flags).arg("-o").arg(output).arg(source);
        if self.language == Language::C {
            command.arg("-lm");
        }
        command
    }
}
