mod a64;
mod rv64;
mod template;
mod text;
mod x64;
pub use template::*;
pub use text::Bad;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Arch {
    X64,
    A64,
    Rv64,
}
impl Arch {
    pub fn name(self) -> &'static str {
        match self {
            Arch::X64 => "x64",
            Arch::A64 => "arm64",
            Arch::Rv64 => "riscv64",
        }
    }
    pub fn from_name(s: &str) -> Option<Arch> {
        [Arch::X64, Arch::A64, Arch::Rv64].into_iter().find(|a| a.name() == s)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum File {
    General,
    Vector,
    Mask,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub struct Reg {
    pub file: File,
    pub n: u8,
}
impl Reg {
    pub const fn general(n: u8) -> Reg {
        Reg { file: File::General, n }
    }
    pub const fn vector(n: u8) -> Reg {
        Reg { file: File::Vector, n }
    }
}

pub fn register(arch: Arch, name: &str) -> Option<Reg> {
    match arch {
        Arch::X64 => x64::register(name).map(|r| r.0),
        Arch::A64 => a64::register(name).map(|r| r.0),
        Arch::Rv64 => rv64::register(name),
    }
}
