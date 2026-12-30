mod a64;
mod act;
mod bits;
mod places;
mod rv64;
mod shares;
mod whole;
mod x64;

pub use act::{Act, CARRY, Callee, Cell, Do, FLAGS, Goes, LANES_OF, Spot};
pub use whole::Told;

use dream_cpu::Cpu;
use dream_ir::{FuncId, Module};
use dream_obj::{Arch, Code, Target};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Vectors {
    Whole,
    Halved,
    AsWords,
}

impl Vectors {
    pub fn passed_by(target: Target, cpu: &Cpu, is_debug: bool) -> Vectors {
        match target.arch {
            Arch::X64 if cpu.has_avx() => Vectors::Whole,
            Arch::Rv64 if is_debug || !cpu.has_vectors() => Vectors::AsWords,
            _ => Vectors::Halved,
        }
    }
}

pub fn acts(arch: Arch, code: &Code) -> Result<Vec<Act>, String> {
    match arch {
        Arch::X64 => whole::acts::<x64::X64>(code),
        Arch::Rv64 => whole::acts::<rv64::Rv64>(code),
        Arch::A64 => whole::acts::<a64::A64>(code),
        Arch::Wasm32 => Ok(vec![]),
    }
}

pub fn program(m: &Module, code: &[Option<Code>], target: Target, vectors: Vectors, gives: bool) -> Told {
    asked(m, code, target, vectors, gives, None)
}
pub fn is_reached(m: &Module, code: &[Option<Code>], target: Target, vectors: Vectors, gives: bool, f: FuncId, at: u32) -> bool {
    asked(m, code, target, vectors, gives, Some((f, at))).wrong.iter().any(|(id, why)| *id == f && why == whole::REACHED)
}
fn asked(m: &Module, code: &[Option<Code>], target: Target, vectors: Vectors, gives: bool, asked: Option<(FuncId, u32)>) -> Told {
    let passed = match vectors {
        Vectors::Whole => None,
        Vectors::Halved => Some(m.halved_to(16)),
        Vectors::AsWords => {
            let mut m = m.clone();
            m.without_vectors();
            Some(m)
        }
    };
    let w = whole::Whole { m: passed.as_ref().unwrap_or(m), code, os: target.os, gives, asked };
    match target.arch {
        Arch::X64 => whole::all::<x64::X64>(&w),
        Arch::Rv64 => whole::all::<rv64::Rv64>(&w),
        Arch::A64 => whole::all::<a64::A64>(&w),
        Arch::Wasm32 => Told::default(),
    }
}
