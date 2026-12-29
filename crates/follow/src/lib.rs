mod act;
mod whole;
mod x64;

pub use whole::Told;

use dream_ir::Module;
use dream_obj::{Arch, Code, Target};

pub fn program(m: &Module, code: &[Option<Code>], target: Target, gives: bool) -> Told {
    let w = whole::Whole { m, code, os: target.os, gives };
    match target.arch {
        Arch::X64 => whole::all::<x64::X64>(&w),
        Arch::A64 | Arch::Rv64 | Arch::Wasm32 => Told::default(),
    }
}
