mod debug;
mod image;
mod lines;
mod output;
mod stack;
mod stub;

pub use image::link;
pub use output::write_executable;
pub use stack::stack_needs;

use dream_cpu::{Cpu, Features};
use dream_base::{SourceMap, Span};
use dream_ir::{FuncId, Module, TrapCode};
use dream_x64::obj::{Code, Reloc};

#[derive(Clone, Copy)]
pub struct CodeRef<'a> {
    pub bytes: &'a [u8],
    pub rodata: &'a [u8],
    pub rodata_align: u32,
    pub rodata_relocs: &'a [Reloc],
    pub align_log2: u8,
    pub relocs: &'a [Reloc],
    pub traps: &'a [(u32, TrapCode, Span)],
    pub lines: &'a [(u32, Span)],
    pub frame_size: u32,
    pub prologue: u32,
    pub unframed: &'a [(u32, u32)],
    pub callees: &'a [FuncId],
    pub has_indirect_calls: bool,
}

impl<'a> From<&'a Code> for CodeRef<'a> {
    fn from(c: &'a Code) -> Self {
        CodeRef {
            bytes: &c.bytes,
            rodata: &c.rodata,
            rodata_align: c.rodata_align,
            rodata_relocs: &c.rodata_relocs,
            align_log2: c.align_log2,
            relocs: &c.relocs,
            traps: &c.traps,
            lines: &c.lines,
            frame_size: c.frame_size,
            prologue: c.prologue,
            unframed: &c.unframed,
            callees: &c.callees,
            has_indirect_calls: c.has_indirect_calls,
        }
    }
}

pub struct Program<'a> {
    pub module: &'a Module,
    pub code: &'a [Option<CodeRef<'a>>],
    pub sources: &'a SourceMap,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    pub symbols: bool,
    pub debug_info: bool,
    pub compiled_for: &'static str,
    pub needs: Features,
}
impl Default for Options {
    fn default() -> Self {
        Options { symbols: true, debug_info: false, compiled_for: Cpu::baseline().name.as_str(), needs: Cpu::baseline().features }
    }
}

pub const STACK_NEED_PREFIX: &str = "stack_need.";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinkError {
    NoEntry,
    MissingCode { function: String, used_by: String },
    RelocationOutOfRange { function: String },
    TooLarge,
    UnknownStackNeedTarget { function: String },
}
impl std::fmt::Display for LinkError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LinkError::NoEntry => write!(f, "the program has no entry function"),
            LinkError::MissingCode { function, used_by } => write!(f, "`{function}` is used by `{used_by}` but has no code"),
            LinkError::RelocationOutOfRange { function } => write!(f, "an address in `{function}` does not fit its field"),
            LinkError::TooLarge => write!(f, "the program does not fit in 2 GiB of address space"),
            LinkError::UnknownStackNeedTarget { function } => write!(f, "stack need requested for unknown function `{function}`"),
        }
    }
}
impl std::error::Error for LinkError {}

#[cfg(test)]
mod tests;
