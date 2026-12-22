mod debug;
mod image;
mod lines;
mod output;
mod pieces;
mod stack;
mod stub;

pub use image::{link, link_pieces};
pub use output::write_executable;
pub use pieces::{Edit, Pieces};
pub use stack::stack_needs;

use dream_cpu::{Cpu, Features};
use dream_base::SourceMap;
use dream_ir::Module;
use dream_x64::obj::Code;

pub struct Program<'a> {
    pub module: &'a Module,
    pub code: &'a [Option<Code>],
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

#[cfg(all(test, target_arch = "x86_64", target_os = "linux"))]
mod tests;
