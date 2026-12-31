mod archive;
mod bare;
mod debug;
mod dylib;
mod dynamic;
mod elf;
mod endings;
mod image;
mod import_library;
mod lines;
mod macho;
mod output;
mod pages;
mod pe;
mod pieces;
mod relax;
mod shared;
mod signature;
mod stack;
mod start;
mod stubs;
mod unwind;

pub use debug::{PrologueStep, prologue_step};
pub use image::{link, link_archive, link_object, link_pieces};
pub use import_library::{import_library, is_import_library};
pub use dynamic::{ATTACH, LIBC, Needs};
pub use output::{is_left_over, remove_unless_taken, write_executable, write_library, write_text, write_unless_taken};
pub use pe::{BASE_OF_WINDOWS_PROGRAMS, functions_of_windows_program};
pub use lines::{Cursor, LineIndex, Position};
pub use pieces::{Edit, Pieces};
pub use macho::system_of;
pub use dream_base::sha256::sha256;
pub use shared::{Found, SharedLibrary, SymbolKind};
pub use signature::Seal;
pub use stack::{stack_needs, what_gives_back};
pub use start::{ATTACH_IN_HOSTED, ATTACH_IN_HOSTED_ON_ANDROID, ATTACH_IN_HOSTED_ON_ARM, ATTACH_IN_HOSTED_ON_ARM_ANDROID, ATTACH_IN_HOSTED_ON_ARM_FREEBSD, ATTACH_IN_HOSTED_ON_ARM_LINUX, ATTACH_IN_HOSTED_ON_FREEBSD, ATTACH_IN_HOSTED_ON_RISCV, CALL_WRITE_ON_ARM, LAYOUT_IN_BARE, LAYOUT_IN_BARE_ON_ARM, LEAVE_ON_ARM, LOADED_ON_ANDROID, SLOTS_IN_HOSTED_ON_ARM_ANDROID, SLOTS_IN_HOSTED_ON_ARM_FREEBSD, SLOTS_IN_HOSTED_ON_ARM_LINUX, SLOTS_IN_HOSTED_ON_RISCV, SLOTS_IN_LIBRARY, SLOTS_IN_LIBRARY_ON_ARM_FREEBSD, SLOTS_IN_LIBRARY_ON_ARM_LINUX, SLOTS_IN_LIBRARY_ON_FREEBSD, SLOTS_IN_LIBRARY_ON_RISCV, SYSTEM_ON_ARM};

use dream_cpu::{CpuName, Features};
use dream_base::SourceMap;
use dream_ir::{FuncId, Module};
use dream_obj::{Code, Target};

pub struct Program<'a> {
    pub target: Target,
    pub module: &'a Module,
    pub code: &'a [Option<Code>],
    pub cut: &'a [(FuncId, Code)],
    pub sources: &'a SourceMap,
    pub needs: Needs<'a>,
}

impl Program<'_> {
    pub fn has_reports(&self) -> bool {
        self.module.image.is_none_or(|image| image.reports)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    pub symbols: bool,
    pub debug_info: bool,
    pub compiled_for: &'static str,
    pub needs: Features,
    pub flat: bool,
    pub relax: bool,
    pub few_pages: bool,
    pub keeps_in_pages: bool,
}
impl Default for Options {
    fn default() -> Self {
        Options { symbols: true, debug_info: false, compiled_for: CpuName::BASELINE.as_str(), needs: CpuName::BASELINE.features(), flat: false, relax: true, few_pages: false, keeps_in_pages: true }
    }
}

pub const STACK_NEED_PREFIX: &str = "stack_need.";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinkError {
    NoEntry,
    MissingCode { function: String, used_by: String },
    RelocationOutOfRange { function: String },
    TooLarge,
    Image { why: String },
    UnknownStackNeedTarget { function: String },
    NoSections { section: String },
    NotCalled,
    UnknownLibrary { library: String },
    UnknownSymbol { symbol: String, library: String },
}
impl std::fmt::Display for LinkError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LinkError::NoEntry => write!(f, "the program has no entry function"),
            LinkError::MissingCode { function, used_by } => write!(f, "`{function}` is used by `{used_by}` but has no code"),
            LinkError::RelocationOutOfRange { function } => write!(f, "an address in `{function}` does not fit its field"),
            LinkError::NotCalled => write!(f, "only on Linux and Android are functions called when a library is loaded or unloaded (`@at_load`, `@at_unload`): call one from the program that uses the library"),
            LinkError::NoSections { section } => write!(f, "only a static library for Linux (`-o liba.a`) has sections of its own, and `@section(\"{section}\")` asks for one"),
            LinkError::TooLarge => write!(f, "the program does not fit in 2 GiB of address space"),
            LinkError::Image { why } => write!(f, "the image cannot be made: {why}"),
            LinkError::UnknownLibrary { library } => write!(f, "the library `{library}` was not given to the linker"),
            LinkError::UnknownSymbol { symbol, library } => write!(f, "the library `{library}` has no function `{symbol}`"),
            LinkError::UnknownStackNeedTarget { function } => write!(f, "stack need requested for unknown function `{function}`"),
        }
    }
}
impl std::error::Error for LinkError {}

#[cfg(test)]
mod tests;
