//! What a backend produces for one function; what the linker and the store consume.

use dream_base::Span;
use dream_ir::{FuncId, Sym, TrapCode};

/// Position-independent within itself: internal branches are resolved, everything else is a reloc.
#[derive(Clone, Debug, Default)]
pub struct Code {
    pub bytes: Vec<u8>,
    /// Constant pool, placed in read-only data at `rodata_align`.
    pub rodata: Vec<u8>,
    pub rodata_align: u32,
    pub relocs: Vec<Reloc>,
    /// (offset of the trapping instruction, reason, source position), ascending offsets.
    pub traps: Vec<(u32, TrapCode, Span)>,
    /// (code offset, source position), ascending; for profilers and debuggers.
    pub lines: Vec<(u32, Span)>,
    /// Bytes this function moves rsp by, including the return address and pushes.
    pub frame_size: u32,
    /// Direct callees and whether any indirect call exists: the linker derives exact stack needs.
    pub callees: Vec<FuncId>,
    pub has_indirect_calls: bool,
    /// Registers this function may change (transitively), for interprocedural allocation.
    pub clobbers: crate::abi::RegSet,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reloc {
    pub offset: u32,
    pub kind: RelocKind,
    pub target: RelocTarget,
    pub addend: i64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelocKind {
    /// 32-bit pc-relative field; value = target + addend - address_of_field.
    /// (So a plain `call`/`lea` uses addend -4, less if immediate bytes follow the field.)
    Pc32,
    Abs64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelocTarget {
    Sym(Sym),
    /// Offset into this function's `rodata`.
    Rodata(u32),
    /// Offset into this function's code (jump tables).
    Code(u32),
}
