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
    /// Relocations whose `offset` is into `rodata`: jump tables use `Abs32`/`Abs64` entries with `RelocTarget::Code`.
    pub rodata_relocs: Vec<Reloc>,
    /// Wanted alignment of the entry point as a power of two; 0 lets the linker choose (16 bytes, 1 for cold functions).
    /// Anything the backend aligns inside the function is only as aligned as this.
    pub align_log2: u8,
    /// Relocations whose `offset` is into `bytes`.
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
    /// 32-bit absolute address. The output is non-PIE and linked below 2 GiB, so this may be sign- or zero-extended:
    /// `mov r32, imm32` is the shortest way to load an address, `[table + idx*8]` needs no base register.
    Abs32,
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
