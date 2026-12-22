
use dream_base::Span;
use dream_ir::{FuncId, Sym, TrapCode};

#[derive(Clone, Debug, Default)]
pub struct Code {
    pub bytes: Vec<u8>,
    pub rodata: Vec<u8>,
    pub rodata_align: u32,
    pub rodata_relocs: Vec<Reloc>,
    pub align_log2: u8,
    pub relocs: Vec<Reloc>,
    pub traps: Vec<(u32, TrapCode, Span)>,
    pub lines: Vec<(u32, Span)>,
    pub frame_size: u32,
    pub prologue: u32,
    pub unframed: Vec<(u32, u32)>,
    pub callees: Vec<FuncId>,
    pub has_indirect_calls: bool,
    pub clobbers: crate::abi::RegSet,
    pub slots: Vec<Option<i32>>,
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
    Pc32,
    Abs32,
    Abs64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelocTarget {
    Sym(Sym),
    Rodata(u32),
    Code(u32),
}
