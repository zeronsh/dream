mod target;

use dream_base::Span;
use dream_ir::{FuncId, Sym, TrapCode};
pub use target::{Arch, Form, Os, Target};

pub const EXTERN_PREFIX: &str = "extern.";
pub const EXPORT_PREFIX: &str = "export.";
pub const MAY_BE_MISSING: char = '?';
pub const THREAD_SLOT: i32 = -8;
pub const SELECTORS: &str = "objc selector";
pub const SELECTOR_PREFIX: &str = "objc.selector.";

pub const OWN_VARIABLES: &str = "variables_of_the_program";
pub const AT_LOAD: &str = ".init_array";
pub const AT_UNLOAD: &str = ".fini_array";
pub const THREAD_START: &str = "threads.start";
pub const THREAD_SIZES: &str = "threads.sizes";
const OWN_PREFIX: &str = "own.";

pub const WORDS_OF_LIBC_ON_FREEBSD: [&str; 2] = ["__progname", "environ"];

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OwnPlace<'a> {
    pub symbol: &'a str,
    pub section: &'a str,
    pub is_weak: bool,
    pub of_thread: bool,
}
impl<'a> OwnPlace<'a> {
    pub fn read(name: &'a str) -> Option<OwnPlace<'a>> {
        let mut parts = name.strip_prefix(OWN_PREFIX)?.splitn(4, '|');
        let (flags, symbol, section) = (parts.next()?, parts.next()?, parts.next()?);
        Some(OwnPlace { symbol, section, is_weak: flags.contains('w'), of_thread: flags.contains('t') })
    }
    pub fn is_shown(&self) -> bool {
        !self.symbol.is_empty() || self.is_called()
    }
    pub fn is_called(&self) -> bool {
        [AT_LOAD, AT_UNLOAD].contains(&self.section)
    }
    pub fn name(&self, path: &str) -> String {
        let flags = [if self.is_weak { "w" } else { "" }, if self.of_thread { "t" } else { "" }].concat();
        format!("{OWN_PREFIX}{flags}|{}|{}|{path}", self.symbol, self.section)
    }
}

pub fn extern_name(symbol: &str, library: &str) -> String {
    format!("{EXTERN_PREFIX}{symbol}@{library}")
}

pub fn extern_of(name: &str) -> Option<(&str, Option<&str>)> {
    let name = name.strip_prefix(EXTERN_PREFIX)?;
    let name = name.split_once('#').map_or(name, |n| n.0);
    Some(name.split_once('@').map_or((name, None), |(symbol, library)| (symbol, Some(library.strip_suffix(MAY_BE_MISSING).unwrap_or(library)))))
}
pub fn may_be_missing(name: &str) -> bool {
    name.split_once('#').map_or(name, |n| n.0).ends_with(MAY_BE_MISSING)
}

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
    pub unwind: u32,
    pub unframed: Vec<(u32, u32)>,
    pub callees: Vec<FuncId>,
    pub has_indirect_calls: bool,
    pub asks_system: bool,
    pub makes_no_texts: bool,
    pub clobbers: u64,
    pub slots: Vec<Option<i32>>,
}

pub struct Tail {
    pub target: u32,
    pub end: u32,
    pub jumps: bool,
    pub rare: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Label(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reloc {
    pub offset: u32,
    pub kind: RelocKind,
    pub target: RelocTarget,
    pub addend: i64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum RelocKind {
    Pc32,
    Abs32,
    Abs64,
    Branch26,
    Page21,
    Low12,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelocTarget {
    Sym(Sym),
    Rodata(u32),
    Code(u32),
    ThreadSlot,
}

impl RelocKind {
    pub const ALL: [RelocKind; 6] = [RelocKind::Pc32, RelocKind::Abs32, RelocKind::Abs64, RelocKind::Branch26, RelocKind::Page21, RelocKind::Low12];

    #[must_use]
    pub fn apply(self, field: &mut [u8], place: u64, value: i64) -> bool {
        if self == RelocKind::Abs64 {
            field[..8].copy_from_slice(&value.to_le_bytes());
            return true;
        }
        let old = u32::from_le_bytes(field[..4].try_into().unwrap());
        let distance = value.wrapping_sub(place as i64);
        let (word, fits) = match self {
            RelocKind::Pc32 => (distance as u32, i32::try_from(distance).is_ok()),
            RelocKind::Abs32 => (value as u32, i32::try_from(value).is_ok_and(|v| v >= 0)),
            RelocKind::Branch26 => (old & 0xfc00_0000 | (distance >> 2) as u32 & 0x03ff_ffff, distance & 3 == 0 && (-(1 << 27)..1 << 27).contains(&distance)),
            RelocKind::Page21 => {
                let pages = (value >> 12) - (place as i64 >> 12);
                (old & 0x9f00_001f | (pages as u32 & 3) << 29 | ((pages >> 2) as u32 & 0x7_ffff) << 5, (-(1 << 20)..1 << 20).contains(&pages))
            }
            RelocKind::Low12 => {
                let scale = access_size_log2(old);
                let low = value as u32 & 0xfff;
                (old & 0xffc0_03ff | (low >> scale) << 10, low & ((1 << scale) - 1) == 0)
            }
            RelocKind::Abs64 => unreachable!(),
        };
        field[..4].copy_from_slice(&word.to_le_bytes());
        fits
    }
}

fn access_size_log2(instruction: u32) -> u32 {
    if instruction >> 27 & 7 != 0b111 {
        return 0;
    }
    match instruction >> 30 {
        0 if instruction & 0x0480_0000 == 0x0480_0000 => 4,
        size => size,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn applied(kind: RelocKind, instruction: u32, place: u64, value: i64) -> Option<u32> {
        let mut field = instruction.to_le_bytes();
        kind.apply(&mut field, place, value).then(|| u32::from_le_bytes(field))
    }

    #[test]
    fn instructions_receive_distances_and_offsets() {
        use RelocKind::*;
        assert_eq!(applied(Branch26, 0x9400_0000, 0x1000, 0x1008), Some(0x9400_0002));
        assert_eq!(applied(Branch26, 0x9400_0000, 0x1008, 0x1000), Some(0x97ff_fffe));
        assert_eq!(applied(Branch26, 0x1400_0000, 0, 1 << 27), None);
        assert_eq!(applied(Branch26, 0x1400_0000, 1 << 27, 0), Some(0x1600_0000));
        assert_eq!(applied(Page21, 0x9000_0003, 0x1ffc, 0x5010), Some(0x9000_0023));
        assert_eq!(applied(Page21, 0x9000_0003, 0x5010, 0x4fff), Some(0xf0ff_ffe3));
        assert_eq!(applied(Page21, 0x9000_0000, 0, 1 << 32), None);
        assert_eq!(applied(Low12, 0x9100_0063, 0, 0x5123), Some(0x9104_8c63));
        assert_eq!(applied(Low12, 0xf940_0063, 0, 0x5128), Some(0xf940_9463));
        assert_eq!(applied(Low12, 0x3dc0_0063, 0, 0x5120), Some(0x3dc0_4863));
        assert_eq!(applied(Low12, 0xfd40_0063, 0, 0x5128), Some(0xfd40_9463));
        assert_eq!(applied(Low12, 0xf940_0063, 0, 0x5124), None);
    }
}
