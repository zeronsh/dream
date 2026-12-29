mod target;

use dream_base::Span;
use dream_ir::{FuncId, Sym, TrapCode};
pub use target::{Arch, Form, Os, Target};

pub const EXTERN_PREFIX: &str = "extern.";
pub const EXPORT_PREFIX: &str = "export.";
pub const MAY_BE_MISSING: char = '?';
pub const THREAD_SLOT: i32 = -8;
pub const SELECTORS: &str = "objc selector";
pub const CELLS_OF_JAVA: &str = "jni";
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

pub const FRAME_FROM_S0: u32 = 1 << 31;
const EXTRA_STACK_AT: u32 = 25;
const SMALL_EXTRA_STACK: u32 = 32;
const LARGE_EXTRA_STACK: u32 = 2048;

pub fn extra_stack(bytes: u32) -> (u32, u32) {
    let units = bytes.div_ceil(SMALL_EXTRA_STACK);
    if units < 32 {
        return (units * SMALL_EXTRA_STACK, units << EXTRA_STACK_AT);
    }
    let units = bytes.div_ceil(LARGE_EXTRA_STACK);
    assert!(units <= 32, "assembly uses more of the stack than it may");
    (units * LARGE_EXTRA_STACK, (units + 31) << EXTRA_STACK_AT)
}
pub fn extra_stack_of(unwind: u32) -> u32 {
    match unwind >> EXTRA_STACK_AT & 63 {
        n @ 0..32 => n * SMALL_EXTRA_STACK,
        n => (n - 31) * LARGE_EXTRA_STACK,
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Height(pub u32);
impl Height {
    pub const BODY: Height = Height(0);
    pub const UNKNOWN: Height = Height(2);
    pub const CALLER: Height = Height(3);
    pub const fn below(bytes: u32) -> Height {
        Height(bytes)
    }
    pub const fn from_caller(bytes: u32) -> Height {
        Height(bytes | 1)
    }
    pub fn is_unknown(self) -> bool {
        self == Height::UNKNOWN
    }
    pub fn bytes_from_caller(self) -> Option<u32> {
        (self.0 & 1 != 0).then_some(self.0 & !3)
    }
    pub fn bytes_below(self) -> u32 {
        self.0
    }
}
pub fn put_height(heights: &mut Vec<(u32, Height)>, at: u32, height: Height) {
    heights.pop_if(|l| l.0 == at);
    if heights.last().map_or(Height::BODY, |l| l.1) != height {
        heights.push((at, height));
    }
}

pub fn cut_heights(heights: &mut Vec<(u32, Height)>, from: u32, to: u32) {
    let kept = heights.partition_point(|h| h.0 <= from);
    let last = heights.drain(kept..).last();
    if let Some((_, height)) = last {
        put_height(heights, to, height);
    }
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
    pub heights: Vec<(u32, Height)>,
    pub whole: Vec<(u32, u32)>,
    pub callees: Vec<FuncId>,
    pub has_indirect_calls: bool,
    pub asks_system: bool,
    pub looks_outside: bool,
    pub makes_no_texts: bool,
    pub clobbers: u64,
    pub knows_slots: bool,
    pub slots: Vec<Option<(i32, u32)>>,
    pub endings: Option<Box<Endings>>,
}

impl Code {
    pub const USUAL_ALIGN_LOG2: u8 = 4;
    pub const LEAST_ALIGN_LOG2: u8 = 2;

    pub fn at_a_multiple_of(mut self, log2: u8, is_cold: bool) -> Code {
        if log2 > 0 {
            let usual = if self.align_log2 > 0 || is_cold { self.align_log2.max(Code::LEAST_ALIGN_LOG2) } else { Code::USUAL_ALIGN_LOG2 };
            self.align_log2 = log2.max(usual);
        }
        self
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Endings {
    pub jumps: Vec<Jump>,
    pub ends: Vec<End>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Jump {
    pub field: u32,
    pub target: u32,
    pub is_wide: bool,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct End {
    pub at: u32,
    pub steps: Vec<u8>,
}

pub fn distance_in(word: u32) -> Option<(u32, u32)> {
    match word {
        w if w >> 26 & 31 == 0b00101 => Some((0, 26)),
        w if w >> 24 == 0x54 || w >> 25 & 63 == 0b011010 => Some((5, 19)),
        w if w >> 25 & 63 == 0b011011 => Some((5, 14)),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug)]
pub struct WayOut {
    from: u32,
    to: u32,
    goes_on: (u32, u32),
}
impl WayOut {
    pub fn whole(from: u32, to: u32) -> WayOut {
        WayOut { from, to, goes_on: (to, to) }
    }
    fn shared(self, words: &[u32], own: &[u32]) -> (u32, u32) {
        let (last, first) = (&words[self.goes_on.0 as usize..self.goes_on.1 as usize], &words[self.from as usize..self.to as usize]);
        let n = own.iter().rev().zip(last.iter().rev().chain(first.iter().rev())).take_while(|(a, b)| a == b).count() as u32;
        (n, if n <= last.len() as u32 { self.goes_on.1 - n } else { self.to - (n - last.len() as u32) })
    }
    pub fn best(all: &[WayOut], words: &[u32], own: &[u32]) -> Option<(u32, u32)> {
        all.iter().map(|w| w.shared(words, own)).max_by_key(|x| (x.0, std::cmp::Reverse(x.1))).filter(|x| x.0 > 0)
    }
    pub fn cut(from: u32, to: u32, at: u32, n: u32) -> WayOut {
        WayOut { from, to, goes_on: (at, at + n) }
    }
}

pub struct Tail {
    pub alone: Option<Label>,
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
    FarCall,
    FarPair,
    Jump21,
    Shortcut19,
    Shortcut14,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelocTarget {
    Sym(Sym),
    Rodata(u32),
    Code(u32),
    ThreadSlot,
    TrapOfLibrary,
}

impl RelocKind {
    pub const ALL: [RelocKind; 11] = [RelocKind::Pc32, RelocKind::Abs32, RelocKind::Abs64, RelocKind::Branch26, RelocKind::Page21, RelocKind::Low12, RelocKind::FarCall, RelocKind::FarPair, RelocKind::Jump21, RelocKind::Shortcut19, RelocKind::Shortcut14];

    pub fn is_shortcut(self) -> bool {
        matches!(self, RelocKind::Shortcut19 | RelocKind::Shortcut14)
    }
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
            RelocKind::FarCall | RelocKind::FarPair => {
                let low = (distance as i32) << 20 >> 20;
                let second = u32::from_le_bytes(field[4..8].try_into().unwrap());
                let stores = matches!(second & 0x7f, 0x23 | 0x27);
                let placed = if stores { second & 0x01ff_f07f | (low as u32 & 31) << 7 | (low as u32 >> 5) << 25 } else { second & 0xf_ffff | (low as u32) << 20 };
                field[4..8].copy_from_slice(&placed.to_le_bytes());
                (old & 0xfff | (distance as u32).wrapping_sub(low as u32), i32::try_from(distance.wrapping_add(0x800)).is_ok())
            }
            RelocKind::Jump21 => {
                let v = distance as u32;
                let field = (v >> 12 & 255) << 12 | (v >> 11 & 1) << 20 | (v >> 1 & 1023) << 21 | (v >> 20 & 1) << 31;
                (old & 0xfff | field, distance & 1 == 0 && (-(1 << 20)..1 << 20).contains(&distance))
            }
            RelocKind::Shortcut19 | RelocKind::Shortcut14 => {
                let bits = if self == RelocKind::Shortcut19 { 19 } else { 14 };
                let (words, mask) = (distance >> 2, (1u32 << bits) - 1);
                let reaches = distance & 3 == 0 && (-(1i64 << (bits - 1))..1 << (bits - 1)).contains(&words);
                (if reaches { old & !(mask << 5) | (words as u32 & mask) << 5 } else { old }, true)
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
        assert_eq!(applied(Shortcut19, 0x5400_0041, 0x1000, 0x1800), Some(0x5400_4001));
        assert_eq!(applied(Shortcut19, 0x5400_0041, 0x1000, 0xffc), Some(0x54ff_ffe1));
        assert_eq!(applied(Shortcut19, 0x5400_0041, 0, (1 << 20) - 4), Some(0x547f_ffe1));
        assert_eq!(applied(Shortcut19, 0x5400_0041, 0, 1 << 20), Some(0x5400_0041));
        assert_eq!(applied(Shortcut19, 0xb400_0045, 1 << 20, 0), Some(0xb480_0005));
        assert_eq!(applied(Shortcut14, 0x3728_0045, 0x1000, 0xffc), Some(0x372f_ffe5));
        assert_eq!(applied(Shortcut14, 0x3728_0045, 0, 0x7ffc), Some(0x372b_ffe5));
        assert_eq!(applied(Shortcut14, 0x3728_0045, 0, 0x8000), Some(0x3728_0045));
        assert_eq!(applied(Jump21, 0x0000_00ef, 0x1000, 0x1802), Some(0x0030_00ef));
        assert_eq!(applied(Jump21, 0x0000_006f, 0x1000, 0xffe), Some(0xffff_f06f));
        assert_eq!(applied(Jump21, 0x0000_006f, 0, 1 << 20), None);
        assert_eq!(applied(Jump21, 0x0000_006f, 1 << 20, 0), Some(0x8000_006f));
        let pair = |second: u32, place: u64, value: i64| {
            let mut field = [0x97u32.to_le_bytes(), second.to_le_bytes()].concat();
            FarPair.apply(&mut field, place, value).then(|| [0, 4].map(|k| u32::from_le_bytes(field[k..k + 4].try_into().unwrap())))
        };
        assert_eq!(pair(0x0000_80e7, 0x1000, 0x2804), Some([0x2097, 0x8040_80e7]));
        assert_eq!(pair(0x0000_b023, 0x2000, 0x1ff8), Some([0x97, 0xfe00_bc23]));
        assert_eq!(pair(0x0000_80e7, 0, 0x7fff_f7ff), Some([0x7fff_f097, 0x7ff0_80e7]));
        assert_eq!(pair(0x0000_80e7, 0, 0x7fff_f800), None);
    }
}
