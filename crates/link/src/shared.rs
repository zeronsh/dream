use crate::dylib;
use crate::stubs::Stubs;
use dream_base::FxHashMap;

const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PHDR_SIZE: usize = 56;
const SYMBOL_SIZE: usize = 24;
const SHARED_OBJECT: u16 = 3;
const X86_64: u16 = 62;
const HIDDEN: u16 = 0x8000;
const FIRST_NAMED_VERSION: u16 = 2;
const ANY_VERSION: u32 = 1 << 16;

const DT_HASH: u64 = 4;
const DT_STRTAB: u64 = 5;
const DT_SYMTAB: u64 = 6;
const DT_STRSZ: u64 = 10;
const DT_SONAME: u64 = 14;
const DT_GNU_HASH: u64 = 0x6fff_fef5;
const DT_VERSYM: u64 = 0x6fff_fff0;
const DT_VERDEF: u64 = 0x6fff_fffc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolKind {
    Function,
    Data,
}

#[derive(Clone, Debug, Default)]
pub enum Symbols {
    #[default]
    Unknown,
    Table(FxHashMap<Box<str>, (SymbolKind, u16)>),
    Stubs(Stubs),
    Asked(usize, fn(usize, &str) -> bool),
}

#[derive(Clone, Debug, Default)]
pub struct SharedLibrary {
    pub name: String,
    pub file: String,
    pub(crate) symbols: Symbols,
    pub(crate) versions: Vec<(u16, String)>,
    pub(crate) current: [u32; 2],
    pub reexported: Vec<String>,
    pub also: Vec<SharedLibrary>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Found<'a> {
    pub kind: SymbolKind,
    pub version: Option<&'a str>,
}

struct Image<'a> {
    bytes: &'a [u8],
    segments: Vec<[u64; 3]>,
}
impl<'a> Image<'a> {
    fn get<const N: usize>(&self, at: usize) -> Option<[u8; N]> {
        self.bytes.get(at..at.checked_add(N)?)?.try_into().ok()
    }
    fn u16(&self, at: usize) -> Option<u16> {
        self.get(at).map(u16::from_le_bytes)
    }
    fn u32(&self, at: usize) -> Option<u32> {
        self.get(at).map(u32::from_le_bytes)
    }
    fn u64(&self, at: usize) -> Option<u64> {
        self.get(at).map(u64::from_le_bytes)
    }
    fn at(&self, address: u64) -> Option<usize> {
        let [start, _, offset] = self.segments.iter().find(|s| (s[0]..s[0].saturating_add(s[1])).contains(&address))?;
        usize::try_from((address - start).checked_add(*offset)?).ok()
    }
    fn text(&self, at: usize, end: usize) -> Option<&'a str> {
        let rest = self.bytes.get(at..end.min(self.bytes.len()))?;
        std::str::from_utf8(&rest[..rest.iter().position(|b| *b == 0)?]).ok()
    }
}

fn count_of_symbols(image: &Image<'_>, hash: Option<usize>, gnu: Option<usize>) -> Option<usize> {
    if let Some(at) = hash {
        return image.u32(at + 4).map(|n| n as usize);
    }
    let at = gnu?;
    let [buckets, first, words] = [0, 4, 8].map(|o| image.u32(at + o).map(|n| n as usize));
    let (buckets, first, words) = (buckets?, first?, words?);
    let table = at.checked_add(16)?.checked_add(words.checked_mul(8)?)?;
    let chains = table.checked_add(buckets.checked_mul(4)?)?;
    let mut last = 0;
    for b in 0..buckets {
        last = last.max(image.u32(table + b * 4)? as usize);
    }
    if last < first {
        return Some(first);
    }
    while image.u32(chains + (last - first) * 4)? & 1 == 0 {
        last += 1;
    }
    Some(last + 1)
}

impl SharedLibrary {
    pub fn unchecked(name: &str, file: &str) -> SharedLibrary {
        SharedLibrary { name: name.into(), file: file.into(), current: [ANY_VERSION; 2], ..Default::default() }
    }
    pub fn asked(name: &str, file: &str, handle: usize, has: fn(usize, &str) -> bool) -> SharedLibrary {
        SharedLibrary { symbols: Symbols::Asked(handle, has), ..SharedLibrary::unchecked(name, file) }
    }
    pub fn of_stubs(name: &str, text: String) -> Option<SharedLibrary> {
        let s = Stubs::read(text)?;
        Some(SharedLibrary { file: s.install_name.clone(), current: s.versions, reexported: s.reexported.clone(), symbols: Symbols::Stubs(s), ..SharedLibrary::unchecked(name, "") })
    }

    pub fn read(name: &str, file: &str, bytes: &[u8]) -> Option<SharedLibrary> {
        if !bytes.starts_with(b"\x7fELF") {
            return dylib::read(name, file, bytes);
        }
        let mut image = Image { bytes, segments: vec![] };
        if !bytes.starts_with(&[0x7f, b'E', b'L', b'F', 2, 1]) || image.u16(16)? != SHARED_OBJECT || image.u16(18)? != X86_64 {
            return None;
        }
        let (headers, count) = (image.u64(32)? as usize, image.u16(56)? as usize);
        let mut dynamic = None;
        for i in 0..count {
            let at = headers.checked_add(i * PHDR_SIZE)?;
            let [offset, address, _, size] = [8, 16, 24, 32].map(|o| image.u64(at + o));
            match image.u32(at)? {
                PT_LOAD => image.segments.push([address?, size?, offset?]),
                PT_DYNAMIC => dynamic = Some((offset? as usize, size? as usize)),
                _ => {}
            }
        }
        let (start, size) = dynamic?;
        let mut entries: FxHashMap<u64, u64> = FxHashMap::default();
        for i in 0..size / 16 {
            let at = start.checked_add(i * 16)?;
            let tag = image.u64(at)?;
            if tag == 0 {
                break;
            }
            entries.insert(tag, image.u64(at + 8)?);
        }
        let place = |tag: u64| entries.get(&tag).and_then(|a| image.at(*a));
        let (texts, symbols) = (place(DT_STRTAB)?, place(DT_SYMTAB)?);
        let end = texts.checked_add(*entries.get(&DT_STRSZ)? as usize)?;
        let text = |offset: u64| image.text(texts.checked_add(offset as usize)?, end);
        let count = count_of_symbols(&image, place(DT_HASH), place(DT_GNU_HASH))?;
        let versions_of_symbols = place(DT_VERSYM);
        let mut versions = vec![];
        let mut next = place(DT_VERDEF);
        while let Some(at) = next {
            let index = image.u16(at + 4)? & !HIDDEN;
            let first_name = at + image.u32(at + 12)? as usize;
            if index >= FIRST_NAMED_VERSION {
                versions.push((index, text(image.u32(first_name)? as u64)?.to_string()));
            }
            let step = image.u32(at + 16)? as usize;
            next = (step > 0).then_some(at + step);
        }
        let mut known = FxHashMap::default();
        for i in 1..count {
            let at = symbols.checked_add(i.checked_mul(SYMBOL_SIZE)?)?;
            let (offset, info, section) = (image.u32(at)?, image.get::<1>(at + 4)?[0], image.u16(at + 6)?);
            let (binding, kind) = (info >> 4, info & 15);
            let kind = match kind {
                2 | 10 => SymbolKind::Function,
                0 | 1 | 5 => SymbolKind::Data,
                _ => continue,
            };
            if section == 0 || !matches!(binding, 1 | 2 | 10) {
                continue;
            }
            let version = versions_of_symbols.map_or(Some(1), |v| image.u16(v + i * 2))?;
            if version & HIDDEN == 0
                && let Some(name) = text(offset as u64)
            {
                known.insert(name.into(), (kind, version));
            }
        }
        let own = entries.get(&DT_SONAME).and_then(|o| text(*o));
        Some(SharedLibrary { name: name.into(), file: own.unwrap_or(file).into(), symbols: Symbols::Table(known), versions, ..Default::default() })
    }

    pub fn is_checked(&self) -> bool {
        !matches!(self.symbols, Symbols::Unknown)
    }
    pub fn named(self, name: &str) -> SharedLibrary {
        SharedLibrary { name: name.into(), ..self }
    }
    pub fn knows_all(&self) -> bool {
        matches!(self.symbols, Symbols::Stubs(_))
    }
    pub fn find(&self, symbol: &str) -> Option<Found<'_>> {
        let is_there = match &self.symbols {
            Symbols::Unknown => true,
            Symbols::Asked(handle, has) => has(*handle, symbol),
            Symbols::Stubs(s) => s.has(symbol),
            Symbols::Table(symbols) => {
                if let Some((kind, version)) = symbols.get(symbol) {
                    return Some(Found { kind: *kind, version: self.versions.iter().find(|v| v.0 == *version).map(|v| &*v.1) });
                }
                false
            }
        };
        if is_there { Some(Found { kind: SymbolKind::Function, version: None }) } else { self.also.iter().find_map(|l| l.find(symbol)) }
    }
    pub fn functions(&self) -> impl Iterator<Item = &str> {
        let (table, stubs) = match &self.symbols {
            Symbols::Table(t) => (Some(t), None),
            Symbols::Stubs(s) => (None, Some(s)),
            _ => (None, None),
        };
        let of_table = table.into_iter().flatten().filter(|s| s.1.0 == SymbolKind::Function).map(|s| &**s.0);
        of_table.chain(stubs.into_iter().flat_map(Stubs::functions))
    }
}
