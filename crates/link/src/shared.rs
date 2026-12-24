use crate::dylib;
use crate::elf::machine;
use crate::stubs::Stubs;
use dream_base::FxHashMap;
use dream_obj::{Arch, Os, Target};

const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PHDR_SIZE: usize = 56;
const SYMBOL_SIZE: usize = 24;
const SHARED_OBJECT: u16 = 3;
const HIDDEN: u16 = 0x8000;
const FIRST_NAMED_VERSION: u16 = 2;
const ANY_VERSION: u32 = 1 << 16;

const PLACE_OF_HEADER: usize = 0x3c;
const PE_X86_64: u16 = 0x8664;
const PE_SECTION_SIZE: usize = 40;
const PLACE_OF_EXPORTS: usize = 24 + 112;
const EXECUTABLE: u32 = 0x2000_0000;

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
    pub(crate) platform: Option<u32>,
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
    pub fn of_stubs(name: &str, text: String, os: Os) -> Option<SharedLibrary> {
        let s = Stubs::read(text, os)?;
        Some(SharedLibrary { file: s.install_name.clone(), current: s.versions, reexported: s.reexported.clone(), symbols: Symbols::Stubs(s), ..SharedLibrary::unchecked(name, "") })
    }

    pub fn with_functions<'a>(name: &str, file: &str, functions: impl Iterator<Item = &'a str>) -> SharedLibrary {
        SharedLibrary { name: name.into(), file: file.into(), symbols: Symbols::Table(functions.map(|f| (f.into(), (SymbolKind::Function, 0))).collect()), ..Default::default() }
    }

    pub fn with_versions<'a>(name: &str, file: &str, versions: impl Iterator<Item = (&'a str, &'a str)>) -> SharedLibrary {
        let mut library = SharedLibrary::with_functions(name, file, std::iter::empty());
        let mut known = FxHashMap::default();
        for (i, (version, functions)) in versions.enumerate() {
            let index = FIRST_NAMED_VERSION + i as u16;
            library.versions.push((index, version.into()));
            known.extend(functions.split(' ').map(|f| (f.into(), (SymbolKind::Function, index))));
        }
        library.symbols = Symbols::Table(known);
        library
    }

    pub fn read(name: &str, file: &str, bytes: &[u8], arch: Arch) -> Option<SharedLibrary> {
        if !bytes.starts_with(b"\x7fELF") {
            return dylib::read(name, file, bytes);
        }
        let mut image = Image { bytes, segments: vec![] };
        if !bytes.starts_with(&[0x7f, b'E', b'L', b'F', 2, 1]) || image.u16(16)? != SHARED_OBJECT || image.u16(18)? != machine(arch).number {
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

    pub fn read_of_windows(name: &str, file: &str, bytes: &[u8]) -> Option<SharedLibrary> {
        let mut image = Image { bytes, segments: vec![] };
        let header = image.u32(PLACE_OF_HEADER)? as usize;
        if !bytes.starts_with(b"MZ") || bytes.get(header..header.checked_add(4)?)? != b"PE\0\0" || image.u16(header + 4)? != PE_X86_64 {
            return None;
        }
        let (count, optional) = (image.u16(header + 6)? as usize, image.u16(header + 20)? as usize);
        let sections = header + 24 + optional;
        let mut code = vec![];
        for at in (0..count).map(|i| sections + i * PE_SECTION_SIZE) {
            let [size, address, in_file, offset, flags] = [8, 12, 16, 20, 36].map(|o| image.u32(at + o));
            let (size, address) = (size? as u64, address? as u64);
            image.segments.push([address, size.min(in_file? as u64), offset? as u64]);
            if flags? & EXECUTABLE != 0 {
                code.push(address..address + size);
            }
        }
        let (table, size) = (image.u32(header + PLACE_OF_EXPORTS)? as u64, image.u32(header + PLACE_OF_EXPORTS + 4)? as u64);
        let mut known = FxHashMap::default();
        if table != 0 {
            let at = image.at(table)?;
            let [count, functions, names, numbers] = [24, 28, 32, 36].map(|o| image.u32(at + o));
            let count = count? as usize;
            let place = |table: Option<u32>| if count == 0 { Some(0) } else { image.at(table? as u64) };
            let (functions, names, numbers) = (place(functions)?, place(names)?, place(numbers)?);
            for i in 0..count {
                let place = image.at(image.u32(names + i * 4)? as u64)?;
                let address = image.u32(functions + image.u16(numbers + i * 2)? as usize * 4)? as u64;
                let is_function = (table..table + size).contains(&address) || code.iter().any(|c| c.contains(&address));
                if let Some(name) = image.text(place, bytes.len()) {
                    known.insert(name.into(), (if is_function { SymbolKind::Function } else { SymbolKind::Data }, 0));
                }
            }
        }
        Some(SharedLibrary { name: name.into(), file: file.into(), symbols: Symbols::Table(known), ..Default::default() })
    }

    pub fn runs_on(&self, target: Target) -> bool {
        self.platform.is_none_or(|p| p == crate::macho::platform(target)[0])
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
    pub fn holder(&self, symbol: &str) -> &SharedLibrary {
        self.also.iter().find(|l| self.knows(symbol).is_none() && l.find(symbol).is_some()).map_or(self, |l| l.holder(symbol))
    }
    pub fn find(&self, symbol: &str) -> Option<Found<'_>> {
        self.knows(symbol).or_else(|| self.also.iter().find_map(|l| l.find(symbol)))
    }
    fn knows(&self, symbol: &str) -> Option<Found<'_>> {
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
        is_there.then_some(Found { kind: SymbolKind::Function, version: None })
    }
    pub(crate) fn known(&self) -> impl Iterator<Item = (&str, SymbolKind)> {
        let table = if let Symbols::Table(t) = &self.symbols { Some(t) } else { None };
        table.into_iter().flatten().map(|s| (&**s.0, s.1.0))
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
