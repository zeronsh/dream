use crate::shared::{SharedLibrary, SymbolKind, Symbols};
use dream_base::FxHashMap;

const FAT: [u8; 4] = [0xca, 0xfe, 0xba, 0xbe];
const MAGIC: u32 = 0xfeed_facf;
const CPU_ARM64: u32 = 0x0100_000c;
const DYLIB: u32 = 6;
const LC_ID_DYLIB: u32 = 0xd;
const LC_REEXPORT_DYLIB: u32 = 0x8000_001f;
const LC_BUILD_VERSION: u32 = 0x32;
const LC_DYLD_INFO: u32 = 0x22;
const LC_DYLD_INFO_ONLY: u32 = 0x8000_0022;
const LC_DYLD_EXPORTS_TRIE: u32 = 0x8000_0033;
const LONGEST_NAME: usize = 1 << 16;

fn u32_at(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(bytes.get(at..at.checked_add(4)?)?.try_into().ok()?))
}
fn text_at(bytes: &[u8]) -> Option<&str> {
    std::str::from_utf8(&bytes[..bytes.iter().position(|b| *b == 0)?]).ok()
}
fn number(bytes: &[u8], at: &mut usize) -> Option<u64> {
    let mut value = 0u64;
    for shift in (0..64).step_by(7) {
        let byte = *bytes.get(*at)?;
        *at += 1;
        value |= ((byte & 0x7f) as u64) << shift;
        if byte & 0x80 == 0 {
            return Some(value);
        }
    }
    None
}

fn slice_for_arm(bytes: &[u8]) -> Option<&[u8]> {
    if !bytes.starts_with(&FAT) {
        return Some(bytes);
    }
    let word = |at: usize| Some(u32::from_be_bytes(bytes.get(at..at + 4)?.try_into().ok()?));
    (0..word(4)?.min(64) as usize).find_map(|i| {
        let at = 8 + i * 20;
        let (start, size) = (word(at + 8)? as usize, word(at + 12)? as usize);
        (word(at)? == CPU_ARM64).then(|| bytes.get(start..start.checked_add(size)?)).flatten()
    })
}

fn exports(trie: &[u8]) -> Option<FxHashMap<Box<str>, (SymbolKind, u16)>> {
    let mut known = FxHashMap::default();
    let mut work = vec![(0usize, String::new())];
    let mut visited = 0;
    while let Some((node, name)) = work.pop() {
        visited += 1;
        if visited > trie.len() || name.len() > LONGEST_NAME {
            return None;
        }
        let mut at = node;
        let size = number(trie, &mut at)? as usize;
        if size > 0
            && let Some(symbol) = name.strip_prefix('_')
        {
            known.insert(symbol.into(), (SymbolKind::Function, 0));
        }
        at = at.checked_add(size)?;
        let children = *trie.get(at)?;
        at += 1;
        for _ in 0..children {
            let label = text_at(trie.get(at..)?)?;
            at += label.len() + 1;
            work.push((number(trie, &mut at)? as usize, format!("{name}{label}")));
        }
    }
    Some(known)
}

pub fn read(name: &str, file: &str, bytes: &[u8]) -> Option<SharedLibrary> {
    let bytes = slice_for_arm(bytes)?;
    if u32_at(bytes, 0)? != MAGIC || u32_at(bytes, 4)? != CPU_ARM64 || u32_at(bytes, 12)? != DYLIB {
        return None;
    }
    let mut l = SharedLibrary { symbols: Symbols::Table(FxHashMap::default()), ..SharedLibrary::unchecked(name, file) };
    let mut at = 32;
    for _ in 0..u32_at(bytes, 16)? {
        let (command, size) = (u32_at(bytes, at)?, u32_at(bytes, at + 4)? as usize);
        let whole = bytes.get(at..at.checked_add(size.max(8))?)?;
        let part = |from: usize| {
            let (start, size) = (u32_at(whole, from)? as usize, u32_at(whole, from + 4)? as usize);
            bytes.get(start..start.checked_add(size)?)
        };
        let text = |whole: &[u8]| text_at(whole.get(u32_at(whole, 8)? as usize..)?).map(str::to_owned);
        match command {
            LC_ID_DYLIB => {
                l.file = text(whole)?;
                l.current = [u32_at(whole, 16)?, u32_at(whole, 20)?];
            }
            LC_BUILD_VERSION => l.platform = l.platform.or(Some(u32_at(whole, 8)?)),
            LC_REEXPORT_DYLIB => l.reexported.push(text(whole)?),
            LC_DYLD_EXPORTS_TRIE if !part(8)?.is_empty() => l.symbols = Symbols::Table(exports(part(8)?)?),
            LC_DYLD_INFO | LC_DYLD_INFO_ONLY if !part(40)?.is_empty() => l.symbols = Symbols::Table(exports(part(40)?)?),
            _ => {}
        }
        at += whole.len();
    }
    Some(l)
}
