use crate::{SharedLibrary, SymbolKind};

const MACHINE: u16 = 0x8664;
const PLACE_IN_IMAGE: u16 = 3;
const PART_OF_TABLE: u8 = 104;
const OUTSIDE: u8 = 2;
const WITHIN: u8 = 3;
const TABLE: u32 = 0xc030_0040;
const POINTERS: u32 = 0xc040_0040;
const TEXTS: u32 = 0xc020_0040;
const SECTION_SIZE: usize = 40;
const SYMBOL_SIZE: usize = 18;
const RELOCATION_SIZE: usize = 10;
const HEADER_OF_MEMBER: usize = 60;
const LONGEST_NAME: usize = 15;
const NULL_DESCRIPTOR: &str = "__NULL_IMPORT_DESCRIPTOR";
const AS_DATA: u16 = 1;
const BY_NAME: u16 = 1 << 2;

struct Part<'a> {
    name: &'a str,
    flags: u32,
    bytes: Vec<u8>,
    places: &'a [(u32, u32)],
}

fn object(parts: &[Part<'_>], symbols: &[(&str, u8, u16)]) -> Vec<u8> {
    let first = 20 + parts.len() * SECTION_SIZE;
    let size_of = |p: &Part<'_>| p.bytes.len() + p.places.len() * RELOCATION_SIZE;
    let table = first + parts.iter().map(size_of).sum::<usize>();
    let mut out = [MACHINE, parts.len() as u16].map(u16::to_le_bytes).concat();
    out.extend([0, table as u32, symbols.len() as u32, 0].map(u32::to_le_bytes).concat());
    let mut at = first;
    for p in parts {
        let places = if p.places.is_empty() { 0 } else { at + p.bytes.len() };
        out.extend(short(p.name));
        out.extend([0, 0, p.bytes.len() as u32, at as u32, places as u32, 0].map(u32::to_le_bytes).concat());
        out.extend([p.places.len() as u16, 0].map(u16::to_le_bytes).concat());
        out.extend(p.flags.to_le_bytes());
        at += size_of(p);
    }
    for p in parts {
        out.extend(&p.bytes);
        for (offset, symbol) in p.places {
            out.extend([*offset, *symbol].map(u32::to_le_bytes).concat());
            out.extend(PLACE_IN_IMAGE.to_le_bytes());
        }
    }
    let mut names = vec![];
    for (name, class, section) in symbols {
        if name.len() <= 8 {
            out.extend(short(name));
        } else {
            out.extend([0, 4 + names.len() as u32].map(u32::to_le_bytes).concat());
            names.extend(name.bytes().chain([0]));
        }
        out.extend(0u32.to_le_bytes());
        out.extend([*section, 0].map(u16::to_le_bytes).concat());
        out.extend([*class, 0]);
    }
    debug_assert_eq!(out.len(), table + symbols.len() * SYMBOL_SIZE);
    out.extend((4 + names.len() as u32).to_le_bytes());
    out.extend(names);
    out
}

fn short(name: &str) -> [u8; 8] {
    let mut field = [0; 8];
    field[..name.len()].copy_from_slice(name.as_bytes());
    field
}

fn descriptor(file: &str, own: &str, end_of_slots: &str) -> Vec<u8> {
    const PLACES: [(u32, u32); 3] = [(0, 3), (12, 2), (16, 4)];
    let table = Part { name: ".idata$2", flags: TABLE, bytes: vec![0; 20], places: &PLACES };
    let mut text: Vec<u8> = file.bytes().chain([0]).collect();
    text.resize(text.len().next_multiple_of(2), 0);
    let name = Part { name: ".idata$6", flags: TEXTS, bytes: text, places: &[] };
    let symbols = [(own, OUTSIDE, 1), (".idata$2", PART_OF_TABLE, 1), (".idata$6", WITHIN, 2), (".idata$4", PART_OF_TABLE, 0), (".idata$5", PART_OF_TABLE, 0), (NULL_DESCRIPTOR, OUTSIDE, 0), (end_of_slots, OUTSIDE, 0)];
    object(&[table, name], &symbols)
}

fn import(file: &str, symbol: &str, hint: u16, kind: SymbolKind) -> Vec<u8> {
    let how = BY_NAME | if kind == SymbolKind::Data { AS_DATA } else { 0 };
    let mut out = [0, 0xffff, 0, MACHINE].map(u16::to_le_bytes).concat();
    out.extend([0, (symbol.len() + file.len() + 2) as u32].map(u32::to_le_bytes).concat());
    out.extend([hint, how].map(u16::to_le_bytes).concat());
    out.extend(symbol.bytes().chain([0]).chain(file.bytes()).chain([0]));
    out
}

pub fn is_import_library(file: &[u8]) -> Option<bool> {
    const START: &[u8] = b"!<arch>\n";
    const MARK: &[u8] = b"__IMPORT_DESCRIPTOR_";
    let index = file.strip_prefix(START)?;
    let size: usize = std::str::from_utf8(index.get(48..58)?).ok()?.trim_end().parse().ok()?;
    Some(index.get(HEADER_OF_MEMBER..)?.get(..size)?.windows(MARK.len()).any(|w| w == MARK))
}

pub fn import_library(file: &str, library: &[u8]) -> Option<Vec<u8>> {
    let library = SharedLibrary::read_of_windows(file, file, library)?;
    let mut exports: Vec<(&str, SymbolKind)> = library.known().collect();
    exports.sort_unstable_by_key(|e| e.0);
    let stem = file.rsplit_once('.').map_or(file, |f| f.0);
    let (own, end_of_slots) = (format!("__IMPORT_DESCRIPTOR_{stem}"), format!("\x7f{stem}_NULL_THUNK_DATA"));
    let empty = |name, bytes, flags| Part { name, flags, bytes: vec![0; bytes], places: &[] };
    let mut members = vec![
        descriptor(file, &own, &end_of_slots),
        object(&[empty(".idata$3", 20, TABLE)], &[(NULL_DESCRIPTOR, OUTSIDE, 1)]),
        object(&[empty(".idata$5", 8, POINTERS), empty(".idata$4", 8, POINTERS)], &[(&end_of_slots, OUTSIDE, 1)]),
    ];
    let mut symbols = vec![(own.clone(), 0), (NULL_DESCRIPTOR.into(), 1), (end_of_slots.clone(), 2)];
    for (hint, (name, kind)) in exports.iter().enumerate() {
        symbols.push((format!("__imp_{name}"), members.len()));
        if *kind == SymbolKind::Function {
            symbols.push((name.to_string(), members.len()));
        }
        members.push(import(file, name, hint as u16, *kind));
    }
    symbols.sort_unstable();
    Some(archive(file, &members, &symbols))
}

pub(crate) fn archive(file: &str, members: &[Vec<u8>], symbols: &[(String, usize)]) -> Vec<u8> {
    let texts: Vec<u8> = symbols.iter().flat_map(|s| s.0.bytes().chain([0])).collect();
    let long_names: Vec<u8> = if file.len() > LONGEST_NAME { file.bytes().chain([0]).collect() } else { vec![] };
    let whole = |size: usize| HEADER_OF_MEMBER + size.next_multiple_of(2);
    let first_index = 4 + symbols.len() * 4 + texts.len();
    let second_index = 4 + members.len() * 4 + 4 + symbols.len() * 2 + texts.len();
    let mut at = b"!<arch>\n".len() + whole(first_index) + whole(second_index) + if long_names.is_empty() { 0 } else { whole(long_names.len()) };
    let mut places = vec![];
    for m in members {
        places.push(at as u32);
        at += whole(m.len());
    }
    let count = symbols.len() as u32;
    let mut first = count.to_be_bytes().to_vec();
    first.extend(symbols.iter().flat_map(|s| places[s.1].to_be_bytes()));
    first.extend(&texts);
    let mut second = (members.len() as u32).to_le_bytes().to_vec();
    second.extend(places.iter().flat_map(|p| p.to_le_bytes()));
    second.extend(count.to_le_bytes());
    second.extend(symbols.iter().flat_map(|s| (s.1 as u16 + 1).to_le_bytes()));
    second.extend(&texts);
    let mut out = b"!<arch>\n".to_vec();
    let mut put = |name: &str, bytes: &[u8]| {
        out.extend(format!("{name:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", 0, 0, 0, 644, bytes.len()).bytes());
        out.extend(bytes);
        out.resize(out.len().next_multiple_of(2), b'\n');
    };
    put("/", &first);
    put("/", &second);
    if !long_names.is_empty() {
        put("//", &long_names);
    }
    let name = if long_names.is_empty() { format!("{file}/") } else { "/0".into() };
    members.iter().for_each(|m| put(&name, m));
    out
}
