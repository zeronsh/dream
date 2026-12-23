mod macho;

use crate::dynamic::{LIBC, exported};
use crate::image::{Addresses, Home, Places, Plan, Position, fill, fill_globals, largest_alignment, plan, text_alignment};
use crate::elf::{EHDR_SIZE, SHDR_SIZE, SYMBOL_SIZE, Section, put_ehdr, put_shdr, put_symbol};
use crate::pieces::{Pieces, code_of};
use crate::{LinkError, Options, Program, start};
use dream_base::FxHashMap;
use dream_ir::{FuncId, Sym};
use dream_obj::{Os, RelocKind, RelocTarget, extern_of, may_be_missing};

const ET_REL: u16 = 1;
const X86_64: u16 = 62;
const MEMBER: &str = "dream.o/";

const SHT_PROGBITS: u32 = 1;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_NOBITS: u32 = 8;
const SHF_WRITE: u64 = 1;
const SHF_ALLOC: u64 = 2;
const SHF_EXEC: u64 = 4;
const SHF_INFO_LINK: u64 = 0x40;
const SHF_TLS: u64 = 0x400;

const R_64: u32 = 1;
const R_PC32: u32 = 2;
const R_PLT32: u32 = 4;
const R_GOTTPOFF: u32 = 22;
const R_PC64: u32 = 24;
const RELOCATION_SIZE: usize = 24;

const FUNCTION: u8 = 2;
const SECTION: u8 = 3;
const THREAD_LOCAL: u8 = 6;
const GLOBAL: u8 = 1 << 4;
const WEAK: u8 = 2 << 4;

const TEXT: u16 = 1;
const THREAD_SLOT_SECTION: u16 = 6;
const SECTIONS_IN_MEMORY: usize = 6;
const HOMES: [u16; 4] = [2, 3, 4, 5];
const THREAD_SLOT_SYMBOL: u32 = SECTIONS_IN_MEMORY as u32;

struct Relocations(Vec<u8>);
impl Relocations {
    fn add(&mut self, offset: u64, kind: u32, symbol: u32, addend: i64) {
        self.0.extend([offset, (symbol as u64) << 32 | kind as u64, addend as u64].map(u64::to_le_bytes).concat());
    }
}

struct Symbols {
    table: Vec<u8>,
    names: Vec<u8>,
}
impl Symbols {
    fn add(&mut self, name: &str, kind: u8, section: u16, value: u64, size: u64) -> u32 {
        let at = if name.is_empty() { 0 } else { self.names.len() as u32 };
        if !name.is_empty() {
            self.names.extend(name.as_bytes());
            self.names.push(0);
        }
        let start = self.table.len();
        self.table.resize(start + SYMBOL_SIZE, 0);
        put_symbol(&mut self.table[start..], at, kind, section, value, size);
        (start / SYMBOL_SIZE) as u32
    }
}

pub fn link(p: &Program<'_>, pieces: &Pieces, options: Options) -> Result<Vec<u8>, LinkError> {
    let plan = plan(p, pieces, |g| if g.relocs.is_empty() { Home::Readonly } else { Home::Rebased })?;
    let exports = exported(p, &plan);
    let names: Vec<&str> = exports.iter().map(|e| &*e.0).collect();
    Ok(match p.target.os {
        Os::MacOs => macho::archive(&names, &macho::object(p, pieces, options, &plan)?),
        _ => archive(&names, &object(p, pieces, options, &plan, &exports)?),
    })
}

fn archive(names: &[&str], object: &[u8]) -> Vec<u8> {
    let header = |name: &str, size: usize| format!("{name:<16}{:<12}{:<6}{:<6}{:<8}{size:<10}`\n", 0, 0, 0, 644).into_bytes();
    let texts: usize = names.iter().map(|n| n.len() + 1).sum();
    let index_size = (4 + 4 * names.len() + texts).next_multiple_of(2);
    let mut out = b"!<arch>\n".to_vec();
    let member = out.len() + 60 + index_size;
    out.extend(header("/", index_size));
    let index_at = out.len();
    out.extend((names.len() as u32).to_be_bytes());
    names.iter().for_each(|_| out.extend((member as u32).to_be_bytes()));
    names.iter().for_each(|n| out.extend(n.bytes().chain([0])));
    out.resize(index_at + index_size, 0);
    out.extend(header(MEMBER, object.len()));
    out.extend(object);
    out.resize(out.len().next_multiple_of(2), b'\n');
    out
}

fn object(p: &Program<'_>, pieces: &Pieces, options: Options, plan: &Plan<'_>, exports: &[(String, FuncId)]) -> Result<Vec<u8>, LinkError> {
    let text = &plan.text;
    let alignment = largest_alignment(p, plan.live).max(64);
    let sizes = [Home::Readonly, Home::Rebased, Home::Writable, Home::Zeroed].map(|h| if h == Home::Readonly { plan.readonly_size } else { plan.globals.size(h) });
    let mut next = (EHDR_SIZE).next_multiple_of(4096);
    let text_at = next;
    next += text.size;
    let homes = sizes.map(|size| {
        let at = next.next_multiple_of(alignment);
        next = at + size;
        at
    });
    let slot = next.next_multiple_of(8);
    let in_file = homes[Home::Zeroed as usize];

    let mut symbols = Symbols { table: vec![0; SYMBOL_SIZE], names: vec![0] };
    for s in 1..SECTIONS_IN_MEMORY as u16 {
        symbols.add("", SECTION, s, 0, 0);
    }
    let thread_slot = symbols.add("dream_thread_slot", THREAD_LOCAL, THREAD_SLOT_SECTION, 0, 8);
    assert_eq!(thread_slot, THREAD_SLOT_SYMBOL);
    let start_size = start::code(p.target).len() as u64;
    let offsets: FxHashMap<FuncId, u64> = text.functions.iter().map(|f| (f.function, f.offset as u64)).collect();
    if options.symbols {
        symbols.add("dream_attach", FUNCTION, TEXT, 0, start_size);
        for f in &text.functions {
            symbols.add(&p.module.decls[f.function].name, FUNCTION, TEXT, f.offset as u64, pieces.shape(f.function).code as u64);
        }
    }
    let locals = symbols.table.len() / SYMBOL_SIZE;
    for (name, f) in exports {
        symbols.add(name, GLOBAL | FUNCTION, TEXT, offsets[f], pieces.shape(*f).code as u64);
    }
    let mut addresses = Addresses::new(p, 0, plan, text_at, homes);
    addresses.thread_slot = slot;
    let mut externs: FxHashMap<FuncId, u32> = FxHashMap::default();
    let mut known: FxHashMap<&str, u32> = FxHashMap::default();
    for f in &plan.live.externs {
        let name = &p.module.decls[*f].name;
        let (symbol, library) = extern_of(name).expect("imports have the prefix");
        let is_weak = may_be_missing(name);
        addresses.place(*f, text_at);
        if library == Some("") {
            continue;
        }
        let from = library.unwrap_or(LIBC);
        let found = p.needs.libraries.iter().find(|l| l.name == from).ok_or_else(|| LinkError::UnknownLibrary { library: from.into() })?;
        if !is_weak && found.find(symbol).is_none() {
            return Err(LinkError::UnknownSymbol { symbol: symbol.into(), library: from.into() });
        }
        externs.insert(*f, *known.entry(symbol).or_insert_with(|| symbols.add(symbol, if is_weak { WEAK } else { GLOBAL }, 0, 0, 0)));
    }

    let mut image = vec![0u8; in_file as usize];
    let places = start::Places {
        text: text_at,
        text_size: text.size,
        thread_block: homes[3],
        entry: 0,
        trap_table: homes[0] + plan.traps_in_readonly,
        file_names: homes[0] + plan.names_in_readonly,
        imports: 0,
        thread_slot: slot,
        makes_texts: true,
    };
    start::put(p.target, &places, &options, &mut image[text_at as usize..][..start_size as usize]);
    let position = |at: u64| Position { offset: at, address: at };
    fill(p, pieces, plan, &Places { text: position(text_at), readonly: position(homes[0]), lines: None, frames: None, symbol: None }, &addresses, &mut image)?;
    fill_globals(p, plan, &addresses, &mut image, homes, |_, _| {})?;

    let mut of_globals = vec![(0u16, 0u64); p.module.globals.len()];
    for &(id, home, at) in &plan.globals.homes {
        of_globals[id.0 as usize] = (HOMES[home as usize], at);
    }
    let mut in_text = Relocations(vec![]);
    for at in start::SLOTS_IN_LIBRARY {
        in_text.add(at - 4, R_GOTTPOFF, THREAD_SLOT_SYMBOL, -4);
    }
    let params = start_size - start::X86_64_LIBRARY_PARAMS as u64;
    for (i, (section, at)) in [(HOMES[3], 0), (HOMES[0], plan.traps_in_readonly), (HOMES[0], plan.names_in_readonly)].into_iter().enumerate() {
        let place = params + i as u64 * 8;
        in_text.add(place, R_PC64, section as u32, (at + place) as i64);
    }
    for f in &text.functions {
        let code = code_of(p, f.function);
        assert!(code.rodata_relocs.is_empty(), "libraries have no tables of addresses");
        for r in &code.relocs {
            let place = f.offset as u64 + r.offset as u64;
            assert!(r.kind == RelocKind::Pc32 || matches!(r.target, RelocTarget::Code(_)), "libraries have no absolute addresses in their code");
            match r.target {
                RelocTarget::Sym(Sym::Func(g)) => {
                    if let Some(symbol) = externs.get(&g) {
                        in_text.add(place, R_PLT32, *symbol, r.addend);
                    }
                }
                RelocTarget::Sym(Sym::Global(g)) => {
                    let (section, at) = of_globals[g.0 as usize];
                    in_text.add(place, R_PC32, section as u32, at as i64 + r.addend);
                }
                RelocTarget::Rodata(o) => in_text.add(place, R_PC32, HOMES[0] as u32, f.rodata as i64 + o as i64 + r.addend),
                RelocTarget::Code(_) => {}
                RelocTarget::ThreadSlot => in_text.add(place, R_GOTTPOFF, THREAD_SLOT_SYMBOL, r.addend),
            }
        }
    }
    let mut in_globals = [Home::Rebased, Home::Writable].map(|_| Relocations(vec![]));
    for &(id, home, at) in &plan.globals.homes {
        for &(offset, target, addend) in &p.module.globals[id].relocs {
            let list = &mut in_globals[home as usize - Home::Rebased as usize];
            let (symbol, base) = match target {
                Sym::Func(f) => externs.get(&f).map_or((TEXT as u32, offsets.get(&f).copied().unwrap_or(0)), |s| (*s, 0)),
                Sym::Global(g) => (of_globals[g.0 as usize].0 as u32, of_globals[g.0 as usize].1),
            };
            list.add(at + offset as u64, R_64, symbol, base as i64 + addend);
        }
    }

    let read = SHF_ALLOC;
    let memory = |name, kind, flags, at: u64, size, align| (Section { name, kind, flags, offset: at, size, align, ..Default::default() }, None);
    let [relocations, globals, writable] = [in_text.0, std::mem::take(&mut in_globals[0].0), std::mem::take(&mut in_globals[1].0)];
    let symbol_table = SECTIONS_IN_MEMORY as u32 + 5;
    let extra = |name, kind, bytes: Vec<u8>, align, link, info, entry_size: usize| {
        let flags = if kind == SHT_RELA { SHF_INFO_LINK } else { 0 };
        (Section { name, kind, flags, size: bytes.len() as u64, align, link, info, entry_size: entry_size as u64, ..Default::default() }, Some(bytes))
    };
    let mut sections = vec![
        (Section::default(), None),
        memory(".text", SHT_PROGBITS, read | SHF_EXEC, text_at, text.size, 1 << text_alignment(plan.live, pieces)),
        memory(".rodata", SHT_PROGBITS, read, homes[0], sizes[0], alignment),
        memory(".data.rel.ro", SHT_PROGBITS, read | SHF_WRITE, homes[1], sizes[1], alignment),
        memory(".data", SHT_PROGBITS, read | SHF_WRITE, homes[2], sizes[2], alignment),
        memory(".bss", SHT_NOBITS, read | SHF_WRITE, in_file, sizes[3], alignment),
        memory(".tbss", SHT_NOBITS, read | SHF_WRITE | SHF_TLS, in_file, 8, 8),
        extra(".rela.text", SHT_RELA, relocations, 8, symbol_table, TEXT as u32, RELOCATION_SIZE),
        extra(".rela.data.rel.ro", SHT_RELA, globals, 8, symbol_table, HOMES[1] as u32, RELOCATION_SIZE),
        extra(".rela.data", SHT_RELA, writable, 8, symbol_table, HOMES[2] as u32, RELOCATION_SIZE),
        extra(".note.GNU-stack", SHT_PROGBITS, vec![], 1, 0, 0, 0),
        extra(".symtab", SHT_SYMTAB, symbols.table, 8, symbol_table + 1, locals as u32, SYMBOL_SIZE),
        extra(".strtab", SHT_STRTAB, symbols.names, 1, 0, 0, 0),
    ];
    let mut names = vec![0u8];
    let mut name_offsets = vec![0];
    for name in sections[1..].iter().map(|s| s.0.name).chain([".shstrtab"]) {
        name_offsets.push(names.len() as u32);
        names.extend(name.as_bytes());
        names.push(0);
    }
    sections.push(extra(".shstrtab", SHT_STRTAB, names, 1, 0, 0, 0));
    for (s, bytes) in &mut sections {
        let Some(bytes) = bytes else { continue };
        image.resize(image.len().next_multiple_of(8), 0);
        s.offset = image.len() as u64;
        image.append(bytes);
    }
    image.resize(image.len().next_multiple_of(8), 0);
    let mut header = vec![];
    put_ehdr(&mut header, ET_REL, X86_64, 0, 0, sections.len(), image.len() as u64);
    header[54..56].fill(0);
    header[32..40].fill(0);
    image[..header.len()].copy_from_slice(&header);
    let mut table = Vec::with_capacity(sections.len() * SHDR_SIZE);
    sections.iter().zip(name_offsets).for_each(|(s, n)| put_shdr(&mut table, &s.0, n));
    image.extend(table);
    Ok(image)
}
