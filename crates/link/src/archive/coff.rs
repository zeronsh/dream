use crate::dynamic::exported;
use crate::image::{Addresses, Home, Places, Plan, Position, fill, fill_globals, largest_alignment, no_sections, text_alignment};
use crate::pe::{Imports, OFFSET_OF_WORDS, PLACE_OF_THREAD_BLOCK, SIZE_OF_THREAD_BLOCKS, Unwinding, WORD_OF_PROCESS};
use crate::pieces::{Pieces, code_of};
use crate::{LinkError, Options, Program, start};
use dream_base::FxHashMap;
use dream_ir::{FuncId, Sym};
use dream_obj::{RelocKind, RelocTarget};
use std::collections::BTreeSet;

const MACHINE: u16 = 0x8664;
const HEADER_SIZE: usize = 20;
const SECTION_SIZE: usize = 40;
const RELOCATION_SIZE: usize = 10;
const MOST_RELOCATIONS: usize = 0xffff;
const MOST_ALIGNED: u64 = 8192;

const CODE: u32 = 0x6000_0020;
const READONLY: u32 = 0x4000_0040;
const WRITABLE: u32 = 0xc000_0040;
const ONLY_ZEROS: u32 = 0xc000_0080;
const HAS_MORE_RELOCATIONS: u32 = 0x0100_0000;

const TO_POINTER: u16 = 1;
const TO_PLACE_IN_IMAGE: u16 = 3;
const TO_DISTANCE: u16 = 4;

const OUTSIDE: u8 = 2;
const WITHIN: u8 = 3;
const FUNCTION: u16 = 0x20;

const TEXT: usize = 0;
const RDATA: usize = 1;
const DATA: usize = 2;
const BSS: usize = 3;
const SHAPES: usize = 4;
const FUNCTIONS: usize = 5;
const THREADS: usize = 6;
const WHEN_LOADED: usize = 7;
const LIBRARIES: usize = 8;
const END_OF_LIBRARIES: usize = 9;
const LOOKUPS: usize = 10;
const SLOTS: usize = 11;
const NAMES: usize = 12;
const CALLED_THROUGH_POINTERS: usize = 13;
const SECTIONS: usize = 14;
const SECTION_NAMES: [&str; SECTIONS] = [".text", ".rdata", ".data", ".bss", ".xdata", ".pdata", ".tls$", ".CRT$XLB", ".idata$2", ".idata$3", ".idata$4", ".idata$5", ".idata$6", ".gfids$y"];
const INDEX_OF_THREADS: usize = SECTIONS;
const TABLE_OF_THREADS: usize = SECTIONS + 1;
const HOMES: [usize; 4] = [RDATA, RDATA, DATA, BSS];
const SIZE_OF_DESCRIPTOR: usize = 20;
const BLOCK_AFTER_OWN_WORD: usize = 16;
const IN_NO_SECTION: usize = 0xfffe;
const NAMES_WHAT_IS_CALLED_THROUGH_POINTERS: u64 = 0x800;

#[derive(Default)]
struct Section {
    flags: u32,
    align: u64,
    bytes: Vec<u8>,
    zeroed: u64,
    relocations: Vec<u8>,
}
impl Section {
    fn new(flags: u32, align: u64, bytes: Vec<u8>) -> Section {
        Section { flags, align, bytes, ..Section::default() }
    }
    fn relocate(&mut self, at: usize, kind: u16, symbol: usize, addend: i64) -> bool {
        let size = if kind == TO_POINTER { 8 } else { 4 };
        self.bytes[at..at + size].copy_from_slice(&addend.to_le_bytes()[..size]);
        self.relocations.extend([at as u32, symbol as u32].map(u32::to_le_bytes).concat());
        self.relocations.extend(kind.to_le_bytes());
        size == 8 || i32::try_from(addend).is_ok()
    }
}

struct Symbols {
    table: Vec<u8>,
    names: Vec<u8>,
}
impl Symbols {
    fn add(&mut self, name: &str, class: u8, kind: u16, section: Option<usize>, value: u64) {
        if name.len() <= 8 {
            self.table.extend(name.bytes().chain([0; 8]).take(8));
        } else {
            self.table.extend([0, 4 + self.names.len() as u32].map(u32::to_le_bytes).concat());
            self.names.extend(name.bytes().chain([0]));
        }
        self.table.extend((value as u32).to_le_bytes());
        self.table.extend([section.map_or(0, |s| s as u16 + 1), kind].map(u16::to_le_bytes).concat());
        self.table.extend([class, 0]);
    }
    fn count(&self) -> usize {
        self.table.len() / 18
    }
}

fn put_imports(imports: &Imports<'_>, sections: &mut [Section]) {
    let slots = imports.slots_before(imports.libraries.len());
    sections[LIBRARIES].bytes = vec![0; imports.libraries.len() * SIZE_OF_DESCRIPTOR];
    sections[END_OF_LIBRARIES].bytes = vec![0; SIZE_OF_DESCRIPTOR];
    sections[LOOKUPS].bytes = vec![0; slots * 8];
    sections[SLOTS].bytes = vec![0; slots * 8];
    for (l, (library, symbols)) in imports.libraries.iter().enumerate() {
        let first = imports.slots_before(l);
        for (s, symbol) in symbols.iter().enumerate() {
            let names = &mut sections[NAMES].bytes;
            let name = names.len() as i64;
            names.extend([0, 0]);
            names.extend(symbol.bytes().chain([0]));
            names.resize(names.len().next_multiple_of(2), 0);
            sections[LOOKUPS].relocate((first + s) * 8, TO_PLACE_IN_IMAGE, NAMES, name);
            sections[SLOTS].relocate((first + s) * 8, TO_PLACE_IN_IMAGE, NAMES, name);
        }
        let names = &mut sections[NAMES].bytes;
        let name = names.len() as i64;
        names.extend(library.bytes().chain(*b".dll\0"));
        names.resize(names.len().next_multiple_of(2), 0);
        let at = l * SIZE_OF_DESCRIPTOR;
        for (word, section, place) in [(0, LOOKUPS, first as i64 * 8), (12, NAMES, name), (16, SLOTS, first as i64 * 8)] {
            sections[LIBRARIES].relocate(at + word, TO_PLACE_IN_IMAGE, section, place);
        }
    }
}

fn written(sections: &[Section], symbols: &Symbols) -> Vec<u8> {
    let count_of = |s: &Section| s.relocations.len() / RELOCATION_SIZE;
    let has_more = |s: &Section| count_of(s) >= MOST_RELOCATIONS;
    let size_of = |s: &Section| (s.bytes.len() + s.relocations.len() + if has_more(s) { RELOCATION_SIZE } else { 0 }).next_multiple_of(4);
    let first = HEADER_SIZE + sections.len() * SECTION_SIZE;
    let table = first + sections.iter().map(size_of).sum::<usize>();
    let mut out = [MACHINE, sections.len() as u16].map(u16::to_le_bytes).concat();
    out.extend([0, table as u32, symbols.count() as u32, 0].map(u32::to_le_bytes).concat());
    let mut at = first;
    for (s, name) in sections.iter().zip(SECTION_NAMES) {
        let offset = if s.bytes.is_empty() { 0 } else { at };
        let relocations = if s.relocations.is_empty() { 0 } else { at + s.bytes.len() };
        out.extend(name.bytes().chain([0; 8]).take(8));
        out.extend([0, 0, (s.bytes.len() as u64 + s.zeroed) as u32, offset as u32, relocations as u32, 0].map(u32::to_le_bytes).concat());
        out.extend([count_of(s).min(MOST_RELOCATIONS) as u16, 0].map(u16::to_le_bytes).concat());
        let more = if has_more(s) { HAS_MORE_RELOCATIONS } else { 0 };
        out.extend((s.flags | more | (s.align.trailing_zeros() + 1) << 20).to_le_bytes());
        at += size_of(s);
    }
    for s in sections {
        out.extend(&s.bytes);
        if has_more(s) {
            out.extend([count_of(s) as u32 + 1, 0].map(u32::to_le_bytes).concat());
            out.extend([0; 2]);
        }
        out.extend(&s.relocations);
        out.resize(out.len().next_multiple_of(4), 0);
    }
    assert_eq!(out.len(), table);
    out.extend(&symbols.table);
    out.extend((4 + symbols.names.len() as u32).to_le_bytes());
    out.extend(&symbols.names);
    out
}

fn is_branch(before: &[u8]) -> bool {
    matches!(before, [.., 0xe8 | 0xe9] | [.., 0x0f, 0x80..=0x8f])
}

pub fn object(p: &Program<'_>, pieces: &Pieces, options: Options, plan: &Plan<'_>) -> Result<Vec<u8>, LinkError> {
    no_sections(p, plan)?;
    let text = &plan.text;
    let alignment = largest_alignment(p, plan.live).max(64);
    assert!(alignment <= MOST_ALIGNED && 1 << text_alignment(plan.live, pieces) <= MOST_ALIGNED);
    let imports = Imports::new(p, &plan.live.externs)?;
    let sizes = [plan.readonly_size, 0, plan.globals.size(Home::Writable), plan.globals.size(Home::Zeroed)];
    let mut end = text.size;
    let homes = sizes.map(|size| {
        let at = end.next_multiple_of(alignment);
        end = at + size;
        at
    });
    if end >= i32::MAX as u64 {
        return Err(LinkError::TooLarge);
    }
    let slots_at = end.next_multiple_of(8);
    let mut addresses = Addresses::new(p, 0, plan, 0, homes);
    let mut slots: FxHashMap<FuncId, i64> = FxHashMap::default();
    for &(f, library, symbol) in &imports.places {
        let slot = (imports.slots_before(library) + symbol) as u64 * 8;
        addresses.place(f, slots_at + slot);
        slots.insert(f, slot as i64);
    }
    addresses.thread_slot = Some(homes[Home::Zeroed as usize] + PLACE_OF_THREAD_BLOCK);

    let mut image = vec![0u8; homes[Home::Zeroed as usize] as usize];
    let start_size = start::size(p.target, &options);
    let places = start::Places {
        text: 0,
        text_size: text.size,
        thread_block: 0,
        entry: 0,
        trap_table: 0,
        file_names: 0,
        imports: 0,
        thread_slot: 0,
        global_pointer: 0,
        makes_texts: true,
    };
    start::put(p.target, &places, &options, &mut image[..start_size]);
    let position = |at: u64| Position { offset: at, address: at };
    fill(p, pieces, plan, &Places { text: position(0), readonly: position(homes[0]), lines: None, frames: None, symbol: None }, &addresses, &mut image)?;
    fill_globals(p, plan, &addresses, &mut image, homes, |_, _| {})?;

    let bytes_of = |home: Home| image[homes[home as usize] as usize..][..sizes[home as usize] as usize].to_vec();
    let mut sections: Vec<Section> = vec![
        Section::new(CODE, 1 << text_alignment(plan.live, pieces), image[..text.size as usize].to_vec()),
        Section::new(READONLY, alignment, bytes_of(Home::Readonly)),
        Section::new(WRITABLE, alignment, bytes_of(Home::Writable)),
        Section { zeroed: sizes[Home::Zeroed as usize], ..Section::new(ONLY_ZEROS, alignment, vec![]) },
        Section::new(READONLY, 4, vec![]),
        Section::new(READONLY, 4, vec![]),
        Section::new(WRITABLE, 16, vec![0; BLOCK_AFTER_OWN_WORD + SIZE_OF_THREAD_BLOCKS as usize]),
        Section::new(READONLY, 8, vec![0; 8]),
        Section::new(WRITABLE, 4, vec![]),
        Section::new(WRITABLE, 4, vec![]),
        Section::new(WRITABLE, 8, vec![]),
        Section::new(WRITABLE, 8, vec![]),
        Section::new(WRITABLE, 2, vec![]),
        Section::new(READONLY, 4, vec![]),
    ];
    put_imports(&imports, &mut sections);
    sections[THREADS].bytes[..8].copy_from_slice(&(BLOCK_AFTER_OWN_WORD as u64).to_le_bytes());
    sections[THREADS].relocate(BLOCK_AFTER_OWN_WORD + WORD_OF_PROCESS * 8, TO_POINTER, BSS, OFFSET_OF_WORDS as i64);
    sections[WHEN_LOADED].relocate(0, TO_POINTER, TEXT, 0);

    let mut unwinding = Unwinding::default();
    unwinding.rescue(p.target, 0);
    text.functions.iter().for_each(|f| unwinding.function(f.offset, code_of(p, f.function)));
    sections[SHAPES].bytes = unwinding.shapes;
    sections[FUNCTIONS].bytes = vec![0; unwinding.functions.len() * 4];
    for (i, place) in unwinding.functions.into_iter().enumerate() {
        sections[FUNCTIONS].relocate(i * 4, TO_PLACE_IN_IMAGE, if i % 3 == 2 { SHAPES } else { TEXT }, place as i64);
    }

    let traps = (RDATA, plan.traps_in_readonly);
    let names = (RDATA, plan.names_in_readonly);
    let from_start = [traps, names, (SLOTS, 0), (BSS, OFFSET_OF_WORDS), (INDEX_OF_THREADS, 0), (TABLE_OF_THREADS, 0), (THREADS, 0)];
    let params = start_size - start::needs_after_params(p.target, &options) - from_start.len() * 4;
    let mut fits = true;
    for (i, (symbol, offset)) in from_start.into_iter().enumerate() {
        let at = params + i * 4;
        fits &= sections[TEXT].relocate(at, TO_DISTANCE, symbol, (offset as usize + at + 4) as i64);
    }

    let of_function = |g: FuncId| slots.get(&g).map_or_else(|| (TEXT, addresses.of(Sym::Func(g)) as i64), |slot| (SLOTS, *slot));
    let mut of_globals = vec![(RDATA, 0i64); p.module.globals.len()];
    for &(id, home, at) in &plan.globals.homes {
        of_globals[id.0 as usize] = (HOMES[home as usize], at as i64);
    }
    let of = |s: Sym| match s {
        Sym::Func(g) => of_function(g),
        Sym::Global(g) => of_globals[g.0 as usize],
    };
    let mut called = BTreeSet::from(start::CALLED_IN_ARCHIVE_ON_WINDOWS.map(|at| at as i64));
    for f in &text.functions {
        let code = code_of(p, f.function);
        assert!(code.rodata_relocs.is_empty(), "libraries have no tables of addresses");
        for r in code.relocs.iter().filter(|r| !r.kind.is_shortcut()) {
            let at = (f.offset + r.offset) as usize;
            let (symbol, offset) = match r.target {
                RelocTarget::Sym(s) => of(s),
                RelocTarget::Rodata(o) => (RDATA, f.rodata as i64 + o as i64),
                RelocTarget::ThreadSlot => (BSS, PLACE_OF_THREAD_BLOCK as i64),
                RelocTarget::Code(_) | RelocTarget::TrapOfLibrary => continue,
            };
            if symbol != TEXT {
                assert!(r.kind == RelocKind::Pc32, "libraries have no absolute addresses in their code");
                fits &= sections[TEXT].relocate(at, TO_DISTANCE, symbol, offset + r.addend + 4);
            } else if !is_branch(&code.bytes[..r.offset as usize]) {
                called.insert(offset + r.addend + 4);
            }
        }
    }
    if !fits {
        return Err(LinkError::TooLarge);
    }
    for &(id, home, start) in &plan.globals.homes {
        for &(offset, target, addend) in &p.module.globals[id].relocs {
            let (symbol, place) = of(target);
            sections[HOMES[home as usize]].relocate(start as usize + offset as usize, TO_POINTER, symbol, place + addend);
            if symbol == TEXT {
                called.insert(place + addend);
            }
        }
    }

    let mut symbols = Symbols { table: vec![], names: vec![] };
    (0..SECTIONS).for_each(|s| symbols.add(SECTION_NAMES[s], WITHIN, 0, Some(s), 0));
    symbols.add("_tls_index", OUTSIDE, 0, None, 0);
    symbols.add("_tls_used", OUTSIDE, 0, None, 0);
    assert_eq!(symbols.count(), TABLE_OF_THREADS + 1);
    if options.symbols {
        symbols.add("dream_attach", WITHIN, FUNCTION, Some(TEXT), 0);
        text.functions.iter().for_each(|f| symbols.add(&p.module.decls[f.function].name, WITHIN, FUNCTION, Some(TEXT), f.offset as u64));
    }
    for e in exported(p, plan) {
        let (section, at) = of(e.is);
        symbols.add(&e.name, OUTSIDE, if matches!(e.is, Sym::Func(_)) { FUNCTION } else { 0 }, Some(section), at as u64);
        if section == TEXT {
            called.insert(at);
        }
    }
    symbols.add("@feat.00", WITHIN, 0, Some(IN_NO_SECTION), NAMES_WHAT_IS_CALLED_THROUGH_POINTERS);
    for at in called {
        sections[CALLED_THROUGH_POINTERS].bytes.extend((symbols.count() as u32).to_le_bytes());
        symbols.add("called", WITHIN, FUNCTION, Some(TEXT), at as u64);
    }
    Ok(written(&sections, &symbols))
}
