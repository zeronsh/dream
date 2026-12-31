use crate::dynamic::{Exported, exported};
use crate::debug::{PrologueStep, prologue_step};
use crate::image::{ADDRESS_LIMIT, Addresses, Buffer, Home, Placed, Places, Plan, Position, START_NAME, blobs_of_debug_info, fill, fill_globals, largest_alignment, no_sections, plan, text_alignment};
use crate::pieces::{Pieces, code_of};
use crate::start;
use crate::{LinkError, Options, Program};
use dream_base::FxHashMap;
use dream_ir::{FuncId, Sym};
use dream_obj::{Code, Form, RelocKind, Target, extern_of};

pub const BASE_OF_WINDOWS_PROGRAMS: u64 = 0x40_0000;
const BASE_OF_LIBRARIES: u64 = 0x1_8000_0000;

const SYMBOL_SIZE: usize = 18;
const SECTION_SIZE: usize = 40;
const PAGE: u64 = 4096;
const SECTOR: u64 = 512;
const STACK_RESERVED: u64 = 8 << 20;
const STACK_AT_ONCE: u64 = 64 << 10;
const OWN_LIBRARY: &str = "kernel32";
pub const SIZE_OF_THREAD_BLOCKS: u64 = 2048;
const FIRST_THREAD_BLOCK: u64 = 256;
pub const PLACE_OF_THREAD_BLOCK: u64 = 8;
pub const WORD_OF_PROCESS: usize = 10;
const FILLED_IN_THREAD_BLOCK: u64 = WORD_OF_PROCESS as u64 * 8 + 8;
const DIRECTORY_OF_THREAD_BLOCKS: u64 = 40;
const DESCRIPTOR: usize = 20;
const EXPORT_DIRECTORY: usize = 40;
pub const OFFSET_OF_WORDS: u64 = 64;
const ALIGNED_TO_16: u32 = 0x50_0000;

const CODE: u32 = 0x6000_0020;
const READONLY: u32 = 0x4000_0040;
const WRITABLE: u32 = 0xc000_0040;
const ONLY_ZEROS: u32 = 0xc000_0080;
const DISCARDED: u32 = 0x4200_0040;

const HEADERS: usize = 0x40 + 24 + 240;
const MACHINE: u16 = 0x8664;
const LARGE_ADDRESSES: u16 = 0x20;
const EXECUTABLE: u16 = 2;
const IS_LIBRARY: u16 = 0x2000;
const LIES_ANYWHERE: u16 = 0x20;
const MOVABLE: u16 = 0x40;
const NO_CODE_IN_DATA: u16 = 0x100;
const KNOWS_TERMINAL_SERVERS: u16 = 0x8000;
const CONSOLE: u16 = 3;
const LEAST_VERSION: u16 = 6;
const LINKER: u8 = 14;

const EXPORTS: usize = 0;
const IMPORTS: usize = 1;
const FUNCTIONS: usize = 3;
const RELOCATIONS: usize = 5;
const THREAD_BLOCKS: usize = 9;
const SLOTS: usize = 12;

const HALF_POINTER: u16 = 3 << 12;
const POINTER: u16 = 10 << 12;

const FUNCTION_TYPE: u16 = 0x20;
const LOCAL: u8 = 3;
const DEBUG_SECTIONS: [&str; 4] = [".debug_line", ".debug_frame", ".debug_abbrev", ".debug_info"];

struct Section {
    name: [u8; 8],
    flags: u32,
    address: u64,
    size: u64,
    offset: u64,
    in_file: u64,
}

fn short_name(name: &str) -> [u8; 8] {
    let mut field = [0; 8];
    field[..name.len()].copy_from_slice(name.as_bytes());
    field
}

struct Layout {
    sections: Vec<Section>,
    address: u64,
    offset: u64,
}
impl Layout {
    fn add(&mut self, name: [u8; 8], flags: u32, size: u64, in_file: u64) -> Position {
        let at = Position { address: self.address, offset: self.offset };
        if size > 0 {
            self.sections.push(Section { name, flags, address: at.address, size, offset: if in_file == 0 { 0 } else { at.offset }, in_file: in_file.next_multiple_of(SECTOR) });
        }
        self.address = (at.address + size).next_multiple_of(PAGE);
        self.offset = at.offset + in_file.next_multiple_of(SECTOR);
        at
    }
}

pub struct Imports<'a> {
    pub libraries: Vec<(&'a str, Vec<&'a str>)>,
    pub places: Vec<(FuncId, usize, usize)>,
}
impl<'a> Imports<'a> {
    pub fn new(p: &Program<'a>, externs: &[FuncId]) -> Result<Imports<'a>, LinkError> {
        let mut i = Imports { libraries: vec![(OWN_LIBRARY, start::imports_on_windows(p.target).to_vec())], places: vec![] };
        for &f in externs {
            let (symbol, library) = extern_of(&p.module.decls[f].name).expect("imports have the prefix");
            let library = library.ok_or_else(|| LinkError::UnknownSymbol { symbol: symbol.into(), library: "?".into() })?;
            let library = p.needs.libraries.iter().find(|l| l.name == library).map_or(library, |l| l.file.strip_suffix(".dll").unwrap_or(&l.file));
            let l = i.libraries.iter().position(|l| l.0 == library).unwrap_or_else(|| {
                i.libraries.push((library, vec![]));
                i.libraries.len() - 1
            });
            let symbols = &mut i.libraries[l].1;
            let s = symbols.iter().position(|s| *s == symbol).unwrap_or_else(|| {
                symbols.push(symbol);
                symbols.len() - 1
            });
            i.places.push((f, l, s));
        }
        Ok(i)
    }
    pub fn slots_before(&self, library: usize) -> usize {
        self.libraries[..library].iter().map(|l| l.1.len() + 1).sum()
    }
    fn put(&self, address: u32) -> (Vec<u8>, u32) {
        let slots = self.slots_before(self.libraries.len());
        let descriptors = (self.libraries.len() + 1) * DESCRIPTOR;
        let lookups = descriptors.next_multiple_of(8);
        let texts = lookups + slots * 16;
        let mut out = vec![0; texts];
        let own_slots = address + (lookups + slots * 8) as u32;
        let mut slot = 0;
        for (l, (library, symbols)) in self.libraries.iter().enumerate() {
            let first = slot;
            for symbol in symbols {
                let name = address + out.len() as u32;
                out.extend([0, 0]);
                out.extend(symbol.as_bytes());
                out.extend(if symbol.len() % 2 == 0 { &[0, 0][..] } else { &[0][..] });
                for table in [lookups, lookups + slots * 8] {
                    out[table + slot * 8..][..4].copy_from_slice(&name.to_le_bytes());
                }
                slot += 1;
            }
            slot += 1;
            let name = address + out.len() as u32;
            out.extend(library.as_bytes());
            out.extend(b".dll\0\0");
            out.truncate(out.len() - out.len() % 2);
            let words = [address + (lookups + first * 8) as u32, 0, 0, name, own_slots + first as u32 * 8];
            out[l * DESCRIPTOR..][..DESCRIPTOR].copy_from_slice(&words.map(u32::to_le_bytes).concat());
        }
        (out, own_slots)
    }
}

fn saved_vector(code: &[u8]) -> Option<(usize, u8, u32)> {
    let (high, m, rest) = match *code {
        [0xc5, 0xf8, 0x29, m, 0x24, ref rest @ ..] => (0, m, rest),
        [0xc5, 0x78, 0x29, m, 0x24, ref rest @ ..] => (8, m, rest),
        _ => return None,
    };
    let r = high | m >> 3 & 7;
    match (m & 0xc7, rest) {
        (0x04, _) => Some((5, r, 0)),
        (0x44, [n, ..]) => Some((6, r, *n as u32)),
        (0x84, [a, b, c, d, ..]) => Some((9, r, u32::from_le_bytes([*a, *b, *c, *d]))),
        _ => None,
    }
}

struct ExportTable {
    exports: Vec<Exported>,
    name: String,
}
impl ExportTable {
    fn new(p: &Program<'_>, plan: &Plan<'_>) -> ExportTable {
        let exports = if p.target.form == Form::Library { exported(p, plan) } else { vec![] };
        ExportTable { exports, name: p.needs.name.unwrap_or_default().into() }
    }
    fn size(&self) -> u64 {
        if self.exports.is_empty() {
            return 0;
        }
        let texts: usize = self.exports.iter().map(|e| e.name.len() + 1).sum();
        (EXPORT_DIRECTORY + self.exports.len() * (4 + 4 + 2) + texts + self.name.len() + 1) as u64
    }
    fn put(&self, address: u32, place: impl Fn(Sym) -> u32) -> Vec<u8> {
        const FIRST_NUMBER: u32 = 1;
        let count = self.exports.len();
        let [functions, names, numbers, texts] = [0, 4, 8, 10].map(|bytes| address + (EXPORT_DIRECTORY + count * bytes) as u32);
        let name = texts + self.exports.iter().map(|e| e.name.len() as u32 + 1).sum::<u32>();
        let mut out = [0, 0, 0, name, FIRST_NUMBER, count as u32, count as u32, functions, names, numbers].map(u32::to_le_bytes).concat();
        out.extend(self.exports.iter().flat_map(|e| place(e.is).to_le_bytes()));
        let mut at = texts;
        for e in &self.exports {
            out.extend(at.to_le_bytes());
            at += e.name.len() as u32 + 1;
        }
        out.extend((0..count as u16).flat_map(u16::to_le_bytes));
        out.extend(self.exports.iter().map(|e| &e.name).chain([&self.name]).flat_map(|n| n.bytes().chain([0])));
        out
    }
}

#[derive(Default)]
pub struct Unwinding {
    pub functions: Vec<u32>,
    pub shapes: Vec<u8>,
    known: FxHashMap<Vec<u8>, u32>,
}
impl Unwinding {
    fn shape(&mut self, code: &[u8], with_prologue: bool) -> u32 {
        const HEADER: u8 = 1;
        const PUSH: u8 = 0;
        const MANY: u8 = 1;
        const FEW: u8 = 2;
        const FRAME_POINTER: u8 = 3;
        const SAVED_VECTOR: u8 = 8;
        const RBP: u8 = 5;
        let (mut at, mut base, mut codes) = (0, 0, vec![]);
        while let Some((len, step)) = prologue_step(&code[at..]) {
            at += len;
            let place = at.min(255) as u8;
            let mut put = |kind: u8, info: u8, rest: &[u8]| codes.push([&[place, kind | info << 4], rest].concat());
            match step {
                PrologueStep::Push(r) => put(PUSH, r, &[]),
                PrologueStep::Reserve(n @ 8..=128) => put(FEW, ((n - 8) / 8) as u8, &[]),
                PrologueStep::Reserve(n) if n < 512 << 10 => put(MANY, 0, &((n / 8) as u16).to_le_bytes()),
                PrologueStep::Reserve(n) => put(MANY, 1, &n.to_le_bytes()),
                PrologueStep::FramePointer => {
                    put(FRAME_POINTER, 0, &[]);
                    base = RBP;
                    break;
                }
                PrologueStep::Probes => continue,
            }
            if let PrologueStep::Reserve(_) = step {
                break;
            }
        }
        while let Some((len, r, offset)) = saved_vector(&code[at..]) {
            at += len;
            codes.push([&[at.min(255) as u8, SAVED_VECTOR | r << 4][..], &((offset / 16) as u16).to_le_bytes()].concat());
        }
        let length = if with_prologue { at.min(255) as u8 } else { 0 };
        if !with_prologue {
            codes.iter_mut().for_each(|c| c[0] = 0);
        }
        let words: usize = codes.iter().map(|c| c.len() / 2).sum();
        let mut shape = vec![HEADER, length, words as u8, base];
        shape.extend(codes.iter().rev().flatten());
        shape.resize(shape.len().next_multiple_of(4), 0);
        *self.known.entry(shape).or_insert_with_key(|shape| {
            let at = self.shapes.len() as u32;
            self.shapes.extend(shape);
            at
        })
    }
    pub fn rescue(&mut self, target: Target, text: u32) {
        let (start, code) = start::rescue_on_windows(target);
        let shape = self.shape(code, true);
        self.functions.extend([text + start, text + start + code.len() as u32, shape]);
    }
    pub fn function(&mut self, start: u32, code: &Code) {
        let end = code.bytes.len() as u32;
        let mut from = 0;
        for &(bare, until) in code.unframed.iter().chain(&[(end, end)]) {
            if from < bare {
                let shape = self.shape(&code.bytes[code.prologue as usize..], from == code.prologue);
                self.functions.extend([start + from, start + bare, shape]);
            }
            from = until;
        }
    }
    fn finish(self, address: u32) -> (Vec<u8>, u64) {
        let table = self.functions.len() as u32 * 4;
        let mut out: Vec<u8> = self.functions.as_chunks::<3>().0.iter().flat_map(|[start, end, shape]| [*start, *end, address + table + shape]).flat_map(u32::to_le_bytes).collect();
        out.extend(&self.shapes);
        (out, table as u64)
    }
}

fn relocations(mut places: Vec<(u32, u16)>) -> Vec<u8> {
    places.sort_unstable();
    let mut out = vec![];
    for page in places.chunk_by(|a, b| a.0 >> 12 == b.0 >> 12) {
        let count = page.len().next_multiple_of(2);
        out.extend((page[0].0 & !0xfff).to_le_bytes());
        out.extend((8 + count as u32 * 2).to_le_bytes());
        out.extend(page.iter().flat_map(|(at, kind)| (kind | (at & 0xfff) as u16).to_le_bytes()));
        out.resize(out.len().next_multiple_of(4), 0);
    }
    out
}

fn put_headers(out: &mut Vec<u8>, sections: &[Section], entry: u64, directories: &[(u64, u64); 16], symbols: (u64, usize), size: u64, form: Form) {
    let is_library = form == Form::Library;
    out.extend(b"MZ");
    out.resize(0x3c, 0);
    out.extend(0x40u32.to_le_bytes());
    out.extend(b"PE\0\0");
    out.extend([MACHINE, sections.len() as u16].map(u16::to_le_bytes).concat());
    out.extend([0, symbols.0 as u32, symbols.1 as u32].map(u32::to_le_bytes).concat());
    out.extend([240, EXECUTABLE | LARGE_ADDRESSES | if is_library { IS_LIBRARY } else { 0 }].map(u16::to_le_bytes).concat());
    let sum = |flags: u32| sections.iter().filter(|s| s.flags & 0xe0 == flags).map(|s| if flags == 0x80 { s.size } else { s.in_file }).sum::<u64>() as u32;
    out.extend(0x20bu16.to_le_bytes());
    out.extend([LINKER, 0]);
    out.extend([sum(0x20), sum(0x40), sum(0x80), entry as u32, PAGE as u32].map(u32::to_le_bytes).concat());
    out.extend(base(form).to_le_bytes());
    out.extend([PAGE as u32, SECTOR as u32].map(u32::to_le_bytes).concat());
    out.extend([LEAST_VERSION, 0, 0, 0, LEAST_VERSION, 0].map(u16::to_le_bytes).concat());
    out.extend([0, size as u32, sections[0].offset as u32, 0].map(u32::to_le_bytes).concat());
    let characteristics = NO_CODE_IN_DATA | MOVABLE | if is_library { LIES_ANYWHERE } else { KNOWS_TERMINAL_SERVERS };
    out.extend([CONSOLE, characteristics].map(u16::to_le_bytes).concat());
    out.extend([STACK_RESERVED, STACK_AT_ONCE, 1 << 20, PAGE].map(u64::to_le_bytes).concat());
    out.extend([0, 16].map(u32::to_le_bytes).concat());
    out.extend(directories.iter().flat_map(|d| [d.0 as u32, d.1 as u32]).flat_map(u32::to_le_bytes));
    for s in sections {
        out.extend(s.name);
        out.extend([s.size, s.address, s.in_file, s.offset].map(|v| (v as u32).to_le_bytes()).concat());
        out.extend([0; 12]);
        out.extend(s.flags.to_le_bytes());
    }
}

fn size_of_headers(sections: usize) -> u64 {
    ((HEADERS + sections * SECTION_SIZE) as u64).next_multiple_of(SECTOR)
}

fn put_symbol(out: &mut [u8], name: u32, value: u32) {
    out[4..8].copy_from_slice(&(name + 4).to_le_bytes());
    out[8..12].copy_from_slice(&value.to_le_bytes());
    out[12..14].copy_from_slice(&1u16.to_le_bytes());
    out[14..16].copy_from_slice(&FUNCTION_TYPE.to_le_bytes());
    out[16] = LOCAL;
}

fn base(form: Form) -> u64 {
    if form == Form::Library { BASE_OF_LIBRARIES } else { BASE_OF_WINDOWS_PROGRAMS }
}

pub fn link(p: &Program<'_>, pieces: &Pieces, options: Options) -> Result<Vec<u8>, LinkError> {
    let base = base(p.target.form);
    let is_library = p.target.form == Form::Library;
    let mut plan = plan(p, pieces, &options, |_| Home::Readonly)?;
    no_sections(p, &plan)?;
    plan.text.keep_in_pages(p, pieces, &options, 0);
    let Plan { live, ref text, readonly_size, .. } = plan;
    let imports = Imports::new(p, &live.externs)?;
    let exports = ExportTable::new(p, &plan);
    let (writable_size, zeroed_size) = (plan.globals.size(Home::Writable), plan.globals.size(Home::Zeroed));
    assert!(1 << text_alignment(live, pieces) <= PAGE && largest_alignment(p, live) <= PAGE);
    let most_sections = 6 + if options.debug_info { DEBUG_SECTIONS.len() } else { 0 };
    let mut layout = Layout { sections: vec![], address: PAGE, offset: size_of_headers(most_sections) };
    assert!(layout.offset <= PAGE);

    let at_text = layout.add(short_name(".text"), CODE, text.size, text.size);
    let blocks = readonly_size.next_multiple_of(16);
    let at_imports = blocks + DIRECTORY_OF_THREAD_BLOCKS;
    let readonly_address = layout.address;
    let (import_table, slots) = imports.put((readonly_address + at_imports) as u32);
    let at_exports = (at_imports + import_table.len() as u64).next_multiple_of(4);
    let all_readonly = at_exports + exports.size();
    let readonly = layout.add(short_name(".rdata"), READONLY, all_readonly, all_readonly);
    let own_template = writable_size.next_multiple_of(16);
    let (all_writable, writable_in_file) = if is_library { (own_template + SIZE_OF_THREAD_BLOCKS, own_template + FILLED_IN_THREAD_BLOCK) } else { (writable_size, writable_size) };
    let writable = layout.add(short_name(".data"), WRITABLE, all_writable, writable_in_file);
    let zeroed = layout.add(short_name(".bss"), ONLY_ZEROS, zeroed_size, 0);
    if zeroed.address + zeroed_size >= ADDRESS_LIMIT - (16 << 20) {
        return Err(LinkError::TooLarge);
    }
    let mut unwinding = Unwinding::default();
    if is_library {
        unwinding.rescue(p.target, at_text.address as u32);
    }
    for f in &text.functions {
        unwinding.function(at_text.address as u32 + f.offset, code_of(p, f.function));
    }
    let (unwind_table, size_of_functions) = unwinding.finish(layout.address as u32);
    let functions = layout.add(short_name(".pdata"), READONLY, unwind_table.len() as u64, unwind_table.len() as u64);

    let homes = [readonly, Position { address: 0, offset: 0 }, writable, zeroed];
    let index_of_blocks = base + zeroed.address;
    let mut addresses = Addresses::new(p, base, &plan, base + at_text.address, homes.map(|h| base + h.address));
    for &(f, library, symbol) in &imports.places {
        addresses.place(f, base + slots as u64 + 8 * (imports.slots_before(library) + symbol) as u64);
    }
    addresses.thread_slot = is_library.then_some(index_of_blocks + PLACE_OF_THREAD_BLOCK);
    let directory = readonly.address + blocks;
    let mut places: Vec<(u32, u16)> = (0..3).map(|k| (directory as u32 + k * 8, POINTER)).collect();
    if is_library {
        places.push(((writable.address + own_template) as u32 + WORD_OF_PROCESS as u32 * 8, POINTER));
    }
    let mut note = |start: u64, relocs: &[dream_obj::Reloc]| {
        for r in relocs {
            let kind = match r.kind {
                RelocKind::Abs32 => {
                    assert!(!is_library, "the code of a library reaches everything from where it is");
                    HALF_POINTER
                }
                RelocKind::Abs64 => POINTER,
                _ => continue,
            };
            places.push((start as u32 + r.offset, kind));
        }
    };
    for f in &text.functions {
        let code = code_of(p, f.function);
        note(at_text.address + f.offset as u64, &code.relocs);
        if f.owns_rodata {
            note(readonly.address + f.rodata as u64, &code.rodata_relocs);
        }
    }
    for &(id, home, at) in &plan.globals.homes {
        let start = homes[home as usize].address + at;
        places.extend(p.module.globals[id].relocs.iter().map(|r| ((start + r.0 as u64) as u32, POINTER)));
    }
    let relocation_table = relocations(places);
    let relocs = layout.add(short_name(".reloc"), DISCARDED, relocation_table.len() as u64, relocation_table.len() as u64);

    let has_symbols = options.symbols || options.debug_info;
    let mut debug_blobs: Vec<(usize, Vec<u8>)> = vec![];
    let mut long_names = vec![];
    if options.debug_info {
        for (name, start, rest) in blobs_of_debug_info(p, pieces, &plan, base + at_text.address) {
            let mut field = [0; 8];
            let place = format!("/{}", 4 + text.names_size as usize + long_names.len());
            field[..place.len()].copy_from_slice(place.as_bytes());
            long_names.extend(DEBUG_SECTIONS[name as usize].as_bytes());
            long_names.push(0);
            let size = (start.len() + rest) as u64;
            debug_blobs.push((layout.add(field, DISCARDED, size, size).offset as usize, start));
        }
    }
    assert!(layout.sections.len() <= most_sections);
    let count_of_symbols = if has_symbols { text.functions.len() + 1 } else { 0 };
    let symbols_offset = layout.offset as usize;
    let names_offset = symbols_offset + count_of_symbols * SYMBOL_SIZE + 4;
    let file_size = if has_symbols { names_offset + text.names_size as usize + long_names.len() } else { symbols_offset };

    let mut directories = [(0, 0); 16];
    directories[EXPORTS] = (if exports.size() == 0 { 0 } else { readonly.address + at_exports }, exports.size());
    directories[IMPORTS] = (readonly.address + at_imports, ((imports.libraries.len() + 1) * DESCRIPTOR) as u64);
    directories[FUNCTIONS] = (if size_of_functions == 0 { 0 } else { functions.address }, size_of_functions);
    directories[RELOCATIONS] = (relocs.address, relocation_table.len() as u64);
    directories[THREAD_BLOCKS] = (directory, DIRECTORY_OF_THREAD_BLOCKS);
    directories[SLOTS] = (slots as u64, imports.slots_before(imports.libraries.len()) as u64 * 8);
    let mut header = vec![];
    let symbols = if has_symbols { (symbols_offset as u64, count_of_symbols) } else { (0, 0) };
    put_headers(&mut header, &layout.sections, at_text.address, &directories, symbols, layout.address, p.target.form);

    let mut image = vec![0u8; file_size];
    let mut put = |at: usize, bytes: &[u8]| image[at..][..bytes.len()].copy_from_slice(bytes);
    put(0, &header);
    put((readonly.offset + at_imports) as usize, &import_table);
    put((readonly.offset + at_exports) as usize, &if is_library { exports.put((readonly.address + at_exports) as u32, |s| (addresses.of(s) - base) as u32) } else { vec![] });
    put(functions.offset as usize, &unwind_table);
    put(relocs.offset as usize, &relocation_table);
    debug_blobs.iter().for_each(|(at, blob)| put(*at, blob));
    let words_of_process = index_of_blocks + OFFSET_OF_WORDS;
    let template = if is_library { base + writable.address + own_template } else { index_of_blocks + FIRST_THREAD_BLOCK };
    if is_library {
        put((writable.offset + own_template) as usize + WORD_OF_PROCESS * 8, &words_of_process.to_le_bytes());
    }
    put((directory - readonly.address + readonly.offset) as usize, &[template, template + SIZE_OF_THREAD_BLOCKS, index_of_blocks, 0, (ALIGNED_TO_16 as u64) << 32].map(u64::to_le_bytes).concat());
    if has_symbols {
        put(names_offset - 4, &((file_size - names_offset + 4) as u32).to_le_bytes());
        put(names_offset + 1, START_NAME.as_bytes());
        put(names_offset + text.names_size as usize, &long_names);
        put_symbol(&mut image[symbols_offset..], 1, 0);
    }

    let start_size = start::size(p.target, &options);
    let start_places = start::Places {
        text: base + at_text.address,
        text_size: text.size,
        thread_block: words_of_process,
        entry: plan.entry.map_or(0, |entry| addresses.of(Sym::Func(entry))),
        trap_table: base + readonly.address + plan.traps_in_readonly,
        file_names: base + readonly.address + plan.names_in_readonly,
        imports: base + slots as u64,
        thread_slot: 0,
        global_pointer: 0,
        makes_texts: true,
    };
    start::put(p.target, &start_places, &options, &mut image[at_text.offset as usize..][..start_size]);
    let after_start = |i: usize| debug_blobs.get(i).map(|(at, blob)| at + blob.len());
    let symbol = |i: usize, f: &Placed, _: u64, image: &Buffer| {
        put_symbol(unsafe { image.slice(symbols_offset + (i + 1) * SYMBOL_SIZE, SYMBOL_SIZE) }, f.name, f.offset);
        let name = p.module.decls[f.function].name.as_bytes();
        unsafe { image.slice(names_offset + f.name as usize, name.len()) }.copy_from_slice(name);
    };
    let places = Places {
        text: Position { offset: at_text.offset, address: base + at_text.address },
        readonly: Position { offset: readonly.offset, address: base + readonly.address },
        lines: after_start(0),
        frames: after_start(1),
        symbol: has_symbols.then_some(&symbol),
    };
    fill(p, pieces, &plan, &places, &addresses, &mut image)?;
    fill_globals(p, &plan, &addresses, &mut image, homes.map(|h| h.offset), |value, field| field.copy_from_slice(&value.to_le_bytes()))?;
    Ok(image)
}

fn number(image: &[u8], at: usize, bytes: usize) -> Option<usize> {
    let field = image.get(at..at.checked_add(bytes)?)?;
    Some(field.iter().rev().fold(0, |n, b| n << 8 | *b as usize))
}

pub fn functions_of_windows_program(image: &[u8]) -> Option<Vec<(String, u64, u64)>> {
    let header = number(image, 0x3c, 4)?;
    if image.get(header..header + 4)? != b"PE\0\0" {
        return None;
    }
    let (table, count) = (number(image, header + 12, 4)?, number(image, header + 16, 4)?);
    let sections = header + 24 + number(image, header + 20, 2)?;
    let names = table + count * SYMBOL_SIZE;
    let base = number(image, header + 48, 8)? as u64;
    let mut found = vec![];
    let mut i = 0;
    while i < count {
        let at = table + i * SYMBOL_SIZE;
        i += 1 + number(image, at + 17, 1)?;
        let section = number(image, at + 12, 2)?;
        if number(image, at + 14, 2)? != 0x20 || section == 0 || section > 0x7fff {
            continue;
        }
        let name = match number(image, at, 4)? {
            0 => image.get(names + number(image, at + 4, 4)?..)?.split(|b| *b == 0).next()?,
            _ => image[at..at + 8].split(|b| *b == 0).next()?,
        };
        let section = sections + (section - 1) * SECTION_SIZE;
        let (size, start) = (number(image, section + 8, 4)?, number(image, section + 12, 4)?);
        let address = base + start as u64;
        found.push((String::from_utf8_lossy(name).into_owned(), address + number(image, at + 8, 4)? as u64, address + size as u64));
    }
    found.sort_by_key(|f| f.1);
    for i in 1..found.len() {
        found[i - 1].2 = found[i - 1].2.min(found[i].1);
    }
    Some(found.into_iter().map(|(name, start, end)| (name, start, end - start)).collect())
}
