use crate::dynamic::{ATTACH, exported};
use crate::image::{ADDRESS_LIMIT, Addresses, Buffer, Home, Placed, Places, Plan, Position, START_NAME, blobs_of_debug_info, fill, fill_globals, largest_alignment, no_sections, plan, text_alignment};
use crate::pieces::Pieces;
use crate::unwind::{Ranges, of_function};
use crate::{LinkError, Options, Program, signature, start};
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::{FuncId, Sym};
use dream_obj::{Arch, Form, Os, Target, extern_of, may_be_missing};

const BASE_OF_PROGRAMS: u64 = 1 << 32;
const PAGE: u64 = 16 << 10;
pub const HEADER_SIZE: usize = 32;
pub const SEGMENT_SIZE: usize = 72;
pub const SECTION_SIZE: usize = 80;
pub const SYMBOL_SIZE: usize = 16;
const POINTER_SIZE: u64 = 8;

pub const MAGIC: u32 = 0xfeed_facf;
pub const CPU_ARM64: u32 = 0x0100_000c;
const EXECUTE: u32 = 2;
const LIBRARY: u32 = 6;
const NO_UNDEFINED_DYNAMIC_TWO_LEVEL: u32 = 0x85;
const POSITION_INDEPENDENT: u32 = 0x20_0000;
const NO_REEXPORTED_LIBRARIES: u32 = 0x10_0000;
const NEVER_UNLOADED: u32 = 0x80_0000;

const LC_SYMTAB: u32 = 0x2;
const LC_DYSYMTAB: u32 = 0xb;
const LC_LOAD_DYLIB: u32 = 0xc;
const LC_ID_DYLIB: u32 = 0xd;
const LC_LOAD_DYLINKER: u32 = 0xe;
const LC_SEGMENT_64: u32 = 0x19;
const LC_UUID: u32 = 0x1b;
const LC_CODE_SIGNATURE: u32 = 0x1d;
const LC_BUILD_VERSION: u32 = 0x32;
const LC_LOAD_WEAK_DYLIB: u32 = 0x8000_0018;
const LC_RPATH: u32 = 0x8000_001c;
const LC_MAIN: u32 = 0x8000_0028;
const LC_DYLD_EXPORTS_TRIE: u32 = 0x8000_0033;
const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;

const READ: u32 = 1;
const WRITE: u32 = 2;
const EXECUTABLE: u32 = 4;
const READ_ONLY_AFTER_FIXUPS: u32 = 0x10;

pub const REGULAR: u32 = 0;
pub const ZERO_FILL: u32 = 1;
const POINTERS: u32 = 6;
const STUBS: u32 = 8;
pub const INSTRUCTIONS: u32 = 0x8000_0400;
const DEBUG: u32 = 0x0200_0000;
pub const TEXTS: u32 = 2;
pub const SELECTOR_REFERENCES: u32 = 0x1000_0005;
pub const ABOUT_OBJECTIVE_C: [u32; 2] = [0, 64];

const MACOS: [u32; 3] = [1, 14 << 16 | 4 << 8, 14 << 16];
const IOS: [u32; 3] = [2, 17 << 16 | 4 << 8, 26 << 16];
const IOS_SIMULATOR: [u32; 3] = [7, 17 << 16 | 4 << 8, 26 << 16];
const ANY_VERSION: u32 = 1 << 16;
const SYSTEM_LIBRARY: &str = "/usr/lib/libSystem.B.dylib";
const LOADER: &str = "/usr/lib/dyld";

const LOCAL_SYMBOL: u8 = 0x0e;
const UNDEFINED_SYMBOL: u8 = 0x01;
const EXPORTED_SYMBOL: u8 = 0x0f;
pub const WEAK_REFERENCE: u16 = 0x40;
pub const WEAK_DEFINITION: u16 = 0x80;
const TEXT_SECTION: u8 = 1;

const STUB: [u32; 3] = [0x9000_0010, 0xf940_0210, 0xd61f_0200];
const STUB_SIZE: u64 = 12;

const FIXUPS_HEADER: usize = 32;
const STARTS_HEADER: usize = 22;
const IMPORT: u32 = 1;
const OFFSET_IN_IMAGE: u16 = 6;
const NO_POINTERS_IN_PAGE: u16 = 0xffff;
const POINTER_STEP_LOG2: u64 = 2;
const NEXT_SHIFT: u32 = 51;
const IS_IMPORT: u64 = 1 << 63;
const MOST_LIBRARIES: usize = 253;
const LARGEST_ADDEND: i64 = 0xff;

pub fn versions_of(os: Os) -> [u32; 2] {
    let [_, oldest, built_for] = platform_of(os);
    [oldest, built_for]
}
pub fn platform(target: Target) -> [u32; 3] {
    platform_of(target.os)
}
fn platform_of(os: Os) -> [u32; 3] {
    match os {
        Os::Ios => IOS,
        Os::IosSimulator => IOS_SIMULATOR,
        _ => MACOS,
    }
}

struct Section {
    name: &'static str,
    address: u64,
    size: u64,
    offset: u64,
    align_log2: u32,
    flags: u32,
    reserved: [u32; 2],
}

struct Segment {
    name: &'static str,
    address: u64,
    memory_size: u64,
    offset: u64,
    file_size: u64,
    protection: u32,
    flags: u32,
    sections: Vec<Section>,
}

pub fn words(out: &mut Vec<u8>, words: &[u32]) {
    out.extend(words.iter().flat_map(|w| w.to_le_bytes()));
}
fn longs(out: &mut Vec<u8>, longs: &[u64]) {
    out.extend(longs.iter().flat_map(|w| w.to_le_bytes()));
}
pub fn name(out: &mut Vec<u8>, name: &str) {
    out.extend(name.bytes().chain(std::iter::repeat(0)).take(16));
}

fn put_segment(out: &mut Vec<u8>, s: &Segment) {
    words(out, &[LC_SEGMENT_64, (SEGMENT_SIZE + s.sections.len() * SECTION_SIZE) as u32]);
    name(out, s.name);
    longs(out, &[s.address, s.memory_size, s.offset, s.file_size]);
    words(out, &[s.protection, s.protection, s.sections.len() as u32, s.flags]);
    for x in &s.sections {
        name(out, x.name);
        name(out, s.name);
        longs(out, &[x.address, x.size]);
        words(out, &[x.offset as u32, x.align_log2, 0, 0, x.flags, x.reserved[0], x.reserved[1], 0]);
    }
}

pub fn put_symbol(out: &mut [u8], name: u32, kind: u8, section: u8, description: u16, value: u64) {
    out[0..4].copy_from_slice(&name.to_le_bytes());
    out[4] = kind;
    out[5] = section;
    out[6..8].copy_from_slice(&description.to_le_bytes());
    out[8..16].copy_from_slice(&value.to_le_bytes());
}

fn with_text(command: u32, fixed: &[u32], text: &str) -> Vec<u8> {
    let start = 12 + fixed.len() * 4;
    let size = (start + text.len() + 1).next_multiple_of(8);
    let mut out = vec![];
    words(&mut out, &[command, size as u32, start as u32]);
    words(&mut out, fixed);
    out.extend(text.as_bytes());
    out.resize(size, 0);
    out
}

struct Import<'a> {
    name: &'a str,
    library: usize,
    is_weak: bool,
}

struct Imports<'a> {
    all: Vec<Import<'a>>,
    libraries: Vec<(&'a str, [u32; 2])>,
    slots: Vec<Option<u32>>,
    of_extern: FxHashMap<FuncId, u32>,
    in_code: Vec<FuncId>,
}
impl<'a> Imports<'a> {
    fn new(p: &Program<'a>, pieces: &Pieces, plan: &Plan<'_>) -> Result<Imports<'a>, LinkError> {
        let mut all: Vec<Import<'a>> = start::imports(p.target).iter().map(|name| Import { name, library: 0, is_weak: false }).collect();
        let mut libraries = vec![(SYSTEM_LIBRARY, [ANY_VERSION; 2])];
        let mut known: FxHashMap<(&str, usize), u32> = all.iter().enumerate().map(|(i, n)| ((n.name, 0), i as u32)).collect();
        let mut slots = vec![];
        for f in &plan.live.externs {
            let name = &p.module.decls[*f].name;
            let (symbol, from) = extern_of(name).expect("imports have the prefix");
            let is_weak = may_be_missing(name);
            let library = match from {
                None => 0,
                Some("") => {
                    assert_eq!(symbol, ATTACH, "the start code has only this function");
                    slots.push(None);
                    continue;
                }
                Some(from) => {
                    let l = p.needs.libraries.iter().find(|l| l.name == from).ok_or_else(|| LinkError::UnknownLibrary { library: from.into() })?;
                    if !is_weak && l.find(symbol).is_none() {
                        return Err(LinkError::UnknownSymbol { symbol: symbol.into(), library: from.into() });
                    }
                    libraries.iter().position(|o| o.0 == l.file).unwrap_or_else(|| {
                        libraries.push((&l.file, l.current));
                        libraries.len() - 1
                    })
                }
            };
            let slot = *known.entry((symbol, library)).or_insert_with(|| {
                all.push(Import { name: symbol, library, is_weak });
                all.len() as u32 - 1
            });
            all[slot as usize].is_weak &= is_weak;
            slots.push(Some(slot));
        }
        if libraries.len() > MOST_LIBRARIES {
            return Err(LinkError::TooLarge);
        }
        let of_extern: FxHashMap<FuncId, u32> = plan.live.externs.iter().zip(&slots).filter_map(|(f, s)| Some((*f, (*s)?))).collect();
        let pointed_at: FxHashSet<FuncId> = plan.globals.homes.iter().flat_map(|g| &p.module.globals[g.0].relocs).filter_map(|r| if let Sym::Func(f) = r.1 { Some(f) } else { None }).filter(|f| of_extern.contains_key(f)).collect();
        let mut called = FxHashSet::default();
        if !pointed_at.is_empty() {
            let targets = plan.text.functions.iter().flat_map(|f| pieces.targets(f.function));
            called.extend(targets.filter_map(|t| if let Sym::Func(f) = t { Some(*f) } else { None }).filter(|f| pointed_at.contains(f)));
        }
        let in_code = plan.live.externs.iter().copied().filter(|f| of_extern.contains_key(f) && (!pointed_at.contains(f) || called.contains(f))).collect();
        Ok(Imports { all, libraries, slots, of_extern, in_code })
    }
    fn is_library_weak(&self, library: usize) -> bool {
        library > 0 && self.all.iter().filter(|i| i.library == library).all(|i| i.is_weak)
    }
    fn texts(&self) -> (Vec<u8>, Vec<u32>) {
        let mut texts = vec![0];
        let offsets = self.all.iter().map(|n| {
            let at = texts.len() as u32;
            texts.push(b'_');
            texts.extend(n.name.as_bytes());
            texts.push(0);
            at
        });
        let offsets = offsets.collect();
        (texts, offsets)
    }
    fn commands(&self) -> Vec<u8> {
        let libraries = self.libraries.iter().enumerate();
        libraries.flat_map(|(i, (file, versions))| with_text(if self.is_library_weak(i) { LC_LOAD_WEAK_DYLIB } else { LC_LOAD_DYLIB }, &[&[2][..], versions].concat(), file)).collect()
    }
}

fn variable(out: &mut Vec<u8>, mut value: u64) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

struct Branch {
    ends_at: Option<u64>,
    ways: Vec<(String, usize)>,
}

fn branch_of(names: &[(String, u64)], from: usize, all: &mut Vec<Branch>) -> usize {
    let here = all.len();
    let is_end = names[0].0.len() == from;
    all.push(Branch { ends_at: is_end.then_some(names[0].1), ways: vec![] });
    for group in names[is_end as usize..].chunk_by(|a, b| a.0.as_bytes()[from] == b.0.as_bytes()[from]) {
        let (first, last) = (&group[0].0, &group[group.len() - 1].0);
        let mut shared = first.bytes().zip(last.bytes()).take_while(|(a, b)| a == b).count();
        while !first.is_char_boundary(shared) {
            shared -= 1;
        }
        let next = branch_of(group, shared, all);
        all[here].ways.push((first[from..shared].to_owned(), next));
    }
    here
}

fn trie(names: &[(String, u64)]) -> Vec<u8> {
    if names.is_empty() {
        return vec![];
    }
    let mut all = vec![];
    branch_of(names, 0, &mut all);
    let mut places = vec![0u64; all.len()];
    loop {
        let mut out = vec![];
        let mut now = vec![];
        for b in &all {
            now.push(out.len() as u64);
            let mut end = vec![];
            if let Some(address) = b.ends_at {
                variable(&mut end, 0);
                variable(&mut end, address);
            }
            variable(&mut out, end.len() as u64);
            out.extend(end);
            out.push(b.ways.len() as u8);
            for (label, next) in &b.ways {
                out.extend(label.as_bytes());
                out.push(0);
                variable(&mut out, places[*next]);
            }
        }
        if now == places {
            out.resize(out.len().next_multiple_of(8), 0);
            return out;
        }
        places = now;
    }
}

struct Chain {
    segment: usize,
    pointers: Vec<u64>,
}
impl Chain {
    fn pages(&self) -> usize {
        self.pointers.last().map_or(0, |last| (last / PAGE) as usize + 1)
    }
    fn starts_size(&self) -> usize {
        (STARTS_HEADER + self.pages() * 2).next_multiple_of(8)
    }
    fn tie(&self, bytes: &mut [u8]) {
        for (i, &at) in self.pointers.iter().enumerate() {
            let Some(next) = self.pointers.get(i + 1).filter(|n| *n / PAGE == at / PAGE) else { continue };
            let field: &mut [u8; 8] = (&mut bytes[at as usize..][..8]).try_into().expect("eight bytes");
            *field = (u64::from_le_bytes(*field) | (next - at >> POINTER_STEP_LOG2) << NEXT_SHIFT).to_le_bytes();
        }
    }
    fn starts(&self, segment_offset: u64) -> Vec<u8> {
        let mut out = vec![];
        words(&mut out, &[self.starts_size() as u32]);
        out.extend([PAGE as u16, OFFSET_IN_IMAGE].map(u16::to_le_bytes).concat());
        longs(&mut out, &[segment_offset]);
        words(&mut out, &[0]);
        let mut pages = vec![NO_POINTERS_IN_PAGE; self.pages()];
        for at in self.pointers.iter().rev() {
            pages[(at / PAGE) as usize] = (at % PAGE) as u16;
        }
        out.extend((pages.len() as u16).to_le_bytes());
        out.extend(pages.iter().flat_map(|p| p.to_le_bytes()));
        out.resize(self.starts_size(), 0);
        out
    }
}

fn fixups_size(segments: usize, chains: &[Chain], imports: &Imports<'_>) -> usize {
    let starts = (4 + segments * 4).next_multiple_of(8) + chains.iter().filter(|c| !c.pointers.is_empty()).map(Chain::starts_size).sum::<usize>();
    (FIXUPS_HEADER + starts + imports.all.len() * 4 + imports.texts().0.len()).next_multiple_of(8)
}

fn fixups(base: u64, segments: &[Segment], chains: &[Chain], imports: &Imports<'_>) -> Vec<u8> {
    let first = (4 + segments.len() * 4).next_multiple_of(8);
    let mut offsets = vec![0; segments.len()];
    let mut starts = vec![];
    for c in chains.iter().filter(|c| !c.pointers.is_empty()) {
        offsets[c.segment] = (first + starts.len()) as u32;
        starts.extend(c.starts(segments[c.segment].address - base));
    }
    let imports_at = FIXUPS_HEADER + first + starts.len();
    let (texts, names) = imports.texts();
    let mut out = vec![];
    words(&mut out, &[0, FIXUPS_HEADER as u32, imports_at as u32, (imports_at + names.len() * 4) as u32, names.len() as u32, IMPORT, 0, 0]);
    words(&mut out, &[segments.len() as u32]);
    words(&mut out, &offsets);
    out.resize(FIXUPS_HEADER + first, 0);
    out.extend(starts);
    words(&mut out, &imports.all.iter().zip(&names).map(|(i, at)| i.library as u32 + 1 | (i.is_weak as u32) << 8 | at << 9).collect::<Vec<_>>());
    out.extend(texts);
    out.resize(out.len().next_multiple_of(8), 0);
    out
}

fn put_stub(out: &mut [u8], address: u64, slot: u64) -> bool {
    out.as_chunks_mut::<4>().0.iter_mut().zip(STUB).for_each(|(o, w)| *o = w.to_le_bytes());
    start::put_address(Arch::A64, out, address, slot)
}

const DEBUG_SECTIONS: [&str; 4] = ["__debug_line", "__debug_frame", "__debug_abbrev", "__debug_info"];

const SECTIONS_IN_MEMORY: usize = 8;
const SECTIONS_OF_SELECTORS: usize = 4;

fn size_of_commands(is_library: bool, few_pages: bool, has_selectors: bool, debug_sections: usize, texts: usize) -> usize {
    let segments = 3 + !few_pages as usize + !is_library as usize + (debug_sections > 0) as usize;
    let fixups_symbols_uuid_version_signature = 16 + 24 + 80 + 24 + 24 + 16;
    let main_or_exports = if is_library { 16 } else { 24 };
    segments * SEGMENT_SIZE + (SECTIONS_IN_MEMORY + if has_selectors { SECTIONS_OF_SELECTORS } else { 0 } + debug_sections) * SECTION_SIZE + fixups_symbols_uuid_version_signature + main_or_exports + texts
}

struct Layout {
    next: u64,
}
impl Layout {
    fn place(&mut self, size: u64, align: u64) -> u64 {
        let at = self.next.next_multiple_of(align);
        self.next = at + size;
        at
    }
}

fn chain_of(p: &Program<'_>, plan: &Plan<'_>, home: Home, start: u64) -> Vec<u64> {
    let globals = plan.globals.homes.iter().filter(|g| g.1 == home);
    let mut pointers: Vec<u64> = globals.flat_map(|&(id, _, at)| p.module.globals[id].relocs.iter().map(move |r| start + at + r.0 as u64)).collect();
    assert!(pointers.iter().all(|at| at % POINTER_SIZE == 0), "a pointer in a global is not at a multiple of its size");
    pointers.sort_unstable();
    pointers
}

pub fn link(p: &Program<'_>, pieces: &Pieces, options: Options) -> Result<Vec<u8>, LinkError> {
    let plan = plan(p, pieces, &options, |g| if g.relocs.is_empty() { Home::Readonly } else { Home::Rebased })?;
    no_sections(p, &plan)?;
    let Plan { live, ref text, readonly_size, .. } = plan;
    let is_library = p.target.form == Form::Library;
    let base = if is_library { 0 } else { BASE_OF_PROGRAMS };
    let imports = Imports::new(p, pieces, &plan)?;
    let exports = if is_library { exported(p, &plan) } else { vec![] };
    let named = match p.needs.name {
        Some(name) if is_library => with_text(LC_ID_DYLIB, &[1, ANY_VERSION, ANY_VERSION], &format!("@rpath/{name}")),
        _ if is_library => with_text(LC_ID_DYLIB, &[1, ANY_VERSION, ANY_VERSION], "@rpath/library.dylib"),
        _ => with_text(LC_LOAD_DYLINKER, &[], LOADER),
    };
    let libraries = [imports.commands(), p.needs.search.iter().flat_map(|folder| with_text(LC_RPATH, &[], folder)).collect()].concat();
    let start_size = start::size(p.target, &options);
    let unwind = Ranges::new(std::iter::once((0, 0)).chain(text.functions.iter().flat_map(|f| {
        let shape = pieces.shape(f.function);
        of_function(f.offset, shape.code, shape.unwind, pieces.bare(f.function))
    })));
    let alignment = largest_alignment(p, live).max(64);

    let (selector_names, starts_of_names) = plan.globals.names_of_selectors(p);
    let has_selectors = !starts_of_names.is_empty();
    let commands_size = size_of_commands(is_library, options.few_pages, has_selectors, if options.debug_info { DEBUG_SECTIONS.len() } else { 0 }, named.len() + libraries.len());
    let mut file = Layout { next: (HEADER_SIZE + commands_size) as u64 };
    let text_align = text_alignment(live, pieces);
    let text_at = file.place(text.size, 1 << text_align);
    let debug_blobs = if options.debug_info { blobs_of_debug_info(p, pieces, &plan, base + text_at).to_vec() } else { vec![] };
    let stubs_at = file.place(imports.in_code.len() as u64 * STUB_SIZE, 4);
    let readonly_at = file.place(readonly_size, alignment);
    let selector_names_at = file.place(selector_names.len() as u64, 1);
    let unwind_at = file.place(unwind.size() as u64, 4);
    let constants_at = file.place(0, PAGE);
    let got_size = imports.all.len() as u64 * POINTER_SIZE;
    file.place(got_size, 1);
    let rebased_size = plan.globals.size(Home::Rebased);
    let rebased_at = file.place(rebased_size, alignment);
    let about_size = if has_selectors { size_of_val(&ABOUT_OBJECTIVE_C) as u64 } else { 0 };
    let about_at = file.place(about_size, 4);
    let data_at = file.place(0, if options.few_pages { alignment } else { PAGE });
    let writable_size = plan.globals.size(Home::Writable);
    file.place(writable_size, 1);
    let zeroed_at = file.next.next_multiple_of(alignment);
    let zeroed_size = plan.globals.size(Home::Zeroed);
    let mut address = zeroed_at + zeroed_size;
    if address >= ADDRESS_LIMIT {
        return Err(LinkError::TooLarge);
    }
    let first = 1 + !is_library as usize;
    let constant = (0..imports.all.len() as u64).map(|i| i * POINTER_SIZE).chain(chain_of(p, &plan, Home::Rebased, rebased_at - constants_at));
    let from = if options.few_pages { data_at - constants_at } else { 0 };
    let written = plan.globals.selectors().iter().map(|s| from + s.2).chain(chain_of(p, &plan, Home::Writable, from));
    let chains = if options.few_pages {
        vec![Chain { segment: first, pointers: constant.chain(written).collect() }]
    } else {
        vec![Chain { segment: first, pointers: constant.collect() }, Chain { segment: first + 1, pointers: written.collect() }]
    };
    if chains.iter().any(|c| c.pages() >= NO_POINTERS_IN_PAGE as usize) {
        return Err(LinkError::TooLarge);
    }

    let section = |name, at, size, align: u64, flags| Section { name, address: base + at, size, offset: at, align_log2: align.trailing_zeros(), flags, reserved: [0; 2] };
    let segment = |name, from: u64, to: u64, protection, sections| Segment { name, address: base + from, memory_size: to.next_multiple_of(PAGE) - from, offset: from, file_size: to.next_multiple_of(PAGE) - from, protection, flags: 0, sections };
    let stubs = Section { reserved: [0, STUB_SIZE as u32], ..section("__stubs", stubs_at, imports.in_code.len() as u64 * STUB_SIZE, 4, STUBS | INSTRUCTIONS) };
    let got = Section { reserved: [imports.in_code.len() as u32, 0], ..section("__got", constants_at, got_size, POINTER_SIZE, POINTERS) };
    let nothing_at_zero = Segment { name: "__PAGEZERO", address: 0, memory_size: base, offset: 0, file_size: 0, protection: 0, flags: 0, sections: vec![] };
    let mut data = vec![section("__data", data_at, writable_size, alignment, REGULAR)];
    let mut constants = vec![got, section("__const", rebased_at, rebased_size, alignment, REGULAR)];
    let mut code_and_constants = vec![section("__text", text_at, text.size, 1 << text_align, INSTRUCTIONS), stubs, section("__const", readonly_at, readonly_size, alignment, REGULAR)];
    if let [(_, _, first), ..] = *plan.globals.selectors() {
        let end = first + starts_of_names.len() as u64 * POINTER_SIZE;
        data = vec![
            section("__dream_slot", data_at, first, POINTER_SIZE, REGULAR),
            section("__objc_selrefs", data_at + first, end - first, POINTER_SIZE, SELECTOR_REFERENCES),
            section("__data", data_at + end, writable_size - end, POINTER_SIZE, REGULAR),
        ];
        constants.push(section("__objc_imageinfo", about_at, about_size, 4, REGULAR));
        code_and_constants.push(section("__objc_methname", selector_names_at, selector_names.len() as u64, 1, TEXTS));
    }
    code_and_constants.push(section("__unwind_info", unwind_at, unwind.size() as u64, 4, REGULAR));
    data.push(Section { offset: 0, ..section("__bss", zeroed_at, zeroed_size, alignment, ZERO_FILL) });
    let mut segments = Vec::from_iter((!is_library).then_some(nothing_at_zero));
    segments.push(segment("__TEXT", 0, constants_at, READ | EXECUTABLE, code_and_constants));
    let written_at = if options.few_pages {
        data.splice(..0, constants);
        constants_at
    } else {
        segments.push(Segment { flags: READ_ONLY_AFTER_FIXUPS, ..segment("__DATA_CONST", constants_at, data_at, READ | WRITE, constants) });
        data_at
    };
    segments.push(Segment { file_size: (data_at + writable_size - written_at).next_multiple_of(PAGE), ..segment("__DATA", written_at, address, READ | WRITE, data) });
    address = address.next_multiple_of(PAGE);
    let mut debug_at = vec![];
    if !debug_blobs.is_empty() {
        let offset = file.place(0, PAGE);
        let sections = debug_blobs.iter().map(|(which, start, rest)| {
            let size = (start.len() + rest) as u64;
            let at = file.place(size, 1);
            debug_at.push(at as usize);
            Section { address: base + address + at - offset, ..section(DEBUG_SECTIONS[*which as usize], at, size, 1, DEBUG) }
        });
        let sections = sections.collect();
        let size = file.place(0, PAGE) - offset;
        segments.push(Segment { name: "__DWARF", address: base + address, memory_size: size, offset, file_size: size, protection: READ, flags: 0, sections });
        address += size;
    }

    let link_edit = file.place(0, PAGE);
    let fixups_size = fixups_size(segments.len() + 1, &chains, &imports);
    let fixups_at = file.place(fixups_size as u64, 8);
    let text_offsets: FxHashMap<FuncId, u64> = if is_library { text.functions.iter().map(|f| (f.function, f.offset as u64)).collect() } else { FxHashMap::default() };
    let homes = [readonly_at, rebased_at, data_at, zeroed_at];
    let exports: Vec<(String, u64)> = exports
        .into_iter()
        .map(|e| {
            let at = match e.is {
                Sym::Func(f) => text_at + text_offsets[&f],
                Sym::Global(g) => plan.globals.homes.iter().find(|h| h.0 == g).map(|h| homes[h.1 as usize] + h.2).expect("an exported place is live"),
            };
            (format!("_{}", e.name), at)
        })
        .collect();
    let trie = trie(&exports);
    let trie_at = file.place(trie.len() as u64, 8);
    let texts_of_exports: Vec<u8> = exports.iter().flat_map(|e| e.0.bytes().chain([0])).collect();
    let has_symbols = options.symbols || options.debug_info;
    let local_symbols = if has_symbols { text.functions.len() + 1 } else { 0 };
    let first_import = local_symbols + exports.len();
    let all_symbols = first_import + imports.all.len();
    let symbols_at = file.place((all_symbols * SYMBOL_SIZE) as u64, 8) as usize;
    let indirect = imports.in_code.len() + imports.all.len();
    let indirect_at = file.place(indirect as u64 * 4, 4) as usize;
    let (import_texts, import_offsets) = imports.texts();
    let names_of_imports = if has_symbols { text.names_size as usize } else { 0 };
    let names_of_exports = names_of_imports + import_texts.len();
    let names_size = names_of_exports + texts_of_exports.len();
    let names_at = file.place(names_size as u64, 1) as usize;
    let signed = file.place(0, 16);
    let signature_size = signature::size(signed as usize, p.needs.seal) as u64;
    file.place(signature_size, 1);
    let size = file.next - link_edit;
    segments.push(Segment { name: "__LINKEDIT", address: base + address, memory_size: size.next_multiple_of(PAGE), offset: link_edit, file_size: size, protection: READ, flags: 0, sections: vec![] });
    if [address + size, file.next].iter().any(|end| *end >= ADDRESS_LIMIT) {
        return Err(LinkError::TooLarge);
    }

    let mut header = vec![];
    segments.iter().for_each(|s| put_segment(&mut header, s));
    words(&mut header, &[LC_DYLD_CHAINED_FIXUPS, 16, fixups_at as u32, fixups_size as u32]);
    words(&mut header, &[LC_SYMTAB, 24, symbols_at as u32, all_symbols as u32, names_at as u32, names_size as u32]);
    words(&mut header, &[LC_DYSYMTAB, 80, 0, local_symbols as u32, local_symbols as u32, exports.len() as u32, first_import as u32, imports.all.len() as u32]);
    words(&mut header, &[0, 0, 0, 0, 0, 0, indirect_at as u32, indirect as u32, 0, 0, 0, 0]);
    header.extend(named);
    let uuid_at = HEADER_SIZE + header.len() + 8;
    words(&mut header, &[LC_UUID, 24, 0, 0, 0, 0]);
    let [system, oldest, built_for] = platform(p.target);
    words(&mut header, &[LC_BUILD_VERSION, 24, system, oldest, built_for, 0]);
    if is_library {
        words(&mut header, &[LC_DYLD_EXPORTS_TRIE, 16, trie_at as u32, trie.len() as u32]);
    } else {
        words(&mut header, &[LC_MAIN, 24, text_at as u32, 0, 0, 0]);
    }
    header.extend(&libraries);
    words(&mut header, &[LC_CODE_SIGNATURE, 16, signed as u32, signature_size as u32]);
    assert_eq!(header.len(), commands_size);

    let mut image = vec![0u8; file.next as usize];
    let mut start = vec![];
    words(&mut start, &[MAGIC, CPU_ARM64, 0, if is_library { LIBRARY } else { EXECUTE }, (segments.len() + 8 + imports.libraries.len() + p.needs.search.len()) as u32, commands_size as u32, NO_UNDEFINED_DYNAMIC_TWO_LEVEL | if is_library { NO_REEXPORTED_LIBRARIES | NEVER_UNLOADED } else { POSITION_INDEPENDENT }, 0]);
    start.extend(header);
    image[..start.len()].copy_from_slice(&start);

    let mut addresses = Addresses::new(p, base, &plan, base + text_at, homes.map(|h| base + h));
    addresses.thread_slot = (start::slot_in_data(p.target) > 0).then_some(base + data_at);
    for (f, _) in live.externs.iter().zip(&imports.slots).filter(|e| e.1.is_none()) {
        addresses.place(*f, base + text_at + start::attach(p.target));
    }
    for (i, f) in imports.in_code.iter().enumerate() {
        let at = stubs_at + i as u64 * STUB_SIZE;
        addresses.place(*f, base + at);
        let fits = put_stub(&mut image[at as usize..][..STUB_SIZE as usize], base + at, base + constants_at + imports.of_extern[f] as u64 * POINTER_SIZE);
        assert!(fits, "the stubs reach every address of the image");
    }
    let places = start::Places {
        text: text_at,
        text_size: text.size,
        thread_block: zeroed_at,
        entry: if is_library { 0 } else { addresses.of(Sym::Func(plan.entry.expect("programs have an entry"))) - base },
        trap_table: readonly_at + plan.traps_in_readonly,
        file_names: readonly_at + plan.names_in_readonly,
        imports: constants_at,
        thread_slot: data_at,
        global_pointer: 0,
        makes_texts: true,
    };
    start::put(p.target, &places, &options, &mut image[text_at as usize..][..start_size]);
    unwind.put(text_at as u32, (text_at + text.size) as u32, &mut image[unwind_at as usize..][..unwind.size()]);
    for ((_, blob, _), at) in debug_blobs.iter().zip(&debug_at) {
        image[*at..][..blob.len()].copy_from_slice(blob);
    }
    if has_symbols {
        put_symbol(&mut image[symbols_at..], 1, LOCAL_SYMBOL, TEXT_SECTION, 0, base + text_at);
        image[names_at + 1..][..START_NAME.len()].copy_from_slice(START_NAME.as_bytes());
    }
    for (i, at) in import_offsets.iter().enumerate() {
        let import = &imports.all[i];
        let description = (import.library as u16 + 1) << 8 | if import.is_weak { WEAK_REFERENCE } else { 0 };
        put_symbol(&mut image[symbols_at + (first_import + i) * SYMBOL_SIZE..], names_of_imports as u32 + at, UNDEFINED_SYMBOL, 0, description, 0);
    }
    let mut name_of_export = names_of_exports as u32;
    for (i, (name, at)) in exports.iter().enumerate() {
        put_symbol(&mut image[symbols_at + (local_symbols + i) * SYMBOL_SIZE..], name_of_export, EXPORTED_SYMBOL, TEXT_SECTION, 0, base + at);
        name_of_export += name.len() as u32 + 1;
    }
    image[trie_at as usize..][..trie.len()].copy_from_slice(&trie);
    image[names_at + names_of_exports..][..texts_of_exports.len()].copy_from_slice(&texts_of_exports);
    image[names_at + names_of_imports..][..import_texts.len()].copy_from_slice(&import_texts);
    let mut table = vec![];
    words(&mut table, &imports.in_code.iter().map(|f| imports.of_extern[f]).chain(0..imports.all.len() as u32).map(|s| first_import as u32 + s).collect::<Vec<_>>());
    image[indirect_at..][..table.len()].copy_from_slice(&table);
    image[fixups_at as usize..][..fixups_size].copy_from_slice(&fixups(base, &segments, &chains, &imports));

    let after_start = |i: usize| debug_at.get(i).map(|at| at + debug_blobs[i].1.len());
    let symbol = |i: usize, f: &Placed, address: u64, image: &Buffer| {
        put_symbol(unsafe { image.slice(symbols_at + (i + 1) * SYMBOL_SIZE, SYMBOL_SIZE) }, f.name, LOCAL_SYMBOL, TEXT_SECTION, 0, address);
        let name = p.module.decls[f.function].name.as_bytes();
        unsafe { image.slice(names_at + f.name as usize, name.len()) }.copy_from_slice(name);
    };
    let places = Places {
        text: Position { offset: text_at, address: base + text_at },
        readonly: Position { offset: readonly_at, address: base + readonly_at },
        rebased: Position { offset: 0, address: 0 },
        lines: after_start(0),
        frames: after_start(1),
        symbol: has_symbols.then_some(&symbol),
    };
    fill(p, pieces, &plan, &places, &addresses, &mut image)?;
    fill_globals(p, &plan, &addresses, &mut image, homes, |value, field| {
        let offset = value.wrapping_sub(base);
        assert!(offset < 1 << 36, "a pointer in a global leads out of the image");
        field.copy_from_slice(&offset.to_le_bytes());
    })?;
    for &(id, home, at) in plan.globals.homes.iter().filter(|g| g.1 != Home::Zeroed) {
        for &(offset, target, addend) in &p.module.globals[id].relocs {
            let Sym::Func(f) = target else { continue };
            let Some(import) = imports.of_extern.get(&f) else { continue };
            assert!((0..=LARGEST_ADDEND).contains(&addend), "a pointer in a global lies too far behind a symbol of another library");
            let field = &mut image[(homes[home as usize] + at) as usize + offset as usize..][..8];
            field.copy_from_slice(&(IS_IMPORT | *import as u64 | (addend as u64) << 24).to_le_bytes());
        }
    }
    if start::slot_in_data(p.target) > 0 {
        image[data_at as usize..][..8].copy_from_slice(&start::SLOT_ALWAYS_EMPTY.to_le_bytes());
    }
    for i in 0..imports.all.len() {
        image[constants_at as usize + i * POINTER_SIZE as usize..][..8].copy_from_slice(&(IS_IMPORT | i as u64).to_le_bytes());
    }
    if has_selectors {
        image[selector_names_at as usize..][..selector_names.len()].copy_from_slice(&selector_names);
        image[about_at as usize..][..about_size as usize].copy_from_slice(&ABOUT_OBJECTIVE_C.map(u32::to_le_bytes).concat());
        for ((_, _, at), start) in plan.globals.selectors().iter().zip(&starts_of_names) {
            image[(data_at + at) as usize..][..8].copy_from_slice(&(selector_names_at + start).to_le_bytes());
        }
    }
    chains.iter().for_each(|c| c.tie(&mut image[segments[c.segment].offset as usize..]));
    signature::sign(&mut image, signed as usize, constants_at, uuid_at, !is_library, p.needs.seal);
    Ok(image)
}
