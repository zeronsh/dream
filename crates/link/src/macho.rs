use crate::image::{ADDRESS_LIMIT, Addresses, Buffer, Home, Placed, Places, Plan, Position, START_NAME, blobs_of_debug_info, fill, fill_globals, largest_alignment, plan, text_alignment};
use crate::pieces::Pieces;
use crate::unwind::{Ranges, of_function};
use crate::{LinkError, Options, Program, signature, start};
use dream_base::FxHashMap;
use dream_ir::Sym;
use dream_obj::{EXTERN_PREFIX, RelocKind};

const BASE_ADDRESS: u64 = 1 << 32;
const PAGE: u64 = 16 << 10;
const HEADER_SIZE: usize = 32;
const SEGMENT_SIZE: usize = 72;
const SECTION_SIZE: usize = 80;
const SYMBOL_SIZE: usize = 16;
const POINTER_SIZE: u64 = 8;

const MAGIC: u32 = 0xfeed_facf;
const CPU_ARM64: u32 = 0x0100_000c;
const EXECUTE: u32 = 2;
const NO_UNDEFINED_DYNAMIC_TWO_LEVEL_PIE: u32 = 0x20_0085;

const LC_SYMTAB: u32 = 0x2;
const LC_DYSYMTAB: u32 = 0xb;
const LC_LOAD_DYLIB: u32 = 0xc;
const LC_LOAD_DYLINKER: u32 = 0xe;
const LC_SEGMENT_64: u32 = 0x19;
const LC_UUID: u32 = 0x1b;
const LC_CODE_SIGNATURE: u32 = 0x1d;
const LC_BUILD_VERSION: u32 = 0x32;
const LC_MAIN: u32 = 0x8000_0028;
const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;

const READ: u32 = 1;
const WRITE: u32 = 2;
const EXECUTABLE: u32 = 4;
const READ_ONLY_AFTER_FIXUPS: u32 = 0x10;

const REGULAR: u32 = 0;
const ZERO_FILL: u32 = 1;
const POINTERS: u32 = 6;
const STUBS: u32 = 8;
const INSTRUCTIONS: u32 = 0x8000_0400;
const DEBUG: u32 = 0x0200_0000;

const PLATFORM_MACOS: u32 = 1;
const OLDEST_SYSTEM: u32 = 14 << 16 | 4 << 8;
const BUILT_FOR: u32 = 14 << 16;
const ANY_VERSION: u32 = 1 << 16;
const SYSTEM_LIBRARY: &str = "/usr/lib/libSystem.B.dylib";
const LOADER: &str = "/usr/lib/dyld";
const LIBRARY_ORDINAL: u32 = 1;

const LOCAL_SYMBOL: u8 = 0x0e;
const UNDEFINED_SYMBOL: u8 = 0x01;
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

fn words(out: &mut Vec<u8>, words: &[u32]) {
    out.extend(words.iter().flat_map(|w| w.to_le_bytes()));
}
fn longs(out: &mut Vec<u8>, longs: &[u64]) {
    out.extend(longs.iter().flat_map(|w| w.to_le_bytes()));
}
fn name(out: &mut Vec<u8>, name: &str) {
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

fn put_symbol(out: &mut [u8], name: u32, kind: u8, section: u8, description: u16, value: u64) {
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

struct Imports<'a> {
    names: Vec<&'a str>,
    slots: Vec<u32>,
}
impl<'a> Imports<'a> {
    fn new(p: &Program<'a>, plan: &Plan<'_>) -> Imports<'a> {
        let mut names = start::IMPORTS.to_vec();
        let mut known: FxHashMap<&str, u32> = names.iter().enumerate().map(|(i, n)| (*n, i as u32)).collect();
        let slots = plan.live.externs.iter().map(|f| {
            let name = p.module.decls[*f].name.strip_prefix(EXTERN_PREFIX).expect("imports have the prefix");
            *known.entry(name).or_insert_with(|| {
                names.push(name);
                names.len() as u32 - 1
            })
        });
        let slots = slots.collect();
        Imports { names, slots }
    }
    fn texts(&self) -> (Vec<u8>, Vec<u32>) {
        let mut texts = vec![0];
        let offsets = self.names.iter().map(|n| {
            let at = texts.len() as u32;
            texts.push(b'_');
            texts.extend(n.as_bytes());
            texts.push(0);
            at
        });
        let offsets = offsets.collect();
        (texts, offsets)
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
    (FIXUPS_HEADER + starts + imports.names.len() * 4 + imports.texts().0.len()).next_multiple_of(8)
}

fn fixups(segments: &[Segment], chains: &[Chain], imports: &Imports<'_>) -> Vec<u8> {
    let first = (4 + segments.len() * 4).next_multiple_of(8);
    let mut offsets = vec![0; segments.len()];
    let mut starts = vec![];
    for c in chains.iter().filter(|c| !c.pointers.is_empty()) {
        offsets[c.segment] = (first + starts.len()) as u32;
        starts.extend(c.starts(segments[c.segment].address - BASE_ADDRESS));
    }
    let imports_at = FIXUPS_HEADER + first + starts.len();
    let (texts, names) = imports.texts();
    let mut out = vec![];
    words(&mut out, &[0, FIXUPS_HEADER as u32, imports_at as u32, (imports_at + names.len() * 4) as u32, names.len() as u32, IMPORT, 0, 0]);
    words(&mut out, &[segments.len() as u32]);
    words(&mut out, &offsets);
    out.resize(FIXUPS_HEADER + first, 0);
    out.extend(starts);
    words(&mut out, &names.iter().map(|at| LIBRARY_ORDINAL | at << 9).collect::<Vec<_>>());
    out.extend(texts);
    out.resize(out.len().next_multiple_of(8), 0);
    out
}

fn put_stub(out: &mut [u8], address: u64, slot: u64) -> bool {
    out.as_chunks_mut::<4>().0.iter_mut().zip(STUB).for_each(|(o, w)| *o = w.to_le_bytes());
    RelocKind::Page21.apply(out, address, slot as i64) && RelocKind::Low12.apply(&mut out[4..], address + 4, slot as i64)
}

const DEBUG_SECTIONS: [&str; 4] = ["__debug_line", "__debug_frame", "__debug_abbrev", "__debug_info"];

const SECTIONS_IN_MEMORY: usize = 8;

fn size_of_commands(debug_sections: usize) -> usize {
    let segments = 5 + (debug_sections > 0) as usize;
    let fixups_symbols_uuid_version_main_signature = 16 + 24 + 80 + 24 + 24 + 24 + 16;
    let texts = with_text(LC_LOAD_DYLINKER, &[], LOADER).len() + with_text(LC_LOAD_DYLIB, &[0; 3], SYSTEM_LIBRARY).len();
    segments * SEGMENT_SIZE + (SECTIONS_IN_MEMORY + debug_sections) * SECTION_SIZE + fixups_symbols_uuid_version_main_signature + texts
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
    let plan = plan(p, pieces, |g| if g.relocs.is_empty() { Home::Readonly } else { Home::Rebased })?;
    let Plan { live, ref text, readonly_size, .. } = plan;
    let imports = Imports::new(p, &plan);
    let start_size = start::code(p.target).len();
    let unwind = Ranges::new(std::iter::once((0, 0)).chain(text.functions.iter().flat_map(|f| {
        let shape = pieces.shape(f.function);
        of_function(f.offset, shape.code, shape.unwind, pieces.bare(f.function))
    })));
    let alignment = largest_alignment(p, live).max(64);

    let commands_size = size_of_commands(if options.debug_info { DEBUG_SECTIONS.len() } else { 0 });
    let mut file = Layout { next: (HEADER_SIZE + commands_size) as u64 };
    let text_align = text_alignment(live, pieces);
    let text_at = file.place(text.size, 1 << text_align);
    let debug_blobs = if options.debug_info { blobs_of_debug_info(p, &plan, BASE_ADDRESS + text_at).to_vec() } else { vec![] };
    let stubs_at = file.place(live.externs.len() as u64 * STUB_SIZE, 4);
    let readonly_at = file.place(readonly_size, alignment);
    let unwind_at = file.place(unwind.size() as u64, 4);
    let constants_at = file.place(0, PAGE);
    let got_size = imports.names.len() as u64 * POINTER_SIZE;
    file.place(got_size, 1);
    let rebased_size = plan.globals.size(Home::Rebased);
    let rebased_at = file.place(rebased_size, alignment);
    let data_at = file.place(0, PAGE);
    let writable_size = plan.globals.size(Home::Writable);
    file.place(writable_size, 1);
    let zeroed_at = file.next.next_multiple_of(alignment);
    let zeroed_size = plan.globals.size(Home::Zeroed);
    let mut address = zeroed_at + zeroed_size;
    if address >= ADDRESS_LIMIT {
        return Err(LinkError::TooLarge);
    }
    let chains = [
        Chain { segment: 2, pointers: (0..imports.names.len() as u64).map(|i| i * POINTER_SIZE).chain(chain_of(p, &plan, Home::Rebased, rebased_at - constants_at)).collect() },
        Chain { segment: 3, pointers: chain_of(p, &plan, Home::Writable, 0) },
    ];
    if chains.iter().any(|c| c.pages() >= NO_POINTERS_IN_PAGE as usize) {
        return Err(LinkError::TooLarge);
    }

    let section = |name, at, size, align: u64, flags| Section { name, address: BASE_ADDRESS + at, size, offset: at, align_log2: align.trailing_zeros(), flags, reserved: [0; 2] };
    let segment = |name, from: u64, to: u64, protection, sections| Segment { name, address: BASE_ADDRESS + from, memory_size: to.next_multiple_of(PAGE) - from, offset: from, file_size: to.next_multiple_of(PAGE) - from, protection, flags: 0, sections };
    let stubs = Section { reserved: [0, STUB_SIZE as u32], ..section("__stubs", stubs_at, live.externs.len() as u64 * STUB_SIZE, 4, STUBS | INSTRUCTIONS) };
    let got = Section { reserved: [live.externs.len() as u32, 0], ..section("__got", constants_at, got_size, POINTER_SIZE, POINTERS) };
    let mut segments = vec![
        Segment { name: "__PAGEZERO", address: 0, memory_size: BASE_ADDRESS, offset: 0, file_size: 0, protection: 0, flags: 0, sections: vec![] },
        segment(
            "__TEXT",
            0,
            constants_at,
            READ | EXECUTABLE,
            vec![section("__text", text_at, text.size, 1 << text_align, INSTRUCTIONS), stubs, section("__const", readonly_at, readonly_size, alignment, REGULAR), section("__unwind_info", unwind_at, unwind.size() as u64, 4, REGULAR)],
        ),
        Segment { flags: READ_ONLY_AFTER_FIXUPS, ..segment("__DATA_CONST", constants_at, data_at, READ | WRITE, vec![got, section("__const", rebased_at, rebased_size, alignment, REGULAR)]) },
        Segment {
            file_size: writable_size.next_multiple_of(PAGE),
            ..segment("__DATA", data_at, address, READ | WRITE, vec![section("__data", data_at, writable_size, alignment, REGULAR), Section { offset: 0, ..section("__bss", zeroed_at, zeroed_size, alignment, ZERO_FILL) }])
        },
    ];
    address = address.next_multiple_of(PAGE);
    let mut debug_at = vec![];
    if !debug_blobs.is_empty() {
        let offset = file.place(0, PAGE);
        let sections = debug_blobs.iter().map(|(which, start, rest)| {
            let size = (start.len() + rest) as u64;
            let at = file.place(size, 1);
            debug_at.push(at as usize);
            Section { address: BASE_ADDRESS + address + at - offset, ..section(DEBUG_SECTIONS[*which as usize], at, size, 1, DEBUG) }
        });
        let sections = sections.collect();
        let size = file.place(0, PAGE) - offset;
        segments.push(Segment { name: "__DWARF", address: BASE_ADDRESS + address, memory_size: size, offset, file_size: size, protection: READ, flags: 0, sections });
        address += size;
    }

    let link_edit = file.place(0, PAGE);
    let fixups_size = fixups_size(segments.len() + 1, &chains, &imports);
    let fixups_at = file.place(fixups_size as u64, 8);
    let has_symbols = options.symbols || options.debug_info;
    let local_symbols = if has_symbols { text.functions.len() + 1 } else { 0 };
    let symbols_at = file.place(((local_symbols + imports.names.len()) * SYMBOL_SIZE) as u64, 8) as usize;
    let indirect = live.externs.len() + imports.names.len();
    let indirect_at = file.place(indirect as u64 * 4, 4) as usize;
    let (import_texts, import_offsets) = imports.texts();
    let names_of_imports = if has_symbols { text.names_size as usize } else { 0 };
    let names_size = names_of_imports + import_texts.len();
    let names_at = file.place(names_size as u64, 1) as usize;
    let signed = file.place(0, 16);
    let signature_size = signature::size(signed as usize) as u64;
    file.place(signature_size, 1);
    let size = file.next - link_edit;
    segments.push(Segment { name: "__LINKEDIT", address: BASE_ADDRESS + address, memory_size: size.next_multiple_of(PAGE), offset: link_edit, file_size: size, protection: READ, flags: 0, sections: vec![] });
    if [address + size, file.next].iter().any(|end| *end >= ADDRESS_LIMIT) {
        return Err(LinkError::TooLarge);
    }

    let mut header = vec![];
    segments.iter().for_each(|s| put_segment(&mut header, s));
    words(&mut header, &[LC_DYLD_CHAINED_FIXUPS, 16, fixups_at as u32, fixups_size as u32]);
    words(&mut header, &[LC_SYMTAB, 24, symbols_at as u32, (local_symbols + imports.names.len()) as u32, names_at as u32, names_size as u32]);
    words(&mut header, &[LC_DYSYMTAB, 80, 0, local_symbols as u32, local_symbols as u32, 0, local_symbols as u32, imports.names.len() as u32]);
    words(&mut header, &[0, 0, 0, 0, 0, 0, indirect_at as u32, indirect as u32, 0, 0, 0, 0]);
    header.extend(with_text(LC_LOAD_DYLINKER, &[], LOADER));
    let uuid_at = HEADER_SIZE + header.len() + 8;
    words(&mut header, &[LC_UUID, 24, 0, 0, 0, 0]);
    words(&mut header, &[LC_BUILD_VERSION, 24, PLATFORM_MACOS, OLDEST_SYSTEM, BUILT_FOR, 0]);
    words(&mut header, &[LC_MAIN, 24, text_at as u32, 0, 0, 0]);
    header.extend(with_text(LC_LOAD_DYLIB, &[2, ANY_VERSION, ANY_VERSION], SYSTEM_LIBRARY));
    words(&mut header, &[LC_CODE_SIGNATURE, 16, signed as u32, signature_size as u32]);
    assert_eq!(header.len(), commands_size);

    let mut image = vec![0u8; file.next as usize];
    let mut start = vec![];
    words(&mut start, &[MAGIC, CPU_ARM64, 0, EXECUTE, segments.len() as u32 + 9, commands_size as u32, NO_UNDEFINED_DYNAMIC_TWO_LEVEL_PIE, 0]);
    start.extend(header);
    image[..start.len()].copy_from_slice(&start);

    let homes = [readonly_at, rebased_at, data_at, zeroed_at];
    let mut addresses = Addresses::new(p, BASE_ADDRESS, &plan, BASE_ADDRESS + text_at, homes.map(|h| BASE_ADDRESS + h));
    for (i, (f, slot)) in live.externs.iter().zip(&imports.slots).enumerate() {
        let at = stubs_at + i as u64 * STUB_SIZE;
        addresses.place(*f, BASE_ADDRESS + at);
        let fits = put_stub(&mut image[at as usize..][..STUB_SIZE as usize], BASE_ADDRESS + at, BASE_ADDRESS + constants_at + *slot as u64 * POINTER_SIZE);
        assert!(fits, "the stubs reach every address of the image");
    }
    let places = start::Places {
        text: text_at,
        text_size: text.size,
        thread_block: zeroed_at,
        entry: addresses.of(Sym::Func(plan.entry.expect("programs have an entry"))) - BASE_ADDRESS,
        trap_table: readonly_at + plan.traps_in_readonly,
        file_names: readonly_at + plan.names_in_readonly,
        imports: constants_at,
        thread_slot: 0,
    };
    start::put(p.target, &places, &options, &mut image[text_at as usize..][..start_size]);
    unwind.put(text_at as u32, (text_at + text.size) as u32, &mut image[unwind_at as usize..][..unwind.size()]);
    for ((_, blob, _), at) in debug_blobs.iter().zip(&debug_at) {
        image[*at..][..blob.len()].copy_from_slice(blob);
    }
    if has_symbols {
        put_symbol(&mut image[symbols_at..], 1, LOCAL_SYMBOL, TEXT_SECTION, 0, BASE_ADDRESS + text_at);
        image[names_at + 1..][..START_NAME.len()].copy_from_slice(START_NAME.as_bytes());
    }
    for (i, at) in import_offsets.iter().enumerate() {
        put_symbol(&mut image[symbols_at + (local_symbols + i) * SYMBOL_SIZE..], names_of_imports as u32 + at, UNDEFINED_SYMBOL, 0, (LIBRARY_ORDINAL << 8) as u16, 0);
    }
    image[names_at + names_of_imports..][..import_texts.len()].copy_from_slice(&import_texts);
    let mut table = vec![];
    words(&mut table, &imports.slots.iter().copied().chain(0..imports.names.len() as u32).map(|s| local_symbols as u32 + s).collect::<Vec<_>>());
    image[indirect_at..][..table.len()].copy_from_slice(&table);
    image[fixups_at as usize..][..fixups_size].copy_from_slice(&fixups(&segments, &chains, &imports));

    let after_start = |i: usize| debug_at.get(i).map(|at| at + debug_blobs[i].1.len());
    let symbol = |i: usize, f: &Placed, address: u64, image: &Buffer| {
        put_symbol(unsafe { image.slice(symbols_at + (i + 1) * SYMBOL_SIZE, SYMBOL_SIZE) }, f.name, LOCAL_SYMBOL, TEXT_SECTION, 0, address);
        let name = p.module.decls[f.function].name.as_bytes();
        unsafe { image.slice(names_at + f.name as usize, name.len()) }.copy_from_slice(name);
    };
    let places = Places {
        text: Position { offset: text_at, address: BASE_ADDRESS + text_at },
        readonly: Position { offset: readonly_at, address: BASE_ADDRESS + readonly_at },
        lines: after_start(0),
        frames: after_start(1),
        symbol: has_symbols.then_some(&symbol),
    };
    fill(p, pieces, &plan, &places, &addresses, &mut image)?;
    fill_globals(p, &plan, &addresses, &mut image, homes, |value, field| {
        let offset = value.wrapping_sub(BASE_ADDRESS);
        assert!(offset < 1 << 36, "a pointer in a global leads out of the image");
        field.copy_from_slice(&offset.to_le_bytes());
    })?;
    for i in 0..imports.names.len() {
        image[constants_at as usize + i * POINTER_SIZE as usize..][..8].copy_from_slice(&(IS_IMPORT | i as u64).to_le_bytes());
    }
    chains.iter().for_each(|c| c.tie(&mut image[segments[c.segment].offset as usize..]));
    signature::sign(&mut image, signed as usize, constants_at, uuid_at);
    Ok(image)
}
