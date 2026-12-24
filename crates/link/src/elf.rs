use crate::image::{ADDRESS_LIMIT, Addresses, Buffer, Home, Placed, Places, Plan, Position, START_NAME, blobs_of_debug_info, fill, fill_globals, largest_alignment, no_sections, plan, text_alignment};
use crate::pieces::Pieces;
use crate::dynamic::{RELOCATION_SIZE, Tables, interpreter};
use crate::rebase::RebasedWords;
use crate::{LinkError, Options, Program, start};
use dream_ir::Sym;
use dream_obj::{Arch, Form, Os, Target};

const LARGEST_PAGE_OF_ANDROID: u64 = 16 << 10;
const ALIGNMENT_OF_THREADS_ON_ANDROID: u64 = 64;
const SMALLEST_PAGE: u64 = 4 << 10;
const BASE_ADDRESS: u64 = 0x40_0000;
pub const EHDR_SIZE: u64 = 64;
pub const PHDR_SIZE: u64 = 56;
pub const SHDR_SIZE: usize = 64;
pub const SYMBOL_SIZE: usize = 24;

#[derive(Default, Clone, Copy)]
pub struct Section {
    pub name: &'static str,
    pub kind: u32,
    pub flags: u64,
    pub address: u64,
    pub offset: u64,
    pub size: u64,
    pub link: u32,
    pub info: u32,
    pub align: u64,
    pub entry_size: u64,
}

pub struct Segment {
    pub kind: u32,
    pub flags: u32,
    pub offset: u64,
    pub address: u64,
    pub file_size: u64,
    pub memory_size: u64,
    pub align: u64,
}

pub const ET_EXEC: u16 = 2;
const ET_DYN: u16 = 3;
pub const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PT_NOTE: u32 = 4;
const PT_PHDR: u32 = 6;
const PT_TLS: u32 = 7;
const PT_GNU_RELRO: u32 = 0x6474_e552;
const PT_GNU_STACK: u32 = 0x6474_e551;
pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;
pub const PF_R: u32 = 4;
pub const SHT_PROGBITS: u32 = 1;
pub const SHT_SYMTAB: u32 = 2;
pub const SHT_STRTAB: u32 = 3;
const REBASE_NAME: &str = "_rebase";
const SHT_RELA: u32 = 4;
const SHT_DYNAMIC: u32 = 6;
const SHT_RELR: u32 = 19;
const SHT_NOTE: u32 = 7;
pub const SHT_NOBITS: u32 = 8;
pub const SHF_WRITE: u64 = 1;
pub const SHF_ALLOC: u64 = 2;
pub const SHF_EXEC: u64 = 4;
pub const STT_FUNC: u8 = 2;
const STATIC_SEGMENTS: usize = 4;

const MARK_OF_FREEBSD: u8 = 9;
const OLDEST_FREEBSD: u32 = 1_400_097;

fn note(os: Os) -> Vec<u8> {
    if os != Os::FreeBsd {
        return vec![];
    }
    let mut out = [8, 4, 1].map(u32::to_le_bytes).concat();
    out.extend(b"FreeBSD\0");
    out.extend(OLDEST_FREEBSD.to_le_bytes());
    out
}

pub fn put_ehdr(out: &mut Vec<u8>, kind: u16, target: Target, entry: u64, segments: usize, sections: usize, section_table: u64) {
    let machine = machine(target.arch);
    let mark = if target.os == Os::FreeBsd { MARK_OF_FREEBSD } else { 0 };
    out.extend([0x7f, b'E', b'L', b'F', 2, 1, 1, mark, 0, 0, 0, 0, 0, 0, 0, 0]);
    out.extend([kind, machine.number].map(u16::to_le_bytes).concat());
    out.extend(1u32.to_le_bytes());
    out.extend([entry, EHDR_SIZE, section_table].map(u64::to_le_bytes).concat());
    out.extend(machine.flags.to_le_bytes());
    let names = sections.saturating_sub(1);
    out.extend([EHDR_SIZE as u16, PHDR_SIZE as u16, segments as u16, SHDR_SIZE as u16, sections as u16, names as u16].map(u16::to_le_bytes).concat());
}

pub fn put_phdr(out: &mut Vec<u8>, s: &Segment) {
    out.extend([s.kind, s.flags].map(u32::to_le_bytes).concat());
    out.extend([s.offset, s.address, s.address, s.file_size, s.memory_size, s.align].map(u64::to_le_bytes).concat());
}

pub fn put_shdr(out: &mut Vec<u8>, s: &Section, name: u32) {
    out.extend([name, s.kind].map(u32::to_le_bytes).concat());
    out.extend([s.flags, s.address, s.offset, s.size].map(u64::to_le_bytes).concat());
    out.extend([s.link, s.info].map(u32::to_le_bytes).concat());
    out.extend([s.align, s.entry_size].map(u64::to_le_bytes).concat());
}

pub fn put_symbol(out: &mut [u8], name: u32, kind: u8, section: u16, value: u64, size: u64) {
    out[0..4].copy_from_slice(&name.to_le_bytes());
    out[4] = kind;
    out[6..8].copy_from_slice(&section.to_le_bytes());
    out[8..16].copy_from_slice(&value.to_le_bytes());
    out[16..24].copy_from_slice(&size.to_le_bytes());
}

pub struct FileLayout {
    pub next: u64,
    pub sections: Vec<Section>,
}
impl FileLayout {
    pub fn add(&mut self, s: Section) -> u64 {
        let offset = self.next.next_multiple_of(s.align.max(1));
        if s.kind != SHT_NOBITS {
            self.next = offset + s.size;
        }
        self.sections.push(Section { offset, ..s });
        offset
    }
}

const SHORT_FORMS_AND_DOUBLES_IN_REGISTERS: u32 = 5;

pub struct Machine {
    pub number: u16,
    flags: u32,
    largest_page: u64,
    stub_size: u64,
}
fn machine_of(target: Target) -> Machine {
    let own = machine(target.arch);
    if target.os == Os::Android { Machine { largest_page: LARGEST_PAGE_OF_ANDROID, ..own } } else { own }
}
pub fn machine(arch: Arch) -> Machine {
    match arch {
        Arch::X64 => Machine { number: 62, flags: 0, largest_page: 4 << 10, stub_size: 8 },
        Arch::A64 => Machine { number: 183, flags: 0, largest_page: 64 << 10, stub_size: 16 },
        Arch::Rv64 => Machine { number: 243, flags: SHORT_FORMS_AND_DOUBLES_IN_REGISTERS, largest_page: 4 << 10, stub_size: 16 },
        Arch::Wasm32 => unreachable!("a WebAssembly module is not written by this part of the compiler"),
    }
}

const STUB_ON_ARM: [u32; 4] = [0x9000_0010, 0xf940_0210, 0xd61f_0200, 0xd420_0000];
const STUB_ON_RISCV: [u32; 4] = [0x0000_0f97, 0x000f_bf83, 0x000f_8067, 0];
fn put_stub(arch: Arch, stub: &mut [u8], at: u64, slot: u64) {
    let words = match arch {
        Arch::A64 => Some(STUB_ON_ARM),
        Arch::Rv64 => Some(STUB_ON_RISCV),
        _ => None,
    };
    if let Some(words) = words {
        stub.copy_from_slice(&words.map(u32::to_le_bytes).concat());
        assert!(start::put_address(arch, stub, at, slot), "the stubs reach every address of the image");
        return;
    }
    let distance = slot.wrapping_sub(at + JUMP_THROUGH_SLOT.len() as u64 + 4) as i32;
    stub.fill(0xcc);
    stub[..2].copy_from_slice(&JUMP_THROUGH_SLOT);
    stub[2..6].copy_from_slice(&distance.to_le_bytes());
}

pub fn global_pointer(data: u64) -> u64 {
    data + 0x800
}

fn next_segment(page: u64, address_end: u64, offset: u64) -> u64 {
    address_end.next_multiple_of(page) + offset % page
}

const SIZE_OF_THREAD_SLOT: u64 = 8;
const JUMP_THROUGH_SLOT: [u8; 2] = [0xff, 0x25];
pub const DEBUG_SECTIONS: [&str; 4] = [".debug_line", ".debug_frame", ".debug_abbrev", ".debug_info"];

pub fn link(p: &Program<'_>, pieces: &Pieces, options: Options) -> Result<Vec<u8>, LinkError> {
    let machine = machine_of(p.target);
    let (stub_size, interpreter) = (machine.stub_size, interpreter(p.target));
    let is_library = p.target.form == Form::Library;
    let lies_anywhere = p.target.lies_anywhere();
    let has_own_threads = start::runs_when_loaded(p.target).is_none();
    let note = note(p.target.os);
    let base = if lies_anywhere { 0 } else { BASE_ADDRESS };
    let plan = plan(p, pieces, &options, |g| if lies_anywhere && !g.relocs.is_empty() { Home::Rebased } else { Home::Readonly })?;
    let Plan { live, ref text, readonly_size, .. } = plan;
    no_sections(p, &plan)?;
    let is_static = p.target.form == Form::Static;
    let tables = if is_static { None } else { Some(Tables::new(p, &plan)?) };
    let starts_with_rebase = lies_anywhere && tables.as_ref().is_none_or(|t| t.starts_with_rebase);
    let rebased_words = starts_with_rebase.then(|| RebasedWords::new(p, &plan, |target| tables.as_ref().is_some_and(|t| t.is_import(target))));
    let (writable_size, zeroed_size) = (plan.globals.size(Home::Writable), plan.globals.size(Home::Zeroed));
    let has_own_table = is_static && rebased_words.is_some();
    let own_segments = if has_own_table { 1 + 2 * (plan.globals.size(Home::Rebased) > 0) as usize } else { 0 };
    let count_of_segments = STATIC_SEGMENTS + own_segments + [0, 5, 3][p.target.form as usize] - !has_own_threads as usize + !note.is_empty() as usize;
    let mut file = FileLayout { next: EHDR_SIZE + PHDR_SIZE * count_of_segments as u64, sections: vec![Section::default()] };
    let page_aligned = largest_alignment(p, live) > 64;
    let alignment = if page_aligned { 4096 } else { 64 };
    let headers_end = file.next;
    let note_offset = if note.is_empty() { 0 } else { file.add(Section { name: ".note.tag", kind: SHT_NOTE, flags: SHF_ALLOC, address: base + headers_end, size: note.len() as u64, align: 4, ..Default::default() }) };
    let mut placed_tables = vec![];
    if let Some(tables) = &tables {
        if !is_library {
            let offset = file.next;
            file.add(Section { name: ".interp", kind: SHT_PROGBITS, flags: SHF_ALLOC, address: base + offset, size: interpreter.len() as u64, align: 1, ..Default::default() });
        }
        for s in tables.sections(file.sections.len() as u32) {
            let address = base + file.next.next_multiple_of(s.align);
            file.add(Section { address, ..s });
            placed_tables.push(*file.sections.last().expect("it was just added"));
        }
    }
    let mut dynamic = Section::default();
    let mut placed_words = Section::default();
    let mut placed_singles = Section::default();
    if let Some(words) = &rebased_words {
        let mut add = |s: Section| {
            let offset = file.next.next_multiple_of(8);
            let s = Section { address: base + offset, offset, flags: SHF_ALLOC, align: 8, ..s };
            if s.size > 0 {
                file.add(s);
            }
            s
        };
        placed_words = add(Section { name: ".relr.dyn", kind: SHT_RELR, size: words.words.len() as u64 * 8, entry_size: 8, ..Default::default() });
        placed_singles = add(Section { name: if is_static { ".rela.dyn" } else { ".rela.own" }, kind: SHT_RELA, size: words.singles.len() as u64 * RELOCATION_SIZE as u64, entry_size: RELOCATION_SIZE as u64, ..Default::default() });
        if is_static {
            dynamic = add(Section { name: ".dynamic", kind: SHT_DYNAMIC, size: words.dynamic([Section::default(); 2]).len() as u64, entry_size: 16, ..Default::default() });
        }
    }
    let readonly_align = if text.rodata_size == 0 && !live.globals.iter().any(|g| p.module.globals[*g].align_log2 > 3) { 8 } else { alignment };
    let readonly_address = base + file.next.next_multiple_of(readonly_align);
    let readonly_offset = file.add(Section { name: ".rodata", kind: SHT_PROGBITS, flags: SHF_ALLOC, address: readonly_address, size: readonly_size, align: readonly_align, ..Default::default() });
    let text_align = text_alignment(live, pieces);
    let text_offset = file.next.next_multiple_of(1 << text_align);
    let text_address = next_segment(machine.largest_page, readonly_address + readonly_size, text_offset);
    let text_section = file.sections.len() as u16;
    file.add(Section { name: ".text", kind: SHT_PROGBITS, flags: SHF_ALLOC | SHF_EXEC, address: text_address, size: text.size, align: 1 << text_align, ..Default::default() });
    let mut text_end = text_address + text.size;
    let mut stubs = Position { offset: 0, address: 0 };
    let mut rebase = Position { offset: 0, address: 0 };
    if placed_words.size + placed_singles.size > 0 {
        let address = text_end.next_multiple_of(16);
        let size = start::rebase(p.target).len() as u64;
        rebase = Position { offset: file.add(Section { name: ".init", kind: SHT_PROGBITS, flags: SHF_ALLOC | SHF_EXEC, address, size, align: 16, ..Default::default() }), address };
        text_end = address + size;
    }
    if tables.is_some() {
        let address = text_end.next_multiple_of(stub_size);
        let size = live.externs.len() as u64 * stub_size;
        stubs = Position { offset: file.add(Section { name: ".plt", kind: SHT_PROGBITS, flags: SHF_ALLOC | SHF_EXEC, address, size, align: stub_size, ..Default::default() }), address };
        text_end = address + size;
    }
    let mut slots = Position { offset: 0, address: 0 };
    let mut rebased = Position { offset: 0, address: 0 };
    let mut relocated = None;
    if let Some(tables) = &tables {
        let offset = file.next.next_multiple_of(alignment);
        let address = next_segment(machine.largest_page, text_end, offset);
        let link = file.sections.iter().position(|s| s.name == ".dynstr").expect("there are dynamic names") as u32;
        let mut add = |s: Section| {
            let at = address + (file.next.next_multiple_of(s.align) - offset);
            Position { offset: file.add(Section { address: at, flags: SHF_ALLOC | SHF_WRITE, ..s }), address: at }
        };
        rebased = add(Section { name: ".data.rel.ro", kind: SHT_PROGBITS, size: plan.globals.size(Home::Rebased), align: alignment, ..Default::default() });
        add(Section { name: ".dynamic", kind: SHT_DYNAMIC, size: tables.dynamic_size(), align: 16, link, entry_size: 16, ..Default::default() });
        slots = add(Section { name: ".got", kind: SHT_PROGBITS, size: tables.slots_size(), align: 8, entry_size: 8, ..Default::default() });
        dynamic = file.sections[file.sections.len() - 2];
        file.next = (address + file.next - offset).next_multiple_of(machine.largest_page) - address + offset;
        relocated = Some((Position { offset, address }, file.next - offset));
    }
    let mut fixed = None;
    let rebased_size = plan.globals.size(Home::Rebased);
    if has_own_table && rebased_size > 0 {
        let address = next_segment(machine.largest_page, text_end, file.next.next_multiple_of(alignment));
        let offset = file.add(Section { name: ".data.rel.ro", kind: SHT_PROGBITS, flags: SHF_ALLOC | SHF_WRITE, address, size: rebased_size, align: alignment, ..Default::default() });
        rebased = Position { offset, address };
        fixed = Some(rebased);
    }
    let read_or_run_end = if fixed.is_some() { rebased.address + rebased_size } else { text_end };
    let data_align = if writable_size == 0 { 1 } else { alignment };
    let data_offset = file.next.next_multiple_of(data_align);
    let data_address = match relocated {
        Some((start, _)) => start.address + data_offset - start.offset,
        None => next_segment(machine.largest_page, read_or_run_end, data_offset),
    };
    if writable_size > 0 {
        file.add(Section { name: ".data", kind: SHT_PROGBITS, flags: SHF_ALLOC | SHF_WRITE, address: data_address, size: writable_size, align: data_align, ..Default::default() });
    }
    let zeroed_address = (data_address + writable_size).next_multiple_of(alignment);
    let first_touched = start::thread_block_size(p.target).min(SMALLEST_PAGE);
    let zeroed_address = if zeroed_address % SMALLEST_PAGE + first_touched > SMALLEST_PAGE { zeroed_address.next_multiple_of(SMALLEST_PAGE) } else { zeroed_address };
    file.sections.push(Section { name: ".bss", kind: SHT_NOBITS, flags: SHF_ALLOC | SHF_WRITE, address: zeroed_address, offset: file.next, size: zeroed_size, align: alignment, ..Default::default() });
    let zeroed_end = zeroed_address + zeroed_size;
    if zeroed_end >= ADDRESS_LIMIT {
        return Err(LinkError::TooLarge);
    }
    let writable = relocated.map_or(Position { offset: data_offset, address: data_address }, |r| r.0);
    let mut segments = vec![
        Segment { kind: PT_LOAD, flags: PF_R, offset: 0, address: base, file_size: readonly_offset + readonly_size, memory_size: readonly_offset + readonly_size, align: machine.largest_page },
        Segment { kind: PT_LOAD, flags: PF_R | PF_X, offset: text_offset, address: text_address, file_size: text_end - text_address, memory_size: text_end - text_address, align: machine.largest_page },
        Segment { kind: PT_LOAD, flags: PF_R | PF_W, offset: writable.offset, address: writable.address, file_size: data_offset + writable_size - writable.offset, memory_size: zeroed_end - writable.address, align: machine.largest_page },
        Segment { kind: PT_GNU_STACK, flags: PF_R | PF_W, offset: 0, address: 0, file_size: 0, memory_size: 0, align: 16 },
    ];
    if !note.is_empty() {
        let size = note.len() as u64;
        segments.push(Segment { kind: PT_NOTE, flags: PF_R, offset: note_offset, address: base + note_offset, file_size: size, memory_size: size, align: 4 });
    }
    let whole = |kind, flags, at: Position, size, align| Segment { kind, flags, offset: at.offset, address: at.address, file_size: size, memory_size: size, align };
    if let Some(at) = fixed {
        segments.insert(2, whole(PT_LOAD, PF_R | PF_W, at, rebased_size, machine.largest_page));
        segments.push(whole(PT_GNU_RELRO, PF_R, at, rebased_size, 1));
    }
    if has_own_table {
        segments.push(whole(PT_DYNAMIC, PF_R, Position { offset: dynamic.offset, address: dynamic.address }, dynamic.size, 8));
    }
    if let Some((start, size)) = relocated {
        segments.push(whole(PT_DYNAMIC, PF_R | PF_W, Position { offset: dynamic.offset, address: dynamic.address }, dynamic.size, 16));
        if has_own_threads {
            let align = if p.target.os == Os::Android { ALIGNMENT_OF_THREADS_ON_ANDROID } else { SIZE_OF_THREAD_SLOT };
            segments.push(Segment { file_size: 0, memory_size: start::SIZE_OF_THREAD_PLACE, ..whole(PT_TLS, PF_R, start, 0, align) });
        }
        segments.push(whole(PT_GNU_RELRO, PF_R, start, size, 1));
        if !is_library {
            let interpreted = file.sections.iter().find(|s| s.name == ".interp").expect("a program beside C names its loader");
            let named = Position { offset: interpreted.offset, address: interpreted.address };
            segments.insert(0, whole(PT_INTERP, PF_R, named, interpreter.len() as u64, 1));
            segments.insert(0, whole(PT_PHDR, PF_R, Position { offset: EHDR_SIZE, address: base + EHDR_SIZE }, headers_end - EHDR_SIZE, 8));
        }
    }
    assert_eq!(segments.len(), count_of_segments);

    let homes = [readonly_address, rebased.address, data_address, zeroed_address];
    let mut addresses = Addresses::new(p, 0, &plan, text_address, homes);
    if let Some(tables) = &tables {
        addresses.thread_slot = Some(if has_own_threads { tables.last_slot(slots.address) } else { data_address });
        for (i, (f, slot)) in live.externs.iter().zip(&tables.slots).enumerate() {
            addresses.place(*f, match slot {
                Some(_) => stubs.address + i as u64 * stub_size,
                None => text_address + start::attach(p.target),
            });
        }
    }

    let mut symbols_offset = 0;
    let mut names_offset = 0;
    let own_name = if rebase.address != 0 { REBASE_NAME } else { "" };
    let symbol_count = text.functions.len() + 2 + !own_name.is_empty() as usize;
    let names_size = text.names_size as usize + own_name.len() + !own_name.is_empty() as usize;
    let mut debug_blobs: Vec<(usize, Vec<u8>)> = vec![];
    if options.symbols || options.debug_info {
        let link = file.sections.len() as u32 + 1;
        symbols_offset = file.add(Section { name: ".symtab", kind: SHT_SYMTAB, size: (symbol_count * SYMBOL_SIZE) as u64, link, info: symbol_count as u32, align: 8, entry_size: SYMBOL_SIZE as u64, ..Default::default() });
        names_offset = file.add(Section { name: ".strtab", kind: SHT_STRTAB, size: names_size as u64, align: 1, ..Default::default() });
        if options.debug_info {
            for (name, start, rest) in blobs_of_debug_info(p, pieces, &plan, text_address) {
                let at = file.add(Section { name: DEBUG_SECTIONS[name as usize], kind: SHT_PROGBITS, size: (start.len() + rest) as u64, align: 1, ..Default::default() });
                debug_blobs.push((at as usize, start));
            }
        }
    }
    let mut section_names = vec![0u8];
    let mut name_offsets = vec![0u32];
    for s in &file.sections[1..] {
        name_offsets.push(section_names.len() as u32);
        section_names.extend(s.name.as_bytes());
        section_names.push(0);
    }
    name_offsets.push(section_names.len() as u32);
    section_names.extend(b".shstrtab\0");
    let section_names_offset = file.add(Section { name: ".shstrtab", kind: SHT_STRTAB, size: section_names.len() as u64, align: 1, ..Default::default() });
    let section_table = file.next.next_multiple_of(8);
    let file_size = section_table as usize + file.sections.len() * SHDR_SIZE;

    let mut image = vec![0u8; file_size];
    let mut header = Vec::with_capacity(headers_end as usize);
    let kind = if lies_anywhere { ET_DYN } else { ET_EXEC };
    let entry = match rebase.address {
        _ if is_library => 0,
        0 => text_address,
        at => at,
    };
    put_ehdr(&mut header, kind, p.target, entry, segments.len(), file.sections.len(), section_table);
    segments.iter().for_each(|s| put_phdr(&mut header, s));
    image[..header.len()].copy_from_slice(&header);
    image[note_offset as usize..][..note.len()].copy_from_slice(&note);
    let mut table = Vec::with_capacity(file.sections.len() * SHDR_SIZE);
    file.sections.iter().zip(&name_offsets).for_each(|(s, n)| put_shdr(&mut table, s, *n));
    image[section_table as usize..].copy_from_slice(&table);
    image[section_names_offset as usize..][..section_names.len()].copy_from_slice(&section_names);

    let start_size = start::size(p.target, &options);
    let makes_texts = live.functions.iter().any(|f| p.code[f.0 as usize].as_ref().is_some_and(|c| !c.makes_no_texts));
    let places = start::Places {
        text: text_address,
        text_size: text.size,
        thread_block: zeroed_address,
        entry: plan.entry.map_or(0, |entry| addresses.of(Sym::Func(entry))),
        trap_table: readonly_address + plan.traps_in_readonly,
        file_names: readonly_address + plan.names_in_readonly,
        imports: if tables.is_some() { slots.address } else { text_address },
        thread_slot: addresses.thread_slot.unwrap_or_default(),
        global_pointer: if is_library { 0 } else { global_pointer(data_address) },
        makes_texts,
    };
    start::put(p.target, &places, &options, &mut image[text_offset as usize..][..start_size]);
    if let Some(words) = &rebased_words {
        if is_static {
            let entries = words.dynamic([placed_words, placed_singles]);
            image[dynamic.offset as usize..][..entries.len()].copy_from_slice(&entries);
        }
        if rebase.address != 0 {
            words.put(p, &addresses, homes, [&placed_words, &placed_singles], &mut image);
            let fixed = if p.target.arch == Arch::A64 { rebased.address } else { rebased.address & !(SMALLEST_PAGE - 1) };
            let params = start::Rebase {
                code: rebase.address,
                words: placed_words.address,
                words_end: placed_words.address + placed_words.size,
                single_end: placed_singles.address + placed_singles.size,
                fixed,
                fixed_size: relocated.map_or(rebased.address + rebased_size, |(at, size)| at.address + size) - fixed,
                start: text_address,
            };
            let size = start::rebase(p.target).len();
            start::put_rebase(p.target, &params, &mut image[rebase.offset as usize..][..size]);
        }
    }
    if let Some(tables) = &tables {
        if !is_library {
            let named = file.sections.iter().find(|s| s.name == ".interp").expect("a program beside C names its loader");
            image[named.offset as usize..][..interpreter.len()].copy_from_slice(interpreter);
        }
        let section_at = |at: u64| file.sections.iter().position(|s| s.flags & SHF_ALLOC != 0 && (s.address..s.address + s.size).contains(&at)).expect("what is shown lies in a section") as u16;
        tables.put(p, &plan, &addresses, homes, &section_at, &placed_tables, slots.address, &mut image);
        let entries = tables.dynamic(p, &plan, &addresses, &placed_tables);
        image[dynamic.offset as usize..][..entries.len()].copy_from_slice(&entries);
        for (i, slot) in tables.slots.iter().enumerate() {
            let at = i as u64 * stub_size;
            let slot = slots.address + slot.unwrap_or(0) as u64 * SIZE_OF_THREAD_SLOT;
            put_stub(p.target.arch, &mut image[(stubs.offset + at) as usize..][..stub_size as usize], stubs.address + at, slot);
        }
    }
    if symbols_offset > 0 {
        put_symbol(&mut image[symbols_offset as usize + SYMBOL_SIZE..], 1, STT_FUNC, text_section, text_address, start_size as u64);
        image[names_offset as usize + 1..][..START_NAME.len()].copy_from_slice(START_NAME.as_bytes());
        if !own_name.is_empty() {
            let section = file.sections.iter().position(|s| s.address == rebase.address).expect("its place was given") as u16;
            let entry = &mut image[symbols_offset as usize + (symbol_count - 1) * SYMBOL_SIZE..];
            put_symbol(entry, text.names_size, STT_FUNC, section, rebase.address, start::rebase(p.target).len() as u64);
            image[names_offset as usize + text.names_size as usize..][..own_name.len()].copy_from_slice(own_name.as_bytes());
        }
    }
    for (at, blob) in &debug_blobs {
        image[*at..][..blob.len()].copy_from_slice(blob);
    }
    let after_start = |i: usize| debug_blobs.get(i).map(|(at, blob)| at + blob.len());
    let symbol = |i: usize, f: &Placed, address: u64, image: &Buffer| {
        let entry = unsafe { image.slice(symbols_offset as usize + (i + 2) * SYMBOL_SIZE, SYMBOL_SIZE) };
        put_symbol(entry, f.name, STT_FUNC, text_section, address, pieces.shape(f.function).code as u64);
        let name = p.module.decls[f.function].name.as_bytes();
        unsafe { image.slice(names_offset as usize + f.name as usize, name.len()) }.copy_from_slice(name);
    };
    let places = Places {
        text: Position { offset: text_offset, address: text_address },
        readonly: Position { offset: readonly_offset, address: readonly_address },
        rebased,
        lines: after_start(0),
        frames: after_start(1),
        symbol: (symbols_offset > 0).then_some(&symbol),
    };
    fill(p, pieces, &plan, &places, &addresses, &mut image)?;
    fill_globals(p, &plan, &addresses, &mut image, [readonly_offset, rebased.offset, data_offset, 0], |value, field| field.copy_from_slice(&value.to_le_bytes()))?;
    Ok(image)
}
