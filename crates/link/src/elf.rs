use crate::image::{ADDRESS_LIMIT, Addresses, Buffer, Home, Placed, Places, Plan, Position, START_NAME, blobs_of_debug_info, fill, fill_globals, largest_alignment, plan, text_alignment};
use crate::pieces::Pieces;
use crate::{LinkError, Options, Program, start};
use dream_ir::Sym;
use dream_obj::Arch;

const BASE_ADDRESS: u64 = 0x40_0000;
const EHDR_SIZE: u64 = 64;
const PHDR_SIZE: u64 = 56;
const SHDR_SIZE: usize = 64;
const SYMBOL_SIZE: usize = 24;

#[derive(Default, Clone, Copy)]
struct Section {
    name: &'static str,
    kind: u32,
    flags: u64,
    address: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    entry_size: u64,
}

struct Segment {
    kind: u32,
    flags: u32,
    offset: u64,
    address: u64,
    file_size: u64,
    memory_size: u64,
    align: u64,
}

const PT_LOAD: u32 = 1;
const PT_GNU_STACK: u32 = 0x6474_e551;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const PF_R: u32 = 4;
const SHT_PROGBITS: u32 = 1;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_NOBITS: u32 = 8;
const SHF_WRITE: u64 = 1;
const SHF_ALLOC: u64 = 2;
const SHF_EXEC: u64 = 4;
const STT_FUNC: u8 = 2;
const TEXT_SECTION: u16 = 2;

fn put_ehdr(out: &mut Vec<u8>, machine: u16, entry: u64, segments: usize, sections: usize, section_table: u64) {
    out.extend([0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    out.extend([2u16, machine].map(u16::to_le_bytes).concat());
    out.extend(1u32.to_le_bytes());
    out.extend([entry, EHDR_SIZE, section_table].map(u64::to_le_bytes).concat());
    out.extend(0u32.to_le_bytes());
    let names = sections.saturating_sub(1);
    out.extend([EHDR_SIZE as u16, PHDR_SIZE as u16, segments as u16, SHDR_SIZE as u16, sections as u16, names as u16].map(u16::to_le_bytes).concat());
}

fn put_phdr(out: &mut Vec<u8>, s: &Segment) {
    out.extend([s.kind, s.flags].map(u32::to_le_bytes).concat());
    out.extend([s.offset, s.address, s.address, s.file_size, s.memory_size, s.align].map(u64::to_le_bytes).concat());
}

fn put_shdr(out: &mut Vec<u8>, s: &Section, name: u32) {
    out.extend([name, s.kind].map(u32::to_le_bytes).concat());
    out.extend([s.flags, s.address, s.offset, s.size].map(u64::to_le_bytes).concat());
    out.extend([s.link, s.info].map(u32::to_le_bytes).concat());
    out.extend([s.align, s.entry_size].map(u64::to_le_bytes).concat());
}

fn put_symbol(out: &mut [u8], name: u32, kind: u8, section: u16, value: u64, size: u64) {
    out[0..4].copy_from_slice(&name.to_le_bytes());
    out[4] = kind;
    out[6..8].copy_from_slice(&section.to_le_bytes());
    out[8..16].copy_from_slice(&value.to_le_bytes());
    out[16..24].copy_from_slice(&size.to_le_bytes());
}

struct FileLayout {
    next: u64,
    sections: Vec<Section>,
}
impl FileLayout {
    fn add(&mut self, s: Section) -> u64 {
        let offset = self.next.next_multiple_of(s.align.max(1));
        if s.kind != SHT_NOBITS {
            self.next = offset + s.size;
        }
        self.sections.push(Section { offset, ..s });
        offset
    }
}

struct Machine {
    number: u16,
    largest_page: u64,
}
fn machine(arch: Arch) -> Machine {
    match arch {
        Arch::X64 => Machine { number: 62, largest_page: 4 << 10 },
        Arch::A64 => Machine { number: 183, largest_page: 64 << 10 },
    }
}


fn next_segment(page: u64, address_end: u64, offset: u64) -> u64 {
    address_end.next_multiple_of(page) + offset % page
}

const DEBUG_SECTIONS: [&str; 4] = [".debug_line", ".debug_frame", ".debug_abbrev", ".debug_info"];

pub fn link(p: &Program<'_>, pieces: &Pieces, options: Options) -> Result<Vec<u8>, LinkError> {
    let machine = machine(p.target.arch);
    let plan = plan(p, pieces, |_| Home::Readonly)?;
    let Plan { live, ref text, readonly_size, .. } = plan;
    let (writable_size, zeroed_size) = (plan.globals.size(Home::Writable), plan.globals.size(Home::Zeroed));
    let mut file = FileLayout { next: EHDR_SIZE + PHDR_SIZE * 4, sections: vec![Section::default()] };
    let page_aligned = largest_alignment(p, live) > 64;
    let alignment = if page_aligned { 4096 } else { 64 };
    let headers_end = file.next;
    let readonly_align = if text.rodata_size == 0 && !live.globals.iter().any(|g| p.module.globals[*g].align_log2 > 3) { 8 } else { alignment };
    let readonly_offset = file.add(Section { name: ".rodata", kind: SHT_PROGBITS, flags: SHF_ALLOC, address: BASE_ADDRESS + headers_end.next_multiple_of(readonly_align), size: readonly_size, align: readonly_align, ..Default::default() });
    let readonly_address = BASE_ADDRESS + readonly_offset;
    let text_align = text_alignment(live, pieces);
    let text_offset = file.next.next_multiple_of(1 << text_align);
    let text_address = next_segment(machine.largest_page, readonly_address + readonly_size, text_offset);
    file.add(Section { name: ".text", kind: SHT_PROGBITS, flags: SHF_ALLOC | SHF_EXEC, address: text_address, size: text.size, align: 1 << text_align, ..Default::default() });
    let data_align = if writable_size == 0 { 1 } else { alignment };
    let data_offset = file.next.next_multiple_of(data_align);
    let data_address = next_segment(machine.largest_page, text_address + text.size, data_offset);
    if writable_size > 0 {
        file.add(Section { name: ".data", kind: SHT_PROGBITS, flags: SHF_ALLOC | SHF_WRITE, address: data_address, size: writable_size, align: data_align, ..Default::default() });
    }
    let zeroed_address = (data_address + writable_size).next_multiple_of(alignment);
    file.sections.push(Section { name: ".bss", kind: SHT_NOBITS, flags: SHF_ALLOC | SHF_WRITE, address: zeroed_address, offset: file.next, size: zeroed_size, align: alignment, ..Default::default() });
    let zeroed_end = zeroed_address + zeroed_size;
    if zeroed_end >= ADDRESS_LIMIT {
        return Err(LinkError::TooLarge);
    }
    let segments = [
        Segment { kind: PT_LOAD, flags: PF_R, offset: 0, address: BASE_ADDRESS, file_size: readonly_offset + readonly_size, memory_size: readonly_offset + readonly_size, align: machine.largest_page },
        Segment { kind: PT_LOAD, flags: PF_R | PF_X, offset: text_offset, address: text_address, file_size: text.size, memory_size: text.size, align: machine.largest_page },
        Segment { kind: PT_LOAD, flags: PF_R | PF_W, offset: data_offset, address: data_address, file_size: writable_size, memory_size: zeroed_end - data_address, align: machine.largest_page },
        Segment { kind: PT_GNU_STACK, flags: PF_R | PF_W, offset: 0, address: 0, file_size: 0, memory_size: 0, align: 16 },
    ];

    let addresses = Addresses::new(p, 0, &plan, text_address, [readonly_address, readonly_address, data_address, zeroed_address]);

    let mut symbols_offset = 0;
    let mut names_offset = 0;
    let symbol_count = text.functions.len() + 2;
    let mut debug_blobs: Vec<(usize, Vec<u8>)> = vec![];
    if options.symbols || options.debug_info {
        let link = file.sections.len() as u32 + 1;
        symbols_offset = file.add(Section { name: ".symtab", kind: SHT_SYMTAB, size: (symbol_count * SYMBOL_SIZE) as u64, link, info: symbol_count as u32, align: 8, entry_size: SYMBOL_SIZE as u64, ..Default::default() });
        names_offset = file.add(Section { name: ".strtab", kind: SHT_STRTAB, size: text.names_size as u64, align: 1, ..Default::default() });
        if options.debug_info {
            for (name, start, rest) in blobs_of_debug_info(p, &plan, text_address) {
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
    put_ehdr(&mut header, machine.number, text_address, segments.len(), file.sections.len(), section_table);
    segments.iter().for_each(|s| put_phdr(&mut header, s));
    image[..header.len()].copy_from_slice(&header);
    let mut table = Vec::with_capacity(file.sections.len() * SHDR_SIZE);
    file.sections.iter().zip(&name_offsets).for_each(|(s, n)| put_shdr(&mut table, s, *n));
    image[section_table as usize..].copy_from_slice(&table);
    image[section_names_offset as usize..][..section_names.len()].copy_from_slice(&section_names);

    let start_size = start::code(p.target.arch).len();
    let places = start::Places {
        text: text_address,
        text_size: text.size,
        thread_block: zeroed_address,
        entry: addresses.of(Sym::Func(plan.entry)),
        trap_table: readonly_address + plan.traps_in_readonly,
        file_names: readonly_address + plan.names_in_readonly,
        imports: text_address,
    };
    start::put(p.target, &places, &options, &mut image[text_offset as usize..][..start_size]);
    if symbols_offset > 0 {
        put_symbol(&mut image[symbols_offset as usize + SYMBOL_SIZE..], 1, STT_FUNC, TEXT_SECTION, text_address, start_size as u64);
        image[names_offset as usize + 1..][..START_NAME.len()].copy_from_slice(START_NAME.as_bytes());
    }
    for (at, blob) in &debug_blobs {
        image[*at..][..blob.len()].copy_from_slice(blob);
    }
    let after_start = |i: usize| debug_blobs.get(i).map(|(at, blob)| at + blob.len());
    let symbol = |i: usize, f: &Placed, address: u64, image: &Buffer| {
        let entry = unsafe { image.slice(symbols_offset as usize + (i + 2) * SYMBOL_SIZE, SYMBOL_SIZE) };
        put_symbol(entry, f.name, STT_FUNC, TEXT_SECTION, address, pieces.shape(f.function).code as u64);
        let name = p.module.decls[f.function].name.as_bytes();
        unsafe { image.slice(names_offset as usize + f.name as usize, name.len()) }.copy_from_slice(name);
    };
    let places = Places {
        text: Position { offset: text_offset, address: text_address },
        readonly: Position { offset: readonly_offset, address: readonly_address },
        lines: after_start(0),
        frames: after_start(1),
        symbol: (symbols_offset > 0).then_some(&symbol),
    };
    fill(p, pieces, &plan, &places, &addresses, &mut image)?;
    fill_globals(p, &plan, &addresses, &mut image, [readonly_offset, readonly_offset, data_offset, 0], |value, field| field.copy_from_slice(&value.to_le_bytes()))?;
    Ok(image)
}
