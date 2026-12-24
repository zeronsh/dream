use crate::elf::{EHDR_SIZE, FileLayout, PHDR_SIZE, SHDR_SIZE, SYMBOL_SIZE, Section, Segment, put_ehdr, put_phdr, put_shdr, put_symbol};
use crate::elf::{DEBUG_SECTIONS, ET_EXEC, PF_R, PF_W, PF_X, PT_LOAD, SHF_ALLOC, SHF_EXEC, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS, SHT_STRTAB, SHT_SYMTAB, STT_FUNC};
use crate::image::{ADDRESS_LIMIT, Addresses, Buffer, Home, Placed, Places, Plan, Position, START_NAME, blobs_of_debug_info, fill, fill_globals, plan};
use crate::pieces::Pieces;
use crate::{LinkError, Options, Program, stack_needs, start};
use dream_ir::{Conv, ImageShape, Sym};
use dream_obj::Arch;

const PAGE: u64 = 4096;
const PART: u64 = 2 << 20;
const GIGABYTE: u64 = 1 << 30;
const PT_NOTE: u32 = 4;
const NOTE_OF_XEN: [u32; 4] = [4, 4, 18, u32::from_le_bytes(*b"Xen\0")];
const NOTE_SIZE: u64 = 20;
const LOOSE: u64 = 16;
const PAGES_OF_THE_MACHINE: u64 = 4;
const TABLES_FOR_DEVICES: u64 = 4;
const MOST_TABLES: u64 = 64;
const LARGEST_BASE_ON_ARM: u64 = 1 << 38;
const LARGEST_STACK: u64 = 1 << 30;
const PLACE_IN_HEADER_ON_ARM: usize = 8;

type Room = [u64; 2];

struct Rooms {
    next: u64,
}
impl Rooms {
    fn take(&mut self, bytes: u64) -> Room {
        let from = self.next;
        self.next = from + bytes;
        [from, self.next]
    }
    fn guarded(&mut self, bytes: u64) -> Room {
        self.take(PAGE);
        self.take(bytes)
    }
}

struct Memory {
    text: Room,
    readonly: Room,
    data: Room,
    zeroed: u64,
    of_machine: Room,
    tables: Room,
    stack: Room,
    stack_of_interrupts: Room,
    stack_of_faults: Room,
    texts: Room,
    texts_of_interrupts: Room,
    end: u64,
}
impl Memory {
    fn new(p: &Program<'_>, shape: &ImageShape, plan: &Plan<'_>) -> Result<Memory, LinkError> {
        let is_x86 = p.target.arch == Arch::X64;
        let text = [shape.base, shape.base + plan.text.size];
        let from = text[1].next_multiple_of(PAGE);
        let readonly = [from, from + plan.readonly_size];
        let from = readonly[1].next_multiple_of(PAGE);
        let data = [from, (from + plan.globals.size(Home::Writable)).next_multiple_of(PAGE)];
        let mut rooms = Rooms { next: (data[1] + plan.globals.size(Home::Zeroed)).next_multiple_of(PAGE) };
        let of_machine = rooms.take(PAGES_OF_THE_MACHINE * PAGE);
        let furthest = rooms.next + (MOST_TABLES + 8) * PAGE + shape.stack + 2 * (shape.interrupt_stack + shape.texts);
        let touched = |bytes: u64| furthest.div_ceil(bytes) - shape.base / bytes;
        let tables = if is_x86 { 6 + 1 } else { 2 + touched(GIGABYTE) } + touched(PART) + TABLES_FOR_DEVICES;
        if tables > MOST_TABLES {
            return Err(LinkError::TooLarge);
        }
        let memory = Memory {
            text,
            readonly,
            data,
            zeroed: data[1],
            of_machine,
            tables: rooms.take(tables * PAGE),
            stack: rooms.guarded(shape.stack),
            stack_of_interrupts: rooms.guarded(shape.interrupt_stack),
            stack_of_faults: rooms.guarded(shape.interrupt_stack),
            texts: rooms.guarded(shape.texts),
            texts_of_interrupts: rooms.guarded(shape.texts),
            end: rooms.next + PAGE,
        };
        if is_x86 && memory.end >= ADDRESS_LIMIT { Err(LinkError::TooLarge) } else { Ok(memory) }
    }
    fn layout(&self, block: u64, entry: u64, trap_table: u64, file_names: u64, options: &Options) -> Vec<u8> {
        let rooms = [self.stack, self.stack_of_interrupts, self.stack_of_faults, self.texts];
        let mut words = vec![self.text[0], self.text[1], self.readonly[0], self.readonly[1], self.data[0], self.data[1], self.end, block, self.tables[0], self.tables[1]];
        words.extend(rooms.into_iter().flatten());
        words.extend([entry, start::registers_of(options), self.of_machine[0], trap_table, file_names]);
        words.extend(self.texts_of_interrupts);
        words.into_iter().flat_map(u64::to_le_bytes).collect()
    }
}

fn check(p: &Program<'_>, shape: &ImageShape) -> Result<(), LinkError> {
    let refuse = |why: String| Err(LinkError::Image { why });
    let (step, limit) = if p.target.arch == Arch::X64 { (PAGE, ADDRESS_LIMIT) } else { (PART, LARGEST_BASE_ON_ARM) };
    if shape.base == 0 || shape.base % step != 0 || shape.base >= limit {
        return refuse(format!("`base` is {:#x}, but an image for {} starts at a multiple of {step:#x} below {limit:#x}", shape.base, p.target));
    }
    for (name, bytes, least) in [("stack", shape.stack, PAGE), ("interrupt_stack", shape.interrupt_stack, PAGE), ("texts", shape.texts, 0)] {
        if bytes % (2 * PAGE) != 0 || bytes < least || bytes > LARGEST_STACK {
            return refuse(format!("`{name}` is {bytes} bytes, but it is a multiple of {} from {least} to {LARGEST_STACK}", 2 * PAGE));
        }
    }
    let needs = stack_needs(p);
    let entry = p.module.entry.into_iter().map(|f| (f, "stack", shape.stack));
    let answers = p.module.decls.iter_enumerated().filter(|(_, d)| d.sig.conv == Conv::Interrupt).map(|(f, _)| (f, "interrupt_stack", shape.interrupt_stack));
    for (f, name, room) in entry.chain(answers) {
        if let Some(need) = needs[f.0 as usize].filter(|n| *n as u64 > room) {
            return refuse(format!("`{name}` is {room} bytes, but `{}` needs {need}", p.module.decls[f].name));
        }
    }
    Ok(())
}

pub fn link(p: &Program<'_>, pieces: &Pieces, options: Options) -> Result<Vec<u8>, LinkError> {
    let shape = p.module.image.ok_or_else(|| LinkError::Image { why: "nothing says how it looks".into() })?;
    check(p, &shape)?;
    let plan = plan(p, pieces, &options, |_| Home::Readonly)?;
    let m = Memory::new(p, &shape, &plan)?;
    let text = &plan.text;
    let writable_size = plan.globals.size(Home::Writable);
    let is_x86 = p.target.arch == Arch::X64;
    let is_described = !options.flat && (options.symbols || options.debug_info);

    let count_of_segments = 3 + is_x86 as usize;
    let note_at = EHDR_SIZE + PHDR_SIZE * count_of_segments as u64;
    let mut file = FileLayout { next: note_at + if is_x86 { NOTE_SIZE } else { 0 }, sections: vec![Section::default()] };
    let mut loaded = |name, kind, flags, address: u64, size| {
        let s = Section { name, kind, flags: SHF_ALLOC | flags, address, size, align: LOOSE, ..Default::default() };
        if !options.flat {
            return file.add(s);
        }
        let offset = address - shape.base;
        file.next = offset + if kind == SHT_NOBITS { 0 } else { size };
        offset
    };
    let text_offset = loaded(".text", SHT_PROGBITS, SHF_EXEC, m.text[0], text.size);
    let readonly_offset = loaded(".rodata", SHT_PROGBITS, 0, m.readonly[0], plan.readonly_size);
    let data_offset = loaded(".data", SHT_PROGBITS, SHF_WRITE, m.data[0], writable_size);
    loaded(".bss", SHT_NOBITS, SHF_WRITE, m.zeroed, m.end - m.zeroed);
    let homes = [m.readonly[0], 0, m.data[0], m.zeroed];
    let addresses = Addresses::new(p, shape.base, &plan, m.text[0], homes);

    let (mut symbols_offset, mut names_offset) = (0, 0);
    let symbol_count = text.functions.len() + 2;
    let mut debug_blobs: Vec<(usize, Vec<u8>)> = vec![];
    if is_described {
        let link = file.sections.len() as u32 + 1;
        symbols_offset = file.add(Section { name: ".symtab", kind: SHT_SYMTAB, size: (symbol_count * SYMBOL_SIZE) as u64, link, info: symbol_count as u32, align: 8, entry_size: SYMBOL_SIZE as u64, ..Default::default() });
        names_offset = file.add(Section { name: ".strtab", kind: SHT_STRTAB, size: text.names_size as u64, align: 1, ..Default::default() });
        if options.debug_info {
            for (name, start, rest) in blobs_of_debug_info(p, pieces, &plan, m.text[0]) {
                let at = file.add(Section { name: DEBUG_SECTIONS[name as usize], kind: SHT_PROGBITS, size: (start.len() + rest) as u64, align: 1, ..Default::default() });
                debug_blobs.push((at as usize, start));
            }
        }
    }
    let mut names = vec![0u8];
    let mut name_offsets = vec![0u32];
    for name in file.sections[1..].iter().map(|s| s.name).chain([".shstrtab"]) {
        name_offsets.push(names.len() as u32);
        names.extend(name.as_bytes());
        names.push(0);
    }
    let mut image = vec![];
    if options.flat {
        image.resize(file.next as usize, 0);
    } else {
        let names_of_sections = file.add(Section { name: ".shstrtab", kind: SHT_STRTAB, size: names.len() as u64, align: 1, ..Default::default() });
        let table = file.next.next_multiple_of(8);
        put_ehdr(&mut image, ET_EXEC, p.target, m.text[0], count_of_segments, file.sections.len(), table);
        let segment = |flags, offset, address, file_size, memory_size| Segment { kind: PT_LOAD, flags, offset, address, file_size, memory_size, align: LOOSE };
        put_phdr(&mut image, &segment(PF_R | PF_X, text_offset, m.text[0], text.size, text.size));
        put_phdr(&mut image, &segment(PF_R, readonly_offset, m.readonly[0], plan.readonly_size, plan.readonly_size));
        put_phdr(&mut image, &segment(PF_R | PF_W, data_offset, m.data[0], writable_size, m.end - m.data[0]));
        if is_x86 {
            put_phdr(&mut image, &Segment { kind: PT_NOTE, align: 4, ..segment(PF_R, note_at, 0, NOTE_SIZE, NOTE_SIZE) });
            image.extend(NOTE_OF_XEN.into_iter().chain([m.text[0] as u32]).flat_map(u32::to_le_bytes));
        }
        image.resize(table as usize, 0);
        image[names_of_sections as usize..][..names.len()].copy_from_slice(&names);
        file.sections.iter().zip(&name_offsets).for_each(|(s, n)| put_shdr(&mut image, s, *n));
        assert_eq!(image.len(), table as usize + file.sections.len() * SHDR_SIZE);
    }

    let entry = plan.entry.map_or(0, |entry| addresses.of(Sym::Func(entry)));
    let layout = m.layout(m.zeroed, entry, m.readonly[0] + plan.traps_in_readonly, m.readonly[0] + plan.names_in_readonly, &options);
    let start_size = start::size(p.target, &options);
    let start = &mut image[text_offset as usize..][..start_size];
    start::put_bare(p.target, m.text[0], &layout, &options, start);
    if !is_x86 {
        let header = [m.text[0] % PART, m.end - m.text[0]].map(u64::to_le_bytes).concat();
        start[PLACE_IN_HEADER_ON_ARM..][..header.len()].copy_from_slice(&header);
    }
    const TEXT_SECTION: u16 = 1;
    if is_described {
        put_symbol(&mut image[symbols_offset as usize + SYMBOL_SIZE..], 1, STT_FUNC, TEXT_SECTION, m.text[0], start_size as u64);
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
        text: Position { offset: text_offset, address: m.text[0] },
        readonly: Position { offset: readonly_offset, address: m.readonly[0] },
        rebased: Position { offset: 0, address: 0 },
        lines: after_start(0),
        frames: after_start(1),
        symbol: is_described.then_some(&symbol),
    };
    fill(p, pieces, &plan, &places, &addresses, &mut image)?;
    fill_globals(p, &plan, &addresses, &mut image, [readonly_offset, 0, data_offset, 0], |value, field| field.copy_from_slice(&value.to_le_bytes()))?;
    Ok(image)
}
