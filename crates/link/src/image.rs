use crate::lines::LineIndex;
use crate::{CodeRef, LinkError, Options, Program, STACK_NEED_PREFIX, debug, stack_needs, stub};
use dream_base::par::{par_for, par_map};
use dream_base::{BitSet, FxHashMap, SourceMap};
use dream_ir::{FuncId, GlobalId, Sym};
use dream_x64::obj::{Reloc, RelocKind, RelocTarget};
use std::ops::Range;
use std::sync::atomic::{AtomicU32, Ordering};

const BASE_ADDRESS: u64 = 0x40_0000;
const PAGE: u64 = 4096;
const ADDRESS_LIMIT: u64 = 1 << 31;
const CHUNK_BYTES: usize = 96 << 10;
const NOWHERE: u32 = u32::MAX;

const EHDR_SIZE: u64 = 64;
const PHDR_SIZE: u64 = 56;
const SHDR_SIZE: usize = 64;
const SYMBOL_SIZE: usize = 24;
const NOP_FILL: u8 = 0xcc;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Home {
    Readonly,
    Writable,
    Zeroed,
}

struct Reachable {
    functions: Vec<FuncId>,
    globals: Vec<GlobalId>,
}

struct Uses {
    targets: Vec<Vec<u32>>,
    ranges: Vec<Vec<Range<u32>>>,
}
impl Uses {
    const GRAIN: usize = 512;

    fn collect(p: &Program<'_>) -> Uses {
        let functions = p.code.len();
        let node = |s: Sym| match s {
            Sym::Func(f) => f.0,
            Sym::Global(g) => functions as u32 + g.0,
        };
        let total = functions + p.module.globals.len();
        let parts = par_map(total.div_ceil(Self::GRAIN), 1, |c| {
            let (mut targets, mut ranges) = (vec![], Vec::with_capacity(Self::GRAIN));
            for i in c * Self::GRAIN..((c + 1) * Self::GRAIN).min(total) {
                let start = targets.len() as u32;
                if i >= functions {
                    targets.extend(p.module.globals[GlobalId((i - functions) as u32)].relocs.iter().map(|r| node(r.1)));
                } else if let Some(code) = &p.code[i] {
                    targets.extend(code.relocs.iter().chain(code.rodata_relocs).filter_map(|r| match r.target {
                        RelocTarget::Sym(s) => Some(node(s)),
                        _ => None,
                    }));
                }
                ranges.push(start..targets.len() as u32);
            }
            (targets, ranges)
        });
        let (targets, ranges) = parts.into_iter().unzip();
        Uses { targets, ranges }
    }
    fn of(&self, node: u32) -> &[u32] {
        let (chunk, i) = (node as usize / Self::GRAIN, node as usize % Self::GRAIN);
        let r = &self.ranges[chunk][i];
        &self.targets[chunk][r.start as usize..r.end as usize]
    }
}

fn reachable(p: &Program<'_>, entry: FuncId) -> Result<Reachable, LinkError> {
    let m = p.module;
    let functions = m.decls.len() as u32;
    let uses = Uses::collect(p);
    let mut seen = BitSet::new(m.decls.len() + m.globals.len());
    let mut out = Reachable { functions: Vec::with_capacity(m.decls.len()), globals: Vec::with_capacity(m.globals.len()) };
    let mut cold = vec![];
    let mut work: Vec<(u32, u32)> = vec![];
    let name = |node: u32| if node < functions { m.decls[FuncId(node)].name.clone() } else { m.globals[GlobalId(node - functions)].name.clone() };
    let exported = m.decls.iter_enumerated().filter(|(f, d)| d.attrs.export && p.code[f.0 as usize].is_some()).map(|(f, _)| f);
    for root in std::iter::once(entry).chain(exported) {
        if !seen.insert(root.0 as usize) {
            continue;
        }
        let mut found = Some(root.0);
        loop {
            if let Some(node) = found {
                let f = FuncId(node);
                if node >= functions {
                    out.globals.push(GlobalId(node - functions));
                } else if p.code[node as usize].is_none() {
                    return Err(LinkError::MissingCode { function: name(node), used_by: name(work.last().map_or(node, |w| w.0)) });
                } else if m.decls[f].attrs.cold {
                    cold.push(f);
                } else {
                    out.functions.push(f);
                }
                work.push((node, 0));
            }
            let Some((node, next)) = work.last_mut() else { break };
            let targets = &uses.of(*node)[*next as usize..];
            found = targets.iter().position(|t| seen.insert(*t as usize)).map(|i| {
                *next += i as u32 + 1;
                targets[i]
            });
            if found.is_none() {
                work.pop();
            }
        }
    }
    out.functions.extend(cold);
    Ok(out)
}

struct Placed {
    function: FuncId,
    offset: u32,
    rodata: u32,
    owns_rodata: bool,
    name: u32,
}

struct Text {
    functions: Vec<Placed>,
    chunks: Vec<Range<usize>>,
    size: u64,
    rodata_size: u64,
    names_size: u32,
}

fn place_functions(p: &Program<'_>, order: &[FuncId]) -> Text {
    let mut t = Text { functions: Vec::with_capacity(order.len()), chunks: vec![], size: stub::template().len() as u64, rodata_size: 0, names_size: "\0_start\0".len() as u32 };
    let mut pools: FxHashMap<(&[u8], u32), u32> = FxHashMap::default();
    let mut chunk_start = 0;
    let mut chunk_bytes = 0;
    for (i, &function) in order.iter().enumerate() {
        let code = code_of(p, function);
        let decl = &p.module.decls[function];
        let align = match code.align_log2 {
            0 if decl.attrs.cold => 1,
            0 => 16,
            a => 1u64 << a,
        };
        let offset = t.size.next_multiple_of(align);
        t.size = offset + code.bytes.len() as u64;
        let mut owns_rodata = false;
        let rodata = if code.rodata.is_empty() {
            0
        } else {
            let align = code.rodata_align.max(1);
            let fresh = t.rodata_size.next_multiple_of(align as u64) as u32;
            let at = if code.rodata_relocs.is_empty() { *pools.entry((code.rodata, align)).or_insert(fresh) } else { fresh };
            if at == fresh {
                owns_rodata = true;
                t.rodata_size = fresh as u64 + code.rodata.len() as u64;
            }
            at
        };
        t.functions.push(Placed { function, offset: offset as u32, rodata, owns_rodata, name: t.names_size });
        t.names_size += decl.name.len() as u32 + 1;
        chunk_bytes += code.bytes.len() + code.rodata.len();
        if chunk_bytes >= CHUNK_BYTES || i + 1 == order.len() {
            t.chunks.push(chunk_start..i + 1);
            chunk_start = i + 1;
            chunk_bytes = 0;
        }
    }
    t
}

fn put_varint(out: &mut Vec<u8>, mut v: u32) {
    while v >= 0x80 {
        out.push(v as u8 | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

const SET_FILE: u32 = 15;

fn encode_traps(p: &Program<'_>, functions: &[Placed], index: &LineIndex<'_>, used_files: &mut BitSet) -> Vec<u8> {
    let mut out = vec![];
    let mut cursor = index.cursor();
    for placed in functions {
        let code = code_of(p, placed.function);
        if code.traps.is_empty() {
            continue;
        }
        out.extend(placed.offset.to_le_bytes());
        let (mut at, mut line, mut file) = (0, 0i32, 0);
        for &(offset, reason, span) in code.traps {
            let pos = cursor.position(span);
            if let Some(pos) = pos {
                used_files.insert(pos.file as usize);
                if pos.file != file {
                    file = pos.file;
                    put_varint(&mut out, file << 4 | SET_FILE);
                }
            }
            put_varint(&mut out, (offset - at) << 4 | (reason as u32 + 1));
            at = offset;
            let new_line = pos.map_or(line, |p| p.line as i32);
            let delta = new_line - line;
            line = new_line;
            put_varint(&mut out, (delta << 1 ^ delta >> 31) as u32);
            put_varint(&mut out, pos.map_or(0, |p| p.column));
        }
        out.push(0);
    }
    out
}

fn file_names(sources: &SourceMap, used: &BitSet) -> Vec<u8> {
    const LONGEST: usize = 4096;
    let mut out = vec![];
    for i in 0..used.iter().last().map_or(0, |l| l + 1) {
        if used.contains(i) {
            let path = sources.files[i].path.as_os_str().as_encoded_bytes();
            out.extend(&path[..path.len().min(LONGEST)]);
        }
        out.push(0);
    }
    out
}

struct Globals {
    homes: Vec<(GlobalId, Home, u64)>,
    readonly_size: u64,
    writable_size: u64,
    zeroed_size: u64,
}

fn place_globals(p: &Program<'_>, order: &[GlobalId], readonly_start: u64) -> Result<Globals, LinkError> {
    let mut g = Globals { homes: Vec::with_capacity(order.len()), readonly_size: readonly_start, writable_size: 0, zeroed_size: stub::THREAD_BLOCK_SIZE + stub::SIGNAL_STACK_SIZE };
    for &id in order {
        let d = &p.module.globals[id];
        if d.align_log2 as u32 > PAGE.trailing_zeros() {
            return Err(LinkError::TooLarge);
        }
        let untouched = d.data.is_empty() && d.relocs.is_empty() && !d.name.starts_with(STACK_NEED_PREFIX);
        let (home, size) = match d.writable {
            _ if untouched && d.zeroed > 0 => (Home::Zeroed, &mut g.zeroed_size),
            true => (Home::Writable, &mut g.writable_size),
            false => (Home::Readonly, &mut g.readonly_size),
        };
        let at = size.next_multiple_of(1 << d.align_log2);
        *size = at.checked_add(d.data.len() as u64).and_then(|s| s.checked_add(d.zeroed)).filter(|s| *s < ADDRESS_LIMIT).ok_or(LinkError::TooLarge)?;
        g.homes.push((id, home, at));
    }
    Ok(g)
}

struct Buffer {
    start: *mut u8,
    len: usize,
}
unsafe impl Sync for Buffer {}
impl Buffer {
    #[allow(clippy::mut_from_ref)]
    unsafe fn slice(&self, at: usize, len: usize) -> &mut [u8] {
        assert!(at + len <= self.len);
        unsafe { std::slice::from_raw_parts_mut(self.start.add(at), len) }
    }
}

struct Addresses {
    functions: Vec<u32>,
    globals: Vec<u32>,
}
impl Addresses {
    fn of(&self, s: Sym) -> u32 {
        match s {
            Sym::Func(f) => self.functions[f.0 as usize],
            Sym::Global(g) => self.globals[g.0 as usize],
        }
    }
}

fn relocate(bytes: &mut [u8], address: u64, relocs: &[Reloc], code: u64, rodata: u64, addresses: &Addresses) -> bool {
    let mut fits = true;
    for r in relocs {
        let target = match r.target {
            RelocTarget::Sym(s) => addresses.of(s) as u64,
            RelocTarget::Rodata(o) => rodata + o as u64,
            RelocTarget::Code(o) => code + o as u64,
        };
        let value = target as i64 + r.addend;
        let at = r.offset as usize;
        match r.kind {
            RelocKind::Pc32 => {
                let delta = value - (address + at as u64) as i64;
                fits &= i32::try_from(delta).is_ok();
                bytes[at..at + 4].copy_from_slice(&(delta as i32).to_le_bytes());
            }
            RelocKind::Abs32 => {
                fits &= (0..ADDRESS_LIMIT as i64).contains(&value);
                bytes[at..at + 4].copy_from_slice(&(value as u32).to_le_bytes());
            }
            RelocKind::Abs64 => bytes[at..at + 8].copy_from_slice(&value.to_le_bytes()),
        }
    }
    fits
}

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

fn put_ehdr(out: &mut Vec<u8>, entry: u64, segments: usize, sections: usize, section_table: u64) {
    out.extend([0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    out.extend([2u16, 62].map(u16::to_le_bytes).concat());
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

fn next_segment(address_end: u64, offset: u64) -> u64 {
    address_end.next_multiple_of(PAGE) + offset % PAGE
}

pub fn link(p: &Program<'_>, options: Options) -> Result<Vec<u8>, LinkError> {
    let m = p.module;
    assert_eq!(p.code.len(), m.decls.len());
    let entry = m.entry.ok_or(LinkError::NoEntry)?;
    let live = reachable(p, entry)?;
    let at_most = |c: &CodeRef<'_>| (c.bytes.len() + c.rodata.len()) as u64 + (16 << c.align_log2) + c.rodata_align as u64;
    let total: u64 = live.functions.iter().map(|f| at_most(code_of(p, *f))).sum();
    if total >= ADDRESS_LIMIT {
        return Err(LinkError::TooLarge);
    }
    let text = place_functions(p, &live.functions);
    let index = LineIndex::new(p.sources);

    let traps: Vec<(Vec<u8>, BitSet)> = par_map(text.chunks.len(), 1, |i| {
        let mut used = BitSet::default();
        let table = encode_traps(p, &text.functions[text.chunks[i].clone()], &index, &mut used);
        (table, used)
    });
    let mut used_files = BitSet::default();
    traps.iter().for_each(|t| {
        used_files.union_with(&t.1);
    });
    let names = file_names(p.sources, &used_files);
    let trap_bytes: usize = traps.iter().map(|t| t.0.len()).sum::<usize>() + 4;

    let globals = place_globals(p, &live.globals, text.rodata_size)?;
    let traps_in_readonly = globals.readonly_size;
    let names_in_readonly = traps_in_readonly + trap_bytes as u64;
    let readonly_size = names_in_readonly + names.len() as u64;
    let segment_count = 4;

    let mut file = FileLayout { next: EHDR_SIZE + PHDR_SIZE * segment_count, sections: vec![Section::default()] };
    let page_aligned = live.globals.iter().map(|g| m.globals[*g].align_log2).max().unwrap_or(0) > 6;
    let alignment = if page_aligned { PAGE } else { 64 };
    let headers_end = file.next;
    let readonly_align = if text.rodata_size == 0 && !live.globals.iter().any(|g| m.globals[*g].align_log2 > 3) { 8 } else { alignment };
    let readonly_offset = file.add(Section { name: ".rodata", kind: SHT_PROGBITS, flags: SHF_ALLOC, address: BASE_ADDRESS + headers_end.next_multiple_of(readonly_align), size: readonly_size, align: readonly_align, ..Default::default() });
    let readonly_address = BASE_ADDRESS + readonly_offset;
    let text_align = live.functions.iter().map(|f| p.code[f.0 as usize].as_ref().map_or(0, |c| c.align_log2)).max().unwrap_or(0).clamp(4, 12);
    let text_offset = file.next.next_multiple_of(1 << text_align);
    let text_address = next_segment(readonly_address + readonly_size, text_offset);
    file.add(Section { name: ".text", kind: SHT_PROGBITS, flags: SHF_ALLOC | SHF_EXEC, address: text_address, size: text.size, align: 1 << text_align, ..Default::default() });
    let data_align = if globals.writable_size == 0 { 1 } else { alignment };
    let data_offset = file.next.next_multiple_of(data_align);
    let data_address = next_segment(text_address + text.size, data_offset);
    if globals.writable_size > 0 {
        file.add(Section { name: ".data", kind: SHT_PROGBITS, flags: SHF_ALLOC | SHF_WRITE, address: data_address, size: globals.writable_size, align: data_align, ..Default::default() });
    }
    let zeroed_address = (data_address + globals.writable_size).next_multiple_of(alignment);
    file.sections.push(Section { name: ".bss", kind: SHT_NOBITS, flags: SHF_ALLOC | SHF_WRITE, address: zeroed_address, offset: file.next, size: globals.zeroed_size, align: alignment, ..Default::default() });
    let zeroed_end = zeroed_address + globals.zeroed_size;
    if zeroed_end >= ADDRESS_LIMIT {
        return Err(LinkError::TooLarge);
    }
    let segments = [
        Segment { kind: PT_LOAD, flags: PF_R, offset: 0, address: BASE_ADDRESS, file_size: readonly_offset + readonly_size, memory_size: readonly_offset + readonly_size, align: PAGE },
        Segment { kind: PT_LOAD, flags: PF_R | PF_X, offset: text_offset, address: text_address, file_size: text.size, memory_size: text.size, align: PAGE },
        Segment { kind: PT_LOAD, flags: PF_R | PF_W, offset: data_offset, address: data_address, file_size: globals.writable_size, memory_size: zeroed_end - data_address, align: PAGE },
        Segment { kind: PT_GNU_STACK, flags: PF_R | PF_W, offset: 0, address: 0, file_size: 0, memory_size: 0, align: 16 },
    ];

    let mut addresses = Addresses { functions: vec![NOWHERE; m.decls.len()], globals: vec![NOWHERE; m.globals.len()] };
    for f in &text.functions {
        addresses.functions[f.function.0 as usize] = text_address as u32 + f.offset;
    }
    for &(id, home, at) in &globals.homes {
        let start = match home {
            Home::Readonly => readonly_address,
            Home::Writable => data_address,
            Home::Zeroed => zeroed_address,
        };
        addresses.globals[id.0 as usize] = (start + at) as u32;
    }

    let mut symbols_offset = 0;
    let mut names_offset = 0;
    let symbol_count = text.functions.len() + 2;
    let mut debug_blobs: Vec<(u64, Vec<u8>)> = vec![];
    if options.symbols || options.debug_info {
        let link = file.sections.len() as u32 + 1;
        symbols_offset = file.add(Section { name: ".symtab", kind: SHT_SYMTAB, size: (symbol_count * SYMBOL_SIZE) as u64, link, info: symbol_count as u32, align: 8, entry_size: SYMBOL_SIZE as u64, ..Default::default() });
        names_offset = file.add(Section { name: ".strtab", kind: SHT_STRTAB, size: text.names_size as u64, align: 1, ..Default::default() });
        if options.debug_info {
            let functions: Vec<debug::Function<'_>> = text
                .functions
                .iter()
                .map(|f| debug::Function { address: text_address + f.offset as u64, code: code_of(p, f.function) })
                .collect();
            for (name, parts) in debug::sections(&functions, &text.chunks, &index, p.sources, text_address, text.size) {
                let size = parts.iter().map(|p| p.len() as u64).sum();
                let mut at = file.add(Section { name, kind: SHT_PROGBITS, size, align: 1, ..Default::default() });
                for part in parts {
                    let len = part.len() as u64;
                    debug_blobs.push((at, part));
                    at += len;
                }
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
    put_ehdr(&mut header, text_address, segments.len(), file.sections.len(), section_table);
    segments.iter().for_each(|s| put_phdr(&mut header, s));
    image[..header.len()].copy_from_slice(&header);
    let mut table = Vec::with_capacity(file.sections.len() * SHDR_SIZE);
    file.sections.iter().zip(&name_offsets).for_each(|(s, n)| put_shdr(&mut table, s, *n));
    image[section_table as usize..].copy_from_slice(&table);
    image[section_names_offset as usize..][..section_names.len()].copy_from_slice(&section_names);

    let start = &mut image[text_offset as usize..][..stub::template().len()];
    start.copy_from_slice(stub::template());
    let trap_table = readonly_address + traps_in_readonly;
    stub::patch(
        start,
        &stub::Params {
            scratch_size: stub::SCRATCH_SIZE,
            thread_block: zeroed_address as u32,
            signal_stack: (zeroed_address + stub::THREAD_BLOCK_SIZE) as u32,
            entry: addresses.functions[entry.0 as usize],
            text_start: text_address as u32,
            trap_table: trap_table as u32,
            file_names: (readonly_address + names_in_readonly) as u32,
            needs: stub::needs(options.compiled_for, options.needs),
        },
    );
    if symbols_offset > 0 {
        let start_size = stub::template().len() as u64;
        put_symbol(&mut image[symbols_offset as usize + SYMBOL_SIZE..], 1, STT_FUNC, TEXT_SECTION, text_address, start_size);
        image[names_offset as usize + 1..][..7].copy_from_slice(b"_start\0");
    }
    let mut at = (readonly_offset + traps_in_readonly) as usize;
    for (t, _) in &traps {
        image[at..at + t.len()].copy_from_slice(t);
        at += t.len();
    }
    image[at..at + 4].fill(0xff);
    image[at + 4..][..names.len()].copy_from_slice(&names);

    let misfit = AtomicU32::new(NOWHERE);
    let buffer = Buffer { start: image.as_mut_ptr(), len: image.len() };
    par_for(text.chunks.len(), 1, |c| {
        let range = text.chunks[c].clone();
        for i in range {
            let f = &text.functions[i];
            let code = code_of(p, f.function);
            let end = text.functions.get(i + 1).map_or(text.size, |n| n.offset as u64) as usize;
            let bytes = unsafe { buffer.slice(text_offset as usize + f.offset as usize, end - f.offset as usize) };
            let (body, gap) = bytes.split_at_mut(code.bytes.len());
            body.copy_from_slice(code.bytes);
            gap.fill(NOP_FILL);
            let address = text_address + f.offset as u64;
            let rodata = readonly_address + f.rodata as u64;
            let mut fits = relocate(body, address, code.relocs, address, rodata, &addresses);
            if f.owns_rodata {
                let pool = unsafe { buffer.slice(readonly_offset as usize + f.rodata as usize, code.rodata.len()) };
                pool.copy_from_slice(code.rodata);
                fits &= relocate(pool, rodata, code.rodata_relocs, address, rodata, &addresses);
            }
            if !fits {
                misfit.fetch_min(f.function.0, Ordering::Relaxed);
            }
            if symbols_offset > 0 {
                let entry = unsafe { buffer.slice(symbols_offset as usize + (i + 2) * SYMBOL_SIZE, SYMBOL_SIZE) };
                put_symbol(entry, f.name, STT_FUNC, TEXT_SECTION, address, code.bytes.len() as u64);
                let name = m.decls[f.function].name.as_bytes();
                unsafe { buffer.slice(names_offset as usize + f.name as usize, name.len()) }.copy_from_slice(name);
            }
        }
    });
    if misfit.load(Ordering::Relaxed) != NOWHERE {
        return Err(LinkError::RelocationOutOfRange { function: m.decls[FuncId(misfit.into_inner())].name.clone() });
    }
    par_for(debug_blobs.len(), 1, |i| {
        let (at, blob) = &debug_blobs[i];
        unsafe { buffer.slice(*at as usize, blob.len()) }.copy_from_slice(blob);
    });

    fill_globals(p, &globals, &addresses, &mut image, readonly_offset, data_offset)?;
    Ok(image)
}

fn fill_globals(p: &Program<'_>, globals: &Globals, addresses: &Addresses, image: &mut [u8], readonly_offset: u64, data_offset: u64) -> Result<(), LinkError> {
    let mut needs: Option<(Vec<Option<u32>>, FxHashMap<&str, FuncId>)> = None;
    for &(id, home, at) in &globals.homes {
        let start = match home {
            Home::Readonly => readonly_offset,
            Home::Writable => data_offset,
            Home::Zeroed => continue,
        };
        let g = &p.module.globals[id];
        let bytes = &mut image[(start + at) as usize..][..g.data.len() + g.zeroed as usize];
        bytes[..g.data.len()].copy_from_slice(&g.data);
        for &(offset, target, addend) in &g.relocs {
            let value = addresses.of(target) as i64 + addend;
            bytes[offset as usize..][..8].copy_from_slice(&value.to_le_bytes());
        }
        if let Some(function) = g.name.strip_prefix(STACK_NEED_PREFIX) {
            let (needs, by_name) = needs.get_or_insert_with(|| (stack_needs(p.code), p.module.decls.iter_enumerated().map(|(i, d)| (d.name.as_str(), i)).collect()));
            let target = by_name.get(function).ok_or_else(|| LinkError::UnknownStackNeedTarget { function: function.into() })?;
            let need = needs[target.0 as usize].unwrap_or(0) as u64;
            bytes[..8].copy_from_slice(&need.to_le_bytes());
        }
    }
    Ok(())
}

fn code_of<'a, 'p>(p: &'p Program<'a>, f: FuncId) -> &'p CodeRef<'a> {
    p.code[f.0 as usize].as_ref().expect("reachable functions have code")
}
