mod coff;
mod macho;

use crate::dynamic::{Exported, LIBC, exported};
use crate::image::{Addresses, Home, Places, Plan, Position, fill, fill_globals, largest_alignment, no_sections, plan, text_alignment};
use crate::elf::{EHDR_SIZE, SHDR_SIZE, SYMBOL_SIZE, Section, put_ehdr, put_shdr, put_symbol};
use crate::pieces::{Pieces, code_of};
use crate::{LinkError, Options, Program, import_library, start};
use dream_base::FxHashMap;
use dream_ir::{FuncId, GlobalId, Sym};
use dream_obj::{AT_LOAD, AT_UNLOAD, Arch, Os, OwnPlace, Reloc, RelocKind, RelocTarget, extern_of, may_be_missing};

const ET_REL: u16 = 1;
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

const ARM_64: u32 = 257;
const ARM_PC32: u32 = 261;
const ARM_PAGE: u32 = 275;
const ARM_LOW_OF_SUM: u32 = 277;
const ARM_LOW_OF_ACCESS: [u32; 5] = [278, 284, 285, 286, 299];
const ARM_JUMP: u32 = 282;
const ARM_CALL: u32 = 283;
const ARM_PAGE_OF_SLOT: u32 = 311;
const ARM_LOW_OF_SLOT: u32 = 312;
const ARM_PAGE_OF_THREAD_SLOT: u32 = 541;
const ARM_LOW_OF_THREAD_SLOT: u32 = 542;
const STUB_ON_ARM: [u32; 3] = [0x9000_0010, 0xf940_0210, 0xd61f_0200];
const STUB_SIZE: u64 = 12;

const RISCV_64: u32 = 2;
const RISCV_CALL: u32 = 19;
const RISCV_HIGH_OF_SLOT: u32 = 20;
const RISCV_HIGH_OF_THREAD_SLOT: u32 = 21;
const RISCV_HIGH: u32 = 23;
const RISCV_LOW_OF_LOAD: u32 = 24;
const RISCV_LOW_OF_STORE: u32 = 25;
const RISCV_PC32: u32 = 57;
const STUB_ON_RISCV: [u32; 3] = [0x0000_0f97, 0x000f_bf83, 0x000f_8067];

fn kind_on_arm(r: &Reloc, word: u32) -> u32 {
    const IS_LOAD_OR_STORE: u32 = 0x0800_0000;
    match r.kind {
        RelocKind::Branch26 if word >> 31 != 0 => ARM_CALL,
        RelocKind::Branch26 => ARM_JUMP,
        RelocKind::Page21 => ARM_PAGE,
        RelocKind::Low12 if word & IS_LOAD_OR_STORE == 0 => ARM_LOW_OF_SUM,
        RelocKind::Low12 => ARM_LOW_OF_ACCESS[if word & 0x0480_0000 == 0x0480_0000 && word >> 30 == 0 { 4 } else { word >> 30 } as usize],
        _ => unreachable!("the code for this machine has no such fields"),
    }
}

const RELOCATION_SIZE: usize = 24;

const OBJECT: u8 = 1;
const FUNCTION: u8 = 2;
const SECTION: u8 = 3;
const THREAD_LOCAL: u8 = 6;
const GLOBAL: u8 = 1 << 4;
const WEAK: u8 = 2 << 4;

const TEXT: u16 = 1;
const THREAD_SLOT_SECTION: u16 = 6;
const SECTIONS_IN_MEMORY: usize = 6;
const SHT_INIT_ARRAY: u32 = 14;
const SHT_FINI_ARRAY: u32 = 15;
const FIRST_OWN_SECTION: usize = 13;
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

const OBJECT_ON_WINDOWS: &str = "dream.obj";

pub fn link(p: &Program<'_>, pieces: &Pieces, options: Options, is_alone: bool) -> Result<Vec<u8>, LinkError> {
    if p.target.os == Os::Windows {
        let plan = plan(p, pieces, &options, |_| Home::Readonly)?;
        let object = coff::object(p, pieces, options, &plan)?;
        if is_alone {
            return Ok(object);
        }
        let symbols: Vec<(String, usize)> = exported(p, &plan).into_iter().map(|e| (e.name, 0)).collect();
        return Ok(import_library::archive(OBJECT_ON_WINDOWS, &[object], &symbols));
    }
    let plan = plan(p, pieces, &options, |g| if g.relocs.is_empty() { Home::Readonly } else { Home::Rebased })?;
    let exports = exported(p, &plan);
    let names: Vec<&str> = exports.iter().map(|e| &*e.name).collect();
    Ok(match p.target.os {
        Os::MacOs | Os::Ios | Os::IosSimulator => {
            no_sections(p, &plan)?;
            macho::archive(&names, &macho::object(p, pieces, options, &plan)?)
        }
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

fn addressed(p: &Program<'_>, plan: &Plan<'_>) -> Vec<FuncId> {
    if !p.target.arch.has_fixed_words() {
        return vec![];
    }
    let is_extern = |g: &FuncId| plan.live.externs.contains(g);
    let relocs = plan.text.functions.iter().flat_map(|f| code_of(p, f.function).relocs.iter());
    let mut all: Vec<FuncId> = relocs.filter(|r| !r.kind.is_shortcut() && !matches!(r.kind, RelocKind::Branch26 | RelocKind::FarCall)).filter_map(|r| if let RelocTarget::Sym(Sym::Func(g)) = r.target { Some(g) } else { None }).filter(is_extern).collect();
    all.sort_unstable_by_key(|f| f.0);
    all.dedup();
    all
}

fn object(p: &Program<'_>, pieces: &Pieces, options: Options, plan: &Plan<'_>, exports: &[Exported]) -> Result<Vec<u8>, LinkError> {
    let text = &plan.text;
    let alignment = largest_alignment(p, plan.live).max(64);
    let sizes = [Home::Readonly, Home::Rebased, Home::Writable, Home::Zeroed].map(|h| if h == Home::Readonly { plan.readonly_size } else { plan.globals.size(h) });
    let mut next = (EHDR_SIZE).next_multiple_of(4096);
    let text_at = next;
    let stubs_at = (text_at + text.size).next_multiple_of(4);
    let text_size = stubs_at - text_at + addressed(p, plan).len() as u64 * STUB_SIZE;
    next += text_size;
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
    let thread_slot = symbols.add("dream_thread_slot", THREAD_LOCAL, THREAD_SLOT_SECTION, 0, start::SIZE_OF_THREAD_PLACE);
    assert_eq!(thread_slot, THREAD_SLOT_SYMBOL);
    let start_size = start::size(p.target, &options) as u64;
    let offsets: FxHashMap<FuncId, u64> = text.functions.iter().map(|f| (f.function, f.offset as u64)).collect();
    if options.symbols {
        symbols.add("dream_attach", FUNCTION, TEXT, 0, start_size);
        for f in &text.functions {
            symbols.add(&p.module.decls[f.function].name, FUNCTION, TEXT, f.offset as u64, pieces.shape(f.function).code as u64);
        }
    }
    let is_riscv = p.target.arch == Arch::Rv64;
    let mut halves: FxHashMap<u64, u32> = FxHashMap::default();
    if is_riscv {
        let pairs = text.functions.iter().flat_map(|f| {
            let pairs = code_of(p, f.function).relocs.iter().filter(|r| r.kind == RelocKind::FarPair && !matches!(r.target, RelocTarget::Code(_)));
            pairs.map(|r| f.offset as u64 + r.offset as u64)
        });
        let stubs = (0..addressed(p, plan).len() as u64).map(|i| stubs_at - text_at + i * STUB_SIZE);
        let all: Vec<u64> = start::thread_slots(p.target).iter().copied().chain(pairs).chain(stubs).collect();
        for at in all {
            halves.insert(at, symbols.add("", 0, TEXT, at, 0));
        }
    }
    let locals = symbols.table.len() / SYMBOL_SIZE;
    let mut of_globals = vec![(0u32, 0u64); p.module.globals.len()];
    for &(id, home, at) in &plan.globals.homes {
        of_globals[id.0 as usize] = (HOMES[home as usize] as u32, at);
    }
    let section_of = |g: GlobalId| OwnPlace::read(&p.module.globals[g].name).map_or("", |own| own.section);
    let own_sections: Vec<(GlobalId, Home, u64)> = plan.globals.homes.iter().copied().filter(|g| !section_of(g.0).is_empty()).collect();
    for (i, (g, ..)) in own_sections.iter().enumerate() {
        of_globals[g.0 as usize] = ((FIRST_OWN_SECTION + 2 * i) as u32, 0);
    }
    for e in exports {
        let binding = if e.is_weak { WEAK } else { GLOBAL };
        match e.is {
            Sym::Func(f) => _ = symbols.add(&e.name, binding | FUNCTION, TEXT, offsets[&f], pieces.shape(f).code as u64),
            Sym::Global(g) => {
                let (d, (section, at)) = (&p.module.globals[g], of_globals[g.0 as usize]);
                of_globals[g.0 as usize] = (symbols.add(&e.name, binding | OBJECT, section as u16, at, d.data.len() as u64 + d.zeroed), 0);
            }
        }
    }
    let mut addresses = Addresses::new(p, 0, plan, text_at, homes);
    addresses.thread_slot = Some(slot);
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

    let mut far: Vec<u32> = addressed(p, plan).iter().map(|f| externs[f]).collect();
    far.sort_unstable();
    far.dedup();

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
        global_pointer: 0,
        makes_texts: true,
    };
    start::put(p.target, &places, &options, &mut image[text_at as usize..][..start_size as usize]);
    let position = |at: u64| Position { offset: at, address: at };
    fill(p, pieces, plan, &Places { text: position(text_at), readonly: position(homes[0]), lines: None, frames: None, symbol: None }, &addresses, &mut image)?;
    fill_globals(p, plan, &addresses, &mut image, homes, |_, _| {})?;

    let is_arm = p.target.arch == Arch::A64;
    let mut in_text = Relocations(vec![]);
    let is_wide = is_arm || is_riscv;
    let through_slot = |place: u64, symbol: u32, kinds: [u32; 2], in_text: &mut Relocations| {
        in_text.add(place, kinds[0], symbol, 0);
        in_text.add(place + 4, kinds[1], if is_riscv { halves[&place] } else { symbol }, 0);
    };
    let of_thread = if is_riscv { [RISCV_HIGH_OF_THREAD_SLOT, RISCV_LOW_OF_LOAD] } else { [ARM_PAGE_OF_THREAD_SLOT, ARM_LOW_OF_THREAD_SLOT] };
    let places = [(HOMES[3], 0), (HOMES[0], plan.traps_in_readonly), (HOMES[0], plan.names_in_readonly)];
    if is_wide {
        for at in start::thread_slots(p.target) {
            image[(text_at + at) as usize..][..8].copy_from_slice(&start::code(p.target)[*at as usize..][..8]);
            through_slot(*at, THREAD_SLOT_SYMBOL, of_thread, &mut in_text);
        }
        let params = start_size - start::params_of_library(p.target.arch) as u64;
        for word in [3, 7] {
            image[(text_at + params) as usize + word * 4..][..4].fill(0);
        }
        for (word, (section, at)) in [1, 5, 6, 2].into_iter().zip(places.into_iter().chain([(HOMES[3], start::THREAD_BLOCK_SIZE)])) {
            let place = params + word * 4;
            image[(text_at + place) as usize..][..4].fill(0);
            in_text.add(place, if is_riscv { RISCV_PC32 } else { ARM_PC32 }, section as u32, (at + place) as i64);
        }
        if is_arm {
            image[(text_at + start_size) as usize - 8..][..8].fill(0);
        }
    } else {
        for at in start::thread_slots_in_library(p.target) {
            in_text.add(at - 4, R_GOTTPOFF, THREAD_SLOT_SYMBOL, -4);
        }
        let params = start::params_of_x86_library(p.target) as u64;
        for (i, (section, at)) in places.into_iter().enumerate() {
            let place = params + i as u64 * 8;
            in_text.add(place, R_PC64, section as u32, (at + place) as i64);
        }
    }
    let mut in_rodata = Relocations(vec![]);
    for f in &text.functions {
        let code = code_of(p, f.function);
        for r in &code.rodata_relocs {
            let (true, RelocKind::Pc32, RelocTarget::Code(o)) = (is_riscv, r.kind, r.target) else { panic!("libraries have no tables of addresses") };
            in_rodata.add(f.rodata as u64 + r.offset as u64, RISCV_PC32, TEXT as u32, f.offset as i64 + o as i64 + r.addend);
        }
        for r in code.relocs.iter().filter(|r| !r.kind.is_shortcut()) {
            let place = f.offset as u64 + r.offset as u64;
            let is_near = is_wide || r.kind == RelocKind::Pc32;
            assert!(is_near || matches!(r.target, RelocTarget::Code(_)), "libraries have no absolute addresses in their code");
            let is_call = matches!(r.kind, RelocKind::Branch26 | RelocKind::FarCall);
            let word = |at: usize| u32::from_le_bytes(code.bytes[r.offset as usize + at..][..4].try_into().unwrap());
            let (near, call) = match p.target.arch {
                Arch::A64 => (kind_on_arm(r, word(0)), kind_on_arm(r, word(0))),
                Arch::Rv64 => (RISCV_HIGH, RISCV_CALL),
                _ => (R_PC32, R_PLT32),
            };
            let mut add = |kind, symbol, addend| {
                in_text.add(place, kind, symbol, addend);
                if is_riscv && kind != RISCV_CALL {
                    let is_store = matches!(word(4) & 0x7f, 0x23 | 0x27);
                    in_text.add(place + 4, if is_store { RISCV_LOW_OF_STORE } else { RISCV_LOW_OF_LOAD }, halves[&place], 0);
                }
                if is_wide {
                    let size = if is_riscv { 8 } else { 4 };
                    image[(text_at + place) as usize..][..size].copy_from_slice(&code.bytes[r.offset as usize..][..size]);
                }
            };
            match r.target {
                RelocTarget::Sym(Sym::Func(g)) => match externs.get(&g) {
                    Some(symbol) if !is_wide || is_call => add(call, *symbol, r.addend),
                    Some(symbol) => {
                        let stub = far.binary_search(symbol).expect("the stubs were counted") as u64 * STUB_SIZE;
                        add(near, TEXT as u32, (stubs_at - text_at + stub) as i64 + r.addend);
                    }
                    None if is_wide && !is_call => add(near, TEXT as u32, (addresses.of(Sym::Func(g)) - text_at) as i64 + r.addend),
                    None => {}
                },
                RelocTarget::Sym(Sym::Global(g)) => {
                    let (section, at) = of_globals[g.0 as usize];
                    add(near, section, at as i64 + r.addend);
                }
                RelocTarget::Rodata(o) => add(near, HOMES[0] as u32, f.rodata as i64 + o as i64 + r.addend),
                RelocTarget::Code(o) if is_arm && !is_call => add(near, TEXT as u32, f.offset as i64 + o as i64 + r.addend),
                RelocTarget::Code(_) | RelocTarget::TrapOfLibrary => {}
                RelocTarget::ThreadSlot if is_wide => add(if r.kind == RelocKind::Low12 { of_thread[1] } else { of_thread[0] }, THREAD_SLOT_SYMBOL, 0),
                RelocTarget::ThreadSlot => add(R_GOTTPOFF, THREAD_SLOT_SYMBOL, r.addend),
            }
        }
    }
    let (stub, of_slot) = if is_riscv { (STUB_ON_RISCV, [RISCV_HIGH_OF_SLOT, RISCV_LOW_OF_LOAD]) } else { (STUB_ON_ARM, [ARM_PAGE_OF_SLOT, ARM_LOW_OF_SLOT]) };
    for (i, symbol) in far.iter().enumerate() {
        let place = stubs_at - text_at + i as u64 * STUB_SIZE;
        image[(text_at + place) as usize..][..STUB_SIZE as usize].copy_from_slice(&stub.map(u32::to_le_bytes).concat());
        through_slot(place, *symbol, of_slot, &mut in_text);
    }
    let mut in_globals = [Home::Rebased, Home::Writable].map(|_| Relocations(vec![]));
    let mut in_own_sections: Vec<Relocations> = own_sections.iter().map(|_| Relocations(vec![])).collect();
    for &(id, home, at) in &plan.globals.homes {
        let own = own_sections.iter().position(|s| s.0 == id);
        for &(offset, target, addend) in &p.module.globals[id].relocs {
            let (list, at) = match own {
                Some(i) => (&mut in_own_sections[i], 0),
                None => (&mut in_globals[home as usize - Home::Rebased as usize], at),
            };
            let (symbol, base) = match target {
                Sym::Func(f) => externs.get(&f).map_or((TEXT as u32, offsets.get(&f).copied().unwrap_or(0)), |s| (*s, 0)),
                Sym::Global(g) => of_globals[g.0 as usize],
            };
            list.add(at + offset as u64, match p.target.arch {
                Arch::A64 => ARM_64,
                Arch::Rv64 => RISCV_64,
                _ => R_64,
            }, symbol, base as i64 + addend);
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
        memory(".text", SHT_PROGBITS, read | SHF_EXEC, text_at, text_size, 1 << text_alignment(plan.live, pieces)),
        memory(".rodata", SHT_PROGBITS, read, homes[0], sizes[0], alignment),
        memory(".data.rel.ro", SHT_PROGBITS, read | SHF_WRITE, homes[1], sizes[1], alignment),
        memory(".data", SHT_PROGBITS, read | SHF_WRITE, homes[2], sizes[2], alignment),
        memory(".bss", SHT_NOBITS, read | SHF_WRITE, in_file, sizes[3], alignment),
        memory(".tbss", SHT_NOBITS, read | SHF_WRITE | SHF_TLS, in_file, start::SIZE_OF_THREAD_PLACE, 8),
        extra(".rela.text", SHT_RELA, relocations, 8, symbol_table, TEXT as u32, RELOCATION_SIZE),
        extra(".rela.data.rel.ro", SHT_RELA, globals, 8, symbol_table, HOMES[1] as u32, RELOCATION_SIZE),
        extra(".rela.data", SHT_RELA, writable, 8, symbol_table, HOMES[2] as u32, RELOCATION_SIZE),
        extra(".note.GNU-stack", SHT_PROGBITS, vec![], 1, 0, 0, 0),
        extra(".symtab", SHT_SYMTAB, symbols.table, 8, symbol_table + 1, locals as u32, SYMBOL_SIZE),
        extra(".strtab", SHT_STRTAB, symbols.names, 1, 0, 0, 0),
    ];
    let mut names = vec![0u8];
    let mut name_offsets = vec![0];
    let of_own = own_sections.iter().flat_map(|s| [section_of(s.0).to_string(), format!(".rela{}", section_of(s.0))]);
    let of_rodata = (!in_rodata.0.is_empty()).then(|| ".rela.rodata".to_string());
    for name in sections[1..].iter().map(|s| s.0.name.to_string()).chain(of_own).chain(of_rodata).chain([".shstrtab".to_string()]) {
        name_offsets.push(names.len() as u32);
        names.extend(name.as_bytes());
        names.push(0);
    }
    assert_eq!(sections.len(), FIRST_OWN_SECTION);
    for ((g, home, at), relocations) in own_sections.iter().zip(in_own_sections) {
        let d = &p.module.globals[*g];
        let size = d.data.len() + d.zeroed as usize;
        let bytes = if *home == Home::Zeroed { vec![0; size] } else { image[(homes[*home as usize] + at) as usize..][..size].to_vec() };
        let number = sections.len() as u32;
        sections.push(extra("", SHT_PROGBITS, bytes, 1 << d.align_log2, 0, 0, 0));
        let section = &mut sections.last_mut().expect("it was just added").0;
        section.flags = SHF_ALLOC | SHF_WRITE;
        section.kind = match section_of(*g) {
            AT_LOAD => SHT_INIT_ARRAY,
            AT_UNLOAD => SHT_FINI_ARRAY,
            _ => SHT_PROGBITS,
        };
        sections.push(extra("", SHT_RELA, relocations.0, 8, symbol_table, number, RELOCATION_SIZE));
    }
    if !in_rodata.0.is_empty() {
        sections.push(extra("", SHT_RELA, in_rodata.0, 8, symbol_table, HOMES[0] as u32, RELOCATION_SIZE));
    }
    sections.push(extra(".shstrtab", SHT_STRTAB, names, 1, 0, 0, 0));
    for (s, bytes) in &mut sections {
        let Some(bytes) = bytes else { continue };
        image.resize(image.len().next_multiple_of(s.align.max(8) as usize), 0);
        s.offset = image.len() as u64;
        image.append(bytes);
    }
    image.resize(image.len().next_multiple_of(8), 0);
    let mut header = vec![];
    put_ehdr(&mut header, ET_REL, p.target, 0, 0, sections.len(), image.len() as u64);
    header[54..56].fill(0);
    header[32..40].fill(0);
    image[..header.len()].copy_from_slice(&header);
    let mut table = Vec::with_capacity(sections.len() * SHDR_SIZE);
    sections.iter().zip(name_offsets).for_each(|(s, n)| put_shdr(&mut table, &s.0, n));
    image.extend(table);
    Ok(image)
}
