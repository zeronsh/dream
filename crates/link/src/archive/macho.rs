use crate::dynamic::exported;
use crate::image::{Addresses, Home, Places, Plan, Position, fill, fill_globals, largest_alignment, text_alignment};
use crate::macho::{ABOUT_OBJECTIVE_C, SELECTOR_REFERENCES, TEXTS, CPU_ARM64, HEADER_SIZE, INSTRUCTIONS, MAGIC, REGULAR, SECTION_SIZE, SEGMENT_SIZE, SYMBOL_SIZE, WEAK_DEFINITION, WEAK_REFERENCE, ZERO_FILL, name, platform, put_symbol, system_of, words};
use crate::pieces::{Pieces, code_of};
use crate::unwind::of_function;
use crate::{LinkError, Options, Program, SharedLibrary, start};
use dream_base::FxHashMap;
use dream_ir::{FuncId, Sym};
use dream_obj::{Arch, RelocKind, RelocTarget, extern_of, may_be_missing};

const OBJECT: u32 = 1;
const LC_SEGMENT_64: u32 = 0x19;
const LC_SYMTAB: u32 = 0x2;
const LC_DYSYMTAB: u32 = 0xb;
const LC_LINKER_OPTION: u32 = 0x2d;
const LC_BUILD_VERSION: u32 = 0x32;
const ALL_RIGHTS: u32 = 7;
const HAS_RELOCATIONS: u32 = 0x400;
const DEBUG: u32 = 0x0200_0000;
const KEPT: u32 = 0x1000_0000;
const THREAD_ZERO_FILL: u32 = 0x12;
const THREAD_DESCRIPTORS: u32 = 0x13;
const START_OF_THREAD_VARIABLES: &str = "_tlv_bootstrap";

const LOCAL: u8 = 0x0e;
const EXPORTED: u8 = 0x0f;
const UNDEFINED: u8 = 0x01;

const UNSIGNED: u32 = 0;
const SUBTRACTOR: u32 = 1;
const BRANCH: u32 = 2;
const PAGE: u32 = 3;
const LOW: u32 = 4;
const PAGE_OF_PLACE: u32 = 5;
const LOW_OF_PLACE: u32 = 6;
const IS_SYMBOL: u32 = 1 << 27;
const MOST_SYMBOLS: usize = 1 << 24;

const STUB: [u32; 3] = [0x9000_0010, 0xf940_0210, 0xd61f_0200];
const STUB_SIZE: u64 = 12;
const UNWIND_SIZE: u64 = 32;

const TEXT: usize = 0;
const STUBS: usize = 1;
const READONLY: usize = 2;
const REBASED: usize = 3;
const IMPORTS: usize = 4;
const WRITABLE: usize = 5;
const UNWIND: usize = 6;
const THREAD_VARIABLES: usize = 7;
const SELECTORS: usize = 8;
const SELECTOR_NAMES: usize = 9;
const ABOUT: usize = 10;
const ZEROED: usize = 11;
const THREAD_MEMORY: usize = 12;
const SECTIONS: usize = 13;
const HOMES: [usize; 4] = [READONLY, REBASED, WRITABLE, ZEROED];

#[derive(Clone, Copy)]
enum Symbol {
    Here(usize),
    Elsewhere(usize),
    Section(usize),
}

struct Relocation {
    place: u64,
    symbol: Symbol,
    kind: u32,
    size_log2: u32,
}

struct Elsewhere<'a> {
    names: Vec<(&'a str, bool)>,
    of: FxHashMap<&'a str, usize>,
}
impl<'a> Elsewhere<'a> {
    fn number(&mut self, name: &'a str, is_weak: bool) -> usize {
        let at = *self.of.entry(name).or_insert_with(|| {
            self.names.push((name, is_weak));
            self.names.len() - 1
        });
        self.names[at].1 &= is_weak;
        at
    }
}

#[derive(Default)]
struct Here {
    places: Vec<(usize, u64)>,
    of: FxHashMap<(usize, u64), usize>,
}
impl Here {
    fn at(&mut self, section: usize, offset: u64) -> Symbol {
        Symbol::Here(*self.of.entry((section, offset)).or_insert_with(|| {
            self.places.push((section, offset));
            self.places.len() - 1
        }))
    }
}

pub fn archive(names: &[&str], object: &[u8]) -> Vec<u8> {
    const INDEX: &str = "__.SYMDEF";
    const MEMBER: &str = "dream.o";
    const NAME_SIZE: usize = 12;
    let header = |out: &mut Vec<u8>, name: &str, size: usize| {
        out.extend(format!("{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n{name:\0<NAME_SIZE$}", format!("#1/{NAME_SIZE}"), 0, 0, 0, "100644", size + NAME_SIZE).into_bytes());
    };
    let texts: usize = names.iter().map(|n| n.len() + 2).sum::<usize>().next_multiple_of(8);
    let index_size = (8 + names.len() * 8 + texts).next_multiple_of(8);
    let mut out = b"!<arch>\n".to_vec();
    let first_header = 60 + NAME_SIZE;
    let member = (out.len() + first_header + index_size).next_multiple_of(8);
    header(&mut out, INDEX, index_size);
    words(&mut out, &[names.len() as u32 * 8]);
    let mut text = 0;
    for n in names {
        words(&mut out, &[text, member as u32]);
        text += n.len() as u32 + 2;
    }
    words(&mut out, &[texts as u32]);
    names.iter().for_each(|n| out.extend(b"_".iter().copied().chain(n.bytes()).chain([0])));
    out.resize(member, 0);
    header(&mut out, MEMBER, object.len());
    out.extend(object);
    out
}

fn linker_option(library: &SharedLibrary) -> Option<Vec<u8>> {
    const FRAMEWORKS: &str = "/System/Library/Frameworks/";
    let words_of_it = match library.file.strip_prefix(FRAMEWORKS) {
        Some(rest) => vec!["-framework".to_owned(), rest.split_once(".framework/")?.0.to_owned()],
        None => vec![format!("-l{}", library.file.strip_prefix("/usr/lib/lib").filter(|_| library.name != "System")?.split('.').next()?)],
    };
    let mut out = vec![];
    let texts: Vec<u8> = words_of_it.iter().flat_map(|w| w.bytes().chain([0])).collect();
    let size = (12 + texts.len()).next_multiple_of(8);
    words(&mut out, &[LC_LINKER_OPTION, size as u32, words_of_it.len() as u32]);
    out.extend(texts);
    out.resize(size, 0);
    Some(out)
}

fn kinds(kind: RelocKind) -> u32 {
    match kind {
        RelocKind::Branch26 => BRANCH,
        RelocKind::Page21 => PAGE,
        RelocKind::Low12 => LOW,
        _ => unreachable!("the code for this machine has no such fields"),
    }
}

pub fn object(p: &Program<'_>, pieces: &Pieces, options: Options, plan: &Plan<'_>) -> Result<Vec<u8>, LinkError> {
    let text = &plan.text;
    let exports = exported(p, plan);
    let mut elsewhere = Elsewhere { names: vec![], of: FxHashMap::default() };
    start::imports(p.target).iter().for_each(|n| _ = elsewhere.number(n, false));
    let start_imports = elsewhere.names.len();
    let of_thread_variables = elsewhere.number(START_OF_THREAD_VARIABLES, false);
    let mut externs: FxHashMap<FuncId, usize> = FxHashMap::default();
    let mut from_start: Vec<FuncId> = vec![];
    let mut linked: Vec<&SharedLibrary> = vec![];
    for f in &plan.live.externs {
        let name = &p.module.decls[*f].name;
        let (symbol, library) = extern_of(name).expect("imports have the prefix");
        if library == Some("") {
            from_start.push(*f);
            continue;
        }
        let is_weak = may_be_missing(name);
        if let Some(from) = library {
            let l = p.needs.libraries.iter().find(|l| l.name == from).ok_or_else(|| LinkError::UnknownLibrary { library: from.into() })?;
            if !is_weak && l.find(symbol).is_none() {
                return Err(LinkError::UnknownSymbol { symbol: symbol.into(), library: from.into() });
            }
            if !linked.iter().any(|o| o.name == l.name) {
                linked.push(l);
            }
        }
        externs.insert(*f, elsewhere.number(symbol, is_weak));
    }
    let is_far = |r: &dream_obj::Reloc| if let RelocTarget::Sym(Sym::Func(g)) = r.target { externs.get(&g).copied().filter(|_| r.kind != RelocKind::Branch26 && !r.kind.is_shortcut()) } else { None };
    let mut stubs: Vec<usize> = text.functions.iter().flat_map(|f| code_of(p, f.function).relocs.iter()).filter_map(is_far).collect();
    stubs.sort_unstable();
    stubs.dedup();
    let unwind: Vec<(u32, u32, u32)> = text.functions.iter().flat_map(|f| {
        let shape = pieces.shape(f.function);
        let ranges = of_function(f.offset, shape.code, shape.unwind, pieces.bare(f.function));
        let ends: Vec<u32> = ranges.iter().skip(1).map(|r| r.0).chain([f.offset + shape.code]).collect();
        ranges.into_iter().zip(ends).map(|((from, how), to)| (from, to - from, how)).collect::<Vec<_>>()
    }).collect();

    let alignment = largest_alignment(p, plan.live).max(64);
    let of_home = |h: Home| if h == Home::Readonly { plan.readonly_size } else { plan.globals.size(h) };
    let (selector_names, starts_of_names) = plan.globals.names_of_selectors(p);
    let sections: [(&str, &str, u64, u64, u32); SECTIONS] = [
        ("__TEXT", "__text", text.size, 1 << text_alignment(plan.live, pieces), INSTRUCTIONS),
        ("__TEXT", "__dream_stubs", stubs.len() as u64 * STUB_SIZE, 4, INSTRUCTIONS),
        ("__TEXT", "__const", of_home(Home::Readonly), alignment, REGULAR),
        ("__DATA", "__const", of_home(Home::Rebased), alignment, REGULAR),
        ("__DATA", "__dream_imports", start_imports as u64 * 8, 8, REGULAR),
        ("__DATA", "__data", of_home(Home::Writable), alignment, REGULAR),
        ("__LD", "__compact_unwind", unwind.len() as u64 * UNWIND_SIZE, 8, DEBUG),
        ("__DATA", "__thread_vars", 24, 8, THREAD_DESCRIPTORS | KEPT),
        ("__DATA", "__objc_selrefs", starts_of_names.len() as u64 * 8, 8, SELECTOR_REFERENCES),
        ("__TEXT", "__objc_methname", selector_names.len() as u64, 1, TEXTS),
        ("__DATA", "__objc_imageinfo", if starts_of_names.is_empty() { 0 } else { size_of_val(&ABOUT_OBJECTIVE_C) as u64 }, 4, KEPT),
        ("__DATA", "__bss", of_home(Home::Zeroed), alignment, ZERO_FILL),
        ("__DATA", "__thread_bss", 8, 8, THREAD_ZERO_FILL),
    ];
    let mut next = 0;
    let at = sections.map(|s| {
        let at = u64::next_multiple_of(next, s.3);
        next = at + s.2;
        at
    });
    let end = next;
    let options_of_linker: Vec<Vec<u8>> = linked.iter().filter_map(|l| linker_option(l)).collect();
    let commands_size = SEGMENT_SIZE + sections.len() * SECTION_SIZE + 24 + 24 + 80 + options_of_linker.iter().map(Vec::len).sum::<usize>();
    let base = ((HEADER_SIZE + commands_size) as u64).next_multiple_of(alignment.max(sections[TEXT].3));
    if base + end >= 1 << 31 {
        return Err(LinkError::TooLarge);
    }

    let mut addresses = Addresses::new(p, 0, plan, at[TEXT], HOMES.map(|h| at[h]));
    addresses.thread_slot = Some(at[WRITABLE]);
    externs.keys().for_each(|f| addresses.place(*f, 0));
    from_start.iter().for_each(|f| addresses.place(*f, at[TEXT]));
    let mut image = vec![0u8; (base + at[ZEROED]) as usize];
    let start_size = start::size(p.target, &options);
    let places = start::Places { text: 0, text_size: text.size, thread_block: 0, entry: 0, trap_table: 0, file_names: 0, imports: 0, thread_slot: 0, global_pointer: 0, makes_texts: true };
    start::put(p.target, &places, &options, &mut image[(base + at[TEXT]) as usize..][..start_size]);
    let position = |s: usize| Position { offset: base + at[s], address: at[s] };
    fill(p, pieces, plan, &Places { text: position(TEXT), readonly: position(READONLY), lines: None, frames: None, symbol: None }, &addresses, &mut image)?;
    fill_globals(p, plan, &addresses, &mut image, HOMES.map(|h| base + at[h]), |value, field| field.copy_from_slice(&value.to_le_bytes()))?;
    image[(base + at[WRITABLE]) as usize..][..8].copy_from_slice(&start::SLOT_ALWAYS_EMPTY.to_le_bytes());

    let mut here = Here::default();
    let mut of_globals = vec![(0usize, 0u64); p.module.globals.len()];
    for &(id, home, offset) in &plan.globals.homes {
        of_globals[id.0 as usize] = (HOMES[home as usize], offset);
    }
    for (i, (id, ..)) in plan.globals.selectors().iter().enumerate() {
        of_globals[id.0 as usize] = (SELECTORS, i as u64 * 8);
    }
    let mut relocations: [Vec<Relocation>; SECTIONS] = Default::default();
    let beginning = here.at(TEXT, 0);
    let mut distance = |here: &mut Here, place: usize, to: (usize, u64), size_log2: u32| {
        let symbol = here.at(to.0, to.1);
        relocations[TEXT].push(Relocation { place: place as u64, symbol: beginning, kind: SUBTRACTOR, size_log2 });
        relocations[TEXT].push(Relocation { place: place as u64, symbol, kind: UNSIGNED, size_log2 });
    };
    let params = start::params_of_library(Arch::A64);
    let block_size = start::THREAD_BLOCK_SIZE;
    for (word, to) in [(1, (ZEROED, 0)), (2, (ZEROED, block_size)), (5, (READONLY, plan.traps_in_readonly)), (6, (READONLY, plan.names_in_readonly)), (7, (IMPORTS, 0))] {
        distance(&mut here, start_size - params + word * 4, to, 2);
        image[(base + at[TEXT]) as usize + start_size - params + word * 4..][..4].fill(0);
    }
    distance(&mut here, start_size - 8, (WRITABLE, 0), 3);
    for f in &text.functions {
        let code = code_of(p, f.function);
        for r in code.relocs.iter().filter(|r| !r.kind.is_shortcut()) {
            let place = f.offset as u64 + r.offset as u64;
            let symbol = match r.target {
                RelocTarget::Sym(Sym::Func(g)) => match externs.get(&g) {
                    Some(e) if r.kind == RelocKind::Branch26 => Symbol::Elsewhere(*e),
                    Some(e) => here.at(STUBS, stubs.binary_search(e).expect("the stubs were counted") as u64 * STUB_SIZE),
                    None if r.kind == RelocKind::Branch26 => continue,
                    None => here.at(TEXT, (addresses.of(Sym::Func(g)) - at[TEXT]).wrapping_add_signed(r.addend)),
                },
                RelocTarget::Sym(Sym::Global(g)) => here.at(of_globals[g.0 as usize].0, of_globals[g.0 as usize].1.wrapping_add_signed(r.addend)),
                RelocTarget::Rodata(o) => here.at(READONLY, (f.rodata as u64 + o as u64).wrapping_add_signed(r.addend)),
                RelocTarget::Code(o) if r.kind != RelocKind::Branch26 => here.at(TEXT, (f.offset as u64 + o as u64).wrapping_add_signed(r.addend)),
                RelocTarget::Code(_) | RelocTarget::TrapOfLibrary => continue,
                RelocTarget::ThreadSlot => here.at(WRITABLE, 0),
            };
            relocations[TEXT].push(Relocation { place, symbol, kind: kinds(r.kind), size_log2: 2 });
            image[(base + at[TEXT] + place) as usize..][..4].copy_from_slice(&code.bytes[r.offset as usize..][..4]);
        }
    }
    for (i, e) in stubs.iter().enumerate() {
        let place = i as u64 * STUB_SIZE;
        let out = &mut image[(base + at[STUBS] + place) as usize..][..STUB_SIZE as usize];
        out.copy_from_slice(&STUB.map(u32::to_le_bytes).concat());
        relocations[STUBS].push(Relocation { place, symbol: Symbol::Elsewhere(*e), kind: PAGE_OF_PLACE, size_log2: 2 });
        relocations[STUBS].push(Relocation { place: place + 4, symbol: Symbol::Elsewhere(*e), kind: LOW_OF_PLACE, size_log2: 2 });
    }
    let unsigned = |place, symbol| Relocation { place, symbol, kind: UNSIGNED, size_log2: 3 };
    relocations[THREAD_VARIABLES].extend([unsigned(0, Symbol::Elsewhere(of_thread_variables)), unsigned(16, here.at(THREAD_MEMORY, 0))]);
    here.at(THREAD_VARIABLES, 0);
    if !starts_of_names.is_empty() {
        image[(base + at[SELECTOR_NAMES]) as usize..][..selector_names.len()].copy_from_slice(&selector_names);
        image[(base + at[ABOUT]) as usize..][..size_of_val(&ABOUT_OBJECTIVE_C)].copy_from_slice(&ABOUT_OBJECTIVE_C.map(u32::to_le_bytes).concat());
        for (i, start) in starts_of_names.iter().enumerate() {
            image[(base + at[SELECTORS]) as usize + i * 8..][..8].copy_from_slice(&(at[SELECTOR_NAMES] + start).to_le_bytes());
            relocations[SELECTORS].push(unsigned(i as u64 * 8, Symbol::Section(SELECTOR_NAMES)));
        }
    }
    relocations[IMPORTS].extend((0..start_imports).map(|i| unsigned(i as u64 * 8, Symbol::Elsewhere(i))));
    for &(id, home, offset) in &plan.globals.homes {
        for &(o, target, _) in &p.module.globals[id].relocs {
            let symbol = match target {
                Sym::Func(f) => externs.get(&f).map_or(Symbol::Section(TEXT), |e| Symbol::Elsewhere(*e)),
                Sym::Global(g) => Symbol::Section(of_globals[g.0 as usize].0),
            };
            relocations[HOMES[home as usize]].push(unsigned(offset + o as u64, symbol));
        }
    }
    for (i, (from, size, how)) in unwind.iter().enumerate() {
        let place = i as u64 * UNWIND_SIZE;
        let out = &mut image[(base + at[UNWIND] + place) as usize..][..16];
        out[..8].copy_from_slice(&(at[TEXT] + *from as u64).to_le_bytes());
        out[8..12].copy_from_slice(&size.to_le_bytes());
        out[12..16].copy_from_slice(&how.to_le_bytes());
        relocations[UNWIND].push(unsigned(place, Symbol::Section(TEXT)));
    }

    let mut names = vec![0u8];
    let mut symbols: Vec<u8> = vec![];
    let mut add = |name: std::fmt::Arguments<'_>, kind: u8, place: Option<(usize, u64)>, description: u16| {
        let at_name = names.len() as u32;
        std::io::Write::write_fmt(&mut names, name).expect("memory takes every text");
        names.push(0);
        let from = symbols.len();
        symbols.resize(from + SYMBOL_SIZE, 0);
        put_symbol(&mut symbols[from..], at_name, kind, place.map_or(0, |p| p.0 as u8 + 1), description, place.map_or(0, |p| at[p.0] + p.1));
    };
    for (i, place) in here.places.iter().enumerate() {
        add(format_args!("l_dream.{i}"), LOCAL, Some(*place), 0);
    }
    let named = if options.symbols { &text.functions[..] } else { &[] };
    for f in named {
        add(format_args!("{}", p.module.decls[f.function].name), LOCAL, Some((TEXT, f.offset as u64)), 0);
    }
    let first_export = here.places.len() + named.len();
    let first_undefined = first_export + exports.len();
    let offsets: FxHashMap<FuncId, u64> = text.functions.iter().map(|f| (f.function, f.offset as u64)).collect();
    exports.iter().for_each(|e| {
        let place = match e.is {
            Sym::Func(f) => (TEXT, offsets[&f]),
            Sym::Global(g) => of_globals[g.0 as usize],
        };
        add(format_args!("_{}", e.name), EXPORTED, Some(place), if e.is_weak { WEAK_DEFINITION } else { 0 });
    });
    elsewhere.names.iter().for_each(|(name, is_weak)| add(format_args!("_{name}"), UNDEFINED, None, if *is_weak { WEAK_REFERENCE } else { 0 }));
    let count = first_undefined + elsewhere.names.len();
    if count >= MOST_SYMBOLS {
        return Err(LinkError::TooLarge);
    }

    let mut header = vec![];
    words(&mut header, &[MAGIC, CPU_ARM64, 0, OBJECT, 4 + options_of_linker.len() as u32, commands_size as u32, 0, 0]);
    words(&mut header, &[LC_SEGMENT_64, (SEGMENT_SIZE + sections.len() * SECTION_SIZE) as u32]);
    name(&mut header, "");
    header.extend([0, end, base, at[ZEROED]].map(u64::to_le_bytes).concat());
    words(&mut header, &[ALL_RIGHTS, ALL_RIGHTS, sections.len() as u32, 0]);
    let mut table = vec![];
    let table_at = image.len().next_multiple_of(8);
    for (i, (segment, section, size, align, flags)) in sections.iter().enumerate() {
        name(&mut header, section);
        name(&mut header, segment);
        header.extend([at[i], *size].map(u64::to_le_bytes).concat());
        let own = &relocations[i];
        let from = table_at + table.len();
        let offset = if i >= ZEROED { 0 } else { (base + at[i]) as u32 };
        words(&mut header, &[offset, align.trailing_zeros(), if own.is_empty() { 0 } else { from as u32 }, own.len() as u32, flags | if own.is_empty() || *flags != INSTRUCTIONS { 0 } else { HAS_RELOCATIONS }, 0, 0, 0]);
        for r in own {
            let symbol = match r.symbol {
                Symbol::Here(n) => n as u32 | IS_SYMBOL,
                Symbol::Elsewhere(n) => (first_undefined + n) as u32 | IS_SYMBOL,
                Symbol::Section(s) => s as u32 + 1,
            };
            let from_place = matches!(r.kind, BRANCH | PAGE | PAGE_OF_PLACE) as u32;
            words(&mut table, &[r.place as u32, symbol | from_place << 24 | r.size_log2 << 25 | r.kind << 28]);
        }
    }
    let symbols_at = (table_at + table.len()).next_multiple_of(8);
    let system = system_of(p.target.os);
    let sdk = p.needs.systems.sdk(system);
    words(&mut header, &[LC_BUILD_VERSION, 24, platform(p.target.os), p.needs.systems.oldest(system).min(sdk).word(), sdk.word(), 0]);
    words(&mut header, &[LC_SYMTAB, 24, symbols_at as u32, count as u32, (symbols_at + symbols.len()) as u32, names.len().next_multiple_of(8) as u32]);
    words(&mut header, &[LC_DYSYMTAB, 80, 0, first_export as u32, first_export as u32, exports.len() as u32, first_undefined as u32, elsewhere.names.len() as u32]);
    words(&mut header, &[0; 12]);
    options_of_linker.iter().for_each(|o| header.extend(o));
    assert_eq!(header.len(), HEADER_SIZE + commands_size);
    image[..header.len()].copy_from_slice(&header);
    image.resize(table_at, 0);
    image.extend(table);
    image.resize(symbols_at, 0);
    image.extend(symbols);
    image.extend(names);
    image.resize(image.len().next_multiple_of(8), 0);
    Ok(image)
}
