use crate::pages::{Piece, arranged};
use crate::pieces::{Pieces, Shape, code_of};
use crate::start::{self, SIGNAL_STACK_SIZE};
use crate::{LinkError, Options, Program, STACK_NEED_PREFIX, archive, bare, debug, elf, endings, macho, pe, relax, stack_needs};
use dream_base::par::par_for;
use dream_base::{BitSet, FxHashMap, SourceMap};
use dream_ir::{FuncId, Global, GlobalId, Sym};
use dream_obj::{Arch, EXTERN_PREFIX, Form, Os, OwnPlace, Reloc, RelocTarget, SELECTOR_PREFIX, THREAD_SIZES, THREAD_START};
use std::ops::Range;
use std::sync::atomic::{AtomicU32, Ordering};

pub const ADDRESS_LIMIT: u64 = 1 << 31;
const CHUNK_BYTES: usize = 96 << 10;
const NOWHERE: u32 = u32::MAX;
const NEAR_FUNCTIONS: usize = 8;
const GAP_FILL: [u8; 4] = [0xcc, 0, 0, 0];
const INSTRUCTION_ALIGNMENT: [u64; 4] = [1, 4, 1, 2];
const LARGEST_ALIGNMENT_LOG2: u8 = 12;
pub const START_NAME: &str = "_start";

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Home {
    Readonly,
    Rebased,
    Writable,
    Zeroed,
}

#[derive(Clone)]
pub(crate) struct Reachable {
    pub functions: Vec<FuncId>,
    pub globals: Vec<GlobalId>,
    pub externs: Vec<FuncId>,
}

pub(crate) fn reachable(p: &Program<'_>, pieces: &Pieces) -> Result<Reachable, LinkError> {
    let m = p.module;
    let entry = m.entry.filter(|_| p.target.form != Form::Library);
    let functions = m.decls.len() as u32;
    let number = |s: Sym| match s {
        Sym::Func(f) => f.0,
        Sym::Global(g) => functions + g.0,
    };
    let mut seen = BitSet::new(m.decls.len() + m.globals.len());
    let mut out = Reachable { functions: Vec::with_capacity(m.decls.len()), globals: Vec::with_capacity(m.globals.len()), externs: vec![] };
    let mut cold = vec![];
    let mut work: Vec<(u32, u32)> = vec![];
    let name = |node: u32| if node < functions { m.decls[FuncId(node)].name.clone() } else { m.globals[GlobalId(node - functions)].name.clone() };
    let exported = m.decls.iter_enumerated().filter(|(f, d)| d.attrs.export && pieces.has_code(*f)).map(|(f, _)| f);
    let mut exported = exported.peekable();
    if entry.is_none() && (p.target.form != Form::Library || exported.peek().is_none()) {
        return Err(LinkError::NoEntry);
    }
    let is_shown = |g: &Global| OwnPlace::read(&g.name).is_some_and(|own| own.is_shown());
    let shown = m.globals.iter_enumerated().filter(|g| is_shown(g.1)).map(|(g, _)| functions + g.0);
    for root in entry.into_iter().chain(exported).map(|f| f.0).chain(shown) {
        if !seen.insert(root as usize) {
            continue;
        }
        let mut found = Some(root);
        loop {
            if let Some(node) = found {
                let f = FuncId(node);
                if node >= functions {
                    out.globals.push(GlobalId(node - functions));
                } else if p.target.has_libc() && m.decls[f].name.starts_with(EXTERN_PREFIX) {
                    out.externs.push(f);
                } else if !pieces.has_code(f) {
                    return Err(LinkError::MissingCode { function: name(node), used_by: name(work.last().map_or(node, |w| w.0)) });
                } else if pieces.shape(f).cold {
                    cold.push(f);
                } else {
                    out.functions.push(f);
                }
                work.push((node, 0));
            }
            let Some((node, next)) = work.last_mut() else { break };
            let start = *next as usize;
            let mut take = |s: Sym| {
                *next += 1;
                let target = number(s);
                seen.insert(target as usize).then_some(target)
            };
            found = if *node < functions {
                pieces.targets(FuncId(*node))[start..].iter().find_map(|t| take(*t))
            } else {
                m.globals[GlobalId(*node - functions)].relocs[start..].iter().find_map(|r| take(r.1))
            };
            if found.is_none() {
                work.pop();
            }
        }
    }
    out.functions.extend(cold);
    Ok(out)
}

pub struct Placed {
    pub function: FuncId,
    pub offset: u32,
    pub rodata: u32,
    pub owns_rodata: bool,
    pub name: u32,
}

pub struct Text {
    pub functions: Vec<Placed>,
    chunks: Vec<Range<usize>>,
    sizes: Vec<Sizes>,
    pub size: u64,
    pub rodata_size: u64,
    pub names_size: u32,
}

fn place_functions(p: &Program<'_>, pieces: &Pieces, options: &Options, order: &[FuncId]) -> Text {
    let mut t = Text { functions: Vec::with_capacity(order.len()), chunks: vec![], sizes: vec![], size: start::size(p.target, options) as u64, rodata_size: 0, names_size: START_NAME.len() as u32 + 2 };
    let mut pools: FxHashMap<(&[u8], u32), u32> = FxHashMap::default();
    for &function in order {
        let shape = pieces.shape(function);
        let offset = t.size.next_multiple_of(alignment_of(p, shape));
        t.size = offset + shape.code as u64;
        let mut owns_rodata = false;
        let rodata = if shape.rodata == 0 {
            0
        } else {
            let fresh = t.rodata_size.next_multiple_of(shape.rodata_align as u64) as u32;
            let at = if shape.alone { fresh } else { *pools.entry((&code_of(p, function).rodata[..], shape.rodata_align)).or_insert(fresh) };
            if at == fresh {
                owns_rodata = true;
                t.rodata_size = fresh as u64 + shape.rodata as u64;
            }
            at
        };
        t.functions.push(Placed { function, offset: offset as u32, rodata, owns_rodata, name: t.names_size });
        t.names_size += shape.name + 1;
    }
    t.divide(p, pieces);
    t
}

fn alignment_of(p: &Program<'_>, shape: Shape) -> u64 {
    match shape.align_log2 {
        0 if shape.cold => INSTRUCTION_ALIGNMENT[p.target.arch as usize],
        0 => 16,
        a => 1u64 << a,
    }
}

impl Text {
    fn divide(&mut self, p: &Program<'_>, pieces: &Pieces) {
        let mut chunk_start = 0;
        let mut chunk_bytes = 0;
        let mut sizes = Sizes::default();
        self.chunks.clear();
        self.sizes.clear();
        self.sizes.push(sizes);
        for (i, f) in self.functions.iter().enumerate() {
            let shape = pieces.shape(f.function);
            sizes = sizes.after(Sizes { traps: if p.has_reports() { shape.traps as usize } else { 0 }, lines: shape.lines as usize, frames: shape.frame as usize });
            chunk_bytes += shape.code as usize + shape.rodata as usize;
            if chunk_bytes >= CHUNK_BYTES || i + 1 == self.functions.len() {
                self.chunks.push(chunk_start..i + 1);
                self.sizes.push(sizes);
                chunk_start = i + 1;
                chunk_bytes = 0;
            }
        }
    }

    pub fn keep_in_pages(&mut self, p: &Program<'_>, pieces: &Pieces, options: &Options, address: u64) {
        if p.target.arch != Arch::X64 || !options.keeps_in_pages {
            return;
        }
        let shapes: Vec<Piece> = self.functions.iter().map(|f| pieces.shape(f.function)).map(|s| Piece { size: s.code as u64, align: alignment_of(p, s) }).collect();
        let mut place = vec![usize::MAX; p.module.decls.len()];
        self.functions.iter().enumerate().for_each(|(i, f)| place[f.function.0 as usize] = i);
        let called = |t: &Sym| if let Sym::Func(f) = t { place[f.0 as usize] } else { usize::MAX };
        let first_near = |i: usize| {
            let near = i.saturating_sub(NEAR_FUNCTIONS)..i;
            pieces.targets(self.functions[i].function).iter().map(called).filter(|to| near.contains(to)).min()
        };
        let begin = address + start::size(p.target, options) as u64;
        let places = arranged(&shapes, begin, first_near);
        let mut old: Vec<Option<Placed>> = std::mem::take(&mut self.functions).into_iter().map(Some).collect();
        self.functions = places.iter().map(|&(i, at)| Placed { offset: (at - address) as u32, ..old[i].take().expect("each function has one place") }).collect();
        self.size = places.last().map_or(self.size, |&(i, at)| at - address + shapes[i].size);
        self.divide(p, pieces);
    }
}

fn file_names(sources: &SourceMap, files: &[u32]) -> Vec<u8> {
    const LONGEST: usize = 4096;
    let mut out = vec![];
    for file in files {
        let path = sources.path_in_program(sources.numbered(*file));
        out.extend(&path.as_bytes()[..path.floor_char_boundary(LONGEST)]);
        out.push(0);
    }
    out
}

pub struct Globals {
    pub homes: Vec<(GlobalId, Home, u64)>,
    pub sizes: [u64; 4],
    pub selectors: usize,
    pub threads: ThreadArea,
}
impl Globals {
    pub fn selectors(&self) -> &[(GlobalId, Home, u64)] {
        &self.homes[..self.selectors]
    }
    pub fn names_of_selectors(&self, p: &Program<'_>) -> (Vec<u8>, Vec<u64>) {
        let mut texts = vec![];
        let starts = self.selectors().iter().map(|&(id, ..)| {
            let start = texts.len() as u64;
            texts.extend(p.module.globals[id].name[SELECTOR_PREFIX.len()..].bytes().chain([0]));
            start
        });
        let starts = starts.collect();
        (texts, starts)
    }
    pub fn size(&self, home: Home) -> u64 {
        self.sizes[home as usize]
    }
    fn place_threads(&mut self, p: &Program<'_>, threads: &[GlobalId]) -> Result<(), LinkError> {
        let global = |id: &GlobalId| &p.module.globals[*id];
        let has_values = threads.iter().any(|id| !global(id).data.is_empty());
        let home = if has_values { Home::Writable } else { Home::Zeroed };
        let align = threads.iter().map(|id| 1 << global(id).align_log2).max().unwrap_or(1).max(THREAD_ALIGN);
        let start = self.sizes[home as usize].next_multiple_of(align);
        let mut size = 0u64;
        for id in threads {
            let d = global(id);
            let at = if d.name == THREAD_START { 0 } else { size.next_multiple_of(1 << d.align_log2) };
            self.homes.push((*id, home, start + at));
            size = (d.data.len() as u64 + d.zeroed).checked_add(at).filter(|s| *s < ADDRESS_LIMIT).ok_or(LinkError::TooLarge)?.max(size);
        }
        if !threads.is_empty() {
            size = size.next_multiple_of(align);
            self.threads = ThreadArea { start, size, has_values };
            self.sizes[home as usize] = start + if has_values { 2 * size } else { size };
        }
        Ok(())
    }
}

const THREAD_ALIGN: u64 = 64;

#[derive(Clone, Copy, Default)]
pub struct ThreadArea {
    pub start: u64,
    pub size: u64,
    pub has_values: bool,
}

pub fn largest_alignment(p: &Program<'_>, live: &Reachable) -> u64 {
    1 << live.globals.iter().map(|g| p.module.globals[*g].align_log2).max().unwrap_or(0)
}

pub fn text_alignment(live: &Reachable, pieces: &Pieces) -> u32 {
    live.functions.iter().map(|f| pieces.shape(*f).align_log2).max().unwrap_or(0).clamp(4, 12) as u32
}

fn place_globals(p: &Program<'_>, order: &[GlobalId], readonly_start: u64, readonly_home: impl Fn(&Global) -> Home) -> Result<Globals, LinkError> {
    let mut sizes = [0; 4];
    sizes[Home::Readonly as usize] = readonly_start;
    sizes[Home::Writable as usize] = start::slot_in_data(p.target);
    sizes[Home::Zeroed as usize] = start::THREAD_BLOCK_SIZE + if p.target.is_bare() { start::THREAD_BLOCK_SIZE } else { SIGNAL_STACK_SIZE };
    let is_selector = |id: &GlobalId| p.module.globals[*id].name.starts_with(SELECTOR_PREFIX);
    let selectors: Vec<GlobalId> = if start::slot_in_data(p.target) > 0 { order.iter().copied().filter(is_selector).collect() } else { vec![] };
    let mut g = Globals { homes: Vec::with_capacity(order.len()), sizes, selectors: selectors.len(), threads: ThreadArea::default() };
    let others = order.iter().copied().filter(|id| selectors.is_empty() || !is_selector(id));
    let of_threads = |id: &GlobalId| OwnPlace::read(&p.module.globals[*id].name).is_some_and(|own| own.of_thread);
    let is_start = |id: &GlobalId| p.module.globals[*id].name == THREAD_START;
    let (threads, others): (Vec<GlobalId>, Vec<GlobalId>) = others.partition(|id| of_threads(id) || is_start(id));
    for id in selectors.iter().copied().chain(others) {
        let d = &p.module.globals[id];
        if d.align_log2 > LARGEST_ALIGNMENT_LOG2 {
            return Err(LinkError::TooLarge);
        }
        let untouched = d.data.is_empty() && d.relocs.is_empty() && !d.name.starts_with(STACK_NEED_PREFIX);
        let home = match d.writable {
            _ if untouched && d.zeroed > 0 => Home::Zeroed,
            true => Home::Writable,
            false => readonly_home(d),
        };
        let size = &mut g.sizes[home as usize];
        let align = 1 << if d.relocs.is_empty() { d.align_log2 } else { d.align_log2.max(3) };
        let at = size.next_multiple_of(align);
        *size = at.checked_add(d.data.len() as u64).and_then(|s| s.checked_add(d.zeroed)).filter(|s| *s < ADDRESS_LIMIT).ok_or(LinkError::TooLarge)?;
        g.homes.push((id, home, at));
    }
    g.place_threads(p, &threads)?;
    Ok(g)
}

pub struct Buffer {
    start: *mut u8,
    len: usize,
}
unsafe impl Sync for Buffer {}
impl Buffer {
    #[allow(clippy::mut_from_ref)]
    pub unsafe fn slice(&self, at: usize, len: usize) -> &mut [u8] {
        assert!(at + len <= self.len);
        unsafe { std::slice::from_raw_parts_mut(self.start.add(at), len) }
    }
}

pub struct Addresses {
    base: u64,
    pub text: u64,
    pub thread_slot: Option<u64>,
    trap: u64,
    functions: Vec<u32>,
    globals: Vec<u32>,
}
impl Addresses {
    pub fn new(p: &Program<'_>, base: u64, plan: &Plan<'_>, text: u64, homes: [u64; 4]) -> Addresses {
        let mut a = Addresses { base, text, thread_slot: None, trap: text + start::place_of_traps(p.target), functions: vec![NOWHERE; p.module.decls.len()], globals: vec![NOWHERE; p.module.globals.len()] };
        for f in &plan.text.functions {
            a.functions[f.function.0 as usize] = (text - base) as u32 + f.offset;
        }
        for &(id, home, at) in &plan.globals.homes {
            a.globals[id.0 as usize] = (homes[home as usize] - base + at) as u32;
        }
        a
    }
    pub fn place(&mut self, f: FuncId, address: u64) {
        self.functions[f.0 as usize] = (address - self.base) as u32;
    }
    pub fn of(&self, s: Sym) -> u64 {
        self.base + match s {
            Sym::Func(f) => self.functions[f.0 as usize],
            Sym::Global(g) => self.globals[g.0 as usize],
        } as u64
    }
}

fn relocate(bytes: &mut [u8], address: u64, relocs: &[Reloc], code: u64, rodata: u64, addresses: &Addresses) -> bool {
    let mut fits = true;
    for r in relocs {
        let target = match r.target {
            RelocTarget::Sym(s) => addresses.of(s),
            RelocTarget::Rodata(o) => rodata + o as u64,
            RelocTarget::Code(o) => code + o as u64,
            RelocTarget::ThreadSlot => addresses.thread_slot.expect("only programs that C can call into remember the block of a thread"),
            RelocTarget::TrapOfLibrary => addresses.trap,
        };
        let value = target as i64 + r.addend;
        let at = r.offset as usize;
        fits &= r.kind.apply(&mut bytes[at..], address + at as u64, value);
    }
    fits
}

#[derive(Clone, Copy, Default)]
pub struct Sizes {
    pub traps: usize,
    pub lines: usize,
    pub frames: usize,
}
impl Sizes {
    fn after(self, o: Sizes) -> Sizes {
        Sizes { traps: self.traps + o.traps, lines: self.lines + o.lines, frames: self.frames + o.frames }
    }
}

pub fn link(p: &Program<'_>, options: Options) -> Result<Vec<u8>, LinkError> {
    link_pieces(p, &Pieces::new(p, options.debug_info), options)
}

pub fn link_pieces(p: &Program<'_>, pieces: &Pieces, options: Options) -> Result<Vec<u8>, LinkError> {
    assert_eq!(p.code.len(), p.module.decls.len());
    assert!(pieces.has_debug_info() || !options.debug_info);
    if options.relax && p.target.arch == Arch::Rv64 {
        return relax::link(p, pieces, options);
    }
    if options.relax && matches!(p.target.arch, Arch::X64 | Arch::A64) && let Some(cut) = endings::shared(p, pieces)? {
        let program = Program { cut: &cut, ..*p };
        return link_pieces(&program, &pieces.with_cuts(&program), Options { relax: false, ..options });
    }
    match p.target.os {
        Os::Linux | Os::Android | Os::FreeBsd => elf::link(p, pieces, options),
        Os::MacOs | Os::Ios | Os::IosSimulator => macho::link(p, pieces, options),
        Os::Windows => pe::link(p, pieces, options),
        Os::None => bare::link(p, pieces, options),
        Os::Web | Os::Wasi => unreachable!("a WebAssembly module is not written by this part of the compiler"),
    }
}

pub fn link_archive(p: &Program<'_>, pieces: &Pieces, options: Options) -> Result<Vec<u8>, LinkError> {
    link_for_host(p, pieces, options, false)
}

pub fn link_object(p: &Program<'_>, pieces: &Pieces, options: Options) -> Result<Vec<u8>, LinkError> {
    link_for_host(p, pieces, options, true)
}

fn link_for_host(p: &Program<'_>, pieces: &Pieces, options: Options, is_alone: bool) -> Result<Vec<u8>, LinkError> {
    if options.relax && matches!(p.target.arch, Arch::X64 | Arch::A64) && let Some(cut) = endings::shared(p, pieces)? {
        let program = Program { cut: &cut, ..*p };
        return archive::link(&program, &pieces.with_cuts(&program), options, is_alone);
    }
    archive::link(p, pieces, options, is_alone)
}

pub(crate) fn addresses_in_text(p: &Program<'_>, pieces: &Pieces, options: &Options) -> Result<Vec<Option<u32>>, LinkError> {
    let live = pieces.live.as_ref().map_err(LinkError::clone)?;
    if live.functions.iter().map(|f| pieces.shape(*f).code as u64 + (16 << pieces.shape(*f).align_log2)).sum::<u64>() >= ADDRESS_LIMIT {
        return Err(LinkError::TooLarge);
    }
    let mut places = vec![None; p.code.len()];
    place_functions(p, pieces, options, &live.functions).functions.iter().for_each(|f| places[f.function.0 as usize] = Some(f.offset));
    Ok(places)
}

pub struct Plan<'a> {
    pub entry: Option<FuncId>,
    pub live: &'a Reachable,
    pub text: Text,
    pub sizes: Sizes,
    pub file_names: Vec<u8>,
    pub globals: Globals,
    pub traps_in_readonly: u64,
    pub names_in_readonly: u64,
    pub readonly_size: u64,
}

pub fn no_sections(p: &Program<'_>, plan: &Plan<'_>) -> Result<(), LinkError> {
    let named = plan.globals.homes.iter().filter_map(|g| OwnPlace::read(&p.module.globals[g.0].name)).find(|own| !own.section.is_empty() && !(own.is_called() && p.target.os.has_elf_programs()));
    named.map_or(Ok(()), |own| Err(if own.is_called() { LinkError::NotCalled } else { LinkError::NoSections { section: own.section.into() } }))
}

pub fn plan<'a>(p: &Program<'_>, pieces: &'a Pieces, options: &Options, readonly_home: impl Fn(&Global) -> Home) -> Result<Plan<'a>, LinkError> {
    let entry = p.module.entry;
    let live = pieces.live.as_ref().map_err(LinkError::clone)?;
    let at_most = |f: &FuncId| {
        let s = pieces.shape(*f);
        s.code as u64 + s.rodata as u64 + (16 << s.align_log2) + s.rodata_align as u64
    };
    if live.functions.iter().map(at_most).sum::<u64>() >= ADDRESS_LIMIT {
        return Err(LinkError::TooLarge);
    }
    let text = place_functions(p, pieces, options, &live.functions);
    let sizes = *text.sizes.last().expect("sizes start at nothing");
    let file_names = file_names(p.sources, if p.has_reports() { pieces.files_of_traps() } else { &[] });
    let globals = place_globals(p, &live.globals, text.rodata_size, readonly_home)?;
    let traps_in_readonly = globals.size(Home::Readonly);
    let names_in_readonly = traps_in_readonly + sizes.traps as u64 + END_OF_TRAPS.len() as u64;
    let readonly_size = names_in_readonly + file_names.len() as u64;
    Ok(Plan { entry, live, text, sizes, file_names, globals, traps_in_readonly, names_in_readonly, readonly_size })
}

const END_OF_TRAPS: [u8; 4] = [0xff; 4];

#[derive(Clone, Copy)]
pub struct Position {
    pub offset: u64,
    pub address: u64,
}

pub struct Places<'a> {
    pub text: Position,
    pub readonly: Position,
    pub lines: Option<usize>,
    pub frames: Option<usize>,
    pub symbol: Option<&'a (dyn Fn(usize, &Placed, u64, &Buffer) + Sync)>,
}

pub fn fill(p: &Program<'_>, pieces: &Pieces, plan: &Plan<'_>, places: &Places<'_>, addresses: &Addresses, image: &mut [u8]) -> Result<(), LinkError> {
    let Places { text: at_text, readonly, lines, frames, symbol } = *places;
    let text = &plan.text;
    let traps_offset = (readonly.offset + plan.traps_in_readonly) as usize;
    image[traps_offset + plan.sizes.traps..][..4].copy_from_slice(&END_OF_TRAPS);
    image[(readonly.offset + plan.names_in_readonly) as usize..][..plan.file_names.len()].copy_from_slice(&plan.file_names);
    let gap_fill = GAP_FILL[p.target.arch as usize];
    let misfit = AtomicU32::new(NOWHERE);
    let buffer = Buffer { start: image.as_mut_ptr(), len: image.len() };
    par_for(text.chunks.len(), 1, |c| {
        let mut at = Sizes { traps: traps_offset, lines: lines.unwrap_or(0), frames: frames.unwrap_or(0) }.after(text.sizes[c]);
        let mut start = vec![];
        let put = |at: &mut usize, start: &[u8], rest: &[u8]| {
            let (a, b) = unsafe { buffer.slice(*at, start.len() + rest.len()) }.split_at_mut(start.len());
            a.copy_from_slice(start);
            b.copy_from_slice(rest);
            *at += start.len() + rest.len();
        };
        for i in text.chunks[c].clone() {
            let f = &text.functions[i];
            let code = code_of(p, f.function);
            let end = text.functions.get(i + 1).map_or(text.size, |n| n.offset as u64) as usize;
            let bytes = unsafe { buffer.slice(at_text.offset as usize + f.offset as usize, end - f.offset as usize) };
            let (body, gap) = bytes.split_at_mut(code.bytes.len());
            body.copy_from_slice(&code.bytes);
            gap.fill(gap_fill);
            let address = at_text.address + f.offset as u64;
            let rodata = readonly.address + f.rodata as u64;
            let mut fits = relocate(body, address, &code.relocs, address, rodata, addresses);
            if f.owns_rodata {
                let pool = unsafe { buffer.slice(readonly.offset as usize + f.rodata as usize, code.rodata.len()) };
                pool.copy_from_slice(&code.rodata);
                fits &= relocate(pool, rodata, &code.rodata_relocs, address, rodata, addresses);
            }
            let traps = pieces.traps(f.function, f.offset, &mut start);
            if p.has_reports() {
                put(&mut at.traps, &start, traps);
            }
            if lines.is_some() {
                let lines = pieces.lines(f.function, address, &mut start);
                put(&mut at.lines, &start, lines);
            }
            if frames.is_some() {
                let frame = pieces.frame(f.function, address, &mut start);
                put(&mut at.frames, &start, frame);
            }
            if !fits {
                misfit.fetch_min(f.function.0, Ordering::Relaxed);
            }
            if let Some(symbol) = symbol {
                symbol(i, f, address, &buffer);
            }
        }
    });
    if misfit.load(Ordering::Relaxed) != NOWHERE {
        return Err(LinkError::RelocationOutOfRange { function: p.module.decls[FuncId(misfit.into_inner())].name.clone() });
    }
    Ok(())
}

pub fn fill_globals(p: &Program<'_>, plan: &Plan<'_>, addresses: &Addresses, image: &mut [u8], offsets: [u64; 4], mut pointer: impl FnMut(u64, &mut [u8])) -> Result<(), LinkError> {
    let mut needs: Option<(Vec<Option<u32>>, FxHashMap<&str, FuncId>)> = None;
    for &(id, home, at) in plan.globals.homes.iter().filter(|g| g.1 != Home::Zeroed) {
        let g = &p.module.globals[id];
        let bytes = &mut image[(offsets[home as usize] + at) as usize..][..g.data.len() + g.zeroed as usize];
        bytes[..g.data.len()].copy_from_slice(&g.data);
        for &(offset, target, addend) in &g.relocs {
            let value = addresses.of(target).wrapping_add_signed(addend);
            pointer(value, &mut bytes[offset as usize..][..8]);
        }
        if let Some(function) = g.name.strip_prefix(STACK_NEED_PREFIX) {
            let (needs, by_name) = needs.get_or_insert_with(|| (stack_needs(p), p.module.decls.iter_enumerated().map(|(i, d)| (d.name.as_str(), i)).collect()));
            let target = by_name.get(function).ok_or_else(|| LinkError::UnknownStackNeedTarget { function: function.into() })?;
            let need = needs[p.module.home(*target).0 as usize].unwrap_or(0) as u64;
            bytes[..8].copy_from_slice(&need.to_le_bytes());
        }
        let threads = plan.globals.threads;
        if g.name == THREAD_SIZES {
            bytes[..16].copy_from_slice(&[threads.size, threads.has_values as u64].map(u64::to_le_bytes).concat());
        }
        if threads.has_values && home == Home::Writable && (threads.start..threads.start + threads.size).contains(&at) && !g.data.is_empty() {
            let copy = offsets[home as usize] + at + threads.size;
            image[copy as usize..][..g.data.len()].copy_from_slice(&g.data);
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub enum DebugSection {
    Line,
    Frame,
    Abbrev,
    Info,
}

pub fn blobs_of_debug_info(p: &Program<'_>, pieces: &Pieces, plan: &Plan<'_>, text_address: u64) -> [(DebugSection, Vec<u8>, usize); 4] {
    let (abbreviations, info) = debug::compile_unit(p.sources, text_address, plan.text.size);
    let start_code = plan.text.functions.first().map_or(plan.text.size, |f| f.offset as u64);
    let frames = [debug::common_frame_entry(p.target.arch), debug::outermost_frame_entry(p.target.arch, text_address, start_code)].concat();
    [
        (DebugSection::Line, debug::line_header(p.sources, pieces.files_of_lines(), plan.sizes.lines), plan.sizes.lines),
        (DebugSection::Frame, frames, plan.sizes.frames),
        (DebugSection::Abbrev, abbreviations, 0),
        (DebugSection::Info, info, 0),
    ]
}
