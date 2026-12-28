use crate::debug;
use crate::image::{Reachable, reachable};
use crate::lines::{Cursor, FileCursor, LineIndex, Position};
use crate::{LinkError, Program};
use dream_base::alloc::with_room;
use dream_base::BitSet;
use dream_base::par::{par_convert, par_map};
use dream_base::Span;
use dream_ir::{FuncDecl, FuncId, GlobalId, Module, Sym};
use dream_obj::{Arch, Code, RelocTarget};
use std::sync::Arc;

const PER_STORE: usize = 64;
const SET_FILE: u32 = 15;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edit {
    pub start: u32,
    pub end: u32,
    pub end_of_file: u32,
    pub lines: i32,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Shape {
    pub code: u32,
    pub rodata: u32,
    pub rodata_align: u32,
    pub traps: u32,
    pub lines: u32,
    pub frame: u32,
    pub name: u32,
    pub unwind: u32,
    pub align_log2: u8,
    pub cold: bool,
    pub alone: bool,
}

#[derive(Clone)]
pub struct Pieces {
    of: Vec<Option<Piece>>,
    shapes: Vec<Shape>,
    extents: Vec<Extent>,
    moved: Vec<i32>,
    stores: Vec<Arc<Store>>,
    with_debug_info: bool,
    numbers: Option<Numbers>,
    given: Given,
    named_by_globals: Vec<(GlobalId, Sym)>,
    pub(crate) live: Result<Reachable, LinkError>,
}

#[derive(Clone)]
struct Numbers {
    of_file: Vec<u32>,
    stores: u32,
}

#[derive(Clone, Default, PartialEq)]
struct Given {
    traps: Numbering,
    lines: Numbering,
}

#[derive(Clone, Default, PartialEq)]
struct Numbering {
    files: Vec<u32>,
    of_file: Vec<u32>,
}
impl Numbering {
    fn new(used: &BitSet) -> Numbering {
        let files: Vec<u32> = used.iter().map(|file| file as u32).collect();
        let mut of_file = vec![0; files.last().map_or(0, |last| *last as usize + 1)];
        for (number, file) in files.iter().enumerate() {
            of_file[*file as usize] = number as u32;
        }
        Numbering { files, of_file }
    }
}

#[derive(Clone, Copy)]
struct Names<'a> {
    of_file: Option<&'a [u32]>,
    given: &'a Given,
}
impl Names<'_> {
    fn of(self, given: &Numbering, file: u32) -> u32 {
        let file = self.of_file.and_then(|of| of.get(file as usize)).copied().unwrap_or(file);
        given.of_file.get(file as usize).copied().unwrap_or(0)
    }
    fn trap(self, file: u32) -> u32 {
        self.of(&self.given.traps, file)
    }
    fn line(self, file: u32) -> u32 {
        self.of(&self.given.lines, file)
    }
}

#[derive(Clone, Default)]
struct Store {
    bytes: Vec<u8>,
    targets: Vec<Sym>,
    files: Vec<u32>,
    line_files: Vec<u32>,
    areas: Vec<Area>,
    bare: Vec<(u32, u32)>,
}

#[derive(Clone, Copy)]
struct Area {
    file: u32,
    start: u32,
    end: u32,
}

#[derive(Clone, Copy, Default)]
struct Extent {
    start: u32,
    end: u32,
}
impl Extent {
    fn of(areas: &[Area]) -> Extent {
        let end = areas.iter().map(|a| a.end).max().unwrap_or_default();
        Extent { start: areas.iter().map(|a| a.start).min().unwrap_or_default(), end }
    }
    fn is_left_alone(self, edits: &[Edit]) -> bool {
        let before = edits[..edits.partition_point(|e| e.start < self.end)].last();
        before.is_none_or(|e| self.start > e.end_of_file || e.lines == 0 && self.start >= e.end)
    }
}

#[derive(Clone, Copy, Default)]
struct Part {
    start: u32,
    len: u32,
}
impl Part {
    fn of<T>(self, all: &[T]) -> &[T] {
        &all[self.start as usize..][..self.len as usize]
    }
    fn since<T>(start: usize, all: &[T]) -> Part {
        Part { start: start as u32, len: (all.len() - start) as u32 }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct First {
    pub offset: u32,
    pub reason: u32,
    pub at: Position,
}

#[derive(Clone, Copy)]
struct Piece {
    store: u32,
    targets: Part,
    files: Part,
    line_files: Part,
    areas: Part,
    first_trap: Option<First>,
    traps: Part,
    first_line: Option<First>,
    lines: Part,
    frame: Part,
    bare: Part,
}

fn put_varint(out: &mut Vec<u8>, mut v: u32) {
    while v >= 0x80 {
        out.push(v as u8 | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}
fn put_trap(out: &mut Vec<u8>, trap: &First, file: &mut u32, line: i32) {
    if trap.at.file != *file {
        *file = trap.at.file;
        put_varint(out, *file << 4 | SET_FILE);
    }
    put_varint(out, trap.offset << 4 | trap.reason);
    let delta = trap.at.line as i32 - line;
    put_varint(out, (delta << 1 ^ delta >> 31) as u32);
    put_varint(out, trap.at.column);
}

struct Writer<'s, 'c, 'i, 'a> {
    store: &'s mut Store,
    areas: usize,
    names: Names<'c>,
    cursor: &'c mut Cursor<'i, 'a>,
}
impl Writer<'_, '_, '_, '_> {
    fn note(&mut self, file: u32) {
        let at = self.cursor.last();
        match self.store.areas[self.areas..].iter_mut().find(|a| a.file == file) {
            Some(a) => (a.start, a.end) = (a.start.min(at), a.end.max(at + 1)),
            None => self.store.areas.push(Area { file, start: at, end: at + 1 }),
        }
    }
    fn traps(&mut self, code: &Code) -> Option<First> {
        let (mut at, mut line, mut file) = (0, 0i32, 0);
        let mut first = None;
        for (i, &(offset, reason, span)) in code.traps.iter().enumerate() {
            let place = self.cursor.position(span);
            if let Some(place) = place {
                self.note(place.file);
            }
            let number = place.map_or(file, |place| self.names.trap(place.file));
            let place = place.unwrap_or(Position { file, line: line as u32, column: 0 });
            let trap = First { offset: offset - at, reason: reason as u32 + 1, at: place };
            if i == 0 && self.store.areas.len() > self.areas {
                first = Some(trap);
                file = number;
            } else {
                put_trap(&mut self.store.bytes, &First { at: Position { file: number, ..place }, ..trap }, &mut file, line);
            }
            at = offset;
            line = place.line as i32;
        }
        if !code.traps.is_empty() {
            self.store.bytes.push(0);
        }
        first
    }
    fn lines(&mut self, code: &Code) -> Option<First> {
        let mut first = None;
        let mut program = debug::LineProgram::default();
        let size = code.bytes.len() as u32;
        for (i, &(offset, span)) in code.lines.iter().enumerate() {
            let next = code.lines[i + 1..].iter().find(|l| !l.1.is_none()).map_or(size, |l| l.0);
            let Some(at) = self.cursor.position(span).filter(|_| offset < next) else { continue };
            self.note(at.file);
            let written = Position { file: self.names.line(at.file), ..at };
            match first {
                None => {
                    first = Some(First { offset, reason: 0, at });
                    program.start_after(offset, written);
                }
                Some(_) => program.put(&mut self.store.bytes, offset, written),
            }
        }
        if !code.lines.is_empty() {
            program.end(&mut self.store.bytes, code.bytes.len() as u32);
        }
        first
    }
}

fn note_files(spans: impl Iterator<Item = Span>, cursor: &mut FileCursor<'_>, files: &mut Vec<u32>) -> Part {
    let start = files.len();
    for file in spans.filter_map(|span| cursor.file(span)) {
        if !files[start..].contains(&file) {
            files.push(file);
        }
    }
    Part::since(start, files)
}

impl Store {
    fn outline(&mut self, store: usize, decl: &FuncDecl, code: &Code, cursor: &mut FileCursor<'_>, with_debug_info: bool) -> (Piece, Shape) {
        let (targets, bare) = (self.targets.len(), self.bare.len());
        self.targets.extend(targets_of(code));
        if code.unwind != 0 {
            self.bare.extend(&code.unframed);
        }
        let files = note_files(code.traps.iter().map(|t| t.2), cursor, &mut self.files);
        let line_files = note_files(code.lines.iter().filter(|_| with_debug_info).map(|l| l.1), cursor, &mut self.line_files);
        let piece = Piece {
            store: store as u32,
            targets: Part::since(targets, &self.targets),
            files,
            line_files,
            areas: Part::default(),
            first_trap: None,
            traps: Part::default(),
            first_line: None,
            lines: Part::default(),
            frame: Part::default(),
            bare: Part::since(bare, &self.bare),
        };
        let shape = Shape {
            code: size(code.bytes.len()),
            rodata: size(code.rodata.len()),
            rodata_align: code.rodata_align.max(1),
            name: size(decl.name.len()),
            unwind: code.unwind,
            align_log2: code.align_log2,
            cold: decl.attrs.cold,
            alone: !code.rodata_relocs.is_empty(),
            ..Shape::default()
        };
        (piece, shape)
    }
    fn fill(&mut self, arch: Arch, piece: &mut Piece, shape: &mut Shape, code: &Code, names: Names<'_>, cursor: &mut Cursor<'_, '_>, with_debug_info: bool) {
        let areas = self.areas.len();
        let mut writer = Writer { store: self, areas, names, cursor };
        let start = writer.store.bytes.len();
        piece.first_trap = writer.traps(code);
        piece.traps = Part::since(start, &writer.store.bytes);
        if with_debug_info {
            let start = writer.store.bytes.len();
            piece.first_line = writer.lines(code);
            piece.lines = Part::since(start, &writer.store.bytes);
            let start = writer.store.bytes.len();
            debug::put_frame(arch, code, &mut writer.store.bytes);
            piece.frame = Part::since(start, &writer.store.bytes);
        }
        piece.areas = Part::since(areas, &self.areas);
        shape.frame = piece.frame.len;
        piece.measure(shape, 0, names);
    }
}

struct Outlined {
    functions: Vec<FuncId>,
    of: Vec<Option<(Piece, Shape)>>,
    store: Store,
}

fn outlined(p: &Program<'_>, functions: &[FuncId], first: usize, with_debug_info: bool) -> Vec<Outlined> {
    let numbers = p.sources.numbers();
    par_map(functions.len().div_ceil(PER_STORE), 1, |i| {
        let mut store = Store::default();
        let mut cursor = FileCursor::new(p.sources, &numbers);
        let functions = functions[i * PER_STORE..functions.len().min((i + 1) * PER_STORE)].to_vec();
        let of = functions.iter().map(|f| p.code[f.0 as usize].as_ref().map(|_| store.outline(first + i, &p.module.decls[*f], code_of(p, *f), &mut cursor, with_debug_info))).collect();
        Outlined { functions, of, store }
    })
}

fn targets_of(code: &Code) -> impl Iterator<Item = Sym> {
    code.relocs.iter().chain(&code.rodata_relocs).filter_map(|r| match r.target {
        RelocTarget::Sym(s) => Some(s),
        _ => None,
    })
}

fn size(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}
fn moved(first: First, lines: i32, file: u32) -> First {
    First { at: Position { line: (first.at.line as i32 + lines) as u32, file, ..first.at }, ..first }
}

impl Piece {
    fn put_traps(&self, offset: u32, lines: i32, names: Names<'_>, out: &mut Vec<u8>) {
        out.clear();
        if self.traps.len == 0 {
            return;
        }
        out.extend(offset.to_le_bytes());
        if let Some(first) = self.first_trap {
            put_trap(out, &moved(first, lines, names.trap(first.at.file)), &mut 0, 0);
        }
    }
    fn put_lines(&self, address: u64, lines: i32, names: Names<'_>, out: &mut Vec<u8>) {
        out.clear();
        if self.lines.len == 0 {
            return;
        }
        debug::put_address(out, address);
        if let Some(first) = self.first_line {
            debug::LineProgram::default().put(out, first.offset, moved(first, lines, names.line(first.at.file)).at);
        }
    }
    fn measure(&self, shape: &mut Shape, lines: i32, names: Names<'_>) {
        let mut start = Vec::with_capacity(48);
        self.put_traps(0, lines, names, &mut start);
        shape.traps = self.traps.len + start.len() as u32;
        self.put_lines(0, lines, names, &mut start);
        shape.lines = self.lines.len + start.len() as u32;
    }
    fn moved(&self, areas: &[Area], edits: &[Edit], before: Names<'_>, after: Names<'_>) -> Option<i32> {
        let moved = |a: &Area| match edits[..edits.partition_point(|e| e.start < a.end)].last() {
            Some(e) if a.start < e.end => None,
            Some(e) if a.start <= e.end_of_file => Some(e.lines),
            _ => Some(0),
        };
        let is_named_as_before = |a: &Area| before.trap(a.file) == after.trap(a.file) && before.line(a.file) == after.line(a.file);
        let areas = self.areas.of(areas);
        let Some(first) = areas.first() else { return Some(0) };
        let lines = moved(first)?;
        let is_headless = self.traps.len > 0 && self.first_trap.is_none();
        (areas.len() == 1 && !is_headless || areas.iter().all(|a| moved(a) == Some(0) && is_named_as_before(a))).then_some(lines)
    }
}

impl Pieces {
    pub fn new(p: &Program<'_>, with_debug_info: bool) -> Pieces {
        assert_eq!(p.code.len(), p.module.decls.len());
        let index = LineIndex::new(p.sources);
        let functions: Vec<FuncId> = (0..p.code.len() as u32).map(FuncId).collect();
        let parts = outlined(p, &functions, 0, with_debug_info);
        let mut pieces = Pieces { of: vec![None; p.code.len()], shapes: vec![Shape::default(); p.code.len()], extents: vec![Extent::default(); p.code.len()], moved: vec![], stores: vec![], with_debug_info, numbers: None, given: Given::default(), named_by_globals: named_by_globals(p.module).collect(), live: Err(LinkError::NoEntry) };
        let functions = pieces.take(parts);
        pieces.live = reachable(p, &pieces);
        pieces.given = pieces.numbered();
        pieces.fill(p, &index, &functions);
        pieces
    }

    fn take(&mut self, parts: Vec<Outlined>) -> Vec<Vec<FuncId>> {
        parts.into_iter().map(|Outlined { functions, of, store }| {
            for (f, outlined) in functions.iter().zip(of) {
                let (piece, shape) = outlined.unzip();
                (self.of[f.0 as usize], self.shapes[f.0 as usize]) = (piece, shape.unwrap_or_default());
            }
            self.stores.push(Arc::new(store));
            functions
        }).collect()
    }
    fn files_beside(&self, f: FuncId) -> Option<[Vec<u32>; 2]> {
        let (piece, store) = self.piece(f)?;
        Some([piece.files.of(&store.files).to_vec(), piece.line_files.of(&store.line_files).to_vec()])
    }
    fn numbered(&self) -> Given {
        let (mut traps, mut lines) = (BitSet::default(), BitSet::default());
        for f in self.live.iter().flat_map(|live| &live.functions) {
            let Some((piece, store)) = self.piece(*f) else { continue };
            let file = self.files_of(piece);
            piece.files.of(&store.files).iter().for_each(|f| _ = traps.insert(file(*f) as usize));
            piece.line_files.of(&store.line_files).iter().for_each(|f| _ = lines.insert(file(*f) as usize));
        }
        Given { traps: Numbering::new(&traps), lines: Numbering::new(&lines) }
    }
    fn fill(&mut self, p: &Program<'_>, index: &LineIndex<'_>, functions: &[Vec<FuncId>]) {
        let stores = self.stores.split_off(self.stores.len() - functions.len());
        let (of, shapes, names) = (&self.of, &self.shapes, Names { of_file: None, given: &self.given });
        let stores = stores.into_iter().map(|s| Arc::into_inner(s).expect("nobody else knows what was just outlined")).collect();
        let filled = par_convert(stores, 1, |i, mut store: Store| {
            let mut cursor = index.cursor();
            let made: Vec<Option<(Piece, Shape, Extent)>> = functions[i].iter().map(|f| {
                let (mut piece, mut shape) = (of[f.0 as usize]?, shapes[f.0 as usize]);
                store.fill(p.target.arch, &mut piece, &mut shape, code_of(p, *f), names, &mut cursor, self.with_debug_info);
                Some((piece, shape, Extent::of(piece.areas.of(&store.areas))))
            }).collect();
            (made, store)
        });
        for ((made, store), functions) in filled.into_iter().zip(functions) {
            for (f, (piece, shape, extent)) in functions.iter().zip(made).filter_map(|(f, made)| Some((f, made?))) {
                let f = f.0 as usize;
                (self.of[f], self.shapes[f], self.extents[f]) = (Some(piece), shape, extent);
            }
            self.stores.push(Arc::new(store));
        }
    }

    pub fn gather(&mut self) {
        let (of, shapes, extents, stores) = (with_room(self.of.iter().cloned()), with_room(self.shapes.iter().copied()), with_room(self.extents.iter().copied()), with_room(self.stores.iter().map(|s| Arc::new(Store::clone(s)))));
        *self = Pieces { of, shapes, extents, stores, moved: self.moved.clone(), numbers: self.numbers.clone(), given: self.given.clone(), named_by_globals: with_room(self.named_by_globals.iter().copied()), live: self.live.clone(), ..*self };
    }

    pub fn update(&mut self, p: &Program<'_>, again: &[FuncId], edits: &[Edit], renamed: bool, numbers: Option<Vec<u32>>) {
        let same_uses = self.of.len() == p.code.len() && again.iter().all(|f| self.targets(*f).iter().copied().eq(targets_of(code_of(p, *f))));
        let same_uses = same_uses && self.named_by_globals.iter().copied().eq(named_by_globals(p.module));
        let before = self.of.len();
        self.of.resize(p.code.len(), None);
        self.shapes.resize(p.code.len(), Shape::default());
        self.extents.resize(p.code.len(), Extent::default());
        if !same_uses {
            self.of.iter_mut().zip(p.code).filter(|(_, code)| code.is_none()).for_each(|(piece, _)| *piece = None);
        }
        let files: Vec<_> = again.iter().map(|f| self.files_beside(*f)).collect();
        let had_numbers = self.numbers.is_some();
        let named = if renamed { 0 } else { before };
        for (shape, decl) in self.shapes.iter_mut().zip(&p.module.decls.raw).skip(named) {
            shape.name = size(decl.name.len());
        }
        let index = LineIndex::new(p.sources);
        let first = self.stores.len();
        let redone = outlined(p, again, first, self.with_debug_info);
        let mut redone = self.take(redone);
        self.numbers = numbers.map(|of_file| Numbers { of_file, stores: first as u32 });
        if !same_uses {
            self.named_by_globals = named_by_globals(p.module).collect();
            self.live = reachable(p, self);
        }
        let is_numbered_as_before = same_uses && !had_numbers && self.numbers.is_none() && again.iter().zip(files).all(|(f, before)| self.files_beside(*f) == before);
        let given = if is_numbered_as_before { self.given.clone() } else { self.numbered() };
        let before = std::mem::replace(&mut self.given, given);
        let is_moved = !edits.is_empty() || self.numbers.is_some() || before != self.given;
        self.moved = vec![0; if is_moved { p.code.len() } else { 0 }];
        if is_moved {
            let after = Names { of_file: self.numbers.as_ref().map(|n| &*n.of_file), given: &self.given };
            let mut again = vec![];
            for (f, extent) in self.extents.iter().enumerate() {
                if is_numbered_as_before && extent.is_left_alone(edits) {
                    continue;
                }
                let Some(piece) = self.of[f].as_ref().filter(|piece| (piece.store as usize) < first) else { continue };
                match piece.moved(&self.stores[piece.store as usize].areas, edits, Names { of_file: None, given: &before }, after) {
                    Some(lines) => {
                        self.moved[f] = lines;
                        piece.measure(&mut self.shapes[f], lines, after);
                    }
                    None => again.push(FuncId(f as u32)),
                }
            }
            let moved = outlined(p, &again, self.stores.len(), self.with_debug_info);
            redone.extend(self.take(moved));
        }
        self.fill(p, &index, &redone);
    }

    pub(crate) fn with_cuts(&self, p: &Program<'_>) -> Pieces {
        let cut: Vec<FuncId> = p.cut.iter().map(|c| c.0).collect();
        let mut pieces = self.clone();
        let parts = outlined(p, &cut, self.stores.len(), self.with_debug_info);
        let functions = pieces.take(parts);
        if !pieces.moved.is_empty() {
            cut.iter().for_each(|f| pieces.moved[f.0 as usize] = 0);
        }
        pieces.live = reachable(p, &pieces);
        pieces.fill(p, &LineIndex::new(p.sources), &functions);
        pieces
    }

    pub(crate) fn has_debug_info(&self) -> bool {
        self.with_debug_info
    }
    pub(crate) fn targets(&self, f: FuncId) -> &[Sym] {
        self.piece(f).map_or(&[], |(p, s)| p.targets.of(&s.targets))
    }
    fn files_of(&self, piece: &Piece) -> impl Fn(u32) -> u32 {
        let names = self.renamed(piece);
        move |file| names.and_then(|of| of.get(file as usize)).copied().unwrap_or(file)
    }
    fn renamed(&self, piece: &Piece) -> Option<&[u32]> {
        self.numbers.as_ref().filter(|n| piece.store < n.stores).map(|n| &*n.of_file)
    }
    fn names(&self, piece: &Piece) -> Names<'_> {
        Names { of_file: self.renamed(piece), given: &self.given }
    }
    pub(crate) fn files_of_traps(&self) -> &[u32] {
        &self.given.traps.files
    }
    pub(crate) fn files_of_lines(&self) -> &[u32] {
        &self.given.lines.files
    }
    fn piece(&self, f: FuncId) -> Option<(&Piece, &Store)> {
        let piece = self.of.get(f.0 as usize)?.as_ref()?;
        Some((piece, &self.stores[piece.store as usize]))
    }
    fn moved(&self, f: FuncId) -> i32 {
        self.moved.get(f.0 as usize).copied().unwrap_or_default()
    }
    pub(crate) fn shape(&self, f: FuncId) -> Shape {
        self.shapes[f.0 as usize]
    }
    pub(crate) fn has_code(&self, f: FuncId) -> bool {
        self.piece(f).is_some()
    }

    pub(crate) fn bare(&self, f: FuncId) -> &[(u32, u32)] {
        self.piece(f).map_or(&[], |(piece, store)| piece.bare.of(&store.bare))
    }
    pub(crate) fn traps(&self, f: FuncId, offset: u32, start: &mut Vec<u8>) -> &[u8] {
        let (piece, store) = self.piece(f).expect("what is linked has a piece");
        piece.put_traps(offset, self.moved(f), self.names(piece), start);
        piece.traps.of(&store.bytes)
    }
    pub(crate) fn lines(&self, f: FuncId, address: u64, start: &mut Vec<u8>) -> &[u8] {
        let (piece, store) = self.piece(f).expect("what is linked has a piece");
        piece.put_lines(address, self.moved(f), self.names(piece), start);
        piece.lines.of(&store.bytes)
    }
    pub(crate) fn frame(&self, f: FuncId, address: u64, start: &mut Vec<u8>) -> &[u8] {
        let (piece, store) = self.piece(f).expect("what is linked has a piece");
        let frame = piece.frame.of(&store.bytes);
        start.clear();
        start.extend(&frame[..debug::FRAME_ADDRESS]);
        start.extend(address.to_le_bytes());
        &frame[debug::FRAME_ADDRESS + 8..]
    }
}

fn named_by_globals(m: &Module) -> impl Iterator<Item = (GlobalId, Sym)> {
    m.globals.iter_enumerated().flat_map(|(id, g)| g.relocs.iter().map(move |r| (id, r.1)))
}

pub(crate) fn code_of<'a>(p: &Program<'a>, f: FuncId) -> &'a Code {
    match p.cut.binary_search_by_key(&f.0, |c| c.0.0) {
        Ok(k) => &p.cut[k].1,
        Err(_) => p.code[f.0 as usize].as_ref().expect("reachable functions have code"),
    }
}
