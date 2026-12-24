use crate::debug;
use crate::image::{Reachable, reachable};
use crate::lines::{Cursor, LineIndex, Position};
use crate::{LinkError, Program};
use dream_base::alloc::with_room;
use dream_base::par::par_map;
use dream_ir::{FuncDecl, FuncId, GlobalId, Module, Sym};
use dream_obj::{Arch, Code, RelocTarget};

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
    moved: Vec<Moved>,
    stores: Vec<Store>,
    with_debug_info: bool,
    numbers: Option<Numbers>,
    named_by_globals: Vec<(GlobalId, Sym)>,
    pub(crate) live: Result<Reachable, LinkError>,
}

#[derive(Clone)]
struct Numbers {
    of_file: Vec<u32>,
    stores: u32,
}

#[derive(Clone, Default)]
struct Store {
    bytes: Vec<u8>,
    targets: Vec<Sym>,
    files: Vec<u32>,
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
        let files = self.store.files.len();
        let (mut at, mut line, mut file) = (0, 0i32, 0);
        let mut first = None;
        for (i, &(offset, reason, span)) in code.traps.iter().enumerate() {
            let place = self.cursor.position(span);
            let trap = First { offset: offset - at, reason: reason as u32 + 1, at: place.unwrap_or(Position { file, line: line as u32, column: 0 }) };
            if let Some(place) = place {
                self.note(place.file);
                if !self.store.files[files..].contains(&place.file) {
                    self.store.files.push(place.file);
                }
            }
            if i == 0 && place.is_some() {
                first = Some(trap);
                file = trap.at.file;
            } else {
                put_trap(&mut self.store.bytes, &trap, &mut file, line);
            }
            at = offset;
            line = trap.at.line as i32;
        }
        if !code.traps.is_empty() {
            self.store.bytes.push(0);
        }
        first
    }
    fn lines(&mut self, code: &Code) -> Option<First> {
        let mut first = None;
        let mut program = debug::LineProgram::default();
        for &(offset, span) in &code.lines {
            let Some(at) = self.cursor.position(span) else { continue };
            self.note(at.file);
            match first {
                None => {
                    first = Some(First { offset, reason: 0, at });
                    program.start_after(offset, at);
                }
                Some(_) => program.put(&mut self.store.bytes, offset, at),
            }
        }
        if !code.lines.is_empty() {
            program.end(&mut self.store.bytes, code.bytes.len() as u32);
        }
        first
    }
}

impl Store {
    fn add(&mut self, arch: Arch, store: usize, decl: &FuncDecl, code: &Code, cursor: &mut Cursor<'_, '_>, with_debug_info: bool) -> (Option<Piece>, Shape) {
        let (targets, files, areas, bare) = (self.targets.len(), self.files.len(), self.areas.len(), self.bare.len());
        self.targets.extend(targets_of(code));
        if code.unwind != 0 {
            self.bare.extend(&code.unframed);
        }
        let mut writer = Writer { store: self, areas, cursor };
        let start = writer.store.bytes.len();
        let first_trap = writer.traps(code);
        let traps = Part::since(start, &writer.store.bytes);
        let (mut first_line, mut lines, mut frame) = (None, Part::default(), Part::default());
        if with_debug_info {
            let start = writer.store.bytes.len();
            first_line = writer.lines(code);
            lines = Part::since(start, &writer.store.bytes);
            let start = writer.store.bytes.len();
            debug::put_frame(arch, code, &mut writer.store.bytes);
            frame = Part::since(start, &writer.store.bytes);
        }
        let piece = Piece {
            store: store as u32,
            targets: Part::since(targets, &self.targets),
            files: Part::since(files, &self.files),
            areas: Part::since(areas, &self.areas),
            first_trap,
            traps,
            first_line,
            lines,
            frame,
            bare: Part::since(bare, &self.bare),
        };
        let shape = Shape {
            code: size(code.bytes.len()),
            rodata: size(code.rodata.len()),
            rodata_align: code.rodata_align.max(1),
            traps: piece.traps_size(Moved::default()),
            lines: piece.lines_size(Moved::default()),
            frame: piece.frame.len,
            name: size(decl.name.len()),
            unwind: code.unwind,
            align_log2: code.align_log2,
            cold: decl.attrs.cold,
            alone: !code.rodata_relocs.is_empty(),
        };
        (Some(piece), shape)
    }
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
fn moved(first: Option<First>, by: Moved) -> Option<First> {
    first.map(|x| First { at: Position { line: (x.at.line as i32 + by.lines) as u32, file: by.file.unwrap_or(x.at.file), ..x.at }, ..x })
}

#[derive(Clone, Copy, Default, PartialEq)]
struct Moved {
    lines: i32,
    file: Option<u32>,
}

impl Piece {
    fn put_traps(&self, offset: u32, by: Moved, out: &mut Vec<u8>) {
        out.clear();
        if self.traps.len == 0 {
            return;
        }
        out.extend(offset.to_le_bytes());
        if let Some(first) = moved(self.first_trap, by) {
            put_trap(out, &first, &mut 0, 0);
        }
    }
    fn put_lines(&self, address: u64, by: Moved, out: &mut Vec<u8>) {
        out.clear();
        if self.lines.len == 0 {
            return;
        }
        debug::put_address(out, address);
        if let Some(first) = moved(self.first_line, by) {
            debug::LineProgram::default().put(out, first.offset, first.at);
        }
    }
    fn traps_size(&self, by: Moved) -> u32 {
        let mut start = Vec::with_capacity(32);
        self.put_traps(0, by, &mut start);
        self.traps.len + start.len() as u32
    }
    fn lines_size(&self, by: Moved) -> u32 {
        let mut start = Vec::with_capacity(48);
        self.put_lines(0, by, &mut start);
        self.lines.len + start.len() as u32
    }
    fn moved(&self, areas: &[Area], edits: &[Edit], numbers: &[u32]) -> Option<Moved> {
        let moved = |a: &Area| match edits[..edits.partition_point(|e| e.start < a.end)].last() {
            Some(e) if a.start < e.end => None,
            Some(e) if a.start <= e.end_of_file => Some(e.lines),
            _ => Some(0),
        };
        let file = |a: &Area| numbers.get(a.file as usize).copied().filter(|n| *n != a.file);
        let areas = self.areas.of(areas);
        let Some(first) = areas.first() else { return Some(Moved::default()) };
        let by = Moved { lines: moved(first)?, file: file(first) };
        let (only, headless) = (areas.len() == 1, self.traps.len > 0 && self.first_trap.is_none());
        let stays = |a: &Area| moved(a) == Some(0) && file(a).is_none();
        (by == Moved::default() && areas[1..].iter().all(stays) || only && !headless).then_some(by)
    }
}

impl Pieces {
    pub fn new(p: &Program<'_>, with_debug_info: bool) -> Pieces {
        assert_eq!(p.code.len(), p.module.decls.len());
        let index = LineIndex::new(p.sources);
        let parts = par_map(p.code.len().div_ceil(PER_STORE), 1, |i| {
            let mut store = Store::default();
            let mut cursor = index.cursor();
            let these = i * PER_STORE..p.code.len().min((i + 1) * PER_STORE);
            let of: Vec<(Option<Piece>, Shape)> = these.map(|f| p.code[f].as_ref().map_or_else(Default::default, |c| store.add(p.target.arch, i, &p.module.decls[FuncId(f as u32)], c, &mut cursor, with_debug_info))).collect();
            (of, store)
        });
        let (mut of, mut shapes) = (Vec::with_capacity(p.code.len()), Vec::with_capacity(p.code.len()));
        let mut stores = Vec::with_capacity(parts.len() + 1);
        for (pieces, store) in parts {
            for (piece, shape) in pieces {
                of.push(piece);
                shapes.push(shape);
            }
            stores.push(store);
        }
        let mut pieces = Pieces { of, shapes, moved: vec![], stores, with_debug_info, numbers: None, named_by_globals: named_by_globals(p.module).collect(), live: Err(LinkError::NoEntry) };
        pieces.live = reachable(p, &pieces);
        pieces
    }

    pub fn gather(&mut self) {
        let (of, shapes, stores) = (with_room(self.of.iter().cloned()), with_room(self.shapes.iter().copied()), with_room(self.stores.iter().cloned()));
        *self = Pieces { of, shapes, stores, moved: self.moved.clone(), numbers: self.numbers.clone(), named_by_globals: with_room(self.named_by_globals.iter().copied()), live: self.live.clone(), ..*self };
    }

    pub fn update(&mut self, p: &Program<'_>, again: &[FuncId], edits: &[Edit], renamed: bool, numbers: Option<Vec<u32>>) {
        let same_uses = self.of.len() == p.code.len() && again.iter().all(|f| self.targets(*f).iter().copied().eq(targets_of(code_of(p, *f))));
        let same_uses = same_uses && self.named_by_globals.iter().copied().eq(named_by_globals(p.module));
        let before = self.of.len();
        self.of.resize(p.code.len(), None);
        self.shapes.resize(p.code.len(), Shape::default());
        self.of.iter_mut().zip(p.code).filter(|(_, code)| code.is_none()).for_each(|(piece, _)| *piece = None);
        let named = if renamed { 0 } else { before };
        for (shape, decl) in self.shapes.iter_mut().zip(&p.module.decls.raw).skip(named) {
            shape.name = size(decl.name.len());
        }
        let is_moved = !edits.is_empty() || numbers.is_some();
        self.moved = vec![Moved::default(); if is_moved { p.code.len() } else { 0 }];
        let mut redo = again.to_vec();
        if is_moved {
            for (f, piece) in self.of.iter().enumerate() {
                let Some(piece) = piece else { continue };
                match piece.moved(&self.stores[piece.store as usize].areas, edits, numbers.as_deref().unwrap_or(&[])) {
                    Some(by) if by == Moved::default() => {}
                    Some(by) => {
                        self.moved[f] = by;
                        self.shapes[f].traps = piece.traps_size(by);
                        self.shapes[f].lines = piece.lines_size(by);
                    }
                    None => redo.push(FuncId(f as u32)),
                }
            }
            redo.sort_unstable();
            redo.dedup();
        }
        let first = self.stores.len();
        self.numbers = numbers.map(|of_file| Numbers { of_file, stores: first as u32 });
        let (index, redo) = (LineIndex::new(p.sources), &redo);
        let parts = par_map(redo.len().div_ceil(PER_STORE), 1, |i| {
            let mut store = Store::default();
            let mut cursor = index.cursor();
            let these = &redo[i * PER_STORE..redo.len().min((i + 1) * PER_STORE)];
            let of: Vec<(Option<Piece>, Shape)> = these.iter().map(|f| store.add(p.target.arch, first + i, &p.module.decls[*f], code_of(p, *f), &mut cursor, self.with_debug_info)).collect();
            (of, store)
        });
        let mut redone = redo.iter();
        for (pieces, store) in parts {
            for ((piece, shape), f) in pieces.into_iter().zip(&mut redone) {
                let i = f.0 as usize;
                (self.of[i], self.shapes[i]) = (piece, shape);
                if let Some(by) = self.moved.get_mut(i) {
                    *by = Moved::default();
                }
            }
            self.stores.push(store);
        }
        if !same_uses {
            self.named_by_globals = named_by_globals(p.module).collect();
            self.live = reachable(p, self);
        }
    }

    pub(crate) fn has_debug_info(&self) -> bool {
        self.with_debug_info
    }
    pub(crate) fn targets(&self, f: FuncId) -> &[Sym] {
        self.piece(f).map_or(&[], |(p, s)| p.targets.of(&s.targets))
    }
    pub(crate) fn files(&self, f: FuncId) -> impl Iterator<Item = u32> {
        let piece = self.piece(f);
        let numbers = self.numbers.as_ref().filter(|n| piece.is_some_and(|(p, _)| p.store < n.stores));
        let files = piece.map_or(&[][..], |(p, s)| p.files.of(&s.files));
        files.iter().map(move |f| numbers.and_then(|n| n.of_file.get(*f as usize)).copied().unwrap_or(*f))
    }
    fn piece(&self, f: FuncId) -> Option<(&Piece, &Store)> {
        let piece = self.of.get(f.0 as usize)?.as_ref()?;
        Some((piece, &self.stores[piece.store as usize]))
    }
    fn moved(&self, f: FuncId) -> Moved {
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
        piece.put_traps(offset, self.moved(f), start);
        piece.traps.of(&store.bytes)
    }
    pub(crate) fn lines(&self, f: FuncId, address: u64, start: &mut Vec<u8>) -> &[u8] {
        let (piece, store) = self.piece(f).expect("what is linked has a piece");
        piece.put_lines(address, self.moved(f), start);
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
    p.code[f.0 as usize].as_ref().expect("reachable functions have code")
}
