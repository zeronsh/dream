
use crate::package::Package;
use std::path::{Path, PathBuf};
use std::sync::Arc;

crate::newtype_index!(pub struct FileId, "file");

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, PartialOrd, Ord)]
pub struct Span {
    pub lo: u32,
    pub hi: u32,
}
impl Span {
    pub const NONE: Span = Span { lo: 0, hi: 0 };
    #[inline]
    pub fn new(lo: u32, hi: u32) -> Span {
        Span { lo, hi }
    }
    #[inline]
    pub fn to(self, o: Span) -> Span {
        if self.is_none() {
            return o;
        }
        if o.is_none() {
            return self;
        }
        Span { lo: self.lo.min(o.lo), hi: self.hi.max(o.hi) }
    }
    pub fn is_none(self) -> bool {
        self.hi == 0
    }
}
impl std::fmt::Debug for Span {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}..{}", self.lo, self.hi)
    }
}

#[derive(Clone)]
pub struct SourceFile {
    pub path: PathBuf,
    pub module: String,
    pub text: Arc<str>,
    pub base: u32,
}

#[derive(Default, Clone)]
pub struct SourceMap {
    pub files: Vec<SourceFile>,
    pub moves: Vec<Move>,
    pub package: Arc<Package>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Move {
    pub from: u32,
    pub to: u32,
}

pub struct Loc<'a> {
    pub file: &'a SourceFile,
    pub line: u32,
    pub col: u32,
}

impl SourceMap {
    pub fn add(&mut self, path: impl AsRef<Path>, module: impl Into<String>, text: impl Into<Arc<str>>) -> FileId {
        let base = self.end();
        self.files.push(SourceFile { path: path.as_ref().into(), module: module.into(), text: text.into(), base });
        FileId(self.files.len() as u32 - 1)
    }
    pub fn file(&self, id: FileId) -> &SourceFile {
        &self.files[id.0 as usize]
    }
    #[inline]
    pub fn settled(&self, pos: u32) -> u32 {
        if self.moves.is_empty() { pos } else { self.moved(pos) }
    }
    fn moved(&self, pos: u32) -> u32 {
        match self.moves.partition_point(|m| m.from <= pos) {
            0 => pos,
            i => self.moves[i - 1].to + (pos - self.moves[i - 1].from),
        }
    }
    pub fn settled_span(&self, s: Span) -> Span {
        if s.is_none() {
            return s;
        }
        let lo = self.settled(s.lo);
        Span { lo, hi: self.settled(s.hi.saturating_sub(1).max(s.lo)).max(lo) + (s.hi > s.lo) as u32 }
    }
    pub fn end(&self) -> u32 {
        SourceMap::end_of(&self.files)
    }
    pub fn end_of(files: &[SourceFile]) -> u32 {
        files.last().map_or(1, |f| f.base + f.text.len() as u32 + 1)
    }
    pub fn file_of(&self, pos: u32) -> Option<FileId> {
        self.file_at(self.settled(pos))
    }
    pub fn file_at(&self, pos: u32) -> Option<FileId> {
        let i = self.files.partition_point(|f| f.base <= pos);
        (i > 0).then(|| FileId(i as u32 - 1))
    }
    pub fn text(&self, s: Span) -> &str {
        let s = self.settled_span(s);
        match self.file_at(s.lo) {
            Some(f) if !s.is_none() => {
                let f = self.file(f);
                f.text.get((s.lo - f.base) as usize..(s.hi - f.base) as usize).unwrap_or("")
            }
            _ => "",
        }
    }
    pub fn loc(&self, pos: u32) -> Option<Loc<'_>> {
        let pos = self.settled(pos);
        let f = self.file(self.file_at(pos)?);
        let off = ((pos - f.base) as usize).min(f.text.len());
        let before = &f.text.as_bytes()[..off];
        let line = before.iter().filter(|b| **b == b'\n').count() as u32 + 1;
        let col = (off - before.iter().rposition(|b| *b == b'\n').map_or(0, |p| p + 1)) as u32 + 1;
        Some(Loc { file: f, line, col })
    }
}
