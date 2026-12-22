//! Source files and spans. A span is a half-open byte range in one global position
//! space: each file gets a base offset, so a span alone identifies its file.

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
    /// Module path, e.g. `std.text.json`.
    pub module: String,
    pub text: Arc<str>,
    /// Global position of byte 0. The first file starts at 1 so `Span::NONE` is never real.
    pub base: u32,
}

#[derive(Default, Clone)]
pub struct SourceMap {
    pub files: Vec<SourceFile>,
}

pub struct Loc<'a> {
    pub file: &'a SourceFile,
    pub line: u32, // 1-based
    pub col: u32,  // 1-based, in bytes
}

impl SourceMap {
    pub fn add(&mut self, path: impl AsRef<Path>, module: impl Into<String>, text: impl Into<Arc<str>>) -> FileId {
        let base = self.files.last().map_or(1, |f| f.base + f.text.len() as u32 + 1);
        self.files.push(SourceFile { path: path.as_ref().into(), module: module.into(), text: text.into(), base });
        FileId(self.files.len() as u32 - 1)
    }
    pub fn file(&self, id: FileId) -> &SourceFile {
        &self.files[id.0 as usize]
    }
    pub fn file_of(&self, pos: u32) -> Option<FileId> {
        let i = self.files.partition_point(|f| f.base <= pos);
        (i > 0).then(|| FileId(i as u32 - 1))
    }
    pub fn text(&self, s: Span) -> &str {
        match self.file_of(s.lo) {
            Some(f) if !s.is_none() => {
                let f = self.file(f);
                f.text.get((s.lo - f.base) as usize..(s.hi - f.base) as usize).unwrap_or("")
            }
            _ => "",
        }
    }
    pub fn loc(&self, pos: u32) -> Option<Loc<'_>> {
        let f = self.file(self.file_of(pos)?);
        let off = ((pos - f.base) as usize).min(f.text.len());
        let before = &f.text.as_bytes()[..off];
        let line = before.iter().filter(|b| **b == b'\n').count() as u32 + 1;
        let col = (off - before.iter().rposition(|b| *b == b'\n').map_or(0, |p| p + 1)) as u32 + 1;
        Some(Loc { file: f, line, col })
    }
}
