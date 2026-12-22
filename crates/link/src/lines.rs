use dream_base::{SourceMap, Span};
use std::sync::OnceLock;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Position {
    pub file: u32,
    pub line: u32,
    pub column: u32,
}

pub struct LineIndex<'a> {
    sources: &'a SourceMap,
    line_starts: Vec<OnceLock<Vec<u32>>>,
}

impl<'a> LineIndex<'a> {
    pub fn new(sources: &'a SourceMap) -> Self {
        LineIndex { sources, line_starts: sources.files.iter().map(|_| OnceLock::new()).collect() }
    }
    pub fn cursor(&self) -> Cursor<'_, 'a> {
        Cursor { index: self, file: 0, line: 0, start: 1, end: 0 }
    }
    fn starts(&self, file: usize) -> &[u32] {
        self.line_starts[file].get_or_init(|| {
            let text = self.sources.files[file].text.as_bytes();
            let mut starts = Vec::with_capacity(text.len() / 24 + 1);
            starts.push(0);
            for (k, chunk) in text.chunks(16).enumerate() {
                let mut mask = chunk.iter().enumerate().fold(0u32, |m, (i, b)| m | ((*b == b'\n') as u32) << i);
                while mask != 0 {
                    starts.push(k as u32 * 16 + mask.trailing_zeros() + 1);
                    mask &= mask - 1;
                }
            }
            starts
        })
    }
}

pub struct Cursor<'i, 'a> {
    index: &'i LineIndex<'a>,
    file: u32,
    line: u32,
    start: u32,
    end: u32,
}
impl Cursor<'_, '_> {
    pub fn position(&mut self, span: Span) -> Option<Position> {
        if span.is_none() {
            return None;
        }
        let pos = span.lo;
        if !(self.start..self.end).contains(&pos) {
            let file = self.index.sources.file_of(pos)?.0;
            let source = &self.index.sources.files[file as usize];
            let offset = pos - source.base;
            if offset as usize > source.text.len() {
                return None;
            }
            let starts = self.index.starts(file as usize);
            let line = starts.partition_point(|s| *s <= offset);
            self.file = file;
            self.line = line as u32;
            self.start = source.base + starts[line - 1];
            self.end = source.base + starts.get(line).copied().unwrap_or(source.text.len() as u32 + 1);
        }
        Some(Position { file: self.file, line: self.line, column: pos - self.start + 1 })
    }
}
