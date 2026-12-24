use dream_base::{SourceMap, Span};
use dream_base::wide::{Bytes, LANES};
use std::sync::OnceLock;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Position {
    pub file: u32,
    pub line: u32,
    pub column: u32,
}

pub struct LineIndex<'a> {
    sources: &'a SourceMap,
    numbers: Vec<u32>,
    lines: Vec<OnceLock<Lines>>,
}

const BLOCK_BITS: u32 = 7;

struct Lines {
    starts: Vec<u32>,
    of_block: Vec<u32>,
}
impl Lines {
    fn new(text: &[u8]) -> Lines {
        let mut starts = Vec::with_capacity(text.len() / 24 + 1);
        starts.push(0);
        let (chunks, rest) = text.as_chunks::<LANES>();
        for (k, chunk) in chunks.iter().enumerate() {
            let mut newlines = unsafe { Bytes::load(chunk.as_ptr()) }.equal(b'\n').lanes();
            while newlines.any() {
                starts.push((k * LANES + newlines.first()) as u32 + 1);
                newlines = newlines.without_first();
            }
        }
        let read = text.len() - rest.len();
        starts.extend(rest.iter().enumerate().filter(|(_, b)| **b == b'\n').map(|(i, _)| (read + i) as u32 + 1));
        let mut line = 0;
        let of_block = (0..=text.len() as u32 >> BLOCK_BITS).map(|block| {
            while starts.get(line + 1).is_some_and(|s| *s <= block << BLOCK_BITS) {
                line += 1;
            }
            line as u32
        }).collect();
        Lines { starts, of_block }
    }
    fn number_at(&self, offset: u32) -> usize {
        let mut line = self.of_block[(offset >> BLOCK_BITS) as usize] as usize + 1;
        while self.starts.get(line).is_some_and(|s| *s <= offset) {
            line += 1;
        }
        line
    }
}

impl<'a> LineIndex<'a> {
    pub fn new(sources: &'a SourceMap) -> Self {
        LineIndex { sources, numbers: sources.numbers(), lines: sources.files.iter().map(|_| OnceLock::new()).collect() }
    }
    pub fn cursor(&self) -> Cursor<'_, 'a> {
        Cursor { index: self, file: 0, line: 0, start: 1, end: 0, last: 0 }
    }
    fn lines(&self, file: usize) -> &Lines {
        self.lines[file].get_or_init(|| Lines::new(self.sources.files[file].text.as_bytes()))
    }
}

pub struct FileCursor<'a> {
    sources: &'a SourceMap,
    numbers: &'a [u32],
    file: u32,
    start: u32,
    end: u32,
}
impl<'a> FileCursor<'a> {
    pub fn new(sources: &'a SourceMap, numbers: &'a [u32]) -> Self {
        FileCursor { sources, numbers, file: 0, start: 1, end: 0 }
    }
    pub fn file(&mut self, span: Span) -> Option<u32> {
        if span.is_none() {
            return None;
        }
        let pos = self.sources.settled(span.lo);
        if !(self.start..self.end).contains(&pos) {
            let file = self.sources.file_at(pos)?.0;
            let source = &self.sources.files[file as usize];
            if pos - source.base > source.text.len() as u32 {
                return None;
            }
            (self.file, self.start, self.end) = (self.numbers[file as usize], source.base, source.base + source.text.len() as u32 + 1);
        }
        Some(self.file)
    }
}

pub struct Cursor<'i, 'a> {
    index: &'i LineIndex<'a>,
    file: u32,
    line: u32,
    start: u32,
    end: u32,
    last: u32,
}
impl Cursor<'_, '_> {
    pub fn last(&self) -> u32 {
        self.last
    }
    pub fn position(&mut self, span: Span) -> Option<Position> {
        if span.is_none() {
            return None;
        }
        let pos = self.index.sources.settled(span.lo);
        if !(self.start..self.end).contains(&pos) {
            let file = self.index.sources.file_at(pos)?.0;
            let source = &self.index.sources.files[file as usize];
            let offset = pos - source.base;
            if offset as usize > source.text.len() {
                return None;
            }
            let lines = self.index.lines(file as usize);
            let line = lines.number_at(offset);
            self.file = self.index.numbers[file as usize];
            self.line = line as u32;
            self.start = source.base + lines.starts[line - 1];
            self.end = source.base + lines.starts.get(line).copied().unwrap_or(source.text.len() as u32 + 1);
        }
        self.last = pos;
        Some(Position { file: self.file, line: self.line, column: pos - self.start + 1 })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lines_are_found_from_offsets() {
        let text = ["", "a", &"b".repeat(400), "", "", &"c\n".repeat(90), "d", &"e".repeat(127), "f"].join("\n");
        for text in [text.as_str(), &text[..text.len() - 2], "\n", ""] {
            let lines = Lines::new(text.as_bytes());
            for at in 0..=text.len() {
                assert_eq!(lines.number_at(at as u32), text[..at].matches('\n').count() + 1);
            }
        }
    }
}
