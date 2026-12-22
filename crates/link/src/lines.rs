use dream_base::{SourceMap, Span};
use std::arch::x86_64::{_mm_cmpeq_epi8, _mm_loadu_si128, _mm_movemask_epi8, _mm_set1_epi8};
use std::sync::OnceLock;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Position {
    pub file: u32,
    pub line: u32,
    pub column: u32,
}

pub struct LineIndex<'a> {
    sources: &'a SourceMap,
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
        let (chunks, rest) = text.as_chunks::<16>();
        for (k, chunk) in chunks.iter().enumerate() {
            let mut mask = unsafe {
                let chunk = _mm_loadu_si128(chunk.as_ptr().cast());
                _mm_movemask_epi8(_mm_cmpeq_epi8(chunk, _mm_set1_epi8(b'\n' as i8)))
            };
            while mask != 0 {
                starts.push(k as u32 * 16 + mask.trailing_zeros() + 1);
                mask &= mask - 1;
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
        LineIndex { sources, lines: sources.files.iter().map(|_| OnceLock::new()).collect() }
    }
    pub fn cursor(&self) -> Cursor<'_, 'a> {
        Cursor { index: self, file: 0, line: 0, start: 1, end: 0, last: 0 }
    }
    fn lines(&self, file: usize) -> &Lines {
        self.lines[file].get_or_init(|| Lines::new(self.sources.files[file].text.as_bytes()))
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
            self.file = file;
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
