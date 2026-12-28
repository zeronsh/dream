use dream_base::squeezed::starts_of_lines;
use dream_base::{SourceFile, SourceMap, Span};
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
    lines: Vec<OnceLock<Lines<'a>>>,
}

const REGION_BITS: u32 = 12;
const BLOCK_BITS: u32 = 7;
const BLOCKS: usize = 1 << (REGION_BITS - BLOCK_BITS);

struct Lines<'a> {
    of: Of<'a>,
    before: Vec<u32>,
    regions: Vec<OnceLock<Region>>,
}
enum Of<'a> {
    Text(&'a [u8]),
    Starts(Vec<u32>),
}
struct Region {
    starts: Vec<u32>,
    of_block: [u16; BLOCKS],
}
#[derive(Clone, Copy, PartialEq, Debug)]
struct Line {
    number: u32,
    start: u32,
    end: u32,
}
fn each_newline(text: &[u8], mut f: impl FnMut(usize)) {
    let (chunks, rest) = text.as_chunks::<LANES>();
    for (k, chunk) in chunks.iter().enumerate() {
        let mut newlines = unsafe { Bytes::load(chunk.as_ptr()) }.equal(b'\n').lanes();
        while newlines.any() {
            f(k * LANES + newlines.first());
            newlines = newlines.without_first();
        }
    }
    let read = text.len() - rest.len();
    rest.iter().enumerate().filter(|(_, b)| **b == b'\n').for_each(|(i, _)| f(read + i));
}
fn newlines(text: &[u8]) -> usize {
    let count = |some: &[u8]| some.iter().fold(0u8, |n, b| n.wrapping_add((*b == b'\n') as u8)) as usize;
    let (pieces, rest) = text.as_chunks::<{ u8::MAX as usize }>();
    pieces.iter().map(|piece| count(piece)).sum::<usize>() + count(rest)
}
impl<'a> Lines<'a> {
    fn new(text: &'a [u8]) -> Lines<'a> {
        let mut before = Vec::with_capacity(text.len() / (1 << REGION_BITS) + 2);
        before.push(0);
        for region in text.chunks(1 << REGION_BITS) {
            before.push(before[before.len() - 1] + newlines(region) as u32);
        }
        Lines::with(Of::Text(text), before)
    }
    fn of_lengths(lengths: &[u8], len: usize) -> Lines<'a> {
        let mut starts = Vec::with_capacity(lengths.len() + 2);
        starts.push(0);
        starts.extend(starts_of_lines(lengths));
        let mut before = vec![0; len.div_ceil(1 << REGION_BITS) + 1];
        starts[1..].iter().zip(1..).for_each(|(start, count)| before[((start - 1) >> REGION_BITS) as usize + 1] = count);
        (1..before.len()).for_each(|k| before[k] = before[k].max(before[k - 1]));
        starts.push(len as u32 + 1);
        Lines::with(Of::Starts(starts), before)
    }
    fn with(of: Of<'a>, before: Vec<u32>) -> Lines<'a> {
        let regions = before.iter().map(|_| OnceLock::new()).collect();
        Lines { of, before, regions }
    }
    fn starts(&self, region: usize) -> Vec<u32> {
        match &self.of {
            Of::Starts(all) => {
                let next = self.before.get(region + 1).unwrap_or(&self.before[region]);
                all[self.before[region] as usize..=*next as usize + 1].to_vec()
            }
            Of::Text(text) => {
                let first = (region << REGION_BITS).min(text.len());
                let end = (first + (1 << REGION_BITS)).min(text.len());
                let mut starts = vec![text[..first].iter().rposition(|b| *b == b'\n').map_or(0, |at| at as u32 + 1)];
                each_newline(&text[first..end], |at| starts.push((first + at) as u32 + 1));
                let beyond = text[end..].iter().position(|b| *b == b'\n').map_or(text.len(), |at| end + at);
                starts.push(beyond as u32 + 1);
                starts
            }
        }
    }
    fn region(&self, region: usize) -> &Region {
        self.regions[region].get_or_init(|| {
            let (first, starts) = (region << REGION_BITS, self.starts(region));
            let mut line = 0;
            let of_block = std::array::from_fn(|block| {
                while starts.get(line + 1).is_some_and(|s| *s as usize <= first + (block << BLOCK_BITS)) {
                    line += 1;
                }
                line as u16
            });
            Region { starts, of_block }
        })
    }
    fn at(&self, offset: u32) -> Line {
        let k = (offset >> REGION_BITS) as usize;
        let region = self.region(k);
        let mut line = region.of_block[(offset >> BLOCK_BITS) as usize % BLOCKS] as usize;
        while region.starts[line + 1] <= offset {
            line += 1;
        }
        Line { number: self.before[k] + line as u32 + 1, start: region.starts[line], end: region.starts[line + 1] }
    }
}

impl<'a> LineIndex<'a> {
    pub fn new(sources: &'a SourceMap) -> Self {
        LineIndex { sources, numbers: sources.numbers(), lines: sources.files.iter().chain(sources.texts.iter()).map(|_| OnceLock::new()).collect() }
    }
    pub fn cursor(&self) -> Cursor<'_, 'a> {
        Cursor { index: self, file: 0, line: 0, start: 1, end: 0, last: 0, within: None }
    }
    fn lines(&self, file: usize, source: &'a SourceFile) -> &Lines<'a> {
        self.lines[file].get_or_init(|| match source.text.lengths_of_lines() {
            Some(lengths) => Lines::of_lengths(lengths, source.text.len()),
            None => Lines::new(source.text.as_bytes()),
        })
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
            let id = self.sources.file_at(pos)?;
            let (file, source) = (self.sources.index_of(id), self.sources.file(id));
            if pos - source.base > source.text.len() as u32 {
                return None;
            }
            (self.file, self.start, self.end) = (self.numbers[file], source.base, source.base + source.text.len() as u32 + 1);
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
    within: Option<Within<'i, 'a>>,
}
#[derive(Clone, Copy)]
struct Within<'i, 'a> {
    base: u32,
    len: u32,
    lines: &'i Lines<'a>,
}
impl<'i, 'a> Cursor<'i, 'a> {
    pub fn last(&self) -> u32 {
        self.last
    }
    pub fn position(&mut self, span: Span) -> Option<Position> {
        if span.is_none() {
            return None;
        }
        let pos = self.index.sources.settled(span.lo);
        if !(self.start..self.end).contains(&pos) {
            let known = self.within.filter(|w| pos.checked_sub(w.base).is_some_and(|offset| offset <= w.len));
            let of = known.or_else(|| self.enter(pos))?;
            let line = of.lines.at(pos - of.base);
            self.line = line.number;
            self.start = of.base + line.start;
            self.end = of.base + line.end;
        }
        self.last = pos;
        Some(Position { file: self.file, line: self.line, column: pos - self.start + 1 })
    }
    #[cold]
    fn enter(&mut self, pos: u32) -> Option<Within<'i, 'a>> {
        let id = self.index.sources.file_at(pos)?;
        let (file, source) = (self.index.sources.index_of(id), self.index.sources.file(id));
        if pos - source.base > source.text.len() as u32 {
            return None;
        }
        self.file = self.index.numbers[file];
        self.within = Some(Within { base: source.base, len: source.text.len() as u32, lines: self.index.lines(file, source) });
        self.within
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_base::squeezed::lengths_of_lines;

    #[test]
    fn lines_are_found_from_offsets() {
        let text = ["", "a", &"b".repeat(400), "", "", &"c\n".repeat(90), "d", &"e".repeat(127), "f"].join("\n");
        let long = [text.as_str(), &"g".repeat(9000), &text, &"h\n".repeat(5000), &"i".repeat(3000)].join("\n");
        let whole = &long[..long.len() >> 12 << 12];
        for text in [text.as_str(), &text[..text.len() - 2], "\n", "", &long, whole] {
            let all = [Lines::new(text.as_bytes()), Lines::of_lengths(&lengths_of_lines(text), text.len())];
            let (mut number, mut start) = (1, 0);
            for at in 0..=text.len() {
                let end = text[at..].find('\n').map_or(text.len(), |n| at + n) + 1;
                all.iter().for_each(|lines| assert_eq!(lines.at(at as u32), Line { number, start, end: end as u32 }, "{at}"));
                if text.as_bytes().get(at) == Some(&b'\n') {
                    (number, start) = (number + 1, at as u32 + 1);
                }
            }
        }
    }
}
