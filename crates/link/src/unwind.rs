const PAGE: usize = 4096;
const ENTRIES_PER_PAGE: usize = (PAGE - 8) / 8;
const VERSION: u32 = 1;
const REGULAR_PAGE: u32 = 2;
const HEADER: usize = 28;
const INDEX_ENTRY: usize = 12;

const WITHOUT_FRAME: u32 = 0x0200_0000;

pub fn of_function(start: u32, size: u32, unwind: u32, bare: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let mut of = vec![];
    let mut at = 0;
    for &(from, to) in bare {
        if from > at {
            of.push((start + at, unwind));
        }
        of.push((start + from, WITHOUT_FRAME));
        at = to;
    }
    if at < size {
        of.push((start + at, unwind));
    }
    of
}

pub struct Ranges {
    of: Vec<(u32, u32)>,
}
impl Ranges {
    pub fn new(ranges: impl Iterator<Item = (u32, u32)>) -> Ranges {
        let mut of: Vec<(u32, u32)> = vec![];
        for r in ranges {
            if of.last().is_none_or(|l| l.1 != r.1) {
                of.push(r);
            }
        }
        Ranges { of }
    }
    fn index_end(&self) -> usize {
        HEADER + (self.of.len().div_ceil(ENTRIES_PER_PAGE) + 1) * INDEX_ENTRY
    }
    pub fn size(&self) -> usize {
        self.index_end() + self.of.len().div_ceil(ENTRIES_PER_PAGE) * 8 + self.of.len() * 8
    }
    pub fn put(&self, text: u32, text_end: u32, out: &mut [u8]) {
        let index_end = self.index_end() as u32;
        let count = self.of.len().div_ceil(ENTRIES_PER_PAGE) as u32 + 1;
        let mut words = vec![VERSION, HEADER as u32, 0, HEADER as u32, 0, HEADER as u32, count];
        let mut pages = vec![];
        for entries in self.of.chunks(ENTRIES_PER_PAGE) {
            words.extend([text + entries[0].0, index_end + pages.len() as u32 * 4, index_end]);
            pages.extend([REGULAR_PAGE, 8 | (entries.len() as u32) << 16]);
            pages.extend(entries.iter().flat_map(|e| [text + e.0, e.1]));
        }
        words.extend([text_end, 0, index_end]);
        words.extend(pages);
        out.as_chunks_mut::<4>().0.iter_mut().zip(words).for_each(|(o, w)| *o = w.to_le_bytes());
    }
}
