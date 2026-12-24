use dream_base::json::Json;
use std::ops::Range;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Units {
    Utf8,
    Utf16,
}

pub type Position = (u32, u32);

pub struct Lines<'a> {
    text: &'a str,
    starts: Vec<usize>,
    units: Units,
}

fn line_length(line: &str) -> usize {
    line.trim_end_matches('\n').trim_end_matches('\r').len()
}

impl<'a> Lines<'a> {
    pub fn new(text: &'a str, units: Units) -> Lines<'a> {
        let starts = std::iter::once(0).chain(text.bytes().enumerate().filter(|b| b.1 == b'\n').map(|b| b.0 + 1)).collect();
        Lines { text, starts, units }
    }
    fn width(&self, text: &str) -> u32 {
        match self.units {
            Units::Utf8 => text.len() as u32,
            Units::Utf16 => text.chars().map(|c| c.len_utf16() as u32).sum(),
        }
    }
    pub fn position(&self, at: usize) -> Position {
        let at = (0..=at.min(self.text.len())).rev().find(|i| self.text.is_char_boundary(*i)).unwrap_or(0);
        let line = self.starts.partition_point(|s| *s <= at) - 1;
        (line as u32, self.width(&self.text[self.starts[line]..at]))
    }
    pub fn offset(&self, (line, column): Position) -> usize {
        let Some(start) = self.starts.get(line as usize).copied() else { return self.text.len() };
        let end = self.starts.get(line as usize + 1).copied().unwrap_or(self.text.len());
        let line = &self.text[start..start + line_length(&self.text[start..end])];
        let mut left = column;
        for (i, c) in line.char_indices() {
            let width = match self.units {
                Units::Utf8 => c.len_utf8(),
                Units::Utf16 => c.len_utf16(),
            } as u32;
            if left < width {
                return start + i;
            }
            left -= width;
        }
        start + line.len()
    }
    pub fn range(&self, range: Range<usize>) -> Json {
        range_json((self.position(range.start), self.position(range.end)))
    }
    pub fn within(&self, piece: Range<usize>) -> impl Iterator<Item = (Position, u32)> {
        let first = self.starts.partition_point(|s| *s <= piece.start) - 1;
        let last = self.starts.partition_point(|s| *s < piece.end).max(first + 1);
        (first..last).filter_map(move |l| {
            let start = self.starts[l];
            let end = self.starts.get(l + 1).copied().unwrap_or(self.text.len());
            let from = start.max(piece.start);
            let to = piece.end.min(start + line_length(&self.text[start..end]));
            (from < to).then(|| ((l as u32, self.width(&self.text[start..from])), self.width(&self.text[from..to])))
        })
    }
}

pub fn position_json((line, character): Position) -> Json {
    Json::object([("line", line.into()), ("character", character.into())])
}
pub fn range_json((start, end): (Position, Position)) -> Json {
    Json::object([("start", position_json(start)), ("end", position_json(end))])
}
pub fn position_of(at: &Json) -> Option<Position> {
    Some((at.get("line").index()?, at.get("character").index()?))
}
pub fn range_of(range: &Json) -> Option<(Position, Position)> {
    Some((position_of(range.get("start"))?, position_of(range.get("end"))?))
}

struct Gap {
    bytes: Vec<u8>,
    lo: usize,
    hi: usize,
    line: usize,
}

fn lines_in(bytes: &[u8]) -> usize {
    bytes.iter().filter(|b| **b == b'\n').count()
}

impl Gap {
    fn in_front_of(text: &str) -> Gap {
        Gap { bytes: text.as_bytes().to_vec(), lo: 0, hi: 0, line: 0 }
    }
    fn forward(&mut self, count: usize) {
        self.line += lines_in(&self.bytes[self.hi..self.hi + count]);
        self.bytes.copy_within(self.hi..self.hi + count, self.lo);
        (self.lo, self.hi) = (self.lo + count, self.hi + count);
    }
    fn back(&mut self, count: usize) {
        self.line -= lines_in(&self.bytes[self.lo - count..self.lo]);
        self.bytes.copy_within(self.lo - count..self.lo, self.hi - count);
        (self.lo, self.hi) = (self.lo - count, self.hi - count);
    }
    fn go(&mut self, (line, column): Position, units: Units) {
        let line = line as usize;
        let ends = |bytes: &[u8]| bytes.iter().rposition(|b| *b == b'\n').map_or(0, |n| n + 1);
        let up = self.line.saturating_sub(line);
        let start = (0..up).fold(ends(&self.bytes[..self.lo]), |at, _| ends(&self.bytes[..at - 1]));
        self.back(self.lo - start);
        let after = &self.bytes[self.hi..];
        let Some(start) = (self.line..line).try_fold(0, |at, _| Some(at + after[at..].iter().position(|b| *b == b'\n')? + 1)) else {
            return self.forward(after.len());
        };
        let end = after[start..].iter().position(|b| *b == b'\n').map_or(after.len(), |n| start + n);
        let on_line = String::from_utf8_lossy(&after[start..end]);
        self.forward(start + Lines { text: &on_line, starts: vec![0], units }.offset((0, column)));
    }
    fn replace(&mut self, from: Position, to: Position, new: &str, units: Units) {
        self.go(from, units);
        let start = self.lo;
        self.go(to, units);
        if self.lo < start {
            self.forward(start - self.lo);
        }
        self.line -= lines_in(&self.bytes[start..self.lo]);
        self.lo = start;
        if self.hi - self.lo < new.len() {
            let more = new.len() + self.bytes.len() / 8;
            self.bytes.splice(self.hi..self.hi, std::iter::repeat_n(0, more));
            self.hi += more;
        }
        self.bytes[self.lo..self.lo + new.len()].copy_from_slice(new.as_bytes());
        self.lo += new.len();
        self.line += lines_in(new.as_bytes());
    }
    fn text(mut self) -> String {
        self.bytes.drain(self.lo..self.hi);
        String::from_utf8_lossy(&self.bytes).into_owned()
    }
}

pub fn changed(text: &str, changes: &[Json], units: Units) -> String {
    let whole = changes.iter().rposition(|c| c.get("range").is_null() && c.get("text").text().is_some());
    let begin = whole.map_or(text, |i| changes[i].get("text").text().unwrap_or(text));
    let mut gap = Gap::in_front_of(begin);
    for change in &changes[whole.map_or(0, |i| i + 1)..] {
        if let (Some(new), Some((from, to))) = (change.get("text").text(), range_of(change.get("range"))) {
            gap.replace(from, to, new, units);
        }
    }
    gap.text()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positions_and_offsets_agree() {
        let text = "a😀é\r\nxy\n\nlast";
        for units in [Units::Utf8, Units::Utf16] {
            let lines = Lines::new(text, units);
            for (at, _) in text.char_indices().filter(|c| c.1 != '\n').chain([(text.len(), ' ')]) {
                assert_eq!(lines.offset(lines.position(at)), at, "{units:?} {at}");
            }
        }
        let lines = Lines::new(text, Units::Utf16);
        assert_eq!(lines.position(7), (0, 4));
        assert_eq!(lines.offset((0, 2)), 1);
        assert_eq!(lines.offset((0, 99)), 7);
        assert_eq!(lines.offset((3, 99)), text.len());
        assert_eq!(lines.offset((9, 0)), text.len());
        assert_eq!(lines.within(5..11).collect::<Vec<_>>(), [((0, 3), 1), ((1, 0), 2)]);
    }

    fn change(from: Position, to: Position, text: &str) -> Json {
        Json::object([("range", range_json((from, to))), ("text", text.into())])
    }

    #[test]
    fn changes_are_applied() {
        assert_eq!(changed("ab\ncd\n", &[change((0, 1), (1, 1), "X")], Units::Utf16), "aXd\n");
        assert_eq!(changed("ab", &[change((5, 0), (6, 0), "!")], Units::Utf16), "ab!");
        assert_eq!(changed("ab", &[change((0, 1), (0, 0), "!")], Units::Utf16), "a!b");
        assert_eq!(changed("ab", &[change((0, 0), (0, 1), "lost"), Json::object([("text", "new".into())]), change((0, 3), (0, 3), "er")], Units::Utf16), "newer");
        assert_eq!(changed("ab", &[Json::Null], Units::Utf16), "ab");
    }

    #[test]
    fn many_changes_equal_one_after_the_other() {
        let mut seed = 7u64;
        let mut below = |n: usize| {
            seed = seed.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
            (seed >> 33) as usize % n
        };
        const NEW: [&str; 7] = ["", "x", "\n", "a😀é", "\r\nlong line\n", "\n\n", "é"];
        for round in 0..3000 {
            let units = if round % 2 == 0 { Units::Utf8 } else { Units::Utf16 };
            let first: String = (0..below(12)).map(|_| NEW[below(NEW.len())]).collect();
            let mut text = first.clone();
            let mut changes = vec![];
            for _ in 0..below(8) {
                let lines = Lines::new(&text, units);
                let mut place = || (below(lines.starts.len() + 2) as u32, below(9) as u32);
                let (from, to) = (place(), place());
                let new = NEW[below(NEW.len())];
                let (lo, hi) = (lines.offset(from), lines.offset(to));
                changes.push(change(from, to, new));
                text = format!("{}{new}{}", &text[..lo], &text[hi.max(lo)..]);
            }
            assert_eq!(changed(&first, &changes, units), text, "{first:?} {changes:?}");
        }
    }

    #[test]
    fn a_word_replaced_everywhere_takes_no_time() {
        let text = "let a = a\n".repeat(200_000);
        let down: Vec<Json> = (0..200_000).map(|l| change((l, 4), (l, 5), "bcd")).collect();
        let up: Vec<Json> = down.iter().rev().cloned().collect();
        let began = std::time::Instant::now();
        let wanted = "let bcd = a\n".repeat(200_000);
        assert!(changed(&text, &down, Units::Utf16) == wanted && changed(&text, &up, Units::Utf16) == wanted);
        assert!(began.elapsed().as_secs() < 5);
    }
}
