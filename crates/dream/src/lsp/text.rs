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

pub fn changed(text: &str, change: &Json, units: Units) -> Option<String> {
    let new = change.get("text").text()?;
    if change.get("range").is_null() {
        return Some(new.to_owned());
    }
    let (from, to) = range_of(change.get("range"))?;
    let lines = Lines::new(text, units);
    let from = lines.offset(from);
    let to = lines.offset(to).max(from);
    Some(format!("{}{new}{}", &text[..from], &text[to..]))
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

    #[test]
    fn changes_are_applied() {
        let change = |from, to, text: &str| Json::object([("range", range_json((from, to))), ("text", text.into())]);
        assert_eq!(changed("ab\ncd\n", &change((0, 1), (1, 1), "X"), Units::Utf16).unwrap(), "aXd\n");
        assert_eq!(changed("ab", &change((5, 0), (6, 0), "!"), Units::Utf16).unwrap(), "ab!");
        assert_eq!(changed("ab", &Json::object([("text", "new".into())]), Units::Utf16).unwrap(), "new");
        assert_eq!(changed("ab", &Json::Null, Units::Utf16), None);
    }
}
