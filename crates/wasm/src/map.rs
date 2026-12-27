use dream_base::{SourceMap, Span};
use dream_link::LineIndex;
use std::fmt::Write;

#[derive(Clone, Copy)]
pub struct Mark {
    pub at: u32,
    pub span: Span,
}

fn quoted(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' | '\\' => out.extend(['\\', c]),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => _ = write!(out, "\\u{:04x}", c as u32),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn number(v: i64, out: &mut String) {
    const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut v = if v < 0 { (-v as u64) << 1 | 1 } else { (v as u64) << 1 };
    loop {
        let digit = v & 31;
        v >>= 5;
        out.push(DIGITS[(digit | ((v != 0) as u64) << 5) as usize] as char);
        if v == 0 {
            return;
        }
    }
}

pub fn source_map(sources: &SourceMap, marks: &[Mark], code_start: u32) -> String {
    let index = LineIndex::new(sources);
    let mut cursor = index.cursor();
    let mut number_of = vec![None; sources.files.len() + sources.texts.len()];
    let mut used = vec![];
    let mut mappings = String::new();
    let mut last = [0i64; 4];
    let mut before = None;
    for m in marks {
        let place = cursor.position(m.span);
        if place == before {
            continue;
        }
        before = place;
        if !mappings.is_empty() {
            mappings.push(',');
        }
        let at = (m.at + code_start) as i64;
        number(at - last[0], &mut mappings);
        last[0] = at;
        let Some(place) = place else { continue };
        let file = *number_of[place.file as usize].get_or_insert_with(|| {
            used.push(place.file as usize);
            used.len() as i64 - 1
        });
        for (k, v) in [(1, file), (2, place.line as i64 - 1), (3, place.column as i64 - 1)] {
            number(v - last[k], &mut mappings);
            last[k] = v;
        }
    }
    let mut out = String::from("{\"version\":3,\"sources\":[");
    let comma = |k: usize, out: &mut String| (k > 0).then(|| out.push(','));
    for (k, f) in used.iter().enumerate() {
        comma(k, &mut out);
        quoted(&sources.path_in_program(sources.numbered(*f as u32)), &mut out);
    }
    out.push_str("],\"sourcesContent\":[");
    for (k, f) in used.iter().enumerate() {
        comma(k, &mut out);
        quoted(sources.whole_text(sources.numbered(*f as u32)), &mut out);
    }
    out.push_str("],\"names\":[],\"mappings\":\"");
    out.push_str(&mappings);
    out.push_str("\"}");
    out
}
