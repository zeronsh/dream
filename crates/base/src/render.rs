use crate::json::Quoted;
use crate::diag::Diag;
use crate::generated::{self, Generated, Line};
use crate::source::{FileId, SourceFile, SourceMap, Span};
use std::fmt::Write;

const TAB: usize = 4;
const WIDEST_LINE: usize = 160;
const KEPT_AROUND: usize = 40;
const MOST_FIXED_LINES: usize = 8;

struct Colors {
    severity: &'static str,
    frame: &'static str,
    bold: &'static str,
    fix: &'static str,
    off: &'static str,
}

struct Mark<'a> {
    from: usize,
    to: usize,
    primary: bool,
    text: &'a str,
}

struct Place<'a> {
    file: FileId,
    line: usize,
    mark: Mark<'a>,
}

fn line_starts(text: &str) -> Vec<usize> {
    std::iter::once(0).chain(text.bytes().enumerate().filter(|b| b.1 == b'\n').map(|b| b.0 + 1)).collect()
}

fn line_at(text: &str, start: usize) -> &str {
    let rest = &text[start..];
    rest[..rest.find('\n').unwrap_or(rest.len())].trim_end_matches('\r')
}

fn width(c: char) -> usize {
    match c {
        '\t' => TAB,
        '\u{300}'..='\u{36f}' | '\u{200b}'..='\u{200f}' | '\u{fe00}'..='\u{fe0f}' => 0,
        '\u{1100}'..='\u{115f}' | '\u{2e80}'..='\u{a4cf}' | '\u{ac00}'..='\u{d7a3}' | '\u{f900}'..='\u{faff}' | '\u{fe30}'..='\u{fe6f}' | '\u{ff00}'..='\u{ff60}' | '\u{1f300}'..='\u{1faff}' | '\u{20000}'..='\u{3fffd}' => 2,
        _ => 1,
    }
}

fn columns(s: &str) -> usize {
    s.chars().map(width).sum()
}

fn printable(s: &str) -> String {
    s.chars().fold(String::with_capacity(s.len()), |mut o, c| {
        match c {
            '\t' => o.push_str("    "),
            '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}' => o.push('\u{fffd}'),
            c if c.is_control() => o.push('\u{fffd}'),
            c => o.push(c),
        }
        o
    })
}

fn floor(text: &str, mut at: usize) -> usize {
    at = at.min(text.len());
    while !text.is_char_boundary(at) {
        at -= 1;
    }
    at
}

fn within(file: &SourceFile, sp: Span) -> (usize, usize) {
    let text = &*file.text;
    let lo = floor(text, sp.lo.saturating_sub(file.base) as usize);
    let hi = floor(text, sp.hi.saturating_sub(file.base) as usize).max(lo);
    if lo == text.len() {
        let end = text.trim_end().len();
        return (end, end);
    }
    (lo, hi)
}

fn position(file: &SourceFile, at: usize) -> (usize, usize) {
    let before = &file.text[..at];
    let start = before.rfind('\n').map_or(0, |p| p + 1);
    (before.bytes().filter(|b| *b == b'\n').count() + 1, before[start..].chars().count() + 1)
}

fn place<'a>(sources: &SourceMap, sp: Span, primary: bool, text: &'a str) -> Option<Place<'a>> {
    let file = (!sp.is_none()).then(|| sources.file_of(sp.lo)).flatten()?;
    let f = sources.file(file);
    let (lo, hi) = within(f, sp);
    let start = f.text[..lo].rfind('\n').map_or(0, |p| p + 1);
    let source = line_at(&f.text, start);
    let from = columns(&source[..(lo - start).min(source.len())]);
    let to = columns(&source[..(hi - start).min(source.len())]).max(from + 1);
    Some(Place { file, line: position(f, lo).0, mark: Mark { from, to, primary, text } })
}

fn mark_rows(marks: &mut [&Mark], c: &Colors) -> Vec<String> {
    marks.sort_by_key(|m| (std::cmp::Reverse(m.from), std::cmp::Reverse(m.to), m.primary));
    let end = marks.iter().map(|m| m.to).max().unwrap_or(0);
    let mut cells = vec![(' ', ""); end];
    for primary in [false, true] {
        for m in marks.iter().filter(|m| m.primary == primary) {
            let look = if primary { ('^', c.severity) } else { ('-', c.frame) };
            cells[m.from..m.to].fill(look);
        }
    }
    let paint = |cells: &[(char, &'static str)]| {
        let mut row = String::new();
        let mut now = "";
        for (ch, color) in cells {
            if *color != now {
                row += if color.is_empty() { c.off } else { color };
                now = color;
            }
            row.push(*ch);
        }
        row + if now.is_empty() { "" } else { c.off }
    };
    let color = |m: &Mark| if m.primary { c.severity } else { c.frame };
    let mut rows = vec![paint(&cells)];
    let mut rest: Vec<&Mark> = marks.iter().copied().filter(|m| !m.text.is_empty()).collect();
    if let Some(first) = rest.first()
        && first.to == end
    {
        rows[0] += &format!(" {}{}{}", color(first), first.text, c.off);
        rest.remove(0);
    }
    let bars = |marks: &[&Mark]| {
        let mut cells = vec![(' ', ""); marks.iter().map(|m| m.from + 1).max().unwrap_or(0)];
        marks.iter().rev().for_each(|m| cells[m.from] = ('|', color(m)));
        cells
    };
    for i in 0..rest.len() {
        if i == 0 {
            rows.push(paint(&bars(&rest)));
        }
        let m = rest[i];
        let mut left = bars(&rest[i + 1..]);
        left.truncate(m.from);
        let gap = " ".repeat(m.from - left.len());
        rows.push(format!("{}{gap}{}{}{}", paint(&left), color(m), m.text, c.off));
    }
    rows
}

fn shorten(line: &str, marks: &mut [Mark]) -> String {
    if columns(line) <= WIDEST_LINE {
        return printable(line);
    }
    let first = marks.iter().map(|m| m.from).min().unwrap_or(0).saturating_sub(KEPT_AROUND);
    let last = first + WIDEST_LINE;
    let mut at = 0;
    let mut out = String::new();
    let mut start = None;
    for c in line.chars() {
        if at >= first && at + width(c) <= last {
            start.get_or_insert(at);
            out.push(c);
        }
        at += width(c);
    }
    let start = start.unwrap_or(0);
    let lead = if start > 0 { 3 } else { 0 };
    for m in marks {
        m.from = m.from.clamp(start, last) - start + lead;
        m.to = (m.to.clamp(start, last) - start + lead).max(m.from + 1);
    }
    format!("{}{}{}", if start > 0 { "..." } else { "" }, printable(&out), if at > last { "..." } else { "" })
}

fn edited(sources: &SourceMap, fix: &[(Span, String)]) -> Option<Vec<String>> {
    let file = sources.file_of(fix.first()?.0.lo)?;
    let f = sources.file(file);
    let mut edits = vec![];
    for (sp, text) in fix {
        if sources.file_of(sp.lo) != Some(file) {
            return None;
        }
        let at = |p: u32| floor(&f.text, p.saturating_sub(f.base) as usize);
        edits.push((at(sp.lo), at(sp.hi), &**text));
    }
    edits.sort_by_key(|e| (e.0, e.1));
    if edits.windows(2).any(|w| w[0].1 > w[1].0) {
        return None;
    }
    let mut out: Vec<String> = vec![];
    let mut i = 0;
    let mut done = None;
    while i < edits.len() {
        let from = f.text[..edits[i].0].rfind('\n').map_or(0, |p| p + 1);
        let mut new = String::new();
        let mut at = from;
        let mut to;
        loop {
            new.push_str(&f.text[at..edits[i].0]);
            new.push_str(edits[i].2);
            at = edits[i].1;
            to = at + line_at(&f.text, at).len();
            i += 1;
            if i == edits.len() || edits[i].0 > to {
                break;
            }
        }
        if at > from && new.is_empty() && f.text[..at].ends_with('\n') {
            to = at.saturating_sub(1);
        } else {
            new.push_str(&f.text[at..to]);
        }
        if done.is_some_and(|d| d + 1 != from) {
            return None;
        }
        done = Some(to);
        out.extend(new.lines().map(|l| printable(l).trim_end().to_owned()).filter(|l| !l.trim().is_empty()));
    }
    let indent = out.iter().map(|l| l.len() - l.trim_start().len()).min().unwrap_or(0);
    out.iter_mut().for_each(|l| *l = l.split_off(indent));
    (!out.is_empty() && out.len() <= MOST_FIXED_LINES && out.iter().all(|l| columns(l) <= WIDEST_LINE)).then_some(out)
}

fn quote(s: &str, out: &mut String) {
    let _ = write!(out, "{}", Quoted(s));
}

pub fn json_string(text: &str) -> String {
    let mut out = String::new();
    quote(text, &mut out);
    out
}

pub fn json_message(severity: &str, message: &str) -> String {
    let mut o = format!("{{\"severity\":\"{severity}\",\"code\":null,\"message\":");
    quote(message, &mut o);
    o + ",\"location\":null,\"labels\":[],\"notes\":[],\"fix\":[]}"
}

fn json_location(sources: &SourceMap, sp: Span, out: &mut String) {
    let Some(file) = (!sp.is_none()).then(|| sources.file_of(sp.lo)).flatten().map(|f| sources.file(f)) else { return out.push_str("null") };
    let lo = floor(&file.text, sp.lo.saturating_sub(file.base) as usize);
    let hi = floor(&file.text, sp.hi.saturating_sub(file.base) as usize).max(lo);
    let ((line, column), (end_line, end_column)) = (position(file, lo), position(file, hi));
    out.push_str("{\"file\":");
    quote(&file.path.to_string_lossy(), out);
    let _ = write!(out, ",\"start\":{lo},\"end\":{hi},\"line\":{line},\"column\":{column},\"end_line\":{end_line},\"end_column\":{end_column}}}");
}

const SHORTEST_QUOTE: usize = 3;

impl Generated {
    fn place(&self, sources: &SourceMap) -> String {
        sources.loc(self.origin.lo).filter(|_| !self.origin.is_none()).map_or(String::new(), |l| format!(" ({}:{}:{})", l.file.path.display(), l.line, l.col))
    }
    fn json(&self, sources: &SourceMap, o: &mut String) {
        o.push_str(",\"generated\":{\"by\":");
        quote(&self.by, o);
        o.push_str(",\"from\":");
        json_location(sources, self.origin, o);
        o.push_str(",\"lines\":[");
        for (i, l) in self.lines.iter().enumerate() {
            o.push_str(if i > 0 { ",{\"text\":" } else { "{\"text\":" });
            quote(&l.text, o);
            o.push_str(",\"marks\":[");
            for (i, m) in l.marks.iter().enumerate() {
                let _ = write!(o, "{}{{\"start\":{},\"end\":{},\"primary\":{},\"message\":", if i > 0 { "," } else { "" }, m.from, m.to, m.primary);
                quote(&m.text, o);
                o.push('}');
            }
            o.push_str("]}");
        }
        o.push_str("]}");
    }
    fn shown(&self) -> Vec<(String, Vec<Mark<'_>>)> {
        fn columns_of<'a>(l: &Line, m: &'a generated::Mark) -> Mark<'a> {
            let from = columns(&l.text[..m.from]);
            Mark { from, to: columns(&l.text[..m.to]).max(from + 1), primary: m.primary, text: &m.text }
        }
        self.lines
            .iter()
            .map(|l| {
                let mut marks: Vec<Mark> = l.marks.iter().map(|m| columns_of(l, m)).collect();
                (shorten(&l.text, &mut marks), marks)
            })
            .collect()
    }
}

impl Diag {
    pub fn brief(&self, sources: &SourceMap) -> String {
        if self.is_unexplained() {
            return self.clone().explained(sources).brief(sources);
        }
        let place = |sp: Span| {
            let file = sources.file(sources.file_of(sp.lo).filter(|_| !sp.is_none())?);
            let (lo, _) = within(file, sp);
            Some((file, position(file, lo), lo))
        };
        let Some((file, (line, column), at)) = place(self.span) else {
            return format!("{} {}: {}\n", self.severity.name(), self.code, printable(&self.msg)) + &self.remarks(sources);
        };
        let mut o = format!("{}:{line}:{column}: {} {}: {}\n", file.path.display(), self.severity.name(), self.code, printable(&self.msg));
        if !self.is_error() {
            return o;
        }
        let start = file.text[..at].rfind('\n').map_or(0, |p| p + 1);
        let end = columns(&file.text[start..within(file, self.span).1.max(at)]);
        let source = shorten(line_at(&file.text, start), &mut [Mark { from: columns(&file.text[start..at]), to: end, primary: true, text: "" }]);
        if source.trim().len() >= SHORTEST_QUOTE {
            let _ = writeln!(o, "    {}", source.trim());
        }
        if let Some(g) = &self.generated {
            let _ = writeln!(o, "  in the code made by {}{}:", g.by, g.place(sources));
            for (line, marks) in g.shown() {
                let _ = writeln!(o, "    {line}");
                marks.iter().filter(|m| !m.text.is_empty()).for_each(|m| _ = writeln!(o, "  {}", printable(m.text)));
            }
        }
        for (sp, text) in self.labels.iter().filter(|l| !l.1.is_empty()) {
            match place(*sp) {
                Some((_, (l, c), _)) if *sp == self.span || (l, c) == (line, column) => _ = writeln!(o, "  {}", printable(text)),
                Some((f, (l, _), _)) if f.path == file.path => _ = writeln!(o, "  line {l}: {}", printable(text)),
                Some((f, (l, _), _)) => _ = writeln!(o, "  {}:{l}: {}", f.path.display(), printable(text)),
                None => {}
            }
        }
        o + &self.remarks(sources)
    }

    fn remarks(&self, sources: &SourceMap) -> String {
        let mut o: String = self.notes.iter().map(|n| format!("  {}\n", printable(n))).collect();
        if let Some(lines) = edited(sources, &self.fix) {
            o += "  fix: ";
            o += &lines.join("\n       ");
            o.push('\n');
        }
        o
    }

    pub fn is_unexplained(&self) -> bool {
        self.span.is_made() || self.labels.iter().chain(&self.fix).any(|l| l.0.is_made())
    }

    pub fn json(&self, sources: &SourceMap) -> String {
        if self.is_unexplained() {
            return self.clone().explained(sources).json(sources);
        }
        let mut o = format!("{{\"severity\":\"{}\",\"code\":\"{}\",\"message\":", self.severity.name(), self.code);
        quote(&self.msg, &mut o);
        o.push_str(",\"location\":");
        json_location(sources, self.span, &mut o);
        for (key, field, places) in [("labels", "message", &self.labels), ("fix", "replacement", &self.fix)] {
            let _ = write!(o, ",\"{key}\":[");
            for (i, (span, text)) in places.iter().enumerate() {
                let _ = write!(o, "{}{{\"location\":", if i > 0 { "," } else { "" });
                json_location(sources, *span, &mut o);
                let _ = write!(o, ",\"{field}\":");
                quote(text, &mut o);
                o.push('}');
            }
            o.push(']');
        }
        o.push_str(",\"notes\":[");
        for (i, n) in self.notes.iter().enumerate() {
            o.push_str(if i > 0 { "," } else { "" });
            quote(n, &mut o);
        }
        o.push(']');
        if let Some(g) = &self.generated {
            g.json(sources, &mut o);
        }
        o + "}"
    }

    pub fn render(&self, sources: &SourceMap, color: bool) -> String {
        if self.is_unexplained() {
            return self.clone().explained(sources).render(sources, color);
        }
        let severity = if self.is_error() { "\x1b[1;31m" } else { "\x1b[1;33m" };
        let c = if color { Colors { severity, frame: "\x1b[1;34m", bold: "\x1b[1m", fix: "\x1b[1;32m", off: "\x1b[0m" } } else { Colors { severity: "", frame: "", bold: "", fix: "", off: "" } };
        let (frame, off) = (c.frame, c.off);
        let mut o = format!("{}{}[{}]{off}{}: {}{off}\n", c.severity, self.severity.name(), self.code, c.bold, printable(&self.msg));

        let own = self.labels.iter().find(|l| l.0 == self.span).map_or("", |l| &l.1);
        let mut places: Vec<Place> = place(sources, self.span, true, own).into_iter().collect();
        let has_a_place = !places.is_empty();
        places.extend(self.labels.iter().filter(|l| l.0 != self.span).filter_map(|l| place(sources, l.0, false, &l.1)));
        let gutter = places.iter().map(|p| p.line.to_string().len()).max().unwrap_or(1);
        let pad = " ".repeat(gutter);
        let mut shown = vec![];
        while let Some(first) = places.first() {
            let file = first.file;
            let f = sources.file(file);
            let mut here: Vec<Place> = vec![];
            (here, places) = places.into_iter().partition(|p| p.file == file);
            let head = &here[0];
            let at = position(f, within(f, if shown.is_empty() && has_a_place { self.span } else { self.labels.iter().find(|l| !l.0.is_none() && sources.file_of(l.0.lo) == Some(file)).map_or(self.span, |l| l.0) }).0);
            debug_assert_eq!(at.0, head.line);
            shown.push(file);
            let _ = writeln!(o, "{pad}{frame}-->{off} {}:{}:{}\n{pad} {frame}|{off}", f.path.display(), at.0, at.1);
            let starts = line_starts(&f.text);
            here.sort_by_key(|p| p.line);
            let mut previous = None;
            let mut here = here.into_iter().peekable();
            while let Some(p) = here.next() {
                let line = p.line;
                let mut marks = vec![p.mark];
                while let Some(p) = here.next_if(|p| p.line == line) {
                    marks.push(p.mark);
                }
                match previous.map_or(1, |l| line - l) {
                    1 => {}
                    2 => _ = writeln!(o, "{frame}{:gutter$} |{off} {}", line - 1, shorten(line_at(&f.text, starts[line - 2]), &mut [])),
                    _ => _ = writeln!(o, "{frame}...{off}"),
                }
                previous = Some(line);
                let text = shorten(line_at(&f.text, starts[line - 1]), &mut marks);
                let _ = writeln!(o, "{frame}{line:gutter$} |{off} {text}");
                for row in mark_rows(&mut marks.iter().collect::<Vec<_>>(), &c) {
                    let _ = writeln!(o, "{pad} {frame}|{off} {}", row.trim_end());
                }
            }
        }
        if let Some(g) = &self.generated {
            let _ = writeln!(o, "{pad} {frame}={off} in the code made by {}{}:", g.by, g.place(sources));
            for (line, marks) in g.shown() {
                let _ = writeln!(o, "{pad} {frame}|{off}     {line}");
                for row in mark_rows(&mut marks.iter().collect::<Vec<_>>(), &c) {
                    let _ = writeln!(o, "{pad} {frame}|{off}     {}", row.trim_end());
                }
            }
        }
        for n in &self.notes {
            let _ = writeln!(o, "{pad} {frame}={off} {}", printable(n));
        }
        match edited(sources, &self.fix).as_deref() {
            None => {}
            Some([line]) => _ = writeln!(o, "{pad} {frame}={off} try: {}{line}{off}", c.fix),
            Some(lines) => {
                let _ = writeln!(o, "{pad} {frame}={off} try:");
                for l in lines {
                    let _ = writeln!(o, "{pad}       {}{l}{off}", c.fix);
                }
            }
        }
        o
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sources(text: &str) -> SourceMap {
        let mut sm = SourceMap::default();
        sm.add("a.dream", "a", text);
        sm
    }
    fn span(sm: &SourceMap, what: &str) -> Span {
        let at = sm.files[0].text.find(what).unwrap() as u32 + sm.files[0].base;
        Span::new(at, at + what.len() as u32)
    }

    #[test]
    fn labels_share_one_excerpt() {
        let sm = sources("fn f() {\n    let x = 1\n\n\n    g(x, y)\n    x\n}\n");
        let d = Diag::error("E0001", span(&sm, "y"), "bad").label(span(&sm, "x ="), "born here").label(span(&sm, "g"), "called").label(span(&sm, "y"), "this one").note("think").replace(span(&sm, "x, y"), "z");
        assert_eq!(
            d.render(&sm, false),
            "error[E0001]: bad\n --> a.dream:5:10\n  |\n2 |     let x = 1\n  |         --- born here\n...\n5 |     g(x, y)\n  |     -    ^ this one\n  |     |\n  |     called\n  = think\n  = try: g(z)\n"
        );
    }

    #[test]
    fn an_error_without_a_place_stands_where_its_label_is() {
        let sm = sources("fn f() {\n    g(x)\n}\n");
        let d = Diag::error("E0001", Span::NONE, "bad").label(span(&sm, "g"), "called");
        assert_eq!(d.render(&sm, false), "error[E0001]: bad\n --> a.dream:2:5\n  |\n2 |     g(x)\n  |     - called\n");
    }

    #[test]
    fn wide_characters_and_tabs_line_up() {
        let sm = sources("\t\"日本é\" + x");
        assert!(Diag::error("E0001", span(&sm, "x"), "bad").render(&sm, false).ends_with("1 |     \"日本é\" + x\n  |               ^\n"));
        assert!(Diag::error("E0001", span(&sm, "x"), "bad").render(&sm, false).contains("a.dream:1:10\n"));
    }

    #[test]
    fn long_lines_are_cut_around_the_mark() {
        let sm = sources(&format!("{}x{}", "a ".repeat(500), " b".repeat(500)));
        let r = Diag::error("E0001", span(&sm, "x"), "bad").render(&sm, false);
        let lines: Vec<&str> = r.lines().collect();
        assert!(lines[3].len() < 200 && lines[3].starts_with("1 | ...") && lines[3].ends_with("..."));
        assert_eq!(lines[3].find('x'), lines[4].find('^'));
    }

    #[test]
    fn the_end_of_the_file_is_the_end_of_its_last_line() {
        let sm = sources("fn f() {\n    a\n\n\n");
        let end = sm.files[0].base + sm.files[0].text.len() as u32;
        assert!(Diag::error("E0001", Span::new(end, end + 1), "bad").render(&sm, false).contains("a.dream:2:6\n"));
        assert!(Diag::error("E0001", Span::new(1, 2), "bad").render(&sources(""), false).contains("a.dream:1:1\n"));
    }

    #[test]
    fn fixes_may_change_several_lines() {
        let sm = sources("fn f() {\n    g()\n}\n");
        let d = Diag::error("E0001", span(&sm, "g"), "bad").insert_after(span(&sm, "f()"), "\n    needs Out\n").replace(span(&sm, " {"), "{");
        assert!(d.render(&sm, false).ends_with("  = try:\n        fn f()\n            needs Out\n        {\n"), "{}", d.render(&sm, false));
    }

    #[test]
    fn json_escapes_and_locates() {
        let sm = sources("a \"é\"\nb");
        let d = Diag::warning("W0001", span(&sm, "\"é\""), "say \"x\"\n").replace(span(&sm, "b"), "\t");
        assert_eq!(
            d.json(&sm),
            r#"{"severity":"warning","code":"W0001","message":"say \"x\"\n","location":{"file":"a.dream","start":2,"end":6,"line":1,"column":3,"end_line":1,"end_column":6},"labels":[],"fix":[{"location":{"file":"a.dream","start":7,"end":8,"line":2,"column":1,"end_line":2,"end_column":2},"replacement":"\t"}],"notes":[]}"#
        );
    }
}
