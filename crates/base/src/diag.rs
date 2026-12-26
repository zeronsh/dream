use crate::generated::Generated;
use crate::source::{SourceMap, Span};

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Severity {
    Error,
    Warning,
    Note,
}
impl Severity {
    pub fn name(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note => "note",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Diag {
    pub severity: Severity,
    pub code: &'static str,
    pub msg: String,
    pub span: Span,
    pub labels: Vec<(Span, String)>,
    pub notes: Vec<String>,
    pub fix: Vec<(Span, String)>,
    pub generated: Option<Box<Generated>>,
}

impl Diag {
    pub fn reworded(mut self, new: impl Fn(&str) -> String) -> Diag {
        let texts = std::iter::once(&mut self.msg).chain(self.labels.iter_mut().map(|l| &mut l.1)).chain(&mut self.notes).chain(self.fix.iter_mut().map(|f| &mut f.1));
        texts.for_each(|t| *t = new(t));
        self
    }
    pub fn error(code: &'static str, span: Span, msg: impl Into<String>) -> Diag {
        Diag { severity: Severity::Error, code, msg: msg.into(), span, labels: vec![], notes: vec![], fix: vec![], generated: None }
    }
    pub fn warning(code: &'static str, span: Span, msg: impl Into<String>) -> Diag {
        Diag { severity: Severity::Warning, ..Diag::error(code, span, msg) }
    }
    pub fn label(mut self, span: Span, msg: impl Into<String>) -> Diag {
        self.labels.push((span, msg.into()));
        self
    }
    pub fn note(mut self, msg: impl Into<String>) -> Diag {
        self.notes.push(msg.into());
        self
    }
    pub fn replace(mut self, span: Span, text: impl Into<String>) -> Diag {
        self.fix.push((span, text.into()));
        self
    }
    pub fn insert_before(self, span: Span, text: impl Into<String>) -> Diag {
        self.replace(Span::new(span.lo, span.lo), text)
    }
    pub fn insert_after(self, span: Span, text: impl Into<String>) -> Diag {
        self.replace(Span::new(span.hi, span.hi), text)
    }
    pub fn without_marks(mut self) -> Diag {
        let texts = [&mut self.msg].into_iter().chain(self.labels.iter_mut().map(|l| &mut l.1)).chain(&mut self.notes);
        let marks = self.generated.iter_mut().flat_map(|g| &mut g.lines).flat_map(|l| &mut l.marks).map(|m| &mut m.text);
        let texts = texts.chain(marks);
        texts.filter(|t| t.contains('#')).for_each(|t| *t = as_written(t));
        self
    }
    pub fn settled(self, sources: &SourceMap) -> Diag {
        let mut d = self.explained(sources);
        let places = d.labels.iter_mut().chain(&mut d.fix).map(|l| &mut l.0).chain(d.generated.as_mut().map(|g| &mut g.origin));
        places.chain([&mut d.span]).for_each(|s| *s = sources.settled_span(*s));
        d
    }
    pub fn is_shown(&self, sources: &SourceMap) -> bool {
        self.is_error() || sources.packages.is_alone() || sources.packages.owns(sources.module_at(self.span.lo))
    }
    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }
}

fn as_written(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for (i, part) in text.split('`').enumerate() {
        if i > 0 {
            out.push('`');
        }
        let mut rest = part;
        while let Some(at) = rest.find('#') {
            let (name, mark) = rest.split_at(at);
            let length = |s: &str, of: fn(char) -> bool| s.find(|c: char| !of(c)).unwrap_or(s.len());
            let digits = 1 + length(&mark[1..], |c| c.is_ascii_digit());
            let end = match mark[digits..].strip_prefix('.').map_or(0, |of| length(of, |c| c.is_ascii_digit())) {
                _ if digits == 1 || mark[digits..].starts_with(|c: char| c.is_ascii_alphabetic()) => 1 + length(&mark[1..], |c| c.is_ascii_alphanumeric() || c == '_' || c == '.'),
                0 => digits,
                module => digits + 1 + module,
            };
            let marked = i % 2 == 1 && name.ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_') && end > 1;
            out.push_str(name);
            out.push_str(if marked { "" } else { &mark[..end] });
            rest = &mark[end..];
        }
        out.push_str(rest);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn marks_of_macros_are_not_shown() {
        let d = Diag::error("E0111", Span::NONE, "there is no `size#12` in # 3").label(Span::NONE, "`Vec#std.vec<T#4>`").note("write `#fff` or a#b").note("`n#0.kids[i#1.2].x == f#lib(n#0.12.y)`").without_marks();
        assert_eq!((d.msg.as_str(), d.labels[0].1.as_str(), d.notes[0].as_str(), d.notes[1].as_str()), ("there is no `size` in # 3", "`Vec<T>`", "write `#fff` or a#b", "`n.kids[i].x == f(n.y)`"));
    }
}
