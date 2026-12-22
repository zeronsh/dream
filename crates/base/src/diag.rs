use crate::source::Span;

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
}

impl Diag {
    pub fn error(code: &'static str, span: Span, msg: impl Into<String>) -> Diag {
        Diag { severity: Severity::Error, code, msg: msg.into(), span, labels: vec![], notes: vec![], fix: vec![] }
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
    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }
}
