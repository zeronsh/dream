//! Diagnostics. Phases collect `Vec<Diag>`; the driver sorts by position and renders,
//! so output is deterministic whatever the thread schedule.

use crate::source::{SourceMap, Span};
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

#[derive(Clone, Debug)]
pub struct Diag {
    pub severity: Severity,
    /// Stable code such as `E0301`. Ranges: 00xx lex/parse, 01xx expand, 02xx resolve,
    /// 03xx types, 04xx effects, 05xx ownership, 06xx contracts, 07xx lowering, 08xx driver.
    pub code: &'static str,
    pub msg: String,
    pub span: Span,
    pub labels: Vec<(Span, String)>,
    pub notes: Vec<String>,
}

impl Diag {
    pub fn error(code: &'static str, span: Span, msg: impl Into<String>) -> Diag {
        Diag { severity: Severity::Error, code, msg: msg.into(), span, labels: vec![], notes: vec![] }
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
    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }

    pub fn render(&self, sm: &SourceMap, color: bool) -> String {
        let (red, blue, bold, off) = if color {
            (if self.is_error() { "\x1b[1;31m" } else { "\x1b[1;33m" }, "\x1b[1;34m", "\x1b[1m", "\x1b[0m")
        } else {
            ("", "", "", "")
        };
        let mut o = String::new();
        let sev = match self.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note => "note",
        };
        let _ = writeln!(o, "{red}{sev}[{}]{off}{bold}: {}{off}", self.code, self.msg);
        let mut show = |sp: Span, mark: char, text: &str| {
            let Some(l) = (!sp.is_none()).then(|| sm.loc(sp.lo)).flatten() else { return };
            let src = l.file.text.lines().nth(l.line as usize - 1).unwrap_or("");
            let gutter = l.line.to_string();
            let pad = " ".repeat(gutter.len());
            let _ = writeln!(o, "{pad}{blue}-->{off} {}:{}:{}", l.file.path.display(), l.line, l.col);
            let _ = writeln!(o, "{pad} {blue}|{off}\n{blue}{gutter} |{off} {src}");
            let lead: String =
                src.bytes().take(l.col as usize - 1).map(|b| if b == b'\t' { '\t' } else { ' ' }).collect();
            let n = ((sp.hi - sp.lo) as usize).min(src.len().saturating_sub(l.col as usize - 1)).max(1);
            let m = if mark == '^' { red } else { blue };
            let _ = writeln!(o, "{pad} {blue}|{off} {lead}{m}{} {text}{off}", mark.to_string().repeat(n));
        };
        show(self.span, '^', "");
        for (s, t) in &self.labels {
            show(*s, '-', t);
        }
        for n in &self.notes {
            let _ = writeln!(o, "  {blue}={off} {n}");
        }
        o
    }
}
