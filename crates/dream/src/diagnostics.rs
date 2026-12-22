use dream_base::{Diag, SourceMap};
use std::fmt::Write as _;
use std::io::{IsTerminal, Write as _};

const MOST_SHOWN: usize = 100;

pub fn arrange(mut diags: Vec<Diag>) -> Vec<Diag> {
    diags.sort_by(|a, b| (a.span, a.severity, a.code, &a.msg).cmp(&(b.span, b.severity, b.code, &b.msg)));
    diags.dedup_by(|a, b| (a.span, a.code, &a.msg) == (b.span, b.code, &b.msg));
    diags
}

fn count(n: usize, what: &str) -> String {
    format!("{n} {what}{}", if n == 1 { "" } else { "s" })
}

pub fn render(diags: &[Diag], sources: &SourceMap, color: bool) -> String {
    let mut out = String::new();
    for d in diags.iter().take(MOST_SHOWN) {
        out += &d.render(sources, color);
        out.push('\n');
    }
    if diags.len() > MOST_SHOWN {
        let _ = writeln!(out, "... and {} more", diags.len() - MOST_SHOWN);
    }
    let errors = diags.iter().filter(|d| d.is_error()).count();
    let _ = match (errors, diags.len() - errors) {
        (0, 0) => Ok(()),
        (0, w) => writeln!(out, "{}", count(w, "warning")),
        (e, 0) => writeln!(out, "{}", count(e, "error")),
        (e, w) => writeln!(out, "{}, {}", count(e, "error"), count(w, "warning")),
    };
    out
}

pub fn report(diags: Vec<Diag>, sources: &SourceMap) -> bool {
    let diags = arrange(diags);
    let color = std::io::stderr().is_terminal() && std::env::var_os("NO_COLOR").is_none();
    let _ = std::io::stderr().write_all(render(&diags, sources, color).as_bytes());
    diags.iter().any(|d| d.is_error())
}
