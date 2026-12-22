use crate::cli::Color;
use dream_base::{Diag, SourceMap, render};
use std::io::{IsTerminal, Write as _};
use std::sync::Mutex;

const MOST_SHOWN: usize = 100;
pub const INTERNAL: &str = "E0999";

#[derive(Default)]
struct State {
    json: bool,
    color: bool,
    errors: usize,
    warnings: usize,
    first_error: Option<&'static str>,
    internal: bool,
    shown: String,
}

#[derive(Clone, Default, PartialEq, Debug)]
pub struct Shown {
    pub warnings: usize,
    pub text: String,
}

static STATE: Mutex<State> = Mutex::new(State { json: false, color: false, errors: 0, warnings: 0, first_error: None, internal: false, shown: String::new() });

fn state() -> std::sync::MutexGuard<'static, State> {
    STATE.lock().unwrap_or_else(|e| e.into_inner())
}

pub fn configure(json: bool, color: Color) {
    let wanted = match color {
        Color::Always => true,
        Color::Never => false,
        Color::Auto => std::io::stderr().is_terminal() && std::env::var_os("NO_COLOR").is_none_or(|v| v.is_empty()) && std::env::var_os("TERM").is_none_or(|t| t != "dumb"),
    };
    let mut s = state();
    s.json = json;
    s.color = wanted && !json;
}

fn write(text: &str) {
    let _ = std::io::stderr().write_all(text.as_bytes());
}

pub fn failure(message: &str) {
    let s = state();
    if s.json {
        return write(&(render::json_message("error", message) + "\n"));
    }
    let (red, off) = if s.color { ("\x1b[1;31m", "\x1b[0m") } else { ("", "") };
    write(&format!("{red}error{off}: {message}\n"));
}

pub fn arrange(diags: Vec<Diag>) -> Vec<Diag> {
    let mut diags: Vec<Diag> = diags.into_iter().map(Diag::without_marks).collect();
    diags.sort_by(|a, b| (a.span, a.severity, a.code, &a.msg).cmp(&(b.span, b.severity, b.code, &b.msg)));
    diags.dedup_by(|a, b| (a.span, a.code, &a.msg) == (b.span, b.code, &b.msg));
    diags
}

pub fn report(diags: Vec<Diag>, sources: &SourceMap) -> bool {
    if diags.is_empty() {
        return false;
    }
    let diags = arrange(diags);
    let mut s = state();
    let mut out = String::new();
    for d in &diags {
        let shown = s.json || s.errors + s.warnings < MOST_SHOWN;
        if d.is_error() {
            s.errors += 1;
            s.first_error.get_or_insert(d.code);
            s.internal |= d.code == INTERNAL;
        } else {
            s.warnings += 1;
        }
        if shown {
            out += &if s.json { d.json(sources) } else { d.render(sources, s.color) };
            out.push('\n');
        }
    }
    write(&out);
    s.shown += &out;
    diags.iter().any(|d| d.is_error())
}

pub fn style() -> u64 {
    let s = state();
    s.json as u64 | (s.color as u64) << 1
}

pub fn shown() -> Shown {
    let s = state();
    Shown { warnings: s.warnings, text: s.shown.clone() }
}

pub fn show_again(shown: &Shown) {
    write(&shown.text);
    state().warnings += shown.warnings;
}

fn count(n: usize, what: &str) -> String {
    format!("{n} {what}{}", if n == 1 { "" } else { "s" })
}

pub fn summarize() {
    let s = state();
    let total = s.errors + s.warnings;
    if s.json || total == 0 {
        return;
    }
    let hidden = if total > MOST_SHOWN { format!("... and {} more\n\n", total - MOST_SHOWN) } else { String::new() };
    let counts = match (s.errors, s.warnings) {
        (0, w) => count(w, "warning"),
        (e, 0) => count(e, "error"),
        (e, w) => format!("{}, {}", count(e, "error"), count(w, "warning")),
    };
    let more = s.first_error.map_or(String::new(), |code| format!("; `dream explain {code}` tells more"));
    write(&format!("{hidden}{counts}{more}\n"));
}

pub fn found_internal_error() -> bool {
    state().internal
}
