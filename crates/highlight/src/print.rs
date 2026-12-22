use crate::{Class, Modifiers, Piece, Style};
use dream_base::json::Quoted;
use std::fmt::Write;

pub fn ansi(text: &str, pieces: &[Piece]) -> String {
    let mut out = String::with_capacity(text.len() * 2);
    let mut at = 0;
    for p in pieces {
        out.push_str(&text[at..p.range.start]);
        at = p.range.end;
        let mut codes = p.class.style().ansi().to_owned();
        for (modifier, code) in [(Modifiers::MUTABLE, "4"), (Modifiers::MOVED, "3")] {
            if p.modifiers.has(modifier) {
                codes += if codes.is_empty() { "" } else { ";" };
                codes += code;
            }
        }
        let piece = &text[p.range.clone()];
        if codes.is_empty() {
            out.push_str(piece);
            continue;
        }
        for (i, line) in piece.split('\n').enumerate() {
            out.push_str(if i > 0 { "\n" } else { "" });
            if !line.is_empty() {
                let _ = write!(out, "\x1b[{codes}m{line}\x1b[0m");
            }
        }
    }
    out.push_str(&text[at..]);
    out
}

fn escaped(text: &str, out: &mut String) {
    for c in text.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\r' => {}
            c => out.push(c),
        }
    }
}

fn rules(color: fn(Style) -> &'static str, indent: &str) -> String {
    let mut out = String::new();
    for class in Class::ALL.iter().filter(|c| c.style() != Style::Plain) {
        let _ = writeln!(out, "{indent}.dream .{} {{ color: {} }}", class.name(), color(class.style()));
    }
    out
}

pub fn html(title: &str, text: &str, pieces: &[Piece]) -> String {
    let mut out = String::from("<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<meta name=\"viewport\" content=\"width=device-width\">\n<title>");
    escaped(title, &mut out);
    out.push_str("</title>\n<style>\n:root { color-scheme: light dark }\nbody { margin: 0; background: #ffffff }\n");
    let _ = writeln!(out, ".dream {{ margin: 0; padding: 1.5rem; overflow-x: auto; color: {}; font: 14px/1.55 ui-monospace, \"SF Mono\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace; tab-size: 4 }}", Style::Plain.light());
    out.push_str(&rules(Style::light, ""));
    out.push_str(".dream .contract, .dream .effect, .dream .declaration.function, .dream .declaration.method, .dream .declaration.type { font-weight: 600 }\n");
    out.push_str(".dream .comment, .dream .moved { font-style: italic }\n.dream .mutable { text-decoration: underline; text-decoration-thickness: 1px; text-underline-offset: 3px }\n");
    out.push_str("@media (prefers-color-scheme: dark) {\n  body { background: #14181d }\n");
    let _ = writeln!(out, "  .dream {{ color: {} }}", Style::Plain.dark());
    out.push_str(&rules(Style::dark, "  "));
    out.push_str("}\n</style>\n</head>\n<body>\n<pre class=\"dream\"><code>");
    let mut at = 0;
    for p in pieces {
        escaped(&text[at..p.range.start], &mut out);
        at = p.range.end;
        if p.class == Class::Punctuation {
            escaped(&text[p.range.clone()], &mut out);
            continue;
        }
        let _ = write!(out, "<span class=\"{}", p.class.name());
        for m in p.modifiers.names() {
            let _ = write!(out, " {m}");
        }
        out.push_str("\">");
        escaped(&text[p.range.clone()], &mut out);
        out.push_str("</span>");
    }
    escaped(&text[at..], &mut out);
    out + "</code></pre>\n</body>\n</html>\n"
}

pub fn json(path: &str, checked: bool, text: &str, pieces: &[Piece]) -> String {
    let mut out = format!("{{\"file\":{},\"checked\":{checked},\"spans\":[", Quoted(path));
    let (mut line, mut start, mut at) = (1, 0, 0);
    for (i, p) in pieces.iter().enumerate() {
        for (n, _) in text[at..p.range.start].match_indices('\n') {
            line += 1;
            start = at + n + 1;
        }
        at = p.range.start;
        let column = text[start..at].chars().count() + 1;
        let _ = write!(out, "{}\n{{\"start\":{},\"end\":{},\"line\":{line},\"column\":{column},\"class\":\"{}\"", if i > 0 { "," } else { "" }, p.range.start, p.range.end, p.class.name());
        for (k, m) in p.modifiers.names().enumerate() {
            let _ = write!(out, "{}\"{m}\"", if k > 0 { "," } else { ",\"modifiers\":[" });
        }
        out.push_str(if p.modifiers == Modifiers::NONE { "}" } else { "]}" });
    }
    out + "\n]}\n"
}
