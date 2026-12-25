use crate::symbol::Symbol;
use crate::token::{Token, TokenKind};
use std::fmt::Write;

pub fn base_name(s: Symbol) -> &'static str {
    let t = s.as_str();
    t.split_once('#').map_or(t, |p| p.0)
}
pub const TAKEN_BY: char = '^';
pub const ONLY_NAMED: char = '~';

pub fn names_without_right(s: Symbol) -> bool {
    s.as_str().split_once('#').is_some_and(|(_, home)| home.starts_with(ONLY_NAMED) || home.contains(TAKEN_BY))
}
pub fn as_written(s: Symbol) -> Symbol {
    match s.as_str().split_once(TAKEN_BY) {
        Some((first, _)) if first.contains('#') => Symbol::intern(first),
        _ => s,
    }
}
pub fn token_text(t: &Token) -> &'static str {
    use TokenKind::*;
    match t.kind {
        Ident | Label => base_name(t.sym()),
        Int | Float | Str | StrHead | StrMid | StrTail | FmtSpec | ByteStr | Char | Byte | Unknown => t.sym().as_str(),
        TokenKind::GroupOpen => "(",
        TokenKind::GroupClose => ")",
        k => k.text(),
    }
}
fn literal(k: TokenKind) -> bool {
    use TokenKind::*;
    matches!(k, Str | StrHead | StrMid | StrTail | FmtSpec | ByteStr | Char | Byte)
}
pub fn token_is(t: &Token, s: &str) -> bool {
    !literal(t.kind) && token_text(t) == s
}

fn escaped(o: &mut String, s: &str, quote: char, braces: bool) {
    for c in s.chars() {
        match c {
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            '\0' => o.push_str("\\0"),
            '\\' => o.push_str("\\\\"),
            '{' | '}' if braces => {
                o.push('\\');
                o.push(c);
            }
            c if c == quote => {
                o.push('\\');
                o.push(c);
            }
            c if (c as u32) < 32 || c as u32 == 127 => {
                let _ = write!(o, "\\x{:02x}", c as u32);
            }
            c => o.push(c),
        }
    }
}

pub fn write_token(o: &mut String, t: &Token) {
    use TokenKind::*;
    let s = token_text(t);
    match t.kind {
        Str => {
            o.push('"');
            escaped(o, s, '"', true);
            o.push('"');
        }
        StrHead => {
            o.push('"');
            escaped(o, s, '"', true);
            o.push('{');
        }
        StrMid => {
            o.push('}');
            escaped(o, s, '"', true);
            o.push('{');
        }
        StrTail => {
            o.push('}');
            escaped(o, s, '"', true);
            o.push('"');
        }
        FmtSpec => {
            o.push(':');
            o.push_str(s);
        }
        ByteStr => {
            o.push_str("b\"");
            for c in s.chars() {
                match c {
                    '"' | '\\' => {
                        o.push('\\');
                        o.push(c);
                    }
                    ' '..='~' => o.push(c),
                    c => {
                        let _ = write!(o, "\\x{:02x}", c as u32);
                    }
                }
            }
            o.push('"');
        }
        Char => {
            o.push('\'');
            escaped(o, s, '\'', false);
            o.push('\'');
        }
        Byte => {
            o.push_str("b'");
            escaped(o, s, '\'', false);
            o.push('\'');
        }
        Label => {
            o.push('\'');
            o.push_str(s);
        }
        _ => o.push_str(s),
    }
}
pub fn render(toks: &[Token]) -> String {
    let mut o = String::new();
    for (i, t) in toks.iter().enumerate() {
        if i > 0 && t.nl {
            o.push('\n');
        } else if i > 0 && t.ws {
            o.push(' ');
        }
        write_token(&mut o, t);
    }
    o
}

pub fn render_indented(toks: &[Token]) -> String {
    let mut o = String::new();
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate() {
        depth -= t.kind.is_close() as usize;
        if i > 0 && t.nl {
            o.push('\n');
            o.extend(std::iter::repeat_n("    ", depth));
        } else if i > 0 && t.ws {
            o.push(' ');
        }
        depth += t.kind.is_open() as usize;
        write_token(&mut o, t);
    }
    o
}
