use crate::scan::{self, Cache};
use dream_ast::token::{self, Token, TokenKind, TokenRange};
use dream_base::{Diag, Span, Symbol, sym};
use TokenKind::*;

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum Class {
    Single,
    Word,
    Digit,
    Blank,
    Open,
    Close,
    Quote,
    Tick,
    Slash,
    Colon,
    Operator,
    Other,
}
static CLASS: [Class; 256] = {
    let mut t = [Class::Other; 256];
    let mut i = 0;
    while i < 256 {
        t[i] = match i as u8 {
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => Class::Word,
            b'0'..=b'9' => Class::Digit,
            b' ' | b'\t' | b'\r' | b'\n' => Class::Blank,
            b'(' | b'[' | b'{' => Class::Open,
            b')' | b']' | b'}' => Class::Close,
            b'"' => Class::Quote,
            b'\'' => Class::Tick,
            b'/' => Class::Slash,
            b':' => Class::Colon,
            b',' | b';' | b'?' | b'@' | b'$' | b'#' | b'~' => Class::Single,
            b'.' | b'=' | b'!' | b'<' | b'>' | b'+' | b'-' | b'*' | b'%' | b'&' | b'|' | b'^' => Class::Operator,
            _ => Class::Other,
        };
        i += 1;
    }
    t
};
static SINGLE: [TokenKind; 256] = {
    let mut t = [Unknown; 256];
    t[b'(' as usize] = LParen;
    t[b')' as usize] = RParen;
    t[b'[' as usize] = LBracket;
    t[b']' as usize] = RBracket;
    t[b'{' as usize] = LBrace;
    t[b'}' as usize] = RBrace;
    t[b',' as usize] = Comma;
    t[b';' as usize] = Semi;
    t[b':' as usize] = Colon;
    t[b'?' as usize] = Question;
    t[b'@' as usize] = At;
    t[b'$' as usize] = Dollar;
    t[b'#' as usize] = Hash;
    t[b'~' as usize] = Tilde;
    t
};

const MAX_INTERPOLATION: u32 = 32;

fn is_word(c: u8) -> bool {
    matches!(CLASS[c as usize], Class::Word | Class::Digit)
}

pub struct Lexed {
    pub tokens: Vec<Token>,
    pub sites: Vec<u32>,
    pub diags: Vec<Diag>,
    pub damaged: Span,
    pub strays: u32,
    pub resumes: Option<u32>,
}

impl Lexed {
    pub fn is_whole(&self) -> bool {
        self.diags.is_empty() && self.damaged.is_none()
    }
}

struct Lexer<'a> {
    src: &'a str,
    b: &'a [u8],
    n: usize,
    i: usize,
    base: u32,
    nl: bool,
    ws: bool,
    out: Vec<Token>,
    sites: Vec<u32>,
    diags: Vec<Diag>,
    buf: String,
    open: Vec<u32>,
    unbalanced: bool,
    endless: Option<u32>,
    depth: u32,
    cache: Box<Cache>,
}

pub fn lex(src: &str, base: u32) -> Lexed {
    lex_into(Vec::with_capacity(most_tokens(src)), src, base)
}

pub struct Inside {
    pub tokens: Vec<Token>,
    pub range: TokenRange,
}

pub const BEFORE_INSIDE: u32 = 3;

pub fn lex_inside_a_macro(src: &str, base: u32) -> Option<Inside> {
    const HEAD: &str = "m!{";
    let lexed = lex(&format!("{HEAD}{src}\n}}"), base - BEFORE_INSIDE);
    let close = lexed.tokens.len().checked_sub(2)?;
    let is_whole = close >= HEAD.len() && lexed.tokens[2].close_index() == close && !lexed.diags.iter().any(Diag::is_error);
    is_whole.then(|| Inside { range: TokenRange { start: HEAD.len() as u32, end: close as u32 }, tokens: lexed.tokens })
}

pub fn most_tokens(src: &str) -> usize {
    src.len() / 3 + 16
}

pub fn lex_into(out: Vec<Token>, src: &str, base: u32) -> Lexed {
    let bytes = scan::padded(src);
    let mut l = Lexer {
        src,
        b: &bytes,
        n: src.len(),
        i: 0,
        base,
        nl: true,
        ws: true,
        out,
        sites: vec![],
        diags: vec![],
        buf: String::new(),
        open: Vec::with_capacity(64),
        unbalanced: false,
        endless: None,
        depth: 0,
        cache: Cache::take(src.len()),
    };
    l.run(false);
    l.nl = true;
    l.i = src.len();
    l.push(Eof, src.len(), sym::EMPTY);
    let (damaged, strays, resumes) = if let Some(at) = l.endless {
        let n = l.out.len();
        let (_, strays) = token::link_and_count(&mut l.out, 0..n);
        (Span::new(at, u32::MAX), l.count_hidden(strays), None)
    } else if l.unbalanced || !l.open.is_empty() {
        l.explain_brackets()
    } else {
        (Span::NONE, 0, None)
    };
    l.cache.give_back();
    let lexed = Lexed { tokens: l.out, sites: l.sites, diags: l.diags, damaged, strays, resumes };
    scan::recycle(bytes);
    lexed
}

impl Lexer<'_> {
    #[inline(always)]
    fn at(&self, k: usize) -> u8 {
        debug_assert!(self.i + k < self.b.len());
        unsafe { *self.b.get_unchecked(self.i + k) }
    }
    fn ptr(&self) -> *const u8 {
        debug_assert!(self.i <= self.n);
        unsafe { self.b.as_ptr().add(self.i) }
    }
    #[inline(always)]
    fn push_raw(&mut self, kind: TokenKind, start: usize, val: u32) {
        self.out.push(Token { lo: self.base + start as u32, hi: self.base + self.i as u32, val, kind, nl: self.nl, ws: self.ws });
        self.nl = false;
        self.ws = false;
    }
    #[inline(always)]
    fn push(&mut self, kind: TokenKind, start: usize, s: Symbol) {
        self.push_raw(kind, start, s.0);
    }
    #[cold]
    fn err(&mut self, start: usize, code: &'static str, msg: impl Into<String>) {
        let mut end = self.i.max(start + 1).min(self.n);
        while !self.src.is_char_boundary(end) {
            end += 1;
        }
        let sp = Span::new(self.base + start as u32, self.base + end as u32);
        self.diags.push(Diag::error(code, sp, msg));
    }
    #[cold]
    fn explain_brackets(&mut self) -> (Span, u32, Option<u32>) {
        let n = self.out.len();
        let (Some(i), strays) = token::link_and_count(&mut self.out, 0..n) else { return (Span::NONE, 0, None) };
        let t = self.out[i];
        if !t.kind.is_open() {
            self.diags.push(Diag::error("E0001", t.span(), format!("this `{}` closes nothing", t.kind.text())));
            let end = self.out[i + 1..].iter().find(|t| t.nl).map_or(t.hi, |t| t.lo);
            return (Span::new(t.lo, end), strays, None);
        }
        let mut d = Diag::error("E0001", t.span(), format!("this `{}` is never closed", t.kind.text()));
        let mut end = u32::MAX;
        let mut resumes = None;
        if let Some(j) = self.suspect_line(i) {
            d = d.label(self.out[j].span(), format!("the `{}` seems to be missing before this", t.kind.closer().text()));
            self.out[i].val = j as u32 - 1;
            let mut k = j;
            while self.out[k].kind.is_open() || !self.out[k].kind.is_close() && self.out[k].kind != Eof {
                k = if self.out[k].kind.is_open() { self.out[k].close_index().min(n - 2) + 1 } else { k + 1 };
            }
            end = if self.out[k].kind == Eof { self.out[j].lo } else { self.out[k].hi };
            resumes = (strays == 1 && self.out[k].kind == Eof).then_some(j as u32);
        }
        self.diags.push(d);
        (Span::new(t.lo, end), strays, resumes)
    }
    #[cold]
    fn count_hidden(&self, strays: u32) -> u32 {
        let out = &self.out;
        let open: Vec<usize> = (0..out.len()).filter(|i| out[*i].kind.is_open() && out[*i].val == out.len() as u32).collect();
        let starts_a_line = |i: &usize| (0..=*i).rev().find(|j| out[*j].nl).is_some_and(|j| self.column(out[j]) == 0);
        let are_around = strays as usize == open.len() && (open.is_empty() || open.iter().rposition(starts_a_line) == Some(0));
        if are_around { 0 } else { strays + 1 }
    }
    fn column(&self, t: Token) -> usize {
        let at = (t.lo - self.base) as usize;
        at - self.b[..at].iter().rposition(|c| *c == b'\n').map_or(0, |p| p + 1)
    }
    fn suspect_line(&self, open: usize) -> Option<usize> {
        let first = (0..=open).rev().find(|j| self.out[*j].nl)?;
        let indent = self.column(self.out[first]);
        (open + 1..self.out.len() - 1).find(|j| {
            let t = self.out[*j];
            t.nl && !t.kind.is_close() && !t.kind.is_open() && self.column(t) <= indent
        })
    }

    fn run(&mut self, interp: bool) {
        let floor = self.open.len();
        let text = self.b.as_ptr();
        let base = self.base;
        let mut i = self.i;
        let mut nl = self.nl;
        let mut ws = self.ws;
        macro_rules! byte {
            ($k:expr) => {{
                debug_assert!($k < self.b.len());
                unsafe { *text.add($k) }
            }};
        }
        macro_rules! emit {
            ($kind:expr, $len:expr, $val:expr) => {{
                let t = Token { lo: base + i as u32, hi: base + (i + $len) as u32, val: $val, kind: $kind, nl, ws };
                i += $len;
                self.out.push(t);
                nl = false;
                ws = false;
            }};
        }
        macro_rules! slowly {
            ($e:expr) => {{
                self.i = i;
                self.nl = nl;
                self.ws = ws;
                let r = $e;
                i = self.i;
                nl = self.nl;
                ws = self.ws;
                r
            }};
        }
        loop {
            let one = byte!(i) == b' ';
            i += one as usize;
            ws |= one;
            let c = byte!(i);
            match CLASS[c as usize] {
                Class::Blank => {
                    let (n, line) = unsafe { scan::blank_run(text.add(i)) };
                    i += n;
                    nl |= line;
                    ws = true;
                }
                Class::Word => {
                    let n = unsafe { scan::word_len(text.add(i)) };
                    if n >= 16 {
                        slowly!(self.long_word());
                        continue;
                    }
                    if n == 1 && matches!(byte!(i + 1), b'"' | b'\'' | b'#') && slowly!(self.prefixed_string(c)) {
                        continue;
                    }
                    let (y, k) = unsafe { self.cache.short(text.add(i), n) };
                    emit!(k, n, y.0);
                }
                Class::Digit => {
                    let n = unsafe { scan::word_len(text.add(i)) };
                    let after = byte!(i + n);
                    if n >= 16 || after == b'.' && byte!(i + n + 1).is_ascii_digit() || matches!(after, b'+' | b'-') && matches!(byte!(i + n - 1), b'e' | b'E') {
                        slowly!(self.number());
                        continue;
                    }
                    let (y, k) = unsafe { self.cache.short(text.add(i), n) };
                    emit!(k, n, y.0);
                }
                Class::Single => {
                    if c == b'@' {
                        self.sites.push(self.out.len() as u32);
                    }
                    emit!(SINGLE[c as usize], 1, sym::EMPTY.0);
                }
                Class::Open => {
                    let at = self.out.len() as u32;
                    if c == b'{' && self.out.last().is_some_and(|t| t.kind == Bang) {
                        self.sites.push(at - 1);
                    }
                    if c == b'(' && matches!(self.out[..], [.., test, name] if name.kind == Str && test.kind == Ident && test.sym() == sym::TEST) {
                        self.sites.push(at - 2);
                    }
                    self.open.push(at);
                    emit!(SINGLE[c as usize], 1, u32::MAX);
                }
                Class::Close => {
                    if interp && c == b'}' && !self.open[floor..].iter().any(|o| self.out[*o as usize].kind == LBrace) {
                        self.unbalanced |= self.open.len() > floor;
                        self.open.truncate(floor);
                        break;
                    }
                    let kind = SINGLE[c as usize];
                    let at = self.out.len() as u32;
                    emit!(kind, 1, sym::EMPTY.0);
                    match self.open.last() {
                        Some(&o) if self.open.len() > floor && self.out[o as usize].kind.closer() == kind => {
                            self.out[o as usize].val = at;
                            self.open.pop();
                        }
                        _ => self.mismatch(kind, floor),
                    }
                }
                Class::Quote => {
                    let n = unsafe { scan::plain_run(text.add(i + 1)) };
                    if byte!(i + 1 + n) != b'"' {
                        slowly!(self.string(i));
                        continue;
                    }
                    let y = if n <= 16 { unsafe { self.cache.short(text.add(i + 1), n).0 } } else { self.cache.long(&self.src[i + 1..i + 1 + n]) };
                    emit!(Str, n + 2, y.0);
                }
                Class::Tick => slowly!(self.quote_char(i, false)),
                Class::Slash => match byte!(i + 1) {
                    b'/' if !ws && self.out.last().is_some_and(|t| t.kind == Colon) && self.in_macro() => {
                        emit!(Slash, 1, sym::EMPTY.0);
                        emit!(Slash, 1, sym::EMPTY.0);
                    }
                    b'/' => i = unsafe { scan::to_newline(text.add(i)).offset_from(text) as usize }.min(self.n),
                    b'*' => slowly!(self.block_comment()),
                    b'=' => emit!(SlashEq, 2, sym::EMPTY.0),
                    _ => emit!(Slash, 1, sym::EMPTY.0),
                },
                Class::Colon => {
                    if interp && self.open.len() == floor {
                        slowly!(self.format_spec());
                        break;
                    }
                    emit!(Colon, 1, sym::EMPTY.0);
                }
                Class::Operator => {
                    let (k, n) = operator(c, byte!(i + 1), byte!(i + 2));
                    emit!(k, n, sym::EMPTY.0);
                }
                Class::Other => {
                    if i >= self.n {
                        break;
                    }
                    slowly!(self.unknown());
                }
            }
        }
        self.i = i;
        self.nl = nl;
        self.ws = ws;
    }
    #[cold]
    fn in_macro(&self) -> bool {
        self.open.iter().any(|o| *o > 0 && self.out[*o as usize].kind == LBrace && self.out[*o as usize - 1].kind == Bang)
    }
    fn format_spec(&mut self) {
        self.i += 1;
        let st = self.i;
        while !matches!(self.at(0), b'}' | b'"' | b'\n' | 0) {
            self.i += 1;
        }
        let spec = self.cache.any(&self.src[st..self.i]);
        self.push(FmtSpec, st, spec);
    }
    #[cold]
    fn unknown(&mut self) {
        let s = self.i;
        self.i += self.src[s..].chars().next().map_or(1, |c| c.len_utf8());
        let text = &self.src[s..self.i];
        if text != "\u{feff}" || s != 0 {
            self.push(Unknown, s, Symbol::intern(text));
        }
    }
    #[cold]
    fn mismatch(&mut self, kind: TokenKind, floor: usize) {
        self.unbalanced = true;
        if let Some(p) = self.open[floor..].iter().rposition(|o| self.out[*o as usize].kind.closer() == kind) {
            self.open.truncate(floor + p);
        }
    }

    fn block_comment(&mut self) {
        let s = self.i;
        let mut depth = 0;
        while self.i < self.n {
            match (self.at(0), self.at(1)) {
                (b'/', b'*') => {
                    depth += 1;
                    self.i += 2;
                }
                (b'*', b'/') => {
                    depth -= 1;
                    self.i += 2;
                    if depth == 0 {
                        self.ws = true;
                        return;
                    }
                }
                (c, _) => {
                    self.nl |= c == b'\n';
                    self.i += 1;
                }
            }
        }
        self.i = self.n;
        self.err(s, "E0002", "this comment is never closed with `*/`");
    }

    #[cold]
    fn long_word(&mut self) {
        let s = self.i;
        while is_word(self.at(0)) {
            self.i += 1;
        }
        let text = &self.src[s..self.i];
        let y = self.cache.long(text);
        self.push(scan::kind_of(text.as_bytes(), y), s, y);
    }

    #[cold]
    fn number(&mut self) {
        let s = self.i;
        let digits = |l: &mut Self| {
            while l.at(0).is_ascii_digit() || l.at(0) == b'_' {
                l.i += 1;
            }
        };
        if self.at(0) == b'0' && matches!(self.at(1), b'x' | b'b' | b'o') {
            return self.long_word();
        }
        digits(self);
        let mut kind = Int;
        let after_dot = self.out.last().is_some_and(|t| t.kind == Dot) && !self.ws && !self.nl;
        if !after_dot && self.at(0) == b'.' && self.at(1).is_ascii_digit() {
            kind = Float;
            self.i += 1;
            digits(self);
        }
        if matches!(self.at(0), b'e' | b'E') && (self.at(1).is_ascii_digit() || matches!(self.at(1), b'+' | b'-') && self.at(2).is_ascii_digit()) {
            kind = Float;
            self.i += 2;
            digits(self);
        }
        let suf = self.i;
        while is_word(self.at(0)) {
            self.i += 1;
        }
        if matches!(&self.src[suf..self.i], "f16" | "f32" | "f64") {
            kind = Float;
        }
        let y = self.cache.any(&self.src[s..self.i]);
        self.push(kind, s, y);
    }

    fn prefixed_string(&mut self, c: u8) -> bool {
        let s = self.i;
        match (c, self.at(1)) {
            (b'b', b'"') => {
                self.i += 2;
                self.buf.clear();
                loop {
                    match self.at(0) {
                        b'"' => {
                            self.i += 1;
                            break;
                        }
                        _ if self.i >= self.n => {
                            self.err(s, "E0003", "this byte string is never closed");
                            break;
                        }
                        b'\\' => {
                            let ch = self.escape(true);
                            self.buf.push(ch);
                        }
                        c => {
                            self.buf.push(c as char);
                            self.i += 1;
                        }
                    }
                }
                let y = Symbol::intern(&self.buf);
                self.push(ByteStr, s, y);
                true
            }
            (b'b', b'\'') => {
                self.i += 1;
                self.quote_char(s, true);
                true
            }
            (b'r', b'"' | b'#') => {
                let mut n = 0;
                while self.at(1 + n) == b'#' {
                    n += 1;
                    if self.i + n + 1 >= self.n {
                        return false;
                    }
                }
                if self.at(1 + n) != b'"' {
                    return false;
                }
                self.i += 2 + n;
                let st = self.i;
                let close = format!("\"{}", "#".repeat(n));
                match self.src[st..].find(&close) {
                    Some(e) => {
                        self.i = st + e + close.len();
                        let y = Symbol::intern(&self.src[st..st + e]);
                        self.push(Str, s, y);
                    }
                    None => {
                        self.i = self.n;
                        self.err(s, "E0003", "this raw string is never closed");
                        let y = Symbol::intern(&self.src[st..]);
                        self.push(Str, s, y);
                    }
                }
                true
            }
            _ => false,
        }
    }

    fn escape(&mut self, bytes: bool) -> char {
        let s = self.i;
        let c = self.at(1);
        self.i += 2;
        let r = match c {
            b'n' => '\n',
            b'r' => '\r',
            b't' => '\t',
            b'0' => '\0',
            b'\\' | b'"' | b'\'' | b'{' | b'}' => c as char,
            b'x' => {
                let h = self.src.get(self.i..self.i + 2).and_then(|h| u8::from_str_radix(h, 16).ok());
                match h {
                    Some(v) if bytes || v < 128 => {
                        self.i += 2;
                        v as char
                    }
                    _ => {
                        self.err(s, "E0004", if bytes { "`\\x` needs two hexadecimal digits" } else { "`\\x` needs two hexadecimal digits up to `7f`; other characters are written `\\u{e9}`" });
                        '?'
                    }
                }
            }
            b'u' if !bytes && self.at(0) == b'{' => {
                let e = self.src[self.i..].find('}').map(|e| self.i + e);
                let v = e.and_then(|e| u32::from_str_radix(&self.src[self.i + 1..e], 16).ok()).and_then(char::from_u32);
                match v {
                    Some(v) => {
                        self.i = e.unwrap() + 1;
                        v
                    }
                    None => {
                        self.err(s, "E0004", "`\\u{..}` needs the hexadecimal number of a character");
                        '?'
                    }
                }
            }
            _ => {
                self.i = self.i.min(self.n);
                while !self.src.is_char_boundary(self.i) {
                    self.i += 1;
                }
                self.err(s, "E0004", "there is no such escape: a backslash is written `\\\\`, a character by its number `\\x1b` or `\\u{e9}`");
                '?'
            }
        };
        self.i = self.i.min(self.n);
        r
    }

    fn string(&mut self, start: usize) {
        self.i += 1;
        let mut buf = std::mem::take(&mut self.buf);
        buf.clear();
        let mut seg = start;
        let mut first = true;
        loop {
            let n = unsafe { scan::plain_run(self.ptr()) };
            buf.push_str(&self.src[self.i..self.i + n]);
            self.i += n;
            match self.at(0) {
                b'"' => {
                    self.i += 1;
                    let y = self.cache.any(&buf);
                    self.push(if first { Str } else { StrTail }, seg, y);
                    break;
                }
                b'\\' => buf.push(self.escape(false)),
                b'{' if self.depth == MAX_INTERPOLATION => {
                    let at = self.i;
                    self.i += 1;
                    self.err(at, "E0016", "strings are nested too deeply here");
                }
                b'{' => {
                    self.i += 1;
                    let y = self.cache.any(&buf);
                    buf.clear();
                    self.push(if first { StrHead } else { StrMid }, seg, y);
                    first = false;
                    self.depth += 1;
                    self.run(true);
                    self.depth -= 1;
                    seg = self.i;
                    if self.at(0) == b'}' {
                        self.i += 1;
                    } else {
                        self.open_brace(start);
                        self.push(StrTail, seg, sym::EMPTY);
                        break;
                    }
                }
                b'}' => {
                    let at = self.i;
                    self.i += 1;
                    self.err(at, "E0005", "a `}` in a string is written `\\}`");
                    if let Some(d) = self.diags.last_mut() {
                        d.fix.push((d.span, "\\}".into()));
                    }
                }
                c if self.i < self.n => {
                    buf.push(c as char);
                    self.i += 1;
                }
                _ => {
                    self.endless_string(start);
                    let y = Symbol::intern(&buf);
                    self.push(if first { Str } else { StrTail }, seg, y);
                    break;
                }
            }
        }
        self.buf = buf;
    }

    #[cold]
    fn open_brace(&mut self, start: usize) {
        if self.endless.is_some_and(|at| at <= self.base + start as u32) {
            return;
        }
        match self.first_inverted() {
            Some(first) => self.never_closed(first),
            None => self.err(start, "E0003", "a `{` in this string is never closed; a plain brace is written `\\{`"),
        }
    }
    #[cold]
    fn endless_string(&mut self, last: usize) {
        let start = self.first_inverted().unwrap_or(last);
        self.never_closed(start);
    }
    #[cold]
    fn never_closed(&mut self, start: usize) {
        let line = self.src[start..].lines().next().unwrap_or("").trim_end();
        let span = Span::new(self.base + start as u32, self.base + (start + line.len().max(1)) as u32);
        self.diags.retain(|d| d.span.lo < span.lo);
        self.diags.push(Diag::error("E0003", span, "this string is never closed"));
        self.endless = Some(span.lo);
    }
    #[cold]
    fn first_inverted(&self) -> Option<usize> {
        let mut open: Vec<(usize, bool)> = vec![];
        let mut first = None;
        for t in &self.out {
            let (lo, hi) = ((t.lo - self.base) as usize, (t.hi - self.base) as usize);
            if !matches!(t.kind, Str | ByteStr | StrHead | StrMid | StrTail) {
                continue;
            }
            let goes_on = self.b[lo..hi].contains(&b'\n');
            if matches!(t.kind, StrHead) {
                open.push((lo, goes_on));
                continue;
            }
            if matches!(t.kind, StrMid) {
                open.last_mut().into_iter().for_each(|o| o.1 |= goes_on);
                continue;
            }
            let (start, before) = if t.kind == StrTail { open.pop().unwrap_or((lo, false)) } else { (lo, false) };
            let follows_a_text = self.b[hi].is_ascii_whitespace() || b"),]}.<>:;=+|/?\0".contains(&self.b[hi]);
            if (goes_on || before) && !follows_a_text {
                first = Some(first.map_or(start, |f: usize| f.min(start)));
            }
        }
        first
    }

    fn quote_char(&mut self, start: usize, byte: bool) {
        let save = self.i;
        let told = self.diags.len();
        self.i += 1;
        let c = if self.at(0) == b'\\' {
            let c = self.escape(byte);
            let wrong = self.diags.len() > told;
            if wrong && self.in_macro() {
                self.diags.truncate(told);
                None
            } else {
                let rest = self.src[self.i..].bytes().take(8).position(|b| b == b'\'');
                self.i += rest.filter(|_| wrong).unwrap_or(0);
                Some(c)
            }
        } else {
            let c = self.src[self.i..].chars().next();
            self.i += c.map_or(0, |c| c.len_utf8());
            c.filter(|c| *c != '\n' && *c != '\'')
        };
        if let (Some(c), b'\'') = (c, self.at(0)) {
            self.i += 1;
            let mut t = [0u8; 4];
            let y = self.cache.any(c.encode_utf8(&mut t));
            if byte && c as u32 > 255 {
                self.err(start, "E0004", "a byte is a character up to `\\xff`");
            }
            return self.push(if byte { Byte } else { Char }, start, y);
        }
        self.i = save + 1;
        if !byte && CLASS[self.at(0) as usize] == Class::Word {
            let s = self.i;
            while is_word(self.at(0)) {
                self.i += 1;
            }
            let y = Symbol::intern(&self.src[s..self.i]);
            return self.push(Label, start, y);
        }
        self.push(Unknown, start, Symbol::intern("'"));
    }

}
#[inline]
fn operator(c: u8, d: u8, e: u8) -> (TokenKind, usize) {
        match c {
            b'.' if d != b'.' => (Dot, 1),
            b'.' => if e == b'=' { (DotDotEq, 3) } else { (DotDot, 2) },
            b'=' => match d {
                b'=' => (EqEq, 2),
                b'>' => (FatArrow, 2),
                _ => (Eq, 1),
            },
            b'!' => if d == b'=' { (Ne, 2) } else { (Bang, 1) },
            b'<' => match (d, e) {
                (b'<', b'=') => (ShlEq, 3),
                (b'<', b'%') => (ShlW, 3),
                (b'<', _) => (Shl, 2),
                (b'=', _) => (Le, 2),
                _ => (Lt, 1),
            },
            b'>' => match (d, e) {
                (b'>', b'=') => (ShrEq, 3),
                (b'>', b'%') => (ShrW, 3),
                (b'>', _) => (Shr, 2),
                (b'=', _) => (Ge, 2),
                _ => (Gt, 1),
            },
            b'+' => match (d, e) {
                (b'%', b'=') => (PlusWEq, 3),
                (b'%', _) => (PlusW, 2),
                (b'|', b'=') => (PlusSEq, 3),
                (b'|', e) if e != b'|' => (PlusS, 2),
                (b'=', _) => (PlusEq, 2),
                _ => (Plus, 1),
            },
            b'-' => match (d, e) {
                (b'>', _) => (Arrow, 2),
                (b'%', b'=') => (MinusWEq, 3),
                (b'%', _) => (MinusW, 2),
                (b'|', b'=') => (MinusSEq, 3),
                (b'|', e) if e != b'|' => (MinusS, 2),
                (b'=', _) => (MinusEq, 2),
                _ => (Minus, 1),
            },
            b'*' => match (d, e) {
                (b'%', b'=') => (StarWEq, 3),
                (b'%', _) => (StarW, 2),
                (b'=', _) => (StarEq, 2),
                _ => (Star, 1),
            },
            b'%' => if d == b'=' { (PercentEq, 2) } else { (Percent, 1) },
            b'&' => match d {
                b'&' => (AmpAmp, 2),
                b'=' => (AmpEq, 2),
                _ => (Amp, 1),
            },
            b'|' => match d {
                b'|' => (PipePipe, 2),
                b'=' => (PipeEq, 2),
                _ => (Pipe, 1),
            },
            _ => if d == b'=' { (CaretEq, 2) } else { (Caret, 1) },
        }
}
