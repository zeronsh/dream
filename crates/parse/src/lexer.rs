use dream_ast::token::{self, Token, TokenKind};
use dream_base::{Diag, Span, Symbol, sym};
use TokenKind::*;

const IDENT: u8 = 1;
const DIGIT: u8 = 2;
const SPACE: u8 = 4;
const PLAIN: u8 = 8;
static CLASS: [u8; 256] = {
    let mut t = [0u8; 256];
    let mut i = 0;
    while i < 256 {
        let c = i as u8;
        if c.is_ascii_alphabetic() || c == b'_' {
            t[i] |= IDENT;
        }
        if c.is_ascii_digit() {
            t[i] |= DIGIT;
        }
        if matches!(c, b' ' | b'\t' | b'\r' | b'\n') {
            t[i] |= SPACE;
        }
        if !matches!(c, b'"' | b'\\' | b'{' | b'}' | b'\n') {
            t[i] |= PLAIN;
        }
        i += 1;
    }
    t
};

pub struct Lexer<'a> {
    src: &'a str,
    b: &'a [u8],
    i: usize,
    base: u32,
    nl: bool,
    ws: bool,
    pub out: Vec<Token>,
    pub diags: Vec<Diag>,
    buf: String,
}

pub fn lex(src: &str, base: u32) -> (Vec<Token>, Vec<Diag>) {
    let mut l = Lexer { src, b: src.as_bytes(), i: 0, base, nl: true, ws: true, out: Vec::with_capacity(src.len() / 4 + 8), diags: vec![], buf: String::new() };
    l.run(false);
    let end = src.len();
    l.push(Eof, end, sym::EMPTY);
    let n = l.out.len();
    if let Some(i) = token::link_brackets(&mut l.out, 0..n) {
        let t = l.out[i];
        let what = if t.kind.is_open() { "unclosed" } else { "unmatched" };
        l.diags.push(Diag::error("E0001", t.span(), format!("{what} `{}`", t.kind.text())));
    }
    (l.out, l.diags)
}

impl Lexer<'_> {
    #[inline]
    fn at(&self, k: usize) -> u8 {
        *self.b.get(self.i + k).unwrap_or(&0)
    }
    #[inline]
    fn push(&mut self, kind: TokenKind, start: usize, s: Symbol) {
        self.out.push(Token { lo: self.base + start as u32, hi: self.base + self.i as u32, val: s.0, kind, nl: self.nl, ws: self.ws });
        self.nl = false;
        self.ws = false;
    }
    fn err(&mut self, start: usize, code: &'static str, msg: impl Into<String>) {
        let sp = Span::new(self.base + start as u32, self.base + self.i.max(start + 1) as u32);
        self.diags.push(Diag::error(code, sp, msg));
    }

    fn run(&mut self, interp: bool) {
        let mut depth = 0u32;
        loop {
            let Some(&c) = self.b.get(self.i) else { return };
            let s = self.i;
            let cl = CLASS[c as usize];
            if cl & SPACE != 0 {
                self.nl |= c == b'\n';
                self.ws = true;
                self.i += 1;
                continue;
            }
            if cl & IDENT != 0 {
                if self.prefixed_string(c) {
                    continue;
                }
                self.ident();
                continue;
            }
            if cl & DIGIT != 0 {
                self.number();
                continue;
            }
            match c {
                b'/' if self.at(1) == b'/' => {
                    while self.i < self.b.len() && self.b[self.i] != b'\n' {
                        self.i += 1;
                    }
                }
                b'/' if self.at(1) == b'*' => self.block_comment(),
                b'"' => self.string(s),
                b'\'' => self.quote_char(s, false),
                b'{' => {
                    depth += 1;
                    self.i += 1;
                    self.push(LBrace, s, sym::EMPTY);
                }
                b'}' => {
                    if interp && depth == 0 {
                        return;
                    }
                    depth = depth.saturating_sub(1);
                    self.i += 1;
                    self.push(RBrace, s, sym::EMPTY);
                }
                b'(' | b'[' if interp => {
                    depth += 1;
                    self.punct(c, s);
                }
                b')' | b']' if interp => {
                    depth = depth.saturating_sub(1);
                    self.punct(c, s);
                }
                b':' if interp && depth == 0 => {
                    self.i += 1;
                    let st = self.i;
                    while !matches!(self.at(0), b'}' | b'"' | b'\n' | 0) {
                        self.i += 1;
                    }
                    let spec = Symbol::intern(&self.src[st..self.i]);
                    self.push(FmtSpec, st, spec);
                    return;
                }
                _ => self.punct(c, s),
            }
        }
    }

    fn block_comment(&mut self) {
        let s = self.i;
        let mut depth = 0;
        while self.i < self.b.len() {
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
        self.err(s, "E0002", "unterminated block comment");
    }

    fn ident(&mut self) {
        let s = self.i;
        while self.i < self.b.len() && CLASS[self.b[self.i] as usize] & (IDENT | DIGIT) != 0 {
            self.i += 1;
        }
        let y = Symbol::intern(&self.src[s..self.i]);
        let k = TokenKind::keyword(y).unwrap_or(Ident);
        self.push(k, s, y);
    }

    fn number(&mut self) {
        let s = self.i;
        let digits = |l: &mut Self, f: fn(u8) -> bool| {
            while f(l.at(0)) || l.at(0) == b'_' {
                l.i += 1;
            }
        };
        if self.at(0) == b'0' && matches!(self.at(1), b'x' | b'b' | b'o') {
            self.i += 2;
            digits(self, |c| c.is_ascii_hexdigit());
            while self.at(0).is_ascii_alphanumeric() {
                self.i += 1;
            }
            let y = Symbol::intern(&self.src[s..self.i]);
            return self.push(Int, s, y);
        }
        digits(self, |c| c.is_ascii_digit());
        let mut kind = Int;
        if self.at(0) == b'.' && self.at(1).is_ascii_digit() {
            kind = Float;
            self.i += 1;
            digits(self, |c| c.is_ascii_digit());
        }
        if matches!(self.at(0), b'e' | b'E') && (self.at(1).is_ascii_digit() || matches!(self.at(1), b'+' | b'-') && self.at(2).is_ascii_digit()) {
            kind = Float;
            self.i += 2;
            digits(self, |c| c.is_ascii_digit());
        }
        let suf = self.i;
        while CLASS[self.at(0) as usize] & (IDENT | DIGIT) != 0 {
            self.i += 1;
        }
        if matches!(&self.src[suf..self.i], "f32" | "f64") {
            kind = Float;
        }
        let y = Symbol::intern(&self.src[s..self.i]);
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
                        b'"' => break,
                        0 if self.i >= self.b.len() => {
                            self.err(s, "E0003", "unterminated byte string");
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
                self.i += 1;
                self.i = self.i.min(self.b.len());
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
                        self.i = self.b.len();
                        self.err(s, "E0003", "unterminated raw string");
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
                        self.err(s, "E0004", "invalid `\\x` escape");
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
                        self.err(s, "E0004", "invalid unicode escape");
                        '?'
                    }
                }
            }
            _ => {
                self.i = (self.i).min(self.b.len());
                while !self.src.is_char_boundary(self.i) {
                    self.i += 1;
                }
                self.err(s, "E0004", "unknown escape");
                '?'
            }
        };
        self.i = self.i.min(self.b.len());
        r
    }

    fn string(&mut self, start: usize) {
        self.i += 1;
        let mut buf = std::mem::take(&mut self.buf);
        buf.clear();
        let mut seg = start;
        let mut first = true;
        loop {
            let s = self.i;
            while self.i < self.b.len() && CLASS[self.b[self.i] as usize] & PLAIN != 0 {
                self.i += 1;
            }
            buf.push_str(&self.src[s..self.i]);
            match self.at(0) {
                b'"' => {
                    self.i += 1;
                    let y = Symbol::intern(&buf);
                    self.push(if first { Str } else { StrTail }, seg, y);
                    break;
                }
                b'\\' => buf.push(self.escape(false)),
                b'{' => {
                    self.i += 1;
                    let y = Symbol::intern(&buf);
                    buf.clear();
                    self.push(if first { StrHead } else { StrMid }, seg, y);
                    first = false;
                    self.run(true);
                    seg = self.i;
                    if self.at(0) == b'}' {
                        self.i += 1;
                    } else {
                        self.err(start, "E0003", "unterminated interpolation in string");
                        self.push(StrTail, seg, sym::EMPTY);
                        break;
                    }
                }
                b'\n' if self.i < self.b.len() => {
                    buf.push('\n');
                    self.i += 1;
                }
                b'}' => {
                    let at = self.i;
                    self.i += 1;
                    self.err(at, "E0005", "unescaped `}` in string; write `\\}`");
                }
                _ => {
                    self.err(start, "E0003", "unterminated string");
                    let y = Symbol::intern(&buf);
                    self.push(if first { Str } else { StrTail }, seg, y);
                    break;
                }
            }
        }
        self.buf = buf;
    }

    fn quote_char(&mut self, start: usize, byte: bool) {
        let save = self.i;
        self.i += 1;
        let c = if self.at(0) == b'\\' {
            Some(self.escape(byte))
        } else {
            let c = self.src[self.i..].chars().next();
            self.i += c.map_or(0, |c| c.len_utf8());
            c.filter(|c| *c != '\n' && *c != '\'')
        };
        if let (Some(c), b'\'') = (c, self.at(0)) {
            self.i += 1;
            let mut t = [0u8; 4];
            let y = Symbol::intern(c.encode_utf8(&mut t));
            if byte && c as u32 > 255 {
                self.err(start, "E0004", "byte literal out of range");
            }
            return self.push(if byte { Byte } else { Char }, start, y);
        }
        self.i = save + 1;
        if !byte && CLASS[self.at(0) as usize] & IDENT != 0 {
            let s = self.i;
            while CLASS[self.at(0) as usize] & (IDENT | DIGIT) != 0 {
                self.i += 1;
            }
            let y = Symbol::intern(&self.src[s..self.i]);
            return self.push(Label, start, y);
        }
        self.push(Unknown, start, Symbol::intern("'"));
    }

    fn punct(&mut self, c: u8, s: usize) {
        let (d, e) = (self.at(1), self.at(2));
        let (k, n) = match (c, d, e) {
            (b'(', ..) => (LParen, 1),
            (b')', ..) => (RParen, 1),
            (b'[', ..) => (LBracket, 1),
            (b']', ..) => (RBracket, 1),
            (b',', ..) => (Comma, 1),
            (b';', ..) => (Semi, 1),
            (b':', ..) => (Colon, 1),
            (b'.', b'.', b'=') => (DotDotEq, 3),
            (b'.', b'.', _) => (DotDot, 2),
            (b'.', ..) => (Dot, 1),
            (b'?', ..) => (Question, 1),
            (b'@', ..) => (At, 1),
            (b'$', ..) => (Dollar, 1),
            (b'#', ..) => (Hash, 1),
            (b'~', ..) => (Tilde, 1),
            (b'=', b'=', _) => (EqEq, 2),
            (b'=', b'>', _) => (FatArrow, 2),
            (b'=', ..) => (Eq, 1),
            (b'!', b'=', _) => (Ne, 2),
            (b'!', ..) => (Bang, 1),
            (b'<', b'<', b'=') => (ShlEq, 3),
            (b'<', b'<', b'%') => (ShlW, 3),
            (b'<', b'<', _) => (Shl, 2),
            (b'<', b'=', _) => (Le, 2),
            (b'<', ..) => (Lt, 1),
            (b'>', b'>', b'=') => (ShrEq, 3),
            (b'>', b'>', b'%') => (ShrW, 3),
            (b'>', b'>', _) => (Shr, 2),
            (b'>', b'=', _) => (Ge, 2),
            (b'>', ..) => (Gt, 1),
            (b'+', b'%', b'=') => (PlusWEq, 3),
            (b'+', b'%', _) => (PlusW, 2),
            (b'+', b'|', e) if e != b'|' => (PlusS, 2),
            (b'+', b'=', _) => (PlusEq, 2),
            (b'+', ..) => (Plus, 1),
            (b'-', b'>', _) => (Arrow, 2),
            (b'-', b'%', b'=') => (MinusWEq, 3),
            (b'-', b'%', _) => (MinusW, 2),
            (b'-', b'|', e) if e != b'|' => (MinusS, 2),
            (b'-', b'=', _) => (MinusEq, 2),
            (b'-', ..) => (Minus, 1),
            (b'*', b'%', b'=') => (StarWEq, 3),
            (b'*', b'%', _) => (StarW, 2),
            (b'*', b'=', _) => (StarEq, 2),
            (b'*', ..) => (Star, 1),
            (b'/', b'=', _) => (SlashEq, 2),
            (b'/', ..) => (Slash, 1),
            (b'%', b'=', _) => (PercentEq, 2),
            (b'%', ..) => (Percent, 1),
            (b'&', b'&', _) => (AmpAmp, 2),
            (b'&', b'=', _) => (AmpEq, 2),
            (b'&', ..) => (Amp, 1),
            (b'|', b'|', _) => (PipePipe, 2),
            (b'|', b'=', _) => (PipeEq, 2),
            (b'|', ..) => (Pipe, 1),
            (b'^', b'=', _) => (CaretEq, 2),
            (b'^', ..) => (Caret, 1),
            _ => {
                let n = self.src[self.i..].chars().next().map_or(1, |c| c.len_utf8());
                self.i += n;
                let y = Symbol::intern(&self.src[s..self.i]);
                return self.push(Unknown, s, y);
            }
        };
        self.i += n;
        self.push(k, s, sym::EMPTY);
    }
}
