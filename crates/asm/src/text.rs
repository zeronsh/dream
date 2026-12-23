#[derive(Clone, PartialEq, Debug)]
pub enum Tok {
    Word(String),
    Int(i64),
    Float(f64),
    Sign(char),
    Shift(bool),
    End,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Bad {
    pub at: u32,
    pub message: String,
}
pub type R<T> = Result<T, Bad>;

pub fn bad<T>(at: u32, message: impl Into<String>) -> R<T> {
    Err(Bad { at, message: message.into() })
}

pub fn lines(text: &str) -> R<Vec<Vec<(Tok, u32)>>> {
    let b = text.as_bytes();
    let (mut i, mut all, mut line) = (0, vec![], vec![]);
    let is_word = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'.';
    while i < b.len() {
        let (c, at) = (b[i], i as u32);
        match c {
            b'\n' | b';' => {
                if !line.is_empty() {
                    all.push(std::mem::take(&mut line));
                }
                i += 1;
            }
            b' ' | b'\t' | b'\r' | b'`' => i += 1,
            b'/' if b.get(i + 1) == Some(&b'/') => i += b[i..].iter().position(|c| *c == b'\n').unwrap_or(b.len() - i),
            b'/' if b.get(i + 1) == Some(&b'*') => {
                let (mut depth, start) = (0, i);
                while depth > 0 || i == start {
                    match b.get(i..i + 2) {
                        Some(b"/*") => (depth, i) = (depth + 1, i + 2),
                        Some(b"*/") => (depth, i) = (depth - 1, i + 2),
                        Some(_) => i += 1,
                        None => return bad(at, "this comment is never closed"),
                    }
                }
            }
            b'0'..=b'9' => {
                let from = i;
                while i < b.len() && (is_word(b[i])) {
                    i += 1;
                }
                let t: String = text[from..i].replace('_', "");
                let n = match (t.strip_prefix("0x"), t.strip_prefix("0b"), t.strip_prefix("0o")) {
                    (Some(h), ..) => u64::from_str_radix(h, 16).ok(),
                    (_, Some(h), _) => u64::from_str_radix(h, 2).ok(),
                    (_, _, Some(h)) => u64::from_str_radix(h, 8).ok(),
                    _ => t.parse().ok(),
                };
                line.push((match (n, t.parse::<f64>()) {
                    (Some(n), _) => Tok::Int(n as i64),
                    (_, Ok(f)) if t.contains('.') => Tok::Float(f),
                    _ if t.starts_with("1to") => Tok::Word(t),
                    _ => return bad(at, format!("`{t}` is not a number")),
                }, at));
            }
            _ if is_word(c) => {
                let from = i;
                while i < b.len() && is_word(b[i]) {
                    i += 1;
                }
                line.push((Tok::Word(text[from..i].to_string()), at));
            }
            b'<' | b'>' if b.get(i + 1) == Some(&c) => {
                line.push((Tok::Shift(c == b'<'), at));
                i += 2;
            }
            b'[' | b']' | b'{' | b'}' | b'(' | b')' | b',' | b':' | b'+' | b'-' | b'*' | b'!' | b'#' | b'|' | b'&' | b'~' => {
                line.push((Tok::Sign(c as char), at));
                i += 1;
            }
            _ => return bad(at, format!("`{}` means nothing in assembly", text[i..].chars().next().unwrap_or(' '))),
        }
    }
    if !line.is_empty() {
        all.push(line);
    }
    Ok(all)
}

pub struct Line<'a> {
    toks: &'a [(Tok, u32)],
    i: usize,
    end: u32,
    consts: &'a [(String, i64)],
}
impl<'a> Line<'a> {
    pub fn new(toks: &'a [(Tok, u32)], consts: &'a [(String, i64)]) -> Line<'a> {
        let end = toks.last().map_or(0, |t| t.1 + 1);
        Line { toks, i: 0, end, consts }
    }
    pub fn peek(&self) -> &'a Tok {
        self.toks.get(self.i).map_or(&Tok::End, |t| &t.0)
    }
    pub fn after(&self, n: usize) -> &'a Tok {
        self.toks.get(self.i + n).map_or(&Tok::End, |t| &t.0)
    }
    pub fn at(&self) -> u32 {
        self.toks.get(self.i).map_or(self.end, |t| t.1)
    }
    pub fn bump(&mut self) -> &'a Tok {
        let t = self.peek();
        self.i += 1;
        t
    }
    pub fn is(&self, c: char) -> bool {
        *self.peek() == Tok::Sign(c)
    }
    pub fn eat(&mut self, c: char) -> bool {
        let yes = self.is(c);
        self.i += yes as usize;
        yes
    }
    pub fn expect(&mut self, c: char) -> R<()> {
        if self.eat(c) { Ok(()) } else { bad(self.at(), format!("expected `{c}`")) }
    }
    pub fn over(&self) -> bool {
        *self.peek() == Tok::End
    }
    pub fn word(&self) -> Option<&'a str> {
        if let Tok::Word(w) = self.peek() { Some(w) } else { None }
    }
    pub fn constant(&self, w: &str) -> Option<i64> {
        self.consts.iter().find(|c| c.0 == w).map(|c| c.1)
    }
    pub fn at_number(&self) -> bool {
        match self.peek() {
            Tok::Int(_) | Tok::Float(_) | Tok::Sign('-' | '~' | '(' | '#') => true,
            Tok::Word(w) => self.constant(w).is_some(),
            _ => false,
        }
    }
    pub fn atom(&mut self) -> R<i64> {
        let at = self.at();
        match self.bump() {
            Tok::Int(n) => Ok(*n),
            Tok::Sign('-') => Ok(self.atom()?.wrapping_neg()),
            Tok::Sign('~') => Ok(!self.atom()?),
            Tok::Sign('(') => {
                let n = self.number()?;
                self.expect(')')?;
                Ok(n)
            }
            Tok::Word(w) => match self.constant(w) {
                Some(n) => Ok(n),
                None => bad(at, format!("`{w}` is not a constant")),
            },
            _ => bad(at, "expected a number"),
        }
    }
    pub fn product(&mut self) -> R<i64> {
        let mut n = self.atom()?;
        while self.eat('*') {
            n = n.wrapping_mul(self.atom()?);
        }
        Ok(n)
    }
    pub fn number(&mut self) -> R<i64> {
        let mut n = self.product()?;
        loop {
            n = match self.peek() {
                Tok::Sign('+') => {
                    self.bump();
                    n.wrapping_add(self.product()?)
                }
                Tok::Sign('-') => {
                    self.bump();
                    n.wrapping_sub(self.product()?)
                }
                Tok::Sign('|') => {
                    self.bump();
                    n | self.product()?
                }
                Tok::Sign('&') => {
                    self.bump();
                    n & self.product()?
                }
                Tok::Shift(left) => {
                    self.bump();
                    let by = self.product()? as u32;
                    if *left { n.wrapping_shl(by) } else { n.wrapping_shr(by) }
                }
                _ => return Ok(n),
            }
        }
    }
}
