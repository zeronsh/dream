use crate::scan;
use dream_base::hash::hash_bytes;
use dream_base::wide::{Bytes, LANES};
use std::ops::Range;

pub type Word = u64;

pub fn word(text: &str) -> Word {
    hash_bytes(text.as_bytes())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Fn,
    Macro,
    Struct,
    Alias,
    Enum,
    Const,
    Trait,
    Service,
    Impl,
    Law,
    Test,
    Call,
    Use,
    Foreign,
    Broken,
}

#[derive(Clone, Debug)]
pub struct Piece {
    pub lo: u32,
    pub hi: u32,
    pub kind: Kind,
    pub name: Word,
    pub is_pub: bool,
    pub names_impl: bool,
    pub inside: Range<u32>,
    pub members: Range<u32>,
    pub attributes: Range<u32>,
    pub of: Range<u32>,
}

#[derive(Clone, Debug)]
pub struct Part {
    pub lo: u32,
    pub hi: u32,
    pub word: Word,
}

#[derive(Clone, Debug)]
pub struct Leaf {
    pub path: Range<u32>,
    pub name: Word,
    pub lo: u32,
    pub hi: u32,
    pub item: u32,
}

#[derive(Clone, Debug)]
pub struct Group {
    pub lo: u32,
    pub hi: u32,
    pub leaves: Range<u32>,
}

#[derive(Default, Debug)]
pub struct Glance {
    pub root: Vec<Piece>,
    pub members: Vec<Piece>,
    pub words: Vec<(Word, bool)>,
    pub leaves: Vec<Leaf>,
    pub may_import_within: bool,
    pub parts: Vec<Part>,
    pub len: u32,
    pub groups: Vec<Group>,
}

type R<T> = Result<T, ()>;

struct Reader<'a> {
    b: &'a [u8],
    n: usize,
    i: usize,
    prefix: Vec<Part>,
    out: Glance,
}

impl Glance {
    pub fn broken(text: &str) -> Glance {
        let whole = Piece { lo: 0, hi: text.len() as u32, kind: Kind::Broken, name: 0, is_pub: false, names_impl: false, inside: 0..0, members: 0..0, attributes: 0..0, of: 0..0 };
        Glance { root: vec![whole], len: text.len() as u32, ..Glance::default() }
    }
    pub fn path(&self, leaf: &Leaf) -> &[Part] {
        &self.parts[leaf.path.start as usize..leaf.path.end as usize]
    }
}

pub fn glance(text: &str) -> Option<Glance> {
    let bytes = scan::padded(text);
    let out = glance_at(&bytes, text);
    scan::recycle(bytes);
    out
}

pub fn read<T, E>(read: impl FnOnce(&mut Vec<u8>) -> Result<(), E>, look: impl FnOnce(Result<&str, std::str::Utf8Error>, Option<Glance>) -> T) -> Result<T, E> {
    let mut bytes = scan::empty();
    let done = read(&mut bytes);
    let n = bytes.len();
    bytes.extend_from_slice(&[0; scan::PAD]);
    let out = done.map(|()| {
        let text = std::str::from_utf8(&bytes[..n]);
        look(text, text.ok().and_then(|text| glance_at(&bytes, text)))
    });
    scan::recycle(bytes);
    out
}

fn glance_at(padded: &[u8], text: &str) -> Option<Glance> {
    if text.len() >= u32::MAX as usize {
        return None;
    }
    let mut r = Reader { b: padded, n: text.len(), i: text.len() - crate::past_marks(text).1.len(), prefix: vec![], out: Glance { len: text.len() as u32, ..Glance::default() } };
    let is_read = r.items(false).is_ok() && r.i >= r.n;
    r.out.may_import_within = is_read && r.may_import_within();
    is_read.then_some(r.out)
}

fn is_word(c: u8) -> bool {
    c == b'_' || c.is_ascii_alphanumeric()
}

impl Reader<'_> {
    #[inline(always)]
    fn at(&self, k: usize) -> u8 {
        debug_assert!(k < scan::PAD);
        if self.i <= self.n { unsafe { *self.b.get_unchecked(self.i + k) } } else { 0 }
    }
    fn text(&self, r: Range<usize>) -> &[u8] {
        &self.b[r]
    }

    fn blanks(&mut self) -> R<bool> {
        self.i += (self.at(0) == b' ') as usize;
        if self.at(0) > b' ' && self.at(0) != b'/' {
            return Ok(false);
        }
        let mut is_new_line = false;
        while self.i < self.n {
            match self.at(0) {
                b' ' | b'\t' | b'\r' | b'\n' => {
                    let (n, line) = unsafe { scan::blank_run(self.b.as_ptr().add(self.i)) };
                    self.i += n;
                    is_new_line |= line;
                }
                b'/' if self.at(1) == b'/' => self.line_comment()?,
                b'/' if self.at(1) == b'*' => is_new_line |= self.block_comment()?,
                _ => break,
            }
        }
        Ok(is_new_line)
    }
    fn line_comment(&mut self) -> R<()> {
        if self.i > 0 && self.b[self.i - 1] == b':' {
            return Err(());
        }
        self.i = unsafe { scan::to_newline(self.b.as_ptr().add(self.i)).offset_from(self.b.as_ptr()) as usize }.min(self.n);
        Ok(())
    }
    fn block_comment(&mut self) -> R<bool> {
        let (mut depth, mut is_new_line) = (0, false);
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
                        return Ok(is_new_line);
                    }
                }
                (c, _) => {
                    is_new_line |= c == b'\n';
                    self.i += 1;
                }
            }
        }
        Err(())
    }

    fn word(&mut self) -> Range<usize> {
        let from = self.i;
        while self.i < self.n {
            let n = unsafe { scan::word_len(self.b.as_ptr().add(self.i)) };
            self.i += n;
            if n < LANES {
                break;
            }
        }
        from..self.i
    }

    fn tick(&mut self) -> R<()> {
        self.i += 1;
        if self.at(0) == b'\\' {
            self.escape()?;
            if self.at(0) != b'\'' {
                return Err(());
            }
            self.i += 1;
            return Ok(());
        }
        let len = match self.at(0) {
            b'\n' | b'\'' => return Ok(()),
            0..0x80 => 1,
            0x80..0xe0 => 2,
            0xe0..0xf0 => 3,
            _ => 4,
        };
        if self.at(len) == b'\'' {
            self.i += len + 1;
        }
        Ok(())
    }
    fn escape(&mut self) -> R<()> {
        let is_long = self.at(1) == b'u' && self.at(2) == b'{';
        self.i += 2;
        while is_long && self.at(0) != b'}' {
            if self.i >= self.n || self.at(0) == b'"' {
                return Err(());
            }
            self.i += 1;
        }
        self.i += is_long as usize;
        if self.i <= self.n { Ok(()) } else { Err(()) }
    }

    fn string(&mut self) -> R<()> {
        let hashes = self.b[..self.i].iter().rev().take_while(|c| **c == b'#').count();
        let before = |k: usize| self.i.checked_sub(hashes + k).map_or(0, |i| self.b[i]);
        let prefix = if is_word(before(2)) { 0 } else { before(1) };
        self.i += 1;
        match prefix {
            b'r' => {
                while self.i < self.n {
                    if self.at(0) == b'"' && self.b[self.i + 1..].iter().take(hashes).filter(|c| **c == b'#').count() == hashes {
                        self.i += 1 + hashes;
                        return Ok(());
                    }
                    self.i += 1;
                }
                Err(())
            }
            b'b' if hashes == 0 => {
                while self.i < self.n {
                    match self.at(0) {
                        b'"' => {
                            self.i += 1;
                            return Ok(());
                        }
                        b'\\' => self.i += 2,
                        _ => self.i += 1,
                    }
                }
                Err(())
            }
            _ => self.plain_string(0),
        }
    }
    fn plain_string(&mut self, depth: usize) -> R<()> {
        loop {
            self.i += unsafe { scan::plain_run(self.b.as_ptr().add(self.i)) };
            if self.i >= self.n || depth > 32 {
                return Err(());
            }
            match self.at(0) {
                b'"' => {
                    self.i += 1;
                    return Ok(());
                }
                b'\\' => self.escape()?,
                b'{' => {
                    self.i += 1;
                    self.interpolation(depth)?;
                }
                b'}' => return Err(()),
                _ => self.i += 1,
            }
        }
    }
    fn interpolation(&mut self, depth: usize) -> R<()> {
        let (mut open, mut braces) = (0usize, 0usize);
        while self.i < self.n {
            match self.at(0) {
                b'}' if braces == 0 => {
                    self.i += 1;
                    return if open == 0 { Ok(()) } else { Err(()) };
                }
                b':' if open == 0 => {
                    while !matches!(self.at(0), b'}' | b'"' | b'\n' | 0) {
                        self.i += 1;
                    }
                    if self.at(0) != b'}' {
                        return Err(());
                    }
                    self.i += 1;
                    return Ok(());
                }
                c @ (b'(' | b'[' | b'{') => {
                    open += 1;
                    braces += (c == b'{') as usize;
                    self.i += 1;
                }
                c @ (b')' | b']' | b'}') => {
                    open = open.checked_sub(1).ok_or(())?;
                    braces -= (c == b'}') as usize;
                    self.i += 1;
                }
                b'"' if matches!(self.b[self.i - 1], b'r' | b'b' | b'#') => self.string()?,
                b'"' => {
                    self.i += 1;
                    self.plain_string(depth + 1)?;
                }
                b'\'' => self.tick()?,
                b'/' if matches!(self.at(1), b'/' | b'*') => return Err(()),
                _ => self.i += 1,
            }
        }
        Err(())
    }

    fn one(&mut self) -> R<()> {
        match self.at(0) {
            b'"' => self.string(),
            b'\'' => self.tick(),
            b'(' | b'[' => self.block::<true>(),
            b'{' => self.block::<false>(),
            b')' | b']' | b'}' => Err(()),
            _ => {
                self.i += 1;
                Ok(())
            }
        }
    }
    fn block<const ANY: bool>(&mut self) -> R<()> {
        self.i += 1;
        let mut depth = 1usize;
        while self.i < self.n {
            let at = unsafe { self.b.as_ptr().add(self.i) };
            let (v, next) = unsafe { (Bytes::load(at), Bytes::load(at.add(1))) };
            let comment = v.equal(b'/').and(next.equal(b'/').or(next.equal(b'*')));
            let other = v.equal(b'"').or(v.equal(b'\'')).or(comment).lanes();
            let n = if other.any() { other.first() } else { LANES };
            let (mut open, mut close) = (v.equal(b'{'), v.equal(b'}'));
            if ANY {
                open = open.or(v.equal(b'(')).or(v.equal(b'['));
                close = close.or(v.equal(b')')).or(v.equal(b']'));
            }
            let (open, mut close) = (open.lanes().below(n), close.lanes().below(n));
            let closing = close.count();
            if closing >= depth {
                for closed in 1..=closing {
                    let end = close.first();
                    close = close.without_first();
                    if depth + open.below(end).count() == closed {
                        self.i += end + 1;
                        return Ok(());
                    }
                }
            }
            depth += open.count();
            depth -= closing;
            self.i += n;
            if n < LANES {
                match self.at(0) {
                    b'"' => self.string()?,
                    b'\'' => self.tick()?,
                    _ if self.at(1) == b'/' => self.line_comment()?,
                    _ => _ = self.block_comment()?,
                }
            }
        }
        Err(())
    }

    fn peek_word(&self, from: usize) -> (usize, &[u8]) {
        let start = from + self.b[from..].iter().take_while(|c| matches!(c, b' ' | b'\t')).count();
        let len = self.b[start..].iter().take_while(|c| is_word(**c)).count();
        (start, &self.b[start..start + len])
    }
    fn begins_an_item(&self) -> bool {
        if self.at(0) == b'@' {
            return true;
        }
        let (start, first) = self.peek_word(self.i);
        let (next, second) = self.peek_word(start + first.len());
        let is_name = second.first().is_some_and(|c| !c.is_ascii_digit());
        match first {
            b"fn" | b"struct" | b"enum" | b"trait" | b"service" | b"impl" | b"pub" => true,
            b"const" | b"use" | b"type" | b"macro" | b"foreign" | b"asm" | b"law" => is_name || self.b[next] == b'"' || self.b[next] == b'{',
            b"comptime" | b"ghost" => second == b"fn",
            b"linear" => second == b"struct",
            b"test" => self.b[next] == b'"',
            _ => false,
        }
    }
    fn is_complete(&self, end: usize) -> bool {
        let before = &self.b[..end];
        let word = &before[end - before.iter().rev().take_while(|c| is_word(**c)).count()..];
        match before[end - 1] {
            b'>' => before[end - 2] != b'-',
            b')' | b']' | b'}' | b'?' | b'"' | b'\'' | b'#' => true,
            _ => !word.is_empty() && !matches!(word, b"as" | b"mut" | b"move" | b"once" | b"static" | b"foreign"),
        }
    }
    fn begins_a_call(&self) -> bool {
        let mut at = self.i;
        loop {
            let len = self.b[at..].iter().take_while(|c| is_word(**c)).count();
            at += len;
            if len == 0 || self.b[at] != b'.' {
                break;
            }
            at += 1;
        }
        at > self.i && self.b[at] == b'!' && self.b[at + 1] != b'='
    }

    fn items(&mut self, within: bool) -> R<()> {
        loop {
            self.blanks()?;
            if self.i >= self.n {
                return if within { Err(()) } else { Ok(()) };
            }
            match self.at(0) {
                b'}' if within => return Ok(()),
                b';' => self.i += 1,
                _ => {
                    let piece = self.item(within)?;
                    if within { self.out.members.push(piece) } else { self.out.root.push(piece) }
                }
            }
        }
    }

    fn note(&mut self, r: Range<usize>, follows_a_dot: bool) {
        let w = hash_bytes(self.text(r));
        self.out.words.push((w, follows_a_dot));
    }
    fn words(&self) -> u32 {
        self.out.words.len() as u32
    }

    fn item(&mut self, within: bool) -> R<Piece> {
        let lo = self.i;
        let first = self.words();
        while self.at(0) == b'@' {
            self.i += 1;
            let name = self.word();
            if name.is_empty() {
                return Err(());
            }
            self.note(name, false);
            while self.at(0) == b'.' {
                self.i += 1;
                let name = self.word();
                self.note(name, true);
            }
            if self.at(0) == b'(' {
                self.block::<true>()?;
            }
            self.blanks()?;
        }
        let attributes = first..self.words();
        let mut piece = Piece { lo: lo as u32, hi: 0, kind: Kind::Fn, name: 0, is_pub: false, names_impl: false, inside: 0..0, members: 0..0, attributes, of: 0..0 };
        let mut w = self.word();
        if self.text(w.clone()) == b"pub" {
            piece.is_pub = true;
            self.blanks()?;
            if self.at(0) == b'(' {
                return Err(());
            }
            w = self.word();
        }
        let is_comptime = self.text(w.clone()) == b"comptime";
        if matches!(self.text(w.clone()), b"comptime" | b"ghost" | b"linear") {
            self.blanks()?;
            w = self.word();
        }
        let start = w.start;
        piece.kind = match self.text(w) {
            b"fn" => Kind::Fn,
            b"macro" => Kind::Macro,
            b"struct" => Kind::Struct,
            b"type" => Kind::Alias,
            b"enum" => Kind::Enum,
            b"const" => Kind::Const,
            b"trait" => Kind::Trait,
            b"service" => Kind::Service,
            b"impl" => Kind::Impl,
            b"use" => Kind::Use,
            b"foreign" | b"asm" => Kind::Foreign,
            b"law" => Kind::Law,
            b"test" => Kind::Test,
            _ => Kind::Call,
        };
        if within && !matches!(piece.kind, Kind::Fn | Kind::Alias | Kind::Const) {
            return Err(());
        }
        let is_done = match piece.kind {
            Kind::Use => {
                self.use_item(&mut piece)?;
                true
            }
            Kind::Call => {
                self.i = start;
                if !self.begins_a_call() {
                    return Err(());
                }
                piece.of.start = self.words();
                self.path(&[])?;
                piece.of.end = self.words();
                self.i += 1;
                self.blanks()?;
                if self.at(0) != b'{' {
                    return Err(());
                }
                self.block::<false>()?;
                true
            }
            Kind::Impl => {
                self.head_of_impl(&mut piece)?;
                false
            }
            Kind::Foreign | Kind::Test => false,
            _ => {
                self.blanks()?;
                let name = self.word();
                if name.is_empty() {
                    return Err(());
                }
                piece.name = hash_bytes(self.text(name));
                self.generics()?;
                false
            }
        };
        piece.hi = if is_done { self.i as u32 } else { self.rest(&mut piece)? as u32 };
        match piece.kind {
            Kind::Law => self.words_inside(&mut piece)?,
            Kind::Macro | Kind::Call => self.makes(&mut piece, lo)?,
            Kind::Fn if is_comptime => self.makes(&mut piece, lo)?,
            _ => {}
        }
        Ok(piece)
    }

    fn makes(&mut self, piece: &mut Piece, lo: usize) -> R<()> {
        piece.names_impl = self.b[lo..piece.hi as usize].windows(4).any(|w| w == b"impl");
        self.words_inside(piece)
    }
    fn words_inside(&mut self, piece: &mut Piece) -> R<()> {
        let after = std::mem::replace(&mut self.i, piece.lo as usize);
        piece.of.start = self.words();
        while self.i < piece.hi as usize {
            self.blanks()?;
            match self.at(0) {
                b'"' => self.string()?,
                b'\'' => self.tick()?,
                c if is_word(c) => {
                    let follows_a_dot = self.i > 0 && self.b[self.i - 1] == b'.';
                    let name = self.word();
                    let (next, _) = self.peek_word(self.i);
                    if follows_a_dot || self.b[next] != b':' {
                        self.note(name, follows_a_dot);
                    }
                }
                _ => self.i += 1,
            }
        }
        piece.of.end = self.words();
        self.i = after;
        Ok(())
    }

    fn rest(&mut self, piece: &mut Piece) -> R<usize> {
        let has_a_block = !matches!(piece.kind, Kind::Const | Kind::Alias);
        let has_members = matches!(piece.kind, Kind::Trait | Kind::Service | Kind::Impl | Kind::Enum);
        loop {
            let end = self.i;
            let is_new_line = self.blanks()?;
            if self.i >= self.n || matches!(self.at(0), b'}' | b';') {
                return Ok(end);
            }
            let after_a_block = has_a_block && self.b[end - 1] == b'}';
            let is_over = if has_a_block { is_new_line || after_a_block } else { self.is_complete(end) };
            if is_over && (self.begins_an_item() || (after_a_block || !has_a_block) && self.begins_a_call()) {
                return Ok(end);
            }
            if has_members && self.at(0) == b'{' {
                if !piece.inside.is_empty() {
                    return Err(());
                }
                self.i += 1;
                piece.inside.start = self.i as u32;
                piece.members.start = self.out.members.len() as u32;
                if piece.kind == Kind::Enum { self.variants()? } else { self.items(true)? }
                piece.members.end = self.out.members.len() as u32;
                piece.inside.end = self.i as u32;
                self.i += 1;
                continue;
            }
            if is_word(self.at(0)) {
                self.word();
                continue;
            }
            self.one()?;
        }
    }
    fn variants(&mut self) -> R<()> {
        loop {
            self.blanks()?;
            let lo = self.i;
            while self.at(0) == b'@' {
                self.i += 1;
                self.word();
                if self.at(0) == b'(' {
                    self.block::<true>()?;
                }
                self.blanks()?;
            }
            if self.at(0) == b'}' {
                return Ok(());
            }
            let name = self.word();
            if name.is_empty() {
                return Err(());
            }
            let name = hash_bytes(self.text(name));
            loop {
                let is_new_line = self.blanks()?;
                match self.at(0) {
                    b'}' => break,
                    b',' | b';' => {
                        self.i += 1;
                        break;
                    }
                    _ if is_new_line => break,
                    _ => self.one()?,
                }
            }
            self.out.members.push(Piece { lo: lo as u32, hi: self.i as u32, kind: Kind::Const, name, is_pub: true, names_impl: false, inside: 0..0, members: 0..0, attributes: 0..0, of: 0..0 });
        }
    }

    fn path(&mut self, params: &[Word]) -> R<()> {
        let mut follows_a_dot = false;
        loop {
            let name = self.word();
            if name.is_empty() {
                return Err(());
            }
            if follows_a_dot || !params.contains(&hash_bytes(self.text(name.clone()))) {
                self.note(name, follows_a_dot);
            }
            if self.at(0) != b'.' {
                return Ok(());
            }
            self.i += 1;
            follows_a_dot = true;
        }
    }

    fn generics(&mut self) -> R<Vec<Word>> {
        let mut params = vec![];
        let (mut depth, mut is_first) = (0, true);
        while self.at(0) == b'<' || depth > 0 {
            match self.at(0) {
                b'<' => depth += 1,
                b'>' if self.b[self.i - 1] == b'-' => {}
                b'>' => depth -= 1,
                b',' if depth == 1 => is_first = true,
                c if is_word(c) => {
                    let name = self.word();
                    if is_first && self.text(name.clone()) != b"const" {
                        params.push(hash_bytes(self.text(name)));
                        is_first = false;
                    }
                    self.blanks()?;
                    continue;
                }
                0 => return Err(()),
                _ => {
                    self.one()?;
                    self.blanks()?;
                    continue;
                }
            }
            self.i += 1;
            if depth == 0 {
                break;
            }
            self.blanks()?;
        }
        Ok(params)
    }

    fn head_of_impl(&mut self, piece: &mut Piece) -> R<()> {
        self.blanks()?;
        let params = self.generics()?;
        piece.of.start = self.words();
        loop {
            self.blanks()?;
            match self.at(0) {
                b'{' => break,
                b'(' | b'[' | b')' | b']' => self.i += 1,
                c if c.is_ascii_digit() => _ = self.word(),
                c if is_word(c) => {
                    let (_, next) = self.peek_word(self.i);
                    match next {
                        b"where" => break,
                        b"for" => {
                            self.word();
                            piece.name = 1;
                        }
                        _ => {
                            let from = self.out.words.len();
                            self.path(&params)?;
                            let after = self.i;
                            self.blanks()?;
                            if self.at(0) == b'=' {
                                self.out.words.truncate(from);
                            }
                            self.i = after;
                        }
                    }
                }
                0 => return Err(()),
                b'"' | b'\'' => return Err(()),
                _ => self.i += 1,
            }
        }
        piece.of.end = self.words();
        Ok(())
    }

    fn use_item(&mut self, piece: &mut Piece) -> R<()> {
        self.blanks()?;
        let first = self.out.leaves.len() as u32;
        let mut prefix = std::mem::take(&mut self.prefix);
        prefix.clear();
        self.use_tree(&mut prefix)?;
        self.prefix = prefix;
        piece.members = first..self.out.leaves.len() as u32;
        Ok(())
    }
    fn may_import_within(&self) -> bool {
        let mut from = 0;
        while from < self.n {
            let load = |k: usize| unsafe { Bytes::load(self.b.as_ptr().add(from + k)) };
            let mut found = load(0).equal(b'u').and(load(1).equal(b's')).and(load(2).equal(b'e')).lanes().below(LANES.min(self.n - from));
            while found.any() {
                if self.is_an_import_within(from + found.first()) {
                    return true;
                }
                found = found.without_first();
            }
            from += LANES;
        }
        false
    }
    #[cold]
    fn is_an_import_within(&self, at: usize) -> bool {
        let before = self.b[..at].iter().rev().find(|c| !matches!(c, b' ' | b'\t'));
        let around = self.out.root.partition_point(|p| p.hi as usize <= at);
        let is_inside = self.out.root.get(around).is_some_and(|p| p.kind != Kind::Use && (p.lo as usize) < at);
        is_inside && !is_word(self.b[at + 3]) && before.is_some_and(|c| matches!(c, b'\n' | b'\r' | b'{' | b'}' | b';' | b'/'))
    }
    fn use_tree(&mut self, prefix: &mut Vec<Part>) -> R<()> {
        let (lo, depth) = (self.i, prefix.len());
        loop {
            let name = self.word();
            if name.is_empty() {
                return Err(());
            }
            prefix.push(Part { lo: name.start as u32, hi: name.end as u32, word: hash_bytes(self.text(name)) });
            let after = self.i;
            self.blanks()?;
            if self.at(0) != b'.' {
                self.i = after;
                break;
            }
            self.i += 1;
            self.blanks()?;
            if self.at(0) == b'{' {
                self.i += 1;
                let first = self.out.leaves.len() as u32;
                loop {
                    self.blanks()?;
                    match self.at(0) {
                        b'}' if self.out.leaves.len() as u32 == first => return Err(()),
                        b'}' => break,
                        b',' => self.i += 1,
                        _ => self.use_tree(prefix)?,
                    }
                }
                self.i += 1;
                self.out.groups.push(Group { lo: lo as u32, hi: self.i as u32, leaves: first..self.out.leaves.len() as u32 });
                prefix.truncate(depth);
                return Ok(());
            }
        }
        let after = self.i;
        self.blanks()?;
        let mut name = prefix.last().map(|p| p.word).ok_or(())?;
        if self.peek_word(self.i).1 == b"as" && is_word(self.at(0)) {
            self.word();
            self.blanks()?;
            let own = self.word();
            name = hash_bytes(self.text(own));
        } else {
            self.i = after;
        }
        let start = self.out.parts.len() as u32;
        self.out.parts.extend_from_slice(prefix);
        self.out.leaves.push(Leaf { path: start..self.out.parts.len() as u32, name, lo: lo as u32, hi: self.i as u32, item: self.out.root.len() as u32 });
        prefix.truncate(depth);
        Ok(())
    }
}
