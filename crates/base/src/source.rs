
use crate::Diag;
use crate::Opened;
use crate::alloc::apart;
use crate::compact::{Compact, Reader, Writer};
use crate::image::lasting;
use crate::package::Package;
use crate::packages::{Packages, Worlds};
use crate::squeezed::loosen;
use crate::symbol::Symbol;
use crate::generated::QUOTED;
use crate::token::Token;
use crate::unread::Unread;
use std::borrow::Cow;
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, OnceLock};

crate::newtype_index!(pub struct FileId, "file");

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, PartialOrd, Ord)]
pub struct Span {
    pub lo: u32,
    pub hi: u32,
}
impl Span {
    pub const NONE: Span = Span { lo: 0, hi: 0 };
    #[inline]
    pub fn new(lo: u32, hi: u32) -> Span {
        Span { lo, hi }
    }
    #[inline]
    pub fn to(self, o: Span) -> Span {
        const WRITTEN: u32 = 1 << 29;
        let hi = self.hi.max(o.hi);
        if self.hi != 0 && o.hi != 0 && self.lo | o.lo | hi < WRITTEN {
            return Span { lo: self.lo.min(o.lo), hi };
        }
        self.to_what_is_made(o)
    }
    #[cold]
    fn to_what_is_made(self, o: Span) -> Span {
        if self.is_none() {
            return o;
        }
        if o.is_none() || is_text(self.lo) != is_text(o.lo) {
            return self;
        }
        let made = [self.lo, self.hi, o.lo, o.hi].map(is_made);
        if made.contains(&true) && made.contains(&false) {
            return Span { lo: self.lo, hi: o.hi };
        }
        Span { lo: self.lo.min(o.lo), hi: self.hi.max(o.hi) }
    }
    pub fn is_none(self) -> bool {
        self.hi == 0
    }
    #[inline]
    pub fn is_made(self) -> bool {
        is_made(self.lo) || is_made(self.hi)
    }
}

pub const MADE: u32 = 1 << 30;
#[inline]
pub fn is_made(position: u32) -> bool {
    position >= MADE
}

pub const TEXTS: u32 = 7 << 27;
const FIRST_TEXT: u32 = 1 << 30;
#[inline]
pub fn is_text(position: u32) -> bool {
    (TEXTS..MADE).contains(&position)
}

#[derive(Clone, Debug)]
pub struct Fragment {
    pub start: u32,
    pub site: Span,
    pub by: Symbol,
    pub maker: u32,
    pub tokens: Tokens,
}
#[derive(Clone, Debug)]
pub enum Tokens {
    Open(Vec<Token>),
    Closed(Closed),
}
#[derive(Clone, Copy, Debug)]
pub struct Closed {
    starts: &'static [u32],
    bytes: &'static [u8],
    i: u32,
    len: u32,
}
static OPENED: Opened<Vec<Token>> = Opened::new();

impl Closed {
    fn all(made: &[Fragment]) -> Vec<Fragment> {
        let mut w = Writer::default();
        let mut starts = vec![];
        for f in made {
            starts.push(w.out.len() as u32);
            w.place = Span::NONE;
            f.tokens.iter().for_each(|t| t.put(&mut w));
        }
        let (starts, bytes) = (lasting(&starts), lasting(&w.done()));
        made.iter().zip(0..).map(|(f, i)| Fragment { tokens: Tokens::Closed(Closed { starts, bytes, i, len: f.tokens.len() as u32 }), ..*f }).collect()
    }
}
impl Tokens {
    pub fn len(&self) -> usize {
        match self {
            Tokens::Open(all) => all.len(),
            Tokens::Closed(c) => c.len as usize,
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}
impl std::ops::Deref for Tokens {
    type Target = [Token];
    fn deref(&self) -> &[Token] {
        match self {
            Tokens::Open(all) => all,
            Tokens::Closed(c) => OPENED.get(c.bytes.as_ptr() as usize, c.starts.len(), c.i as usize, || {
                let r = &mut Reader::new(&c.bytes[c.starts[c.i as usize] as usize..]);
                (0..c.len).map(|_| Token::take(r)).collect()
            }),
        }
    }
}
impl std::fmt::Debug for Span {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}..{}", self.lo, self.hi)
    }
}

#[derive(Debug)]
pub struct Squeezed {
    bytes: &'static [u8],
    len: usize,
    lines: &'static [u8],
    text: OnceLock<String>,
}
impl Squeezed {
    pub const fn new(bytes: &'static [u8], len: usize, lines: &'static [u8]) -> Squeezed {
        Squeezed { bytes, len, lines, text: OnceLock::new() }
    }
    pub fn bytes(&self) -> &[u8] {
        self.bytes
    }
}
impl std::ops::Deref for Squeezed {
    type Target = str;
    fn deref(&self) -> &str {
        self.text.get_or_init(|| self.loosened())
    }
}
impl Squeezed {
    fn loosened(&self) -> String {
        apart(|| String::from_utf8(loosen(self.bytes, self.len)).expect("a text was squeezed"))
    }
    pub fn read_once(&self) -> Cow<'_, str> {
        match self.text.get() {
            Some(text) => Cow::Borrowed(&text[..]),
            None => Cow::Owned(self.loosened()),
        }
    }
}

#[derive(Clone)]
pub enum Text {
    Lasting(&'static str),
    Squeezed(&'static Squeezed),
    Owned(Arc<str>),
}
impl Default for Text {
    fn default() -> Text {
        Text::Lasting("")
    }
}
impl Text {
    pub fn read_once(&self) -> Cow<'_, str> {
        if let Text::Squeezed(text) = self { text.read_once() } else { Cow::Borrowed(self) }
    }
    pub fn keep_forever(&mut self) {
        if let Text::Owned(text) = self {
            *self = Text::Lasting(unsafe { &*Arc::into_raw(text.clone()) });
        }
    }
    pub fn len(&self) -> usize {
        match self {
            Text::Squeezed(text) => text.len,
            _ => (**self).len(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn lengths_of_lines(&self) -> Option<&'static [u8]> {
        if let Text::Squeezed(text) = self { Some(text.lines) } else { None }
    }
}
impl<T: Into<Arc<str>>> From<T> for Text {
    fn from(text: T) -> Text {
        Text::Owned(text.into())
    }
}
impl std::ops::Deref for Text {
    type Target = str;
    #[inline]
    fn deref(&self) -> &str {
        match self {
            Text::Lasting(text) => text,
            Text::Squeezed(text) => text,
            Text::Owned(text) => text,
        }
    }
}
impl AsRef<str> for Text {
    fn as_ref(&self) -> &str {
        self
    }
}
impl PartialEq for Text {
    fn eq(&self, other: &Text) -> bool {
        matches!((self, other), (Text::Squeezed(a), Text::Squeezed(b)) if std::ptr::eq(*a, *b)) || **self == **other
    }
}

#[derive(Clone)]
pub struct SourceFile {
    pub path: PathBuf,
    pub module: String,
    pub text: Text,
    pub base: u32,
}

#[derive(Default, Clone)]
pub struct SourceMap {
    pub files: Arc<Vec<SourceFile>>,
    pub texts: Arc<Vec<SourceFile>>,
    pub moves: Vec<Move>,
    pub packages: Arc<Packages>,
    pub worlds: Arc<Worlds>,
    pub made: Arc<Vec<Fragment>>,
    pub unread: Arc<Unread>,
    pub is_released: bool,
    pub order: Vec<u32>,
}
impl SourceFile {
    pub fn end_of_line(&self) -> &'static str {
        if self.text.split_once('\n').is_some_and(|(line, _)| line.ends_with('\r')) { "\r\n" } else { "\n" }
    }
    fn imports(&self, path: &str) -> bool {
        self.text.lines().map(str::trim).any(|l| l.strip_prefix("pub ").unwrap_or(l).strip_prefix("use ").is_some_and(|p| p.trim() == path))
    }
    fn place_of_uses(&self) -> (usize, bool) {
        let text = &self.text[..];
        let start = text.len() - text.trim_start_matches('\u{feff}').trim_start().len();
        let (mut comment, mut at) = after_comments(text, start);
        if let Some(below) = text[at..].strip_prefix("@trusted").filter(|b| !b.starts_with(|c: char| c == '_' || c.is_alphanumeric())) {
            let below = text.len() - below.len();
            let line = text[below..].find('\n').map_or(text.len(), |n| below + n + 1);
            let is_alone = text[below..line].trim().is_empty() || text[below..line].trim_start().starts_with("//");
            let start = if is_alone { line } else { below };
            (comment, at) = after_comments(text, start + text[start..].len() - text[start..].trim_start().len());
        }
        let is_use = ["use", "pub use"].iter().any(|word| text[at..].strip_prefix(word).is_some_and(|rest| rest.starts_with(char::is_whitespace)));
        (if is_use { at } else { comment }, is_use)
    }
}

fn after_comments(text: &str, start: usize) -> (usize, usize) {
    let (mut comment, mut at) = (start, start);
    loop {
        let rest = &text[at..];
        let end = if rest.starts_with("//") {
            rest.find('\n').unwrap_or(rest.len())
        } else if rest.starts_with("/*") {
            end_of_block(rest)
        } else {
            return (comment, at);
        };
        let below = rest[end..].trim_start();
        let is_apart = rest[end..rest.len() - below.len()].matches('\n').count() > 1;
        at = text.len() - below.len();
        if is_apart {
            comment = at;
        }
    }
}
pub fn end_of_block(text: &str) -> usize {
    let (b, mut depth, mut i) = (text.as_bytes(), 0, 0);
    while i < b.len() {
        match b[i..] {
            [b'/', b'*', ..] => (depth, i) = (depth + 1, i + 2),
            [b'*', b'/', ..] => (depth, i) = (depth - 1, i + 2),
            _ => i += 1,
        }
        if depth == 0 {
            break;
        }
    }
    i
}

impl SourceMap {
    pub fn in_order(&self) -> impl Iterator<Item = &SourceFile> {
        let of_all = if self.order.is_empty() { &self.files[..] } else { &[] };
        of_all.iter().chain(self.order.iter().map(|f| &self.files[*f as usize]))
    }
    pub fn numbered(&self, number: u32) -> &SourceFile {
        if let Some(text) = (number as usize).checked_sub(self.files.len()) {
            return &self.texts[text];
        }
        &self.files[self.order.get(number as usize).copied().unwrap_or(number) as usize]
    }
    pub fn numbers(&self) -> Vec<u32> {
        let mut numbers: Vec<u32> = (0..self.files.len() as u32).collect();
        (0..).zip(&self.order).for_each(|(n, f)| numbers[*f as usize] = n);
        numbers.extend((0..self.texts.len()).map(|i| (self.files.len() + i) as u32));
        numbers
    }
    pub fn index_of(&self, id: FileId) -> usize {
        id.0.checked_sub(FIRST_TEXT).map_or(id.0 as usize, |text| self.files.len() + text as usize)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Move {
    pub from: u32,
    pub to: u32,
}

pub struct Loc<'a> {
    pub file: &'a SourceFile,
    pub line: u32,
    pub col: u32,
}

impl Fragment {
    fn is_above(&self) -> bool {
        self.by.as_str().starts_with('@')
    }
}

impl SourceMap {
    pub fn whole_text<'a>(&'a self, file: &'a SourceFile) -> &'a Text {
        self.unread.written.get(&file.path).unwrap_or(&file.text)
    }
    pub fn with_whole_texts(&self) -> Cow<'_, SourceMap> {
        if self.unread.written.is_empty() {
            return Cow::Borrowed(self);
        }
        let mut out = self.clone();
        for file in Arc::make_mut(&mut out.files) {
            file.text = self.whole_text(file).clone();
        }
        Cow::Owned(out)
    }
    pub fn add(&mut self, path: impl AsRef<Path>, module: impl Into<String>, text: impl Into<Text>) -> FileId {
        let base = self.end();
        Arc::make_mut(&mut self.files).push(SourceFile { path: crate::system::shown(path.as_ref()).into(), module: module.into(), text: text.into(), base });
        FileId(self.files.len() as u32 - 1)
    }
    pub fn with_use_of_package(&self, d: Diag, package: &str, path: &str) -> Diag {
        let from = self.writer(d.span.lo).map_or("", |f| &self.file(f).module);
        match self.packages.in_the_way(from, package) {
            Some(why) => d.note(why),
            None => self.with_use(d, path),
        }
    }
    pub fn with_use(&self, d: Diag, path: &str) -> Diag {
        let of_program = |f: &FileId| f.0 < FIRST_TEXT;
        let writer = self.writer(d.span.lo).filter(of_program).or_else(|| self.file_of(d.span.lo).filter(of_program));
        let Some(file) = writer.map(|f| self.file(f)) else { return d };
        let file = SourceFile { text: self.whole_text(file).clone(), ..file.clone() };
        if file.imports(path) {
            return d;
        }
        let (at, is_use) = file.place_of_uses();
        let (at, end) = (self.unsettled(file.base + at as u32), file.end_of_line());
        d.insert_before(Span::new(at, at + 1), format!("use {path}{end}{}", if is_use { "" } else { end }))
    }
    pub fn would_add_a_use_elsewhere(&self, d: &Diag) -> bool {
        d.fix.iter().filter(|(at, new)| at.lo == at.hi && new.starts_with("use ")).any(|(at, new)| {
            let at = self.settled(at.lo);
            let Some(file) = self.file_of(at).map(|f| self.file(f)) else { return true };
            let (place, is_use) = SourceFile { text: self.whole_text(file).clone(), ..file.clone() }.place_of_uses();
            file.base + place as u32 != at || new.trim_end_matches(['\r', '\n']).len() + file.end_of_line().len() * if is_use { 1 } else { 2 } != new.len()
        })
    }
    pub fn writer(&self, position: u32) -> Option<FileId> {
        let mut at = position;
        while let Some(f) = self.fragment_of(at) {
            let t = f.tokens.get((at - f.start) as usize)?;
            at = match t.lo {
                _ if t.is_unwritten() => f.maker,
                lo => lo & !QUOTED,
            };
        }
        self.file_of(at)
    }
    pub fn path_in_program(&self, file: &SourceFile) -> String {
        let path = file.path.to_string_lossy().replace('\\', "/");
        let is_below = !file.path.has_root() && file.path.components().all(|c| matches!(c, Component::Normal(_) | Component::CurDir));
        match file.path.file_name() {
            Some(name) if self.is_released && !is_below => match file.module.as_str() {
                _ if is_text(file.base) => name.to_string_lossy().into_owned(),
                "" => name.to_string_lossy().into_owned(),
                module => self.packages.plain(module).replace('.', "/") + ".dream",
            },
            _ => path,
        }
    }
    pub fn as_written(&self) -> SourceMap {
        SourceMap { files: self.files.clone(), texts: self.texts.clone(), packages: self.packages.clone(), unread: self.unread.clone(), ..SourceMap::default() }
    }
    pub fn module_at(&self, position: u32) -> &str {
        self.file_of(position).map_or("", |f| &self.file(f).module)
    }
    pub fn files_for(&self, writer: Option<FileId>) -> (&Package, PathBuf) {
        match writer {
            Some(f) => (self.packages.files_of(&self.file(f).module), self.place_of(self.file(f))),
            None => (&self.packages.own, PathBuf::new()),
        }
    }
    pub fn place_of(&self, file: &SourceFile) -> PathBuf {
        let kept = self.packages.member_of(&file.module).and_then(|m| Some((m, m.kept()?)));
        kept.and_then(|(m, k)| Some(k.path(file.path.to_str()?.strip_prefix(&m.shown(""))?))).unwrap_or_else(|| file.path.clone())
    }
    pub fn keep_forever(&mut self) {
        let mut files = crate::alloc::with_room(self.files.iter().cloned());
        files.iter_mut().for_each(|f| f.text.keep_forever());
        self.files = files.into();
        Arc::make_mut(&mut self.texts).iter_mut().for_each(|f| f.text.keep_forever());
    }
    pub fn copied(&self) -> SourceMap {
        SourceMap { files: crate::alloc::with_room(self.files.iter().cloned()).into(), texts: Arc::new(crate::alloc::with_room(self.texts.iter().cloned())), moves: self.moves.clone(), packages: Arc::default(), worlds: Arc::default(), made: Arc::new(Closed::all(&self.made)), unread: Arc::default(), is_released: self.is_released, order: self.order.clone() }
    }
    pub fn file(&self, id: FileId) -> &SourceFile {
        match id.0.checked_sub(FIRST_TEXT) {
            Some(text) => &self.texts[text as usize],
            None => &self.files[id.0 as usize],
        }
    }
    pub fn end_of_texts(&self) -> u32 {
        self.texts.last().map_or(TEXTS, |f| f.base + f.text.len() as u32 + 1)
    }
    pub fn has_room_for(&self, text: &str) -> bool {
        text.len() < (MADE - self.end_of_texts()) as usize
    }
    pub fn place_in_texts(&self, path: &Path, module: &str, text: &str) -> Option<u32> {
        self.texts.iter().rev().find(|f| f.path == path && f.module == module && &*f.text == text).map(|f| f.base)
    }
    pub fn add_text(&mut self, path: PathBuf, module: String, text: Text) {
        if self.has_room_for(&text) {
            let base = self.end_of_texts();
            Arc::make_mut(&mut self.texts).push(SourceFile { path, module, text, base });
        }
    }
    fn origin_in_texts(&self, mut at: u32) -> Option<Token> {
        loop {
            let f = self.fragment_of(at)?;
            let t = *f.tokens.get((at - f.start) as usize)?;
            if is_text(t.lo) {
                return Some(t);
            }
            at = t.lo;
        }
    }
    #[inline]
    pub fn in_texts(&self, s: Span) -> Option<Span> {
        if s.is_made() && !self.texts.is_empty() { self.made_from_texts(s) } else { None }
    }
    fn made_from_texts(&self, s: Span) -> Option<Span> {
        if s.hi < s.lo {
            return None;
        }
        let (first, last) = (self.origin_in_texts(s.lo)?, self.origin_in_texts(s.hi.saturating_sub(1).max(s.lo))?);
        (first.lo <= last.lo && self.file_at(first.lo) == self.file_at(last.lo)).then_some(Span { lo: first.lo, hi: last.hi })
    }
    pub fn fragment_of(&self, pos: u32) -> Option<&Fragment> {
        let i = self.made.partition_point(|p| p.start <= pos).checked_sub(1).filter(|_| is_made(pos))?;
        Some(&self.made[i]).filter(|p| pos - p.start <= p.tokens.len() as u32)
    }
    pub fn end_of_made(&self) -> u32 {
        self.made.last().map_or(MADE, |p| p.start + p.tokens.len() as u32 + 1)
    }
    #[inline]
    pub fn called(&self, s: Span) -> Span {
        if s.is_made() { self.site_of(s) } else { s }
    }
    fn site_of(&self, s: Span) -> Span {
        let outermost = |pos: u32| {
            let mut piece = self.fragment_of(pos)?;
            while let Some(outer) = self.fragment_of(piece.site.lo).or_else(|| self.fragment_of(piece.site.hi.saturating_sub(1))) {
                piece = outer;
            }
            Some(piece)
        };
        let (lo, hi) = (outermost(s.lo), outermost(s.hi.saturating_sub(1).max(s.lo)));
        match (lo, hi) {
            (Some(a), Some(b)) => a.site.to(b.site),
            (Some(a), None) if s.hi > a.site.hi && !is_made(s.hi) && !a.is_above() => a.site.to(s),
            (None, Some(b)) if s.lo < b.site.lo && !b.is_above() => Span { lo: s.lo, hi: b.site.hi },
            (Some(p), None) | (None, Some(p)) => p.site,
            (None, None) => Span::NONE,
        }
    }
    #[inline]
    pub fn settled(&self, pos: u32) -> u32 {
        let pos = if is_made(pos) { self.site_of(Span { lo: pos, hi: pos + 1 }).lo } else { pos };
        if self.moves.is_empty() || is_text(pos) { pos } else { self.moved(pos) }
    }
    fn moved(&self, pos: u32) -> u32 {
        match self.moves.partition_point(|m| m.from <= pos) {
            0 => pos,
            i => self.moves[i - 1].to + (pos - self.moves[i - 1].from),
        }
    }
    pub fn unsettled(&self, pos: u32) -> u32 {
        if is_text(pos) {
            return pos;
        }
        let mut places = self.moves.iter().filter(|m| m.to <= pos).map(|m| m.from + (pos - m.to));
        places.find(|p| self.moved(*p) == pos).unwrap_or(pos)
    }
    pub fn unsettled_all(&self, pos: u32) -> impl Iterator<Item = u32> {
        let places = self.moves.iter().rev().filter(move |m| m.to <= pos).map(move |m| m.from + (pos - m.to));
        places.filter(move |p| self.moved(*p) == pos).chain((self.moved(pos) == pos).then_some(pos))
    }
    pub fn settled_span(&self, s: Span) -> Span {
        let s = self.called(s);
        if s.is_none() || is_text(s.lo) {
            return s;
        }
        let lo = self.settled(s.lo);
        Span { lo, hi: self.settled(s.hi.saturating_sub(1).max(s.lo)).max(lo) + (s.hi > s.lo) as u32 }
    }
    pub fn end(&self) -> u32 {
        SourceMap::end_of(&self.files)
    }
    pub fn end_of(files: &[SourceFile]) -> u32 {
        files.last().map_or(1, |f| f.base + f.text.len() as u32 + 1)
    }
    pub fn file_of(&self, pos: u32) -> Option<FileId> {
        self.file_at(self.settled(pos))
    }
    pub fn file_at(&self, pos: u32) -> Option<FileId> {
        if is_text(pos) {
            let i = self.texts.partition_point(|f| f.base <= pos).checked_sub(1)?;
            return Some(FileId(FIRST_TEXT + i as u32));
        }
        let i = self.files.partition_point(|f| f.base <= pos);
        (i > 0).then(|| FileId(i as u32 - 1))
    }
    pub fn text(&self, s: Span) -> &str {
        if s.is_made() {
            return "";
        }
        self.text_at(if is_text(s.lo) { s } else { self.settled_span(s) })
    }
    pub fn text_at(&self, s: Span) -> &str {
        match self.file_at(s.lo) {
            Some(f) if !s.is_none() => {
                let f = self.file(f);
                f.text.get((s.lo - f.base) as usize..(s.hi - f.base) as usize).unwrap_or("")
            }
            _ => "",
        }
    }
    pub fn loc(&self, pos: u32) -> Option<Loc<'_>> {
        let pos = self.settled(pos);
        let f = self.file(self.file_at(pos)?);
        let off = ((pos - f.base) as usize).min(f.text.len());
        let before = &f.text.as_bytes()[..off];
        let line = before.iter().filter(|b| **b == b'\n').count() as u32 + 1;
        let col = (off - before.iter().rposition(|b| *b == b'\n').map_or(0, |p| p + 1)) as u32 + 1;
        Some(Loc { file: f, line, col })
    }
}
