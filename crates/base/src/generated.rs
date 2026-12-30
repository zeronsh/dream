use crate::FxHashSet;
use crate::diag::Diag;
use crate::source::{Fragment, MADE, SourceMap, Span, is_made};
use crate::token::{Token, TokenKind};
use crate::written::{base_name, render, write_token};
use std::borrow::Cow;

pub const QUOTED: u32 = 1 << 31;

pub fn quoted(origin: Span) -> Span {
    if origin.is_none() { Span::new(QUOTED, QUOTED) } else { Span::new(origin.lo | QUOTED, origin.hi | QUOTED) }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mark {
    pub from: usize,
    pub to: usize,
    pub primary: bool,
    pub text: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Line {
    pub first_token: usize,
    pub text: String,
    pub marks: Vec<Mark>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Generated {
    pub by: String,
    pub origin: Span,
    pub lines: Vec<Line>,
}

#[derive(Clone, Copy)]
struct Range<'a> {
    piece: &'a Fragment,
    first: usize,
    last: usize,
}

impl Fragment {
    pub fn maker(&self) -> String {
        let name = base_name(self.by);
        if name.starts_with('@') { format!("`{name}`") } else { format!("`{name}!`") }
    }
    fn origin(&self, first: usize, last: usize) -> Span {
        let origins = self.tokens[first..=last].iter().filter(|t| t.lo & QUOTED != 0 && t.hi != QUOTED).map(|t| Span::new(t.lo & !QUOTED, t.hi & !QUOTED));
        origins.reduce(|a, b| if a.hi <= b.lo { a.to(b) } else { a }).unwrap_or(Span::NONE)
    }
    fn line(&self, at: usize) -> std::ops::Range<usize> {
        let first = (1..=at).rev().find(|i| self.tokens[*i].nl).unwrap_or(0);
        let end = (at + 1..self.tokens.len()).find(|i| self.tokens[*i].nl).unwrap_or(self.tokens.len());
        first..end
    }
    fn mark(&self, lines: &mut Vec<Line>, r: Range, primary: bool, text: &str) {
        let line = self.line(r.first);
        let i = lines.iter().position(|l| l.first_token == line.start).unwrap_or_else(|| {
            lines.push(Line { first_token: line.start, text: render(&self.tokens[line.clone()]), marks: vec![] });
            lines.len() - 1
        });
        let mut written = String::new();
        let (mut from, mut to) = (0, 0);
        for k in line.start..line.end.min(r.last + 1) {
            if k > line.start && self.tokens[k].ws {
                written.push(' ');
            }
            if k == r.first {
                from = written.len();
            }
            write_token(&mut written, &self.tokens[k]);
            to = written.len();
        }
        lines[i].marks.push(Mark { from, to, primary, text: text.to_owned() });
    }
}

#[derive(Default)]
struct AlikeLines {
    last: Option<(u32, u32)>,
    all: FxHashSet<(u32, u32)>,
}

impl SourceMap {
    pub fn are_alike(&self, a: &[Token], b: &[Token]) -> bool {
        let mut known = AlikeLines::default();
        a.len() == b.len() && a.iter().zip(b).all(|(s, t)| s.hi.wrapping_sub(s.lo) == t.hi.wrapping_sub(t.lo) && self.is_place_alike(s.lo, t.lo, &mut known))
    }
    fn is_place_alike(&self, a: u32, b: u32, known: &mut AlikeLines) -> bool {
        if a & QUOTED != b & QUOTED {
            return false;
        }
        let (a, b) = (a & !QUOTED, b & !QUOTED);
        match (self.line_around(a), self.line_around(b)) {
            (None, None) => !is_made(a) && !is_made(b) && self.settled(a) == self.settled(b),
            (Some((f, before)), Some((g, after))) => {
                let starts = (f.start + before.start as u32, g.start + after.start as u32);
                let is_known = known.last == Some(starts) || known.all.contains(&starts);
                known.last = Some(starts);
                a - starts.0 == b - starts.1 && (is_known || known.all.insert(starts) && self.is_line_alike((f, before), (g, after), known))
            }
            _ => false,
        }
    }
    fn line_around(&self, at: u32) -> Option<(&Fragment, std::ops::Range<usize>)> {
        let f = self.fragment_of(at).filter(|f| ((at - f.start) as usize) < f.tokens.len())?;
        Some((f, f.line((at - f.start) as usize)))
    }
    fn is_line_alike(&self, (f, a): (&Fragment, std::ops::Range<usize>), (g, b): (&Fragment, std::ops::Range<usize>), known: &mut AlikeLines) -> bool {
        let is_name = |t: &Token| matches!(t.kind, TokenKind::Ident | TokenKind::Label);
        let says_the_same = |s: &Token, t: &Token| s.kind.is_open() || s.val == t.val || is_name(s) && is_name(t) && base_name(s.sym()) == base_name(t.sym());
        let has_its_size = |a: Span, b: Span| a.hi.wrapping_sub(a.lo) == b.hi.wrapping_sub(b.lo);
        f.by == g.by
            && self.settled(f.maker) == self.settled(g.maker)
            && has_its_size(f.site, g.site)
            && self.is_place_alike(f.site.lo, g.site.lo, known)
            && a.len() == b.len()
            && f.tokens[a].iter().zip(&g.tokens[b]).all(|(s, t)| {
                (s.kind, s.nl, s.ws) == (t.kind, t.nl, t.ws) && says_the_same(s, t) && has_its_size(Span::new(s.lo, s.hi), Span::new(t.lo, t.hi)) && self.is_place_alike(s.lo, t.lo, known)
            })
    }
    fn made_range(&self, s: Span) -> Option<Range<'_>> {
        let mut lo = s.lo;
        while let Some(piece) = self.fragment_of(lo) {
            let first = ((lo - piece.start) as usize).min(piece.tokens.len() - 1);
            let mut hi = s.hi.max(s.lo + (s.hi == s.lo) as u32);
            while let Some(p) = self.fragment_of(hi - 1) {
                if p.start == piece.start {
                    let last = (hi - 1 - piece.start) as usize;
                    return Some(Range { piece, first: first.min(last), last: first.max(last) });
                }
                hi = p.site.hi;
            }
            if let Some(last) = piece.tokens[first..].iter().position(|t| t.hi == hi) {
                return Some(Range { piece, first, last: first + last });
            }
            if !is_made(piece.site.lo) {
                break;
            }
            lo = piece.site.lo;
        }
        let alone = |at: u32| self.fragment_of(at).map(|piece| Range { piece, first: (at - piece.start) as usize, last: (at - piece.start) as usize }).filter(|r| r.first < r.piece.tokens.len());
        let end = || {
            let r = alone(s.hi.checked_sub(1)?)?;
            Some(Range { first: r.piece.tokens[..=r.last].iter().rposition(|t| t.lo == s.lo).unwrap_or(r.last), ..r })
        };
        alone(s.lo).or_else(end)
    }
    pub fn path(&self, mut at: u32) -> Vec<u32> {
        let mut path = vec![at];
        while let Some(f) = self.fragment_of(at) {
            at = f.site.lo;
            path.push(at);
        }
        path.reverse();
        path
    }
    pub fn holds(&self, outer: Span, at: u32) -> bool {
        if outer.is_none() {
            return false;
        }
        if !outer.is_made() && !is_made(at) {
            return outer.lo <= at && at < outer.hi;
        }
        let spliced = |bound: u32| {
            let f = self.fragment_of(bound).filter(|_| !is_made(at))?;
            Some(f.start + f.tokens.iter().position(|t| t.lo == at)? as u32)
        };
        let last = outer.hi - 1;
        self.path(spliced(outer.lo).unwrap_or(at)) >= self.path(outer.lo) && self.path(spliced(last).unwrap_or(at)) <= self.path(last)
    }
    pub fn extent(&self, s: Span) -> u32 {
        if is_made(s.lo) && is_made(s.hi) {
            return s.hi.saturating_sub(s.lo);
        }
        let whole = self.called(s);
        whole.hi - whole.lo + if s.is_made() { 0 } else { MADE }
    }
    pub fn written(&self, s: Span) -> Cow<'_, str> {
        if !s.is_made() {
            return Cow::Borrowed(self.text(s));
        }
        self.made_range(s).map_or(Cow::Borrowed(""), |r| {
            let tokens: Vec<Token> = r.piece.tokens[r.first..=r.last].iter().map(|t| Token { nl: false, ws: t.ws || t.nl, ..*t }).collect();
            Cow::Owned(render(&tokens))
        })
    }
    pub fn made_line(&self, s: Span) -> Option<(String, String)> {
        let r = self.made_range(s).filter(|r| s.is_made() && !self.quoted_at(*r).is_none())?;
        Some((self.made_by(r.piece), render(&r.piece.tokens[r.piece.line(r.first)])))
    }
    pub fn is_made_by_std(&self, s: Span) -> bool {
        s.is_made() && self.made_range(s).is_some_and(|r| self.quoted_at(r).is_none())
    }
    fn quoted_at(&self, r: Range) -> Span {
        let mut origin = r.piece.origin(r.first, r.last);
        while let Some(from) = self.made_range(origin).filter(|_| origin.is_made()).map(|r| r.piece.origin(r.first, r.last))
            && !from.is_none()
            && from.lo < origin.lo
        {
            origin = from;
        }
        let in_std = self.file_of(origin.lo).is_none_or(|f| self.file(f).module.starts_with("std"));
        if in_std { Span::NONE } else { self.called(origin) }
    }
    fn part_in_texts(&self, r: Range) -> Option<Span> {
        let mut parts = (r.first..=r.last).filter_map(|i| self.in_texts(Span::new(r.piece.start + i as u32, r.piece.start + i as u32 + 1)));
        let first = parts.next()?;
        let same = |p: &Span| self.file_at(p.lo) == self.file_at(first.lo);
        Some(parts.filter(same).fold(first, Span::to))
    }
    fn made_by(&self, piece: &Fragment) -> String {
        match self.fragment_of(piece.site.lo) {
            Some(outer) if outer.by != piece.by => format!("{} inside {}", piece.maker(), outer.maker()),
            _ => piece.maker(),
        }
    }
}

impl Diag {
    pub fn explained(mut self, sources: &SourceMap) -> Diag {
        if !self.is_unexplained() {
            return self;
        }
        let placed = |s: Span| sources.in_texts(s).filter(|_| s.lo < s.hi).unwrap_or(s);
        self.fix.iter_mut().for_each(|f| f.0 = placed(f.0));
        if self.fix.iter().any(|f| f.0.is_made()) {
            self.fix.clear();
        }
        let in_text = sources.in_texts(self.span);
        let whole = in_text.unwrap_or_else(|| sources.called(self.span));
        if let Some(r) = sources.made_range(self.span).filter(|_| self.span.is_made() && in_text.is_none()) {
            if let Some(part) = sources.part_in_texts(r) {
                self.labels.push((part, "made from this".into()));
            }
            let own = self.labels.iter().position(|l| l.0 == self.span).map_or(String::new(), |i| self.labels.remove(i).1);
            let mut lines = vec![];
            r.piece.mark(&mut lines, r, true, &own);
            self.labels.retain(|(span, text)| {
                if sources.in_texts(*span).is_some() {
                    return true;
                }
                let there = sources.made_range(*span).filter(|t| span.is_made() && t.piece.start == r.piece.start);
                there.inspect(|t| r.piece.mark(&mut lines, *t, false, text)).is_none()
            });
            lines.sort_by_key(|l| l.first_token);
            self.generated = Some(Box::new(Generated { by: sources.made_by(r.piece), origin: sources.quoted_at(r), lines }));
        }
        self.span = whole;
        self.labels.iter_mut().for_each(|l| l.0 = sources.in_texts(l.0).unwrap_or_else(|| sources.called(l.0)));
        self
    }
}
