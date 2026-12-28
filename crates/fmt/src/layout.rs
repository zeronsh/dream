use dream_parse::comments::{Comment, comments};
use crate::plan::{Group, Kind, NEVER, NONE, Plan, ROOT, Region, flag};
use dream_ast::TokenKind::*;
use dream_ast::{Token, TokenKind};
use dream_base::SourceFile;

const INDENT: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Unseen,
    Postponed,
    Joined,
    Broken,
}

struct Scope {
    open: TokenKind,
    inside: usize,
    close: usize,
}

#[derive(Clone, Copy, Default)]
pub struct Ends {
    pub first_is_tall: bool,
    pub last_is_tall: bool,
    pub last_is_import: bool,
}

struct Trailing {
    line: usize,
    at: usize,
    column: usize,
}

pub struct Layout<'a> {
    text: &'a str,
    base: u32,
    toks: &'a [Token],
    plan: Plan,
    raw: &'a [Region],
    limit: usize,
    width: Vec<u32>,
    hard: Vec<u32>,
    next: Vec<u32>,
    mode: Vec<Mode>,
    indents: Vec<u16>,
    scopes: Vec<Scope>,
    out: String,
    line: usize,
    line_start: usize,
    indent: usize,
    joined_until: usize,
    holes: usize,
    trailing: Vec<Trailing>,
    all_ascii: bool,
}

fn columns(indentation: &str) -> usize {
    indentation.bytes().map(|b| if b == b'\t' { INDENT } else { 1 }).sum()
}

fn continues(previous: TokenKind, t: Token, apart: bool) -> bool {
    dream_parse::continues_line(t.kind) || t.kind == Minus && apart || matches!(previous, Eq | Arrow | FatArrow | Pipe | Minus | Dot | KwIs | KwAs | KwImplies) || (PlusEq..=MinusSEq).contains(&previous) || dream_parse::continues_line(previous) && !matches!(previous, Question | Comma | KwElse | KwCatch)
}

fn is_clause(k: TokenKind) -> bool {
    matches!(k, KwNeeds | KwFails | KwRequires | KwEnsures | KwWhere | KwInvariant | KwDecreases)
}

impl<'a> Layout<'a> {
    pub fn new(file: &'a SourceFile, toks: &'a [Token], plan: Plan, raw: &'a [Region], limit: usize) -> Layout<'a> {
        let groups = plan.groups.len();
        let mut l = Layout {
            text: &file.text,
            base: file.base,
            toks,
            plan,
            raw,
            limit,
            width: vec![],
            hard: vec![],
            next: vec![],
            mode: vec![Mode::Unseen; groups],
            indents: vec![0; groups],
            scopes: vec![Scope { open: LBrace, inside: 0, close: 0 }],
            out: String::with_capacity(file.text.len() + file.text.len() / 4),
            line: 0,
            line_start: 0,
            indent: 0,
            joined_until: 0,
            holes: 0,
            trailing: vec![],
            all_ascii: file.text.is_ascii(),
        };
        l.mode[ROOT as usize] = Mode::Broken;
        l.measure();
        l
    }
    fn source(&self, lo: u32, hi: u32) -> &'a str {
        &self.text[(lo - self.base) as usize..(hi - self.base) as usize]
    }
    fn gap_text(&self, i: usize) -> &'a str {
        let lo = if i > 0 { self.toks[i - 1].hi } else { self.base };
        self.source(lo, if self.toks[i].kind == Eof { self.base + self.text.len() as u32 } else { self.toks[i].lo })
    }
    fn chars(&self, text: &str) -> usize {
        if self.all_ascii { text.len() } else { text.chars().count() }
    }

    fn measure(&mut self) {
        let n = self.toks.len();
        let mut width = Vec::with_capacity(n + 1);
        let mut hard = Vec::with_capacity(2 * n + 1);
        let mut next = vec![n as u32; n + 1];
        let (mut total, mut breaks) = (0, 0);
        let mut found = vec![];
        let mut inside_macro = 0;
        for i in 0..n {
            let t = self.toks[i];
            let flags = self.plan.flags[i];
            width.push(total);
            hard.push(breaks);
            if i < inside_macro {
                hard.push(breaks);
                continue;
            }
            if flags & flag::COMMENT != 0 {
                comments(self.gap_text(i), &mut found);
                total += found.iter().map(|c| self.chars(c.text) + 1).sum::<usize>() as u32;
            }
            total += (flags & flag::SPACE != 0) as u32;
            breaks += (flags & flag::HARD != 0) as u32;
            hard.push(breaks);
            let hi = if flags & flag::MACRO != 0 {
                inside_macro = (t.close_index() + 1).min(n);
                self.toks[inside_macro - 1].hi
            } else {
                t.hi
            };
            if self.all_ascii && flags & (flag::TALL | flag::MACRO) == 0 {
                total += hi - t.lo + (t.kind == FmtSpec) as u32;
            } else {
                let text = self.source(t.lo - (t.kind == FmtSpec) as u32, hi);
                let line = text.find('\n');
                total += self.chars(&text[..line.unwrap_or(text.len())]) as u32;
                breaks += line.is_some() as u32;
            }
        }
        width.push(total);
        hard.push(breaks);
        for i in (0..n).rev() {
            let possible = self.plan.owner[i] != NONE && self.plan.flags[i] & flag::BODY == 0 || self.plan.flags[i] & flag::HARD != 0;
            next[i] = if possible { i as u32 } else { next[i + 1] };
        }
        self.width = width;
        self.hard = hard;
        self.next = next;
    }
    fn space(&self, i: usize) -> usize {
        (self.plan.flags[i] & flag::SPACE != 0) as usize
    }
    fn across(&self, from: usize, to: usize) -> usize {
        if to <= from { 0 } else { (self.width[to] - self.width[from]) as usize - self.space(from) }
    }
    fn broken_between(&self, from: usize, to: usize) -> bool {
        self.hard[2 * to] != self.hard[2 * from + 1]
    }
    fn next_break(&self, from: usize) -> usize {
        let mut i = self.next[from] as usize;
        while i < self.toks.len() {
            let owner = self.plan.owner[i] as usize;
            if self.plan.flags[i] & flag::HARD != 0 || self.mode[owner] != Mode::Joined {
                break;
            }
            i = self.next[i + 1] as usize;
        }
        i
    }
    fn rest_of_line(&self, end: usize) -> usize {
        (self.width[self.next_break(end)] - self.width[end]) as usize
    }
    fn column(&self) -> usize {
        self.chars(&self.out[self.line_start..])
    }

    fn decide(&self, g: &Group) -> (Mode, bool) {
        let (s, e) = (g.start as usize, g.end as usize);
        let column = self.column();
        let hard = self.broken_between(s, e);
        let fits = |width: usize| self.holes > 0 || width <= self.limit;
        let alone = g.kind == Kind::Braces && self.plan.flags[s] & flag::BODY != 0 && column == self.indent * INDENT && e > s + 2;
        if !hard && !alone && g.kind != Kind::Stacked && fits(column + self.across(s, e) + self.rest_of_line(e)) {
            return (Mode::Joined, true);
        }
        let last = g.last as usize;
        let reaches = |from: usize| fits(column + self.across(s, self.next_break(from + 1).min(e)));
        let joined = match g.kind {
            Kind::List if g.last == NEVER => !self.commented(s, e),
            Kind::List if g.moves && !self.broken_between(last, e - 1) && fits((self.indent + 1) * INDENT + self.across(last, e - 1)) => false,
            Kind::List => g.hugs && self.hard[2 * last + 1] == self.hard[2 * s + 1] && self.hard[2 * e - 1] == self.hard[2 * e - 2] && self.next_break(last + 1) < e - 1 && reaches(last),
            Kind::Binary | Kind::Chain => {
                if self.hard[2 * g.first as usize] != self.hard[2 * s + 1] || !fits(column + self.across(s, g.first as usize)) {
                    return (Mode::Postponed, false);
                }
                self.hugs_last(g, s, column)
            }
            Kind::Assign => {
                let moved = (self.indent + 1) * INDENT + self.across(s + 1, e) + self.rest_of_line(e);
                let hard = self.hard[2 * e] != self.hard[2 * s + 2];
                g.hugs || (hard || !fits(moved)) && reaches(s + 1)
            }
            _ => false,
        };
        (if joined { Mode::Joined } else { Mode::Broken }, false)
    }

    fn hugs_last(&self, g: &Group, from: usize, column: usize) -> bool {
        let (last, e) = (g.last as usize, g.end as usize);
        let fits = |width: usize| self.holes > 0 || width <= self.limit;
        let moved = (self.indent + 1) * INDENT + self.across(last, e) + self.rest_of_line(e);
        let wanted = g.kind == Kind::Chain || self.broken_between(last, e) || !fits(moved);
        g.hugs && wanted && self.hard[2 * last + 1] == self.hard[2 * from + 1] && fits(column + self.across(from, self.next_break(last + 1).min(e)))
    }
    fn settle(&mut self, i: usize) {
        let id = self.plan.owner[i] as usize;
        if self.mode[id] == Mode::Postponed {
            let g = self.plan.groups[id];
            let e = g.end as usize;
            let column = self.column() + self.space(i);
            let rest = self.hard[2 * e] == self.hard[2 * i] && (self.holes > 0 || column + self.across(i, e) + self.rest_of_line(e) <= self.limit);
            let joined = rest || self.hugs_last(&g, i, column);
            self.mode[id] = if joined { Mode::Joined } else { Mode::Broken };
        }
    }
    fn commented(&self, from: usize, to: usize) -> bool {
        (from + 1..to).any(|i| self.plan.flags[i] & flag::HARD != 0)
    }
    fn stays_open(&self, end: usize) -> bool {
        let owner = self.plan.owner.get(self.next_break(end)).map_or(NONE, |o| *o) as usize;
        matches!(self.plan.groups[owner].kind, Kind::Binary | Kind::Chain) && matches!(self.mode[owner], Mode::Broken | Mode::Postponed) && self.indents[owner] as usize == self.indent
    }

    fn open_groups(&mut self, i: usize) {
        let mut id = self.plan.first[i];
        while id != NONE {
            let g = self.plan.groups[id as usize];
            let (mode, whole) = self.decide(&g);
            self.mode[id as usize] = mode;
            let nested = self.scopes.last().unwrap().open != LBrace && matches!(g.kind, Kind::Binary | Kind::Chain | Kind::Fill) && self.stays_open(g.end as usize);
            self.indents[id as usize] = (self.indent + nested as usize) as u16;
            if whole {
                self.joined_until = g.end as usize;
                return;
            }
            id = g.next;
        }
    }

    fn breaks(&self, i: usize) -> bool {
        let flags = self.plan.flags[i];
        if flags & flag::HARD != 0 || i == 0 {
            return true;
        }
        let owner = self.plan.owner[i] as usize;
        if i < self.joined_until || owner == NONE as usize || self.mode[owner] != Mode::Broken {
            return false;
        }
        let g = &self.plan.groups[owner];
        match g.kind {
            Kind::Head => self.indent > self.indents[owner] as usize,
            Kind::Fill if self.toks[g.start as usize].kind.is_open() && (i == g.start as usize + 1 || i + 1 == g.end as usize) => true,
            Kind::Fill if g.hugs && self.rows_fit(g) => flags & flag::ROW != 0,
            Kind::Fill => self.column() + self.space(i) + self.across(i, self.next[i + 1] as usize) > self.limit,
            _ => true,
        }
    }
    fn rows_fit(&self, g: &Group) -> bool {
        let mut start = g.start as usize + 1;
        let end = g.end as usize - 1;
        for i in start + 1..=end {
            if i == end || self.plan.flags[i] & flag::ROW != 0 {
                if self.scopes.last().unwrap().inside * INDENT + self.across(start, i) > self.limit {
                    return false;
                }
                start = i;
            }
        }
        true
    }

    fn target(&self, i: usize) -> usize {
        let t = self.toks[i];
        let scope = self.scopes.last().unwrap();
        if t.kind.is_close() {
            return scope.close;
        }
        let owner = self.plan.owner[i] as usize;
        let base = self.indents[owner] as usize;
        let flags = self.plan.flags[i];
        if owner == NONE as usize {
            let statement = scope.open == LBrace;
            if flags & flag::QUOTED == 0 {
                return scope.inside + (statement && i + 1 < self.toks.len()) as usize;
            }
            let closes = matches!(self.toks[i - 1].kind, Gt | Shr) && !self.toks[i - 1].ws;
            let previous = if closes { RParen } else { self.toks[i - 1].kind };
            let apart = self.toks.get(i + 1).is_some_and(|n| n.ws || n.nl);
            return scope.inside + (!previous.is_open() && (statement && continues(previous, t, apart) || is_clause(t.kind))) as usize;
        }
        match self.plan.groups[owner].kind {
            Kind::Root => 0,
            Kind::Braces if flags & flag::LABEL != 0 => scope.close,
            Kind::Braces | Kind::Branches | Kind::List => scope.inside,
            Kind::Fill if self.toks[self.plan.groups[owner].start as usize].kind.is_open() => scope.inside,
            Kind::Attributes | Kind::Stacked => base,
            Kind::Head if flags & flag::BODY != 0 => base,
            _ => base + 1,
        }
    }

    fn new_line(&mut self, blank: bool) {
        self.out.push_str(if blank { "\n\n" } else { "\n" });
        self.line += 1 + blank as usize;
        self.line_start = self.out.len();
    }
    fn pad(&mut self, columns: usize) {
        self.out.extend(std::iter::repeat_n(' ', columns));
    }
    fn copy(&mut self, s: &str) {
        self.out.push_str(s);
    }
    fn copy_lines(&mut self, s: &str) {
        self.out.push_str(s);
        if let Some(last) = s.rfind('\n') {
            self.line += s.bytes().filter(|b| *b == b'\n').count();
            self.line_start = self.out.len() - (s.len() - last - 1);
        }
    }

    pub fn run(mut self) -> (String, Ends) {
        let mut found = vec![];
        let mut regions = self.raw;
        let mut item_line = 0;
        let mut ends = Ends::default();
        let mut i = 0;
        let n = self.toks.len();
        while i < n {
            let last = i + 1 == n;
            let flags = self.plan.flags[i];
            let starts = flags & flag::ITEM != 0;
            self.settle(i);
            let marks = 2 * self.plan.marks;
            let apart = starts && i > 0 && if i <= marks { i == marks } else { self.parts(i, item_line, ends.last_is_import) };
            if last || self.breaks(i) || flags & flag::COMMENT != 0 {
                self.gap(i, last, apart, &mut found);
            } else if flags & flag::SPACE != 0 {
                self.out.push(' ');
            }
            if last {
                ends.last_is_tall = self.line > item_line;
                break;
            }
            if starts {
                if i == 0 {
                    ends.first_is_tall = self.is_tall(i);
                }
                ends.last_is_import = self.is_import(i);
                item_line = self.line;
            }
            if let [region, rest @ ..] = regions
                && region.start == i
            {
                if region.end + 1 == n {
                    self.copy_lines(self.source(self.toks[i].lo, self.base + self.text.len() as u32));
                    ends.last_is_tall = true;
                    return (self.align(), ends);
                }
                self.copy_lines(self.source(self.toks[i].lo, self.toks[region.end - 1].hi));
                i = region.end;
                regions = rest;
                continue;
            }
            if flags & flag::OPENS != 0 && i >= self.joined_until {
                self.open_groups(i);
            }
            i = self.token(i, flags);
        }
        if !self.out.is_empty() {
            self.out.push('\n');
        }
        (self.align(), ends)
    }

    fn is_import(&self, i: usize) -> bool {
        self.toks[i].kind == KwUse || self.toks[i].kind == KwPub && self.toks[i + 1].kind == KwUse
    }
    fn is_tall(&self, i: usize) -> bool {
        let end = (i + 1..self.toks.len()).find(|k| self.plan.owner[*k] == self.plan.owner[i]).unwrap_or(self.toks.len() - 1);
        self.toks[i].kind == At || self.broken_between(i, end) || self.target(i) * INDENT + self.across(i, end) > self.limit
    }
    fn parts(&self, i: usize, item_line: usize, after_import: bool) -> bool {
        if after_import || self.is_import(i) { after_import != self.is_import(i) } else { self.line > item_line || self.is_tall(i) }
    }

    fn gap(&mut self, i: usize, last: bool, apart: bool, found: &mut Vec<Comment<'a>>) {
        let flags = self.plan.flags[i];
        let t = self.toks[i];
        let breaks = last || self.breaks(i);
        let target = if breaks { self.target(i) } else { self.indent };
        let opened = i > 0 && self.toks[i - 1].kind.is_open();
        let owner = self.plan.owner[i] as usize;
        let lines = i == 0 || last || flags & flag::QUOTED != 0 || matches!(self.plan.groups[owner].kind, Kind::Braces | Kind::Branches | Kind::Root) && owner != NONE as usize;
        let mut blank = flags & flag::BLANK != 0 && lines;
        found.clear();
        if flags & flag::COMMENT != 0 {
            comments(self.gap_text(i), found);
        }
        let mut wanted = apart && !blank && !opened && !found.iter().any(|c| c.blank_before);
        for (k, c) in found.iter().enumerate() {
            let inside = if t.kind.is_close() { self.scopes.last().unwrap().inside } else { target };
            let first = k == 0 && opened;
            let apart = c.own_line && std::mem::take(&mut wanted);
            self.comment(c, inside, (c.blank_before && lines || apart) && !first);
        }
        if last {
            return;
        }
        blank |= wanted;
        if breaks {
            if !self.out.is_empty() {
                self.new_line(blank && !t.kind.is_close() && !(opened && found.is_empty()));
            }
            self.indent = target;
            self.pad(target * INDENT);
        } else if if found.is_empty() { flags & flag::SPACE != 0 } else { !matches!(t.kind, Comma | Semi | RParen | RBracket) } {
            self.out.push(' ');
        }
    }

    fn comment(&mut self, c: &Comment, indent: usize, blank: bool) {
        if c.own_line || self.out.is_empty() {
            if !self.out.is_empty() {
                self.new_line(blank);
            }
            self.pad(indent * INDENT);
        } else {
            if c.is_line() {
                self.trailing.push(Trailing { line: self.line, at: self.out.len(), column: self.column() });
            }
            if !self.out.ends_with(['(', '[']) || c.is_line() {
                self.out.push(' ');
            }
        }
        self.copy_lines(c.text);
    }

    fn token(&mut self, i: usize, flags: u16) -> usize {
        let t = self.toks[i];
        if flags & flag::MACRO != 0 {
            self.macro_input(i, t.close_index());
            return t.close_index() + 1;
        }
        if t.kind.is_open() {
            self.scopes.push(Scope { open: t.kind, inside: self.indent + 1, close: self.indent });
        } else if t.kind.is_close() && self.scopes.len() > 1 {
            self.scopes.pop();
        }
        match t.kind {
            StrHead => self.holes += 1,
            StrTail => self.holes = self.holes.saturating_sub(1),
            _ => {}
        }
        let text = self.source(t.lo - (t.kind == FmtSpec) as u32, t.hi);
        if flags & flag::TALL != 0 { self.copy_lines(text) } else { self.copy(text) }
        i + 1
    }
    fn macro_input(&mut self, open: usize, close: usize) {
        let inside = self.lines_inside(open, close).min().unwrap_or(0);
        let new = (self.indent + 1) * INDENT;
        for i in open..=close {
            if i > open {
                let mut gap = self.gap_text(i);
                while let Some(n) = gap.find('\n') {
                    self.copy_lines(gap[..n].trim_end());
                    self.new_line(false);
                    gap = &gap[n + 1..];
                    let text = gap.trim_start_matches([' ', '\t']);
                    if i == close && text.is_empty() {
                        self.pad(self.indent * INDENT);
                    } else if !text.starts_with(['\n', '\r']) {
                        self.pad(new + columns(&gap[..gap.len() - text.len()]) - inside);
                    }
                    gap = text;
                }
                self.copy_lines(gap);
            }
            self.copy_lines(self.source(self.toks[i].lo, self.toks[i].hi));
        }
    }
    fn lines_inside(&self, open: usize, close: usize) -> impl Iterator<Item = usize> {
        let line_before = |i: usize| self.gap_text(i).rfind('\n').map(|n| &self.gap_text(i)[n + 1..]);
        let comments = |i: usize| self.gap_text(i).split('\n').skip(1).filter(|l| l.contains('/')).map(|l| &l[..l.len() - l.trim_start().len()]);
        (open + 1..=close).flat_map(move |i| comments(i).chain(line_before(i).filter(|l| i != close && !l.contains('/')))).map(columns)
    }

    fn align(self) -> String {
        if self.trailing.len() < 2 {
            return self.out;
        }
        let mut out = String::with_capacity(self.out.len() + self.trailing.len() * 8);
        let mut copied = 0;
        for run in self.trailing.chunk_by(|a, b| a.line + 1 == b.line) {
            let column = run.iter().map(|t| t.column).max().unwrap();
            for t in run {
                out.push_str(&self.out[copied..t.at]);
                out.extend(std::iter::repeat_n(' ', column - t.column));
                copied = t.at;
            }
        }
        out + &self.out[copied..]
    }
}
