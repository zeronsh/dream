use dream_base::{Symbol, Text};
use dream_ast::attribute::is_of_the_language;
use dream_ast::{Ast, FnFlavor, Item, Sheet, ItemId, ItemKind, Token, TokenKind, TokenRange};
use dream_base::{Diag, FileId, FxHashMap, FxHashSet, Move, SourceFile, SourceMap, Span, sym};
use dream_link::Edit;
use dream_sema::{Unit, Was};
use dream_thir::DefId;

#[derive(Default)]
pub struct Outline {
    root: Vec<Slot>,
    members: Vec<Slot>,
    damaged: Span,
    makes_items: bool,
    imports: u32,
}

#[derive(Clone, Copy, Debug)]
struct Slot {
    lo: u32,
    hi: u32,
    inside: u32,
    item: ItemId,
    made: (u32, u32),
    is_closed: bool,
    what: What,
}
#[derive(Clone, Copy, Debug, PartialEq)]
enum What {
    Fixed,
    Body { def: DefId, yields: bool },
    Group { first: u32, end: u32 },
}

fn braces(ast: &Ast, item: ItemId) -> Option<usize> {
    let tokens = ast.items[item].tokens;
    let open = match ast.items[item].kind {
        ItemKind::Fn(f) if f.body.is_some() => f.body_tokens.start as usize,
        ItemKind::Test { .. } | ItemKind::Impl { .. } | ItemKind::Trait { .. } | ItemKind::Service { .. } => tokens.range().find(|i| ast.tokens[*i].kind == TokenKind::LBrace)?,
        _ => return None,
    };
    (ast.tokens[open].kind == TokenKind::LBrace && ast.tokens[open].close_index() + 1 == tokens.end as usize).then_some(open)
}
fn has_macros(ast: &Ast, tokens: TokenRange) -> bool {
    let sites = &ast.sites[ast.sites.partition_point(|s| *s < tokens.start)..ast.sites.partition_point(|s| *s < tokens.end)];
    sites.iter().map(|s| &ast.tokens[*s as usize..]).any(|t| t[0].kind != TokenKind::At || t.get(1).is_some_and(|t| !t.kind.is_open() && (matches!(t.sym(), sym::DERIVE | sym::SAMPLED) || !is_of_the_language(t.sym()))))
}
fn yields(ast: &Ast, tokens: TokenRange) -> bool {
    ast.tokens[tokens.range()].iter().any(|t| t.kind == TokenKind::KwYield)
}
fn has_plain_body(ast: &Ast, item: ItemId) -> bool {
    let plain = match ast.items[item].kind {
        ItemKind::Fn(f) => f.flavor == FnFlavor::Normal,
        ItemKind::Test { params, .. } => params.is_empty(),
        _ => false,
    };
    plain && !has_macros(ast, ast.items[item].tokens)
}

fn has_params(ast: &Ast, item: ItemId) -> bool {
    matches!(ast.items[item].kind, ItemKind::Test { params, .. } if !params.is_empty())
}

fn is_macro_call(ast: &Ast, item: ItemId) -> bool {
    matches!(ast.items[item].kind, ItemKind::MacroCall { .. })
}

fn is_closed(ast: &Ast, item: ItemId) -> bool {
    let ends = |kind| ast.tokens[ast.items[item].tokens.range()].last().is_some_and(|t| t.kind == kind);
    let braced = match ast.items[item].kind {
        ItemKind::Fn(f) => f.body.is_some(),
        ItemKind::Struct { tuple, .. } => !tuple,
        ItemKind::Test { .. } | ItemKind::Law { .. } | ItemKind::Impl { .. } | ItemKind::Trait { .. } | ItemKind::Service { .. } | ItemKind::Enum { .. } => true,
        _ => false,
    };
    braced && ends(TokenKind::RBrace)
}

fn apart<'t>(tokens: &'t [Token], items: &[Span]) -> Option<Vec<&'t [Token]>> {
    let items = &items[items.partition_point(|i| i.lo < tokens[0].lo)..];
    let mut rest = tokens;
    let mut out = vec![];
    for item in items {
        let Some(first) = rest.first() else { break };
        let end = rest.partition_point(|t| t.lo < item.hi);
        if first.lo != item.lo || rest[end - 1].hi != item.hi {
            return None;
        }
        let (one, more) = rest.split_at(end);
        out.push(one);
        rest = more;
    }
    rest.is_empty().then_some(out)
}

impl Outline {
    pub fn new(ast: &Ast, sources: &SourceMap, def_of: impl Fn(ItemId) -> Option<DefId>) -> Outline {
        let mut items: Vec<(u32, u32, ItemId)> = vec![];
        for (i, item) in ast.items.iter_enumerated() {
            if !item.tokens.is_empty() && item.tokens.end as usize <= ast.written {
                let tokens = &ast.tokens[item.tokens.range()];
                items.push((tokens[0].lo, tokens[tokens.len() - 1].hi, i));
            }
        }
        items.sort_by_key(|i| (i.0, std::cmp::Reverse(i.1)));
        let mut out = Outline { damaged: ast.damaged, ..Outline::default() };
        for (lo, hi, i) in items {
            let mut slot = Slot { lo, hi, inside: lo, item: i, made: (0, 0), is_closed: is_closed(ast, i), what: What::Fixed };
            if let Some(open) = braces(ast, i) {
                slot.inside = ast.tokens[open].lo;
                match def_of(i) {
                    Some(def) if has_plain_body(ast, i) => slot.what = What::Body { def, yields: yields(ast, ast.items[i].tokens) },
                    _ if matches!(ast.items[i].kind, ItemKind::Impl { .. } | ItemKind::Trait { .. } | ItemKind::Service { .. }) => {
                        let first = out.members.len() as u32;
                        slot.what = What::Group { first, end: first };
                    }
                    _ => {}
                }
            }
            let Some(outer) = out.root.last_mut().filter(|o| lo < o.hi) else {
                out.root.push(slot);
                continue;
            };
            out.makes_items |= is_macro_call(ast, i);
            match &mut outer.what {
                What::Group { first, end } => match out.members[*first as usize..].last_mut() {
                    Some(member) if lo < member.hi => member.what = What::Fixed,
                    _ => {
                        if matches!(slot.what, What::Group { .. }) {
                            slot.what = What::Fixed;
                        }
                        out.members.push(slot);
                        *end += 1;
                    }
                },
                what => *what = What::Fixed,
            }
        }
        out.cover_replaced_items(ast);
        out.find_made_items(ast, sources);
        out
    }

    fn cover_replaced_items(&mut self, ast: &Ast) {
        let end_of = |s: &Slot| ast.items[s.item].tokens.end;
        let site_in = |from: u32, to: u32| ast.sites.get(ast.sites.partition_point(|s| *s < from)).is_some_and(|s| *s < to);
        let mut all = Vec::with_capacity(self.root.len());
        let mut done = 0;
        let written = std::mem::take(&mut self.root);
        let mut replaced = 0;
        let is_replaced = |i: &&Item| i.tokens.start as usize >= ast.written && !i.span.is_none();
        let mut replaced_items: Vec<Span> = ast.root.iter().map(|i| &ast.items[*i]).filter(is_replaced).map(|i| i.span).collect();
        replaced_items.sort_unstable_by_key(|s| s.lo);
        let end_of_file = ast.tokens[..ast.written].iter().rposition(|t| t.kind != TokenKind::Eof).map_or(0, |i| i as u32 + 1);
        for slot in written.into_iter().map(Some).chain([None]) {
            let start = slot.map_or(end_of_file, |s| ast.items[s.item].tokens.start);
            if start < replaced {
                continue;
            }
            let has_site = site_in(done, start);
            let mut at = replaced.max(done);
            while has_site && at < start {
                let close = ast.tokens[at as usize].kind.is_open().then(|| ast.tokens[at as usize].close_index() as u32);
                at = close.unwrap_or(at).max(at).saturating_add(1);
            }
            replaced = at.min(ast.written as u32);
            if start < replaced {
                continue;
            }
            if has_site {
                let slot_of = |tokens: &[Token]| {
                    let (first, last) = (&tokens[0], &tokens[tokens.len() - 1]);
                    Slot { lo: first.lo, hi: last.hi, inside: first.lo, item: ItemId::NONE, made: (0, 0), is_closed: last.kind == TokenKind::RBrace, what: What::Fixed }
                };
                let tokens = &ast.tokens[done as usize..start as usize];
                match apart(tokens, &replaced_items) {
                    Some(each) => all.extend(each.into_iter().map(slot_of)),
                    None => all.push(slot_of(tokens)),
                }
            }
            let Some(mut slot) = slot else { break };
            done = end_of(&slot);
            if let What::Group { first, end } = slot.what {
                let members = &self.members[first as usize..end as usize];
                let open = braces(ast, slot.item).map_or(done, |open| open as u32);
                let starts = members.iter().map(|m| ast.items[m.item].tokens.start).chain([done]);
                if std::iter::once(open).chain(members.iter().map(end_of)).zip(starts).any(|(from, to)| site_in(from, to)) {
                    slot.what = What::Fixed;
                }
            }
            all.push(slot);
        }
        self.root = all;
    }

    pub fn bodies(&self) -> impl Iterator<Item = u32> {
        self.root.iter().chain(&self.members).filter(|s| matches!(s.what, What::Body { .. })).map(|s| s.inside)
    }

    pub fn typical_body(&self) -> Option<u32> {
        let mut all: Vec<(u32, u32)> = self.root.iter().chain(&self.members).filter(|s| matches!(s.what, What::Body { .. })).map(|s| (s.hi - s.lo, s.inside)).collect();
        all.sort_unstable();
        all.get(all.len() / 2).map(|s| s.1)
    }

    pub fn start_of_item(&self, at: u32) -> Option<u32> {
        self.root[..self.root.partition_point(|s| s.lo <= at)].last().map(|s| s.lo)
    }

    fn find_made_items(&mut self, ast: &Ast, sources: &SourceMap) {
        let mut next = 0;
        for item in ast.root.iter().take_while(|i| !ast.items[**i].tokens.is_empty()) {
            let tokens = &ast.tokens[ast.items[*item].tokens.range()];
            let at = sources.called(Span::new(tokens[0].lo, tokens[tokens.len() - 1].hi)).lo;
            let slot = self.root.partition_point(|s| s.lo <= at).checked_sub(1).map(|i| &mut self.root[i]).filter(|s| at < s.hi);
            let Some(slot) = slot.filter(|s| s.made.1 == next || s.made == (0, 0) && (s.item.is_none() || s.item == *item || has_params(ast, s.item) || is_macro_call(ast, s.item))) else {
                self.makes_items = true;
                return;
            };
            if slot.made == (0, 0) {
                (slot.item, slot.made.0, slot.inside) = (*item, next, if slot.item.is_some() && slot.item != *item { slot.lo } else { slot.inside });
            }
            next += 1;
            slot.made.1 = next;
        }
        self.imports = next;
        self.makes_items |= self.root.iter().any(|s| s.made == (0, 0) && s.item.is_some() && !is_macro_call(ast, s.item)) || ast.root[next as usize..].iter().any(|i| !ast.items[*i].tokens.is_empty());
    }
}

pub struct Change {
    pub ast: Ast,
    pub bodies: Vec<Written>,
    pub edits: Vec<Edit>,
    pub diags: Vec<Diag>,
    pub regions: Vec<Span>,
    pub units: Option<Vec<Unit>>,
    pub reproduced: Vec<Reproduced>,
}

#[derive(Clone, Copy, Debug)]
pub struct Reproduced {
    pub ast: usize,
    pub item: ItemId,
    pub old: usize,
    pub made: (u32, u32),
}

#[derive(Clone, Copy, Debug)]
pub struct Written {
    pub def: DefId,
    pub item: ItemId,
    pub header: bool,
}

pub struct Edited<'a> {
    pub id: FileId,
    pub outline: &'a Outline,
    pub old: &'a SourceFile,
    pub old_ast: &'a Ast,
    pub old_index: usize,
    pub new_index: usize,
    pub diags: &'a [Diag],
    pub new: Text,
    pub new_base: u32,
}

pub fn is_found(old: &str, new: &str) -> bool {
    let mut sources = SourceMap::default();
    let id = sources.add("a.dream", "a", old);
    let (ast, diags) = dream_parse::parse_file(id, sources.file(id));
    let outline = Outline::new(&ast, &sources, |i| Some(DefId(i.0)));
    let e = Edited { id, outline: &outline, old: sources.file(id), old_ast: &ast, old_index: 0, new_index: 1, diags: &diags, new: new.into(), new_base: 1 };
    e.change(1 << 30, &mut vec![], false).is_some()
}

fn common_prefix(a: &[u8], b: &[u8]) -> usize {
    const BLOCK: usize = 256;
    let blocks = a.chunks_exact(BLOCK).zip(b.chunks_exact(BLOCK)).take_while(|(x, y)| x == y).count() * BLOCK;
    blocks + a[blocks..].iter().zip(&b[blocks..]).take_while(|(x, y)| x == y).count()
}
fn common_suffix(a: &[u8], b: &[u8]) -> usize {
    const BLOCK: usize = 256;
    let blocks = a.rchunks_exact(BLOCK).zip(b.rchunks_exact(BLOCK)).take_while(|(x, y)| x == y).count() * BLOCK;
    blocks + a[..a.len() - blocks].iter().rev().zip(b[..b.len() - blocks].iter().rev()).take_while(|(x, y)| x == y).count()
}

fn newlines(text: &[u8]) -> i32 {
    text.iter().filter(|b| **b == b'\n').count() as i32
}
fn find(text: &[u8], what: &[u8]) -> Option<usize> {
    let first = *what.first()?;
    let mut at = 0;
    while let Some(next) = text[at..].iter().position(|b| *b == first) {
        at += next;
        if text[at..].starts_with(what) {
            return Some(at);
        }
        at += 1;
    }
    None
}

const LONGEST_REACH: usize = 3;
const NEXT_ITEMS: usize = 8;
const NEAR: usize = 16 << 10;
const NEVER_CLOSED: &str = "E0003";

struct Region {
    slots: std::ops::Range<usize>,
    left: u32,
    right: u32,
    start: usize,
    end: usize,
    is_open: bool,
}

struct Parsed {
    ast: Ast,
    diags: Vec<Diag>,
    own: usize,
}

impl Edited<'_> {
    fn same(&self, old: ItemId, new: Option<ItemId>) -> Unit {
        Unit { ast: if new.is_some() { self.new_index } else { self.old_index }, item: new.unwrap_or(old), was: Was::Same(self.old_index, old), members: vec![] }
    }
    fn old_text(&self, lo: u32, hi: u32) -> &str {
        &self.old.text[(lo - self.old.base) as usize..(hi - self.old.base) as usize]
    }

    pub fn change(&self, from: u32, moves: &mut Vec<Move>, by_units: bool) -> Option<(Change, u32)> {
        let (old, new) = (self.old.text.as_bytes(), self.new.as_bytes());
        let base = self.old.base;
        let is_the_same = std::ptr::eq(old, new);
        let same = if is_the_same { old.len() } else { common_prefix(old, new) };
        let rest = common_suffix(&old[same..], &new[same..]);
        let (lo, hi) = (base + same as u32, base + (old.len() - rest) as u32);
        moves.push(Move { from: base, to: self.new_base });
        if lo == hi && old.len() == new.len() {
            return Some((Change { ast: Ast::default(), bodies: vec![], edits: vec![], diags: vec![], regions: vec![], units: None, reproduced: vec![] }, from));
        }
        let hunks = self.hunks();
        if hunks.len() > 1 {
            let before = moves.len();
            if let Some(found) = self.by_hunks(&hunks, from, moves, by_units) {
                return Some(found);
            }
            moves.truncate(before);
        }
        let edit = Edit {
            start: lo,
            end: hi + old[old.len() - rest..].iter().position(|b| *b == b'\n').unwrap_or(rest) as u32 + 1,
            end_of_file: base + old.len() as u32,
            lines: newlines(&new[same..new.len() - rest]) - newlines(&old[same..old.len() - rest]),
        };
        let root = &self.outline.root[..];
        let touched = |slots: &[Slot]| slots.partition_point(|s| s.hi < lo)..slots.partition_point(|s| s.lo <= hi);
        let outer = touched(root);
        if !by_units
            && outer.len() == 1
            && let Slot { inside, hi: end, what: What::Group { first, end: last }, .. } = root[outer.start]
            && lo > inside
            && hi < end
            && !self.damage_meets(inside, end)
        {
            let slots = &self.outline.members[first as usize..last as usize];
            let first_token = braces(self.old_ast, root[outer.start].item)? + 1;
            let region = self.region(slots, touched(slots), (inside + 1, end - 1), first_token)?;
            let mut inner = moves.clone();
            if let Some(found) = self.pieces(&region, slots, from, &mut inner, edit, false) {
                *moves = inner;
                return Some(found);
            }
        }
        let mut range = outer;
        let damaged = self.damaged();
        if !damaged.is_none() {
            let near = root.partition_point(|s| s.hi <= damaged.lo)..root.partition_point(|s| s.lo < damaged.hi);
            let left = near.start.checked_sub(1).map_or(base, |i| root[i].hi);
            let right = root.get(near.end).map_or(u32::MAX, |s| s.lo);
            if hi >= left && lo <= right {
                range = range.start.min(near.start)..range.end.max(near.end);
            }
        }
        let before = moves.len();
        let rest = root.len() - range.end;
        let reaches = (0..=LONGEST_REACH.min(rest)).chain(Some(rest).filter(|r| *r > LONGEST_REACH));
        for slots in reaches.map(|more| range.start..range.end + more).chain([0..root.len()]) {
            let region = self.region(root, slots, (base, base + old.len() as u32), 0)?;
            if let Some(found) = self.pieces(&region, root, from, moves, edit, by_units) {
                return Some(found);
            }
            moves.truncate(before);
        }
        None
    }

    fn hunks(&self) -> Vec<Region> {
        let (old, new, slots) = (self.old.text.as_bytes(), self.new.as_bytes(), &self.outline.root[..]);
        let base = self.old.base;
        let own = base..=base + old.len() as u32;
        let mut out: Vec<Region> = vec![];
        if !self.outline.damaged.is_none() || self.diags.iter().any(|d| own.contains(&d.span.lo)) {
            return out;
        }
        let (mut o, mut n, mut next) = (0, 0, 0);
        loop {
            let same = common_prefix(&old[o..], &new[n..]);
            (o, n) = (o + same, n + same);
            if o == old.len() && n == new.len() {
                return out;
            }
            let mut first = slots.partition_point(|s| s.hi < base + o as u32);
            while first > next && !slots[first - 1].is_closed {
                first -= 1;
            }
            let (first, left, start) = match out.pop_if(|_| first <= next) {
                Some(h) => (h.slots.start, h.left, h.start),
                None => {
                    let left = if first > 0 { slots[first - 1].hi } else { base };
                    (first, left, n - (o - (left - base) as usize))
                }
            };
            let near = &new[n..new.len().min(n + NEAR)];
            let follows = |j: &usize| {
                let text = &old[(slots[*j].lo - base) as usize..(slots[*j].hi - base) as usize];
                let at = n + find(near, &text[..text.len().min(NEAR / 4)])?;
                (at > 0 && new[at - 1] == b'\n' && new[at..].starts_with(text)).then_some((*j, at))
            };
            let from = slots.partition_point(|s| s.lo < base + o as u32);
            let candidates = (from..slots.len().min(from + NEXT_ITEMS)).filter_map(|j| follows(&j));
            let found = candidates.min_by_key(|(j, at)| (slots[*j].lo - base) as usize - o + at - n);
            let (end_slot, right, end) = found.map_or((slots.len(), base + old.len() as u32, new.len()), |(j, at)| (j, slots[j].lo, at));
            out.push(Region { slots: first..end_slot, left, right, start, end, is_open: false });
            if found.is_none() {
                return out;
            }
            (o, n, next) = ((right - base) as usize, end, end_slot);
        }
    }

    fn by_hunks(&self, hunks: &[Region], from: u32, moves: &mut Vec<Move>, by_units: bool) -> Option<(Change, u32)> {
        let slots = &self.outline.root[..];
        let (mut parts, mut starts) = (vec![], vec![]);
        let mut next = from;
        for h in hunks {
            let text = self.new.get(h.start..h.end)?;
            let (ast, diags) = dream_parse::parse_file(self.id, &SourceFile { path: Default::default(), module: String::new(), text: text.into(), base: next });
            if !diags.is_empty() || !ast.damaged.is_none() || h.start > 0 && ast.trusted.or(ast.small).is_some() || !self.keeps_the_mark(h, &ast) {
                return None;
            }
            starts.push(next);
            next = ast.tokens.last().map_or(0, |t| t.hi).max(next + text.len() as u32) + 1;
            parts.push(ast);
        }
        let mut ends = 0;
        let roots: Vec<_> = parts.iter().map(|p| {
            let start = ends;
            ends += p.root.len();
            start..ends
        }).collect();
        let ast = Ast::join(parts);
        let blocks: Vec<Span> = dream_sema::blocks_with_items(&ast).map(|b| b.0).collect();
        let before = moves.len();
        let places: Vec<(u32, u32)> = starts.iter().zip(hunks).map(|(from, h)| (*from, h.start as u32)).collect();
        let mut pairs = Pairs { of: self, ast: &ast, places: &places, moves: &mut *moves, bodies: vec![], reproduced: vec![], blocks: &blocks };
        let is_paired = hunks.iter().zip(&roots).all(|(h, root)| pairs.pair(&slots[h.slots.clone()], &ast.root[root.clone()]).is_some());
        let mut units = None;
        if !is_paired || by_units && !pairs.bodies.is_empty() {
            if self.outline.makes_items {
                return None;
            }
            let same = |s: &Slot| self.old_ast.root[s.made.0 as usize..s.made.1 as usize].iter().map(|i| self.same(*i, None));
            pairs.moves.truncate(before);
            pairs.bodies.clear();
            let old: Vec<Slot> = hunks.iter().flat_map(|h| &slots[h.slots.clone()]).copied().collect();
            let mut arranged = pairs.arrange(&old, &ast.root, false).into_iter();
            let mut all = vec![];
            let mut done = 0;
            for (h, root) in hunks.iter().zip(&roots) {
                all.extend(slots[done..h.slots.start].iter().flat_map(same));
                all.extend(arranged.by_ref().take(root.len()).flatten());
                done = h.slots.end;
            }
            all.extend(slots[done..].iter().flat_map(same));
            all.extend(self.old_ast.root[self.outline.imports as usize..].iter().map(|i| self.same(*i, None)));
            units = Some(all);
        }
        let (bodies, reproduced) = (pairs.bodies, pairs.reproduced);
        let (old, new, base) = (self.old.text.as_bytes(), self.new.as_bytes(), self.old.base);
        let mut lines = 0;
        let mut edits = vec![];
        for (h, start) in hunks.iter().zip(&starts) {
            lines += newlines(&new[h.start..h.end]) - newlines(&old[(h.left - base) as usize..(h.right - base) as usize]);
            edits.push(Edit { start: h.left, end: h.right, end_of_file: base + old.len() as u32, lines });
            moves.push(Move { from: h.right, to: self.new_base + h.end as u32 });
            moves.push(Move { from: *start, to: self.new_base + h.start as u32 });
        }
        let regions = hunks.iter().map(|h| Span::new(h.left, h.right)).collect();
        Some((Change { ast, bodies, edits, diags: vec![], regions, units, reproduced }, next))
    }

    fn damaged(&self) -> Span {
        let own = self.old.base..self.old.base + self.old.text.len() as u32 + 1;
        let open = self.diags.iter().filter(|d| d.code == NEVER_CLOSED && own.contains(&d.span.lo)).map(|d| d.span.lo).min();
        match (open, self.outline.damaged) {
            (None, d) => d,
            (Some(at), d) => Span::new(if d.is_none() { at } else { at.min(d.lo) }, u32::MAX),
        }
    }

    fn damage_meets(&self, lo: u32, hi: u32) -> bool {
        let d = self.damaged();
        !d.is_none() && d.lo < hi && lo < d.hi
    }

    fn region(&self, slots: &[Slot], mut range: std::ops::Range<usize>, bounds: (u32, u32), first_token: usize) -> Option<Region> {
        let blamed_at_the_start = |range: &std::ops::Range<usize>| {
            let before = if range.start > 0 { slots[range.start - 1].hi } else { bounds.0 };
            let first = slots.get(range.start).map_or(bounds.1, |s| s.lo);
            self.diags.iter().any(|d| before <= d.span.lo && d.span.lo <= first)
        };
        while range.start > 0 && (!slots[range.start - 1].is_closed || self.brackets_cross(first_token, slots[range.start - 1].hi) || blamed_at_the_start(&range)) {
            range.start -= 1;
        }
        let left = if range.start > 0 { slots[range.start - 1].hi } else { bounds.0 };
        let right = slots.get(range.end).map_or(bounds.1, |s| s.lo);
        let start = (left - self.old.base) as usize;
        let end = (right - self.old.base) as usize + self.new.len() - self.old.text.len();
        let is_root = std::ptr::eq(slots, &self.outline.root[..]);
        let is_whole = range.end == slots.len() && is_root;
        let is_open = !is_whole && self.brackets_cross(first_token, right) || !is_root && range.start == 0 && blamed_at_the_start(&range);
        Some(Region { slots: range, left, right, start, end, is_open })
    }

    fn brackets_cross(&self, first_token: usize, at: u32) -> bool {
        if self.diags.is_empty() {
            return false;
        }
        let tokens = &self.old_ast.tokens;
        let mut i = first_token;
        while i < tokens.len() && tokens[i].kind != TokenKind::Eof && tokens[i].lo < at {
            let end = if tokens[i].kind.is_open() { tokens[i].close_index().max(i) } else { i };
            if end > i && tokens.get(end).is_none_or(|t| t.lo >= at) {
                return true;
            }
            i = end + 1;
        }
        false
    }

    fn parse(&self, region: &Region, slots: &[Slot], from: u32) -> Option<Parsed> {
        let is_root = std::ptr::eq(slots, &self.outline.root[..]);
        let is_all = is_root && region.slots == (0..slots.len());
        let damaged = self.damaged();
        let hides_more = self.old_ast.strays > 1 && region.left <= damaged.lo && damaged.lo < region.right;
        if region.is_open || hides_more && !is_all {
            return None;
        }
        let text = self.new.get(region.start..region.end)?;
        let ends = text.trim_end_matches([' ', '\t']);
        let is_apart = ends.is_empty() || ends.ends_with('\n') || region.end == self.new.len();
        let part = |text: &str| dream_parse::parse_file(self.id, &SourceFile { path: Default::default(), module: String::new(), text: text.into(), base: from });
        let next = slots.get(region.slots.end);
        let is_blamed_there = next.is_some() && self.diags.iter().any(|d| d.span.lo == region.right);
        if is_apart && !is_blamed_there {
            let (ast, diags) = part(text);
            if region.start > 0 && ast.trusted.or(ast.small).is_some() || is_root && !self.keeps_the_mark(region, &ast) {
                return None;
            }
            if diags.is_empty() || is_root && next.is_none() {
                let own = ast.root.len();
                let is_right = self.stands_alone(&ast, region, None) && self.end_is_judged_alike(&ast, &diags, region, is_root && next.is_none());
                return is_right.then_some(Parsed { ast, diags, own });
            }
        }
        let next = next.filter(|_| is_root)?;
        let (ast, diags) = part(self.new.get(region.start..region.end + (next.hi - next.lo) as usize)?);
        if region.start > 0 && ast.trusted.or(ast.small).is_some() {
            return None;
        }
        let at = from + (region.end - region.start) as u32;
        let last = &ast.items[*ast.root.last()?];
        let tokens = &ast.tokens[last.tokens.range()];
        let follows = tokens.first()?.lo == at && tokens.last()?.hi == at + (next.hi - next.lo);
        let seen = |d: &Diag, from: u32| (d.span.lo.wrapping_sub(from), d.code, d.msg.clone());
        let before: Vec<_> = self.diags.iter().filter(|d| next.lo <= d.span.lo && d.span.lo <= next.hi).map(|d| seen(d, next.lo)).collect();
        let now: Vec<_> = diags.iter().filter(|d| d.span.lo >= at).map(|d| seen(d, at)).collect();
        if !follows || before != now || diags.iter().any(|d| d.code == NEVER_CLOSED) || !self.stands_alone(&ast, region, Some(at)) || !self.end_is_judged_alike(&ast, &diags, region, false) {
            return None;
        }
        let own = ast.root.len() - 1;
        let diags = diags.into_iter().filter(|d| d.span.lo < at).collect();
        Some(Parsed { ast, diags, own })
    }

    fn keeps_the_mark(&self, region: &Region, before: &Ast) -> bool {
        let Some(next) = self.outline.root.get(region.slots.end).filter(|_| region.slots.start == 0) else { return true };
        let name = self.new[region.end..].strip_prefix('@').map_or("", |t| t.split(|c: char| !c.is_alphanumeric() && c != '_').next().unwrap());
        let was = [self.old_ast.trusted, self.old_ast.small].iter().flatten().any(|s| s.lo == next.lo);
        let is = before.tokens.iter().all(|t| t.kind == TokenKind::Eof);
        was == is || !dream_parse::MARKS.iter().any(|m| m.as_str() == name)
    }

    fn stands_alone(&self, ast: &Ast, region: &Region, next: Option<u32>) -> bool {
        let damaged = ast.damaged;
        if damaged.is_none() {
            return true;
        }
        let is_macro = |s: &u32| ast.tokens[*s as usize].kind != TokenKind::At;
        let base = self.damaged();
        let elsewhere = !base.is_none() && (base.lo < region.left || base.lo >= region.right);
        !elsewhere && !ast.sites.iter().any(is_macro) && next.is_none_or(|at| damaged.hi <= at)
    }

    fn end_is_judged_alike(&self, ast: &Ast, diags: &[Diag], region: &Region, reaches_end: bool) -> bool {
        let base = self.damaged();
        let elsewhere = !base.is_none() && (base.lo < region.left || base.lo >= region.right);
        if reaches_end {
            let end = ast.tokens.last().map_or(u32::MAX, |t| t.lo);
            return !elsewhere || diags.iter().all(|d| d.span.lo < end);
        }
        let is_damaged = elsewhere || !ast.damaged.is_none();
        let after = self.outline.root.last().map_or(self.old.base, |s| s.hi);
        let is_whole = self.outline.root.last().is_none_or(|s| s.is_closed) && self.old.text[(after - self.old.base) as usize..].trim().is_empty();
        is_damaged != base.is_none() || is_whole
    }

    fn pieces(&self, region: &Region, slots: &[Slot], from: u32, moves: &mut Vec<Move>, edit: Edit, by_units: bool) -> Option<(Change, u32)> {
        let is_root = std::ptr::eq(slots, &self.outline.root[..]);
        let Parsed { ast, diags, own } = self.parse(region, slots, from)?;
        let before = moves.len();
        let blocks: Vec<Span> = dream_sema::blocks_with_items(&ast).map(|b| b.0).collect();
        let mut pairs = Pairs { of: self, ast: &ast, places: &[(from, region.start as u32)], moves, bodies: vec![], reproduced: vec![], blocks: &blocks };
        let old = &slots[region.slots.clone()];
        let mut units = None;
        if pairs.pair(old, &ast.root[..own]).is_none() || by_units && !pairs.bodies.is_empty() {
            if !is_root || self.outline.makes_items {
                return None;
            }
            pairs.moves.truncate(before);
            pairs.bodies.clear();
            let found = pairs.arrange(old, &ast.root[..own], false).into_iter().flatten();
            let same = |s: &Slot| self.old_ast.root[s.made.0 as usize..s.made.1 as usize].iter().map(|i| self.same(*i, None));
            let imports = self.old_ast.root[self.outline.imports as usize..].iter().map(|i| self.same(*i, None));
            units = Some(slots[..region.slots.start].iter().flat_map(same).chain(found).chain(slots[region.slots.end..].iter().flat_map(same)).chain(imports).collect());
        }
        let (bodies, reproduced) = (pairs.bodies, pairs.reproduced);
        let end = from + (region.end - region.start) as u32;
        moves.push(Move { from: region.right, to: self.new_base + region.end as u32 });
        moves.push(Move { from, to: self.new_base + region.start as u32 });
        let long = ast.tokens.last().map_or(end, |t| t.hi.max(end));
        let edit = if units.is_some() { Edit { start: edit.start.min(region.left), end: edit.end.max(region.right), ..edit } } else { edit };
        Some((Change { ast, bodies, edits: vec![edit], diags, regions: vec![Span::new(region.left, region.right)], units, reproduced }, long + 1))
    }
}

struct Pairs<'e> {
    of: &'e Edited<'e>,
    ast: &'e Ast,
    places: &'e [(u32, u32)],
    moves: &'e mut Vec<Move>,
    bodies: Vec<Written>,
    reproduced: Vec<Reproduced>,
    blocks: &'e [Span],
}
impl Pairs<'_> {
    fn offset(&self, pos: u32) -> u32 {
        let (from, at) = self.places[self.places.partition_point(|p| p.0 <= pos) - 1];
        pos - from + at
    }
    fn extent(&self, item: ItemId) -> Option<(u32, u32)> {
        let tokens = &self.ast.tokens[self.ast.items[item].tokens.range()];
        Some((self.offset(tokens.first()?.lo), self.offset(tokens.last()?.hi)))
    }
    fn text(&self, (lo, hi): (u32, u32)) -> &str {
        &self.of.new[lo as usize..hi as usize]
    }
    fn keeps_its_name(&self, item: ItemId, old: &[u8], new: &[u8]) -> bool {
        let item = &self.ast.items[item];
        let start = self.ast.tokens[item.tokens.start as usize].lo;
        let end = (item.name.span.hi - start) as usize;
        let ends = |text: &[u8]| text.get(end).is_some_and(|b| !b.is_ascii_alphanumeric() && *b != b'_' && b.is_ascii());
        matches!(item.kind, ItemKind::Fn(_)) && !item.name.span.is_none() && old.get(..end) == new.get(..end) && ends(old) && ends(new)
    }
    fn keeps_its_shape(&self, item: ItemId, before: bool) -> bool {
        let tokens = self.ast.items[item].tokens;
        let within = |x: &dream_ast::Item| x.tokens.start >= tokens.start && x.tokens.end <= tokens.end;
        let span = self.ast.items[item].span;
        let is_inside = |b: &Span| span.lo <= b.lo && b.hi <= span.hi;
        !self.blocks.iter().any(is_inside) && has_plain_body(self.ast, item) && yields(self.ast, tokens) == before && self.ast.items.iter().filter(|x| within(x)).count() == 1
    }
    fn has_macros_in_its_head(&self, item: ItemId) -> bool {
        let tokens = self.ast.items[item].tokens;
        braces(self.ast, item).is_none_or(|open| has_macros(self.ast, TokenRange { end: open as u32, ..tokens }))
    }
    fn head(&self, slot: &Slot, item: ItemId) -> Option<bool> {
        let (lo, _) = self.extent(item)?;
        let inside = self.offset(self.ast.tokens[braces(self.ast, item)?].lo);
        Some(self.of.old_text(slot.lo, slot.inside) == self.text((lo, inside)))
    }

    fn pair(&mut self, slots: &[Slot], items: &[ItemId]) -> Option<()> {
        if slots.len() != items.len() {
            return None;
        }
        for (s, i) in slots.iter().zip(items) {
            let item = &self.ast.items[*i];
            let (lo, hi) = self.extent(*i)?;
            self.moves.push(Move { from: s.lo, to: self.of.new_base + lo });
            let old = self.of.old_text(s.lo, s.hi);
            let new = self.text((lo, hi));
            if old == new {
                continue;
            }
            let header = !self.head(s, *i)?;
            if s.what == What::Fixed || header && !self.keeps_its_name(*i, old.as_bytes(), new.as_bytes()) {
                return None;
            }
            match (s.what, item.kind) {
                (What::Body { def, yields: before }, _) => {
                    if !self.keeps_its_shape(*i, before) {
                        return None;
                    }
                    self.bodies.push(Written { def, item: *i, header });
                }
                (What::Group { first, end }, ItemKind::Impl { items, .. } | ItemKind::Trait { items, .. } | ItemKind::Service { items, .. }) if !header => {
                    let members = &self.of.outline.members[first as usize..end as usize];
                    self.pair(members, &self.ast.item_lists[items])?;
                }
                _ => return None,
            }
            self.moves.push(Move { from: s.hi - 1, to: self.of.new_base + hi - 1 });
        }
        Some(())
    }

    fn arrange(&mut self, slots: &[Slot], items: &[ItemId], members: bool) -> Vec<Vec<Unit>> {
        let mut by_text: FxHashMap<&str, Vec<usize>> = FxHashMap::default();
        for (i, s) in slots.iter().enumerate().rev() {
            by_text.entry(self.of.old_text(s.lo, s.hi)).or_default().push(i);
        }
        let mut taken = vec![false; slots.len()];
        let mut whole: Vec<Option<usize>> = vec![];
        for i in items {
            let found = self.extent(*i).and_then(|at| by_text.get_mut(self.text(at))?.pop());
            found.iter().for_each(|s| taken[*s] = true);
            whole.push(found);
        }
        let mut by_head: FxHashMap<&str, Vec<usize>> = FxHashMap::default();
        for (i, s) in slots.iter().enumerate().rev().filter(|(i, s)| !taken[*i] && s.what != What::Fixed) {
            by_head.entry(self.of.old_text(s.lo, s.inside)).or_default().push(i);
        }
        let mut out = vec![];
        for (i, found) in items.iter().zip(whole) {
            let unit = |was, members| Unit { ast: self.of.new_index, item: *i, was, members };
            let Some((lo, hi)) = self.extent(*i) else {
                out.push(vec![unit(Was::New, vec![])]);
                continue;
            };
            if let Some(s) = found {
                let s = &slots[s];
                self.moves.push(Move { from: s.lo, to: self.of.new_base + lo });
                self.moves.push(Move { from: s.hi - 1, to: self.of.new_base + hi - 1 });
                if members {
                    out.push(vec![self.of.same(s.item, Some(*i))]);
                } else {
                    out.push(self.of.old_ast.root[s.made.0 as usize..s.made.1 as usize].iter().map(|i| self.of.same(*i, None)).collect());
                }
                continue;
            }
            let old = braces(self.ast, *i).and_then(|open| {
                let head = self.text((lo, self.offset(self.ast.tokens[open].lo)));
                by_head.get_mut(head)?.pop()
            });
            let (was, inner) = old.and_then(|s| self.rewritten(&slots[s], *i, (lo, hi))).unwrap_or((Was::New, vec![]));
            out.push(vec![unit(was, inner)]);
            if was == Was::New && !members {
                self.find_what_was_made(slots, &mut taken, *i, (lo, hi));
            }
        }
        out
    }

    fn find_what_was_made(&mut self, slots: &[Slot], taken: &mut [bool], item: ItemId, (lo, hi): (u32, u32)) {
        let Some(open) = braces(self.ast, item) else { return };
        let head = self.text((lo, self.offset(self.ast.tokens[open].hi)));
        let is_replaced = |s: &Slot| s.what == What::Fixed && s.inside == s.lo && s.made.0 < s.made.1;
        let Some(at) = slots.iter().zip(&*taken).position(|(s, is_taken)| !is_taken && is_replaced(s) && self.of.old_text(s.lo, s.hi).starts_with(head)) else { return };
        let (s, head) = (&slots[at], head.len());
        taken[at] = true;
        self.moves.push(Move { from: s.lo, to: self.of.new_base + lo });
        self.members_move(s, item, head);
        self.moves.push(Move { from: s.hi - 1, to: self.of.new_base + hi - 1 });
        self.reproduced.push(Reproduced { ast: self.of.new_index, item, old: self.of.old_index, made: s.made });
    }

    fn members_move(&mut self, s: &Slot, item: ItemId, head: usize) {
        let old = self.of.old_text(s.lo, s.hi).as_bytes();
        let mut next = head;
        for i in &self.ast.item_lists[dream_sema::members_of(&self.ast.items[item].kind)] {
            let Some((lo, hi)) = self.extent(*i) else { continue };
            let end = braces(self.ast, *i).map_or(hi, |open| self.offset(self.ast.tokens[open].hi));
            let place = |hi: u32| {
                let text = self.text((lo, hi)).as_bytes();
                let within = |from: usize| Some((from + find(&old[from..], text)?, text.len()));
                within(next).or_else(|| within(head))
            };
            let Some((at, len)) = place(hi).or_else(|| place(end)) else { continue };
            self.moves.push(Move { from: s.lo + at as u32, to: self.of.new_base + lo });
            next = at + len;
        }
    }

    fn rewritten(&mut self, s: &Slot, item: ItemId, (lo, hi): (u32, u32)) -> Option<(Was, Vec<Unit>)> {
        let was = match (s.what, self.ast.items[item].kind) {
            (What::Body { def, yields: before }, _) if self.keeps_its_shape(item, before) => (Was::Rewritten(def), vec![]),
            (What::Group { first, end }, ItemKind::Impl { items, .. } | ItemKind::Trait { items, .. } | ItemKind::Service { items, .. }) if !self.has_macros_in_its_head(item) => {
                let members = &self.of.outline.members[first as usize..end as usize];
                let items: Vec<ItemId> = self.ast.item_lists[items].to_vec();
                (Was::Extended(self.of.old_index, s.item), self.arrange(members, &items, true).concat())
            }
            _ => return None,
        };
        self.moves.push(Move { from: s.lo, to: self.of.new_base + lo });
        self.moves.push(Move { from: s.hi - 1, to: self.of.new_base + hi - 1 });
        Some(was)
    }
}

pub struct Likeness<'a> {
    old: &'a Ast,
    new: &'a Ast,
    sources: &'a SourceMap,
    brought: Brought,
    brings: Brought,
}

#[derive(Default)]
struct Brought {
    paths: FxHashMap<Symbol, Vec<Symbol>>,
    from_homes: FxHashMap<&'static str, Vec<(Symbol, Vec<Symbol>)>>,
}

impl Brought {
    fn new(a: &Ast) -> Brought {
        let mut out = Brought::default();
        for i in &a.root {
            let ItemKind::Use(u) = a.items[*i].kind else { continue };
            let Some((name, mark)) = u.alias.sym.as_str().split_once('#') else { continue };
            let path: Vec<Symbol> = a.idents[u.path].iter().map(|i| i.sym).collect();
            if !is_number(mark) {
                out.from_homes.entry(name).or_default().push((u.alias.sym, path.clone()));
            }
            out.paths.insert(u.alias.sym, path);
        }
        out.from_homes.values_mut().for_each(|all| {
            all.sort_unstable_by_key(|x| x.0.as_str());
            all.dedup();
        });
        out
    }
}

fn is_number(mark: &str) -> bool {
    mark.starts_with(|c: char| c.is_ascii_digit())
}

impl<'a> Likeness<'a> {
    pub fn new(old: &'a Ast, new: &'a Ast, sources: &'a SourceMap) -> Likeness<'a> {
        Likeness { old, new, sources, brought: Brought::new(old), brings: Brought::new(new) }
    }
    pub fn of(&self, a: TokenRange, b: TokenRange) -> bool {
        let mut marks: FxHashMap<&str, &str> = FxHashMap::default();
        let mut marked = FxHashSet::default();
        let mut is_same = |a: &Token, b: &Token| {
            if a.kind != b.kind || a.kind.is_open() || !a.kind.can_be_a_name() {
                return a.kind == b.kind && (a.kind.is_open() || a.val == b.val);
            }
            let (from, to) = (self.brought.paths.get(&a.sym()), self.brings.paths.get(&b.sym()));
            let marked_names = a.sym().as_str().split_once('#').zip(b.sym().as_str().split_once('#'));
            if from != to {
                return false;
            }
            let Some(((name, was), (same, is))) = marked_names else { return a.val == b.val };
            name == same && self.brought.from_homes.get(name) == self.brings.from_homes.get(name) && (was == is || is_number(was) && is_number(is)) && *marks.entry(was).or_insert_with(|| if marked.insert(is) { is } else { "" }) == is
        };
        let (a, b) = (&self.old.tokens[a.range()], &self.new.tokens[b.range()]);
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| is_same(a, b)) && self.sources.are_alike(a, b)
    }
}

fn name_in(a: &Ast, item: ItemId) -> &'static str {
    let name = a.items[item].name.sym.as_str();
    name.split_once('#').map_or(name, |(name, _)| name)
}

pub fn made_again(r: &Reproduced, asts: &[Sheet], sources: &SourceMap, made: &[ItemId], def_of: impl Fn(ItemId) -> Option<DefId>) -> Option<Vec<Unit>> {
    let (old, new) = (&*asts[r.old], &*asts[r.ast]);
    let before = &old.root[r.made.0 as usize..r.made.1 as usize];
    if before.len() != made.len() {
        return None;
    }
    let likeness = Likeness::new(old, new, sources);
    let blocks: Vec<Span> = dream_sema::blocks_with_items(new).map(|b| b.0).collect();
    let heads_are_alike = |was: ItemId, is: ItemId| {
        let (Some(open), Some(brace)) = (braces(old, was), braces(new, is)) else { return false };
        likeness.of(TokenRange { end: open as u32 + 1, ..old.items[was].tokens }, TokenRange { end: brace as u32 + 1, ..new.items[is].tokens })
    };
    let rewritten = |was: ItemId, is: ItemId| {
        let (a, b) = (&old.items[was], &new.items[is]);
        let is_plain = |a: &Ast, i: ItemId| has_plain_body(a, i) && a.items.iter().filter(|x| x.tokens.start >= a.items[i].tokens.start && x.tokens.end <= a.items[i].tokens.end).count() == 1;
        let has_blocks = blocks.iter().any(|s| b.span.lo <= s.lo && s.hi <= b.span.hi);
        let is_kept = is_plain(old, was) && is_plain(new, is) && !has_blocks && yields(old, a.tokens) == yields(new, b.tokens);
        def_of(was).filter(|_| is_kept && heads_are_alike(was, is))
    };
    let unit = |was: ItemId, is: ItemId| {
        if likeness.of(old.items[was].tokens, new.items[is].tokens) && !has_macros(old, old.items[was].tokens) {
            return Unit { ast: r.old, item: was, was: Was::Same(r.old, was), members: vec![] };
        }
        Unit { ast: r.ast, item: is, was: rewritten(was, is).map_or(Was::New, Was::Rewritten), members: vec![] }
    };
    let members = |a: &Ast, item: ItemId| match a.items[item].kind {
        ItemKind::Impl { items, .. } => Some(a.item_lists[items].to_vec()),
        _ => None,
    };
    let extended = |was: ItemId, is: ItemId| {
        let (before, after) = (members(old, was)?, members(new, is)?);
        if !heads_are_alike(was, is) {
            return None;
        }
        let mut by_name: FxHashMap<&str, Vec<ItemId>> = FxHashMap::default();
        for i in before.iter().rev() {
            by_name.entry(name_in(old, *i)).or_default().push(*i);
        }
        let member = |is: &ItemId| match by_name.get_mut(name_in(new, *is)).and_then(Vec::pop) {
            Some(was) => Unit { ast: r.ast, item: *is, ..unit(was, *is) },
            None => Unit { ast: r.ast, item: *is, was: Was::New, members: vec![] },
        };
        Some(Unit { ast: r.ast, item: is, was: Was::Extended(r.old, was), members: after.iter().map(member).collect() })
    };
    let of_root = |(was, is): (&ItemId, &ItemId)| match unit(*was, *is) {
        u if u.was == Was::New => extended(*was, *is).unwrap_or(u),
        u => u,
    };
    Some(before.iter().zip(made).map(of_root).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Seen {
        bodies: Vec<String>,
        units: Option<Vec<String>>,
        broken: usize,
        read: usize,
    }

    fn edited(old: &str, new: &str, by_units: bool) -> Option<Seen> {
        let mut sources = SourceMap::default();
        let id = sources.add("a.dream", "a", old);
        let (ast, diags) = dream_parse::parse_file(id, sources.file(id));
        let outline = Outline::new(&ast, &sources, |i| Some(DefId(i.0)));
        let mut moves = vec![];
        let e = Edited { id, outline: &outline, old: sources.file(id), old_ast: &ast, old_index: 0, new_index: 1, diags: &diags, new: new.into(), new_base: 1 };
        let (change, _) = e.change(1000, &mut moves, by_units)?;
        moves.sort_by_key(|m| m.from);
        let after = SourceMap { files: vec![SourceFile { text: new.into(), ..sources.file(id).clone() }].into(), moves, ..SourceMap::default() };
        let whole = |a: &Ast, i: ItemId| {
            let tokens = &a.tokens[a.items[i].tokens.range()];
            Span::new(tokens[0].lo, tokens[tokens.len() - 1].hi)
        };
        let changed: Vec<DefId> = change.bodies.iter().map(|b| b.def).collect();
        let mut stays: Vec<ItemId> = ast.root.iter().copied().filter(|_| change.units.is_none()).collect();
        let shown = |u: &Unit| {
            let text = after.text(whole(if u.ast == 0 { &ast } else { &change.ast }, u.item)).to_owned();
            match u.was {
                Was::Same(0, _) => format!("same {text}"),
                Was::New => format!("new {text}"),
                Was::Rewritten(_) => format!("rewritten {text}"),
                was => format!("{was:?} {text}"),
            }
        };
        let mut units = None;
        for u in change.units.iter().flatten() {
            stays.extend(if let Was::Same(0, old) = u.was { Some(old) } else { None });
            let list = units.get_or_insert_with(Vec::new);
            match u.was {
                Was::Extended(0, _) => list.extend(u.members.iter().map(|m| format!("in a group: {}", shown(m)))),
                _ => list.push(shown(u)),
            }
        }
        for i in stays {
            let name = ast.items[i].name.span;
            assert_eq!(after.text(name), sources.text(name));
            if !changed.contains(&DefId(i.0)) && matches!(ast.items[i].kind, ItemKind::Fn(_)) {
                assert_eq!(after.text(whole(&ast, i)), sources.text(whole(&ast, i)));
            }
        }
        let bodies = change.bodies.iter().map(|b| after.text(change.ast.items[b.item].span).to_owned()).collect();
        Some(Seen { bodies, units, broken: change.diags.len(), read: change.regions.iter().map(|r| (r.hi - r.lo) as usize).sum() })
    }

    const BEFORE: &str = "use a.b\nconst N: u32 = 3\nfn one() -> u32 { 1 }\n\n@inline\npub fn two(n: u32) -> u32\n    requires n > 0\n{\n    n\n}\nstruct S { a: u32 }\nimpl S {\n    fn get(self) -> u32 { self.a }\n\n    fn set(mut self) { self.a = 1 }\n}\nimpl T for S { fn f() {} }\ntest \"a\" { one() }\n";

    fn after(change: &[(&str, &str)]) -> Option<Seen> {
        let new = change.iter().fold(BEFORE.to_owned(), |text, (from, to)| {
            assert_eq!(text.matches(from).count(), 1);
            text.replace(from, to)
        });
        edited(BEFORE, &new, false)
    }

    #[test]
    fn changed_bodies_are_found_and_everything_else_only_moves() {
        let bodies = |change: &[(&str, &str)]| after(change).filter(|c| c.units.is_none() && c.broken == 0).map(|c| c.bodies);
        assert_eq!(bodies(&[("{ 1 }", "{ 1 + 2 }")]).unwrap(), ["fn one() -> u32 { 1 + 2 }"]);
        assert_eq!(bodies(&[("{ 1 }", "{\n  1\n}")]).unwrap().len(), 1);
        assert_eq!(bodies(&[("{ self.a }", "{ self.a + 1 }")]).unwrap(), ["fn get(self) -> u32 { self.a + 1 }"]);
        assert_eq!(bodies(&[("{ self.a }", "{ 0 }"), ("fn f() {}", "fn f() { g() }"), ("{ one() }", "{ two() }")]).unwrap().len(), 3);
        assert_eq!(bodies(&[("    n\n", "    n + 1\n"), ("= 1 }", "= 2 }")]).unwrap().len(), 2);
        assert!(bodies(&[("\n\n@inline", "\n// a comment\n\n\n@inline")]).unwrap().is_empty());
        assert!(bodies(&[("\n\n    fn set", "\n    // set\n    fn set")]).unwrap().is_empty());
        assert_eq!(bodies(&[("requires n > 0", "requires n > 1")]).unwrap().len(), 1);
        assert_eq!(bodies(&[("fn get(self) -> u32", "fn get(self, n: u32) -> u64")]).unwrap(), ["fn get(self, n: u32) -> u64 { self.a }"]);
        assert!(bodies(&[("struct S", "// S\nstruct S"), ("use a.b\n", "use a.b\n\n")]).unwrap().is_empty());
        assert!(bodies(&[]).unwrap().is_empty());
    }

    #[test]
    fn nothing_between_two_edits_is_read_again() {
        let seen = after(&[("{ 1 }", "{ 1 + 2 }"), ("{ one() }", "{ two() }")]).unwrap();
        assert_eq!(seen.bodies.len(), 2);
        assert!(seen.read < BEFORE.len() / 2, "{} of {}", seen.read, BEFORE.len());
        let seen = after(&[("= 3", "= 4"), ("struct S { a: u32 }\n", ""), ("{ one() }", "{ two() }")]).unwrap();
        let changed: Vec<String> = seen.units.unwrap().into_iter().filter(|u| !u.starts_with("same ")).collect();
        assert_eq!(changed, ["new const N: u32 = 4", "rewritten test \"a\" { two() }"]);
        assert!(seen.read < BEFORE.len() / 2, "{} of {}", seen.read, BEFORE.len());
        assert_eq!(after(&[("{ 1 }", "{ 1 + }"), ("{ one() }", "{ two() }")]).unwrap().broken, 1);
        let units = after(&[("{ 1 }", "{ /* 1 }"), ("{ one() }", "{ two() */ }")]).unwrap().units.unwrap();
        assert_eq!(units.len(), 3, "{units:?}");
    }

    #[test]
    fn what_follows_a_brace_that_is_never_closed_is_not_read_again() {
        let seen = after(&[("    n\n", "    if n > 1 {\n    n\n")]).unwrap();
        assert_eq!(seen.broken, 1);
        assert!(seen.read < BEFORE.len() / 2, "{} of {}", seen.read, BEFORE.len());
        assert!(!seen.units.unwrap().iter().any(|u| u.contains("fn two")));
    }

    #[test]
    fn a_macro_whose_brace_is_never_closed_covers_the_rest_of_the_file() {
        for (from, to) in [("fn one()", "m!{ fn one()"), ("{ 1 }", "{ \"{a!({}\" }"), ("struct S", "m!(\nstruct S"), ("test \"a\"", "m!{ [")] {
            let broken = BEFORE.replace(from, to);
            assert!(broken != BEFORE);
            assert!(edited(&broken, BEFORE, false).is_none_or(|e| e.broken == 0));
            assert!(edited(BEFORE, &broken, false).is_none_or(|e| e.broken > 0));
        }
    }

    #[test]
    fn items_that_are_not_what_they_were_are_listed_among_those_that_are() {
        let units = |change: &[(&str, &str)]| -> Vec<String> {
            let units = after(change).unwrap_or_else(|| panic!("nothing: {change:?}")).units.unwrap_or_else(|| panic!("{change:?}"));
            let is_whole = units.len() + 3 > dream_parse_count(BEFORE);
            assert!(is_whole, "{units:?}");
            units.into_iter().filter(|u| !u.starts_with("same ")).collect()
        };
        assert_eq!(units(&[("fn one()", "fn uno()")]), ["new fn uno() -> u32 { 1 }"]);
        assert_eq!(units(&[("fn one()", "pub fn one()")]), ["new pub fn one() -> u32 { 1 }"]);
        assert_eq!(units(&[("= 3", "= 4")]), ["new const N: u32 = 4"]);
        assert_eq!(units(&[("{ a: u32 }", "{ a: u64 }")]), ["new struct S { a: u64 }"]);
        assert_eq!(units(&[("use a.b", "use a.c")]), ["new use a.c"]);
        assert_eq!(units(&[("impl T for S {", "impl U for S {")]), ["new impl U for S { fn f() {} }"]);
        assert_eq!(units(&[("fn f() {}", "fn f() {} fn g() {}")]), ["in a group: same fn f() {}", "in a group: new fn g() {}"]);
        assert_eq!(units(&[("fn f() {}", "")]), [""; 0]);
        assert_eq!(units(&[("test \"a\"", "test \"b\"")]), ["new test \"b\" { one() }"]);
        assert_eq!(units(&[("{ 1 }", "{ m!{1} }")]), ["new fn one() -> u32 { m!{1} }"]);
        assert_eq!(units(&[("{ 1 }", "{ fn inner() {}\n 1 }")]), ["new fn one() -> u32 { fn inner() {}\n 1 }"]);
        assert_eq!(units(&[("{ 1 }", "{ yield 1 }")]), ["new fn one() -> u32 { yield 1 }"]);
        assert_eq!(units(&[("{ 1 }\n", "{ 1 } fn new() {}\n")]), ["new fn new() {}"]);
        assert_eq!(units(&[("{ 1 }\n", "{ 2 } fn new() {}\n")]), ["rewritten fn one() -> u32 { 2 }", "new fn new() {}"]);
        assert_eq!(units(&[("fn one() -> u32 { 1 }\n", ""), ("struct S", "fn one() -> u32 { 1 }\nstruct S")]), [""; 0]);
        assert_eq!(units(&[("struct S {", "// struct S {")]), [""; 0]);
        assert_eq!(units(&[("\n\n@inline", "\n\n@cold @inline")]).len(), 1);
    }

    fn dream_parse_count(text: &str) -> usize {
        dream_parse::parse_file(FileId(0), &SourceFile { path: Default::default(), module: String::new(), text: text.into(), base: 1 }).0.root.len()
    }

    fn errors(text: &str) -> usize {
        dream_parse::parse_file(FileId(0), &SourceFile { path: Default::default(), module: String::new(), text: text.into(), base: 1 }).1.len()
    }

    #[test]
    fn an_error_is_kept_apart_from_the_items_around_it_or_left_to_a_whole_build() {
        let broken = |from: &str, to: &str| after(&[(from, to)]).map(|c| c.broken);
        assert_eq!(broken("{ 1 }", "{ 1 + }"), Some(1));
        assert_eq!(broken("{ a: u32 }", "{ a u32 }"), Some(1));
        assert_eq!(broken("\n\n@inline", "\n/* @inline"), Some(1));
        for (from, to) in [("{ 1 }", "{ 1 + }"), ("{ a: u32 }", "{ a u32 }"), ("= 3", "= ")] {
            let wrong = BEFORE.replace(from, to);
            let repaired = edited(&wrong, BEFORE, false).unwrap();
            assert_eq!(repaired.broken, 0);
            let elsewhere = wrong.replace("one() }", "two() }");
            assert_eq!(edited(&wrong, &elsewhere, true).unwrap().broken, 0);
        }
        let read_on = BEFORE.replace("struct S { a: u32 }", "struct S<T: Copy< { a: u32 }");
        let (blamed, repaired) = (read_on.replace("impl S {", "impl S  {"), read_on.replace("impl S {", "impl T {"));
        for (from, to) in [(&read_on, &repaired), (&blamed, &read_on)] {
            assert_eq!(edited(from, to, true).map_or(errors(to), |c| c.broken), errors(to));
        }
        let stray = BEFORE.replace("test \"a\"", "}\ntest \"a\"");
        let endless = "@a\nimpl A {\n    \"\n    fn a() {}\n}\nfn b() {}\n";
        assert!(edited(endless, &endless.replace("    \"\n", ""), false).is_some());
        let paired = stray.replace("N: u32", "N{ u32");
        assert_eq!(edited(&paired, &stray, true).unwrap().broken, 1);
        let unclosed = BEFORE.replace("struct S { a: u32 }", "struct S<A: T< { a: view u32, b: u32 }\n");
        let worse = unclosed.replace("impl S {", "impl<= S {");
        let all = dream_parse::parse_file(FileId(0), &SourceFile { path: Default::default(), module: String::new(), text: worse.as_str().into(), base: 1 }).1.len();
        assert_eq!((all, edited(&unclosed, &worse, true).unwrap().broken), (3, 3));
    }
}
