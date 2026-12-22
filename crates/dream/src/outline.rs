use dream_ast::attribute::is_of_the_language;
use dream_ast::token::TokenKind;
use dream_ast::{Ast, FnFlavor, ItemId, ItemKind, TokenRange};
use dream_base::{sym, FileId, FxHashSet, Move, SourceFile};
use dream_link::Edit;
use dream_thir::DefId;
use std::sync::Arc;

#[derive(Default)]
pub struct Outline {
    root: Vec<Slot>,
    members: Vec<Slot>,
}

#[derive(Clone, Copy, Debug)]
struct Slot {
    lo: u32,
    hi: u32,
    inside: u32,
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
        ItemKind::Test { .. } => true,
        _ => false,
    };
    plain && !has_macros(ast, ast.items[item].tokens)
}

impl Outline {
    pub fn new(ast: &Ast, written_tokens: usize, looked_into: &FxHashSet<ItemId>, def_of: impl Fn(ItemId) -> Option<DefId>) -> Outline {
        let mut items: Vec<(u32, u32, ItemId)> = vec![];
        for (i, item) in ast.items.iter_enumerated() {
            if !item.tokens.is_empty() && item.tokens.end as usize <= written_tokens {
                let tokens = &ast.tokens[item.tokens.range()];
                items.push((tokens[0].lo, tokens[tokens.len() - 1].hi, i));
            }
        }
        items.sort_by_key(|i| (i.0, std::cmp::Reverse(i.1)));
        let mut out = Outline::default();
        for (lo, hi, i) in items {
            let mut slot = Slot { lo, hi, inside: lo, what: What::Fixed };
            if let Some(open) = braces(ast, i) {
                slot.inside = ast.tokens[open].lo;
                match def_of(i) {
                    Some(def) if has_plain_body(ast, i) && !looked_into.contains(&i) => slot.what = What::Body { def, yields: yields(ast, ast.items[i].tokens) },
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
        out
    }
}

pub struct Change {
    pub ast: Ast,
    pub bodies: Vec<Written>,
    pub edit: Option<Edit>,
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
    pub new: Arc<str>,
    pub new_base: u32,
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

impl Edited<'_> {
    pub fn change(&self, from: u32, moves: &mut Vec<Move>, later: &mut Vec<Move>) -> Option<(Change, u32)> {
        let (old, new) = (self.old.text.as_bytes(), self.new.as_bytes());
        let base = self.old.base;
        let same = common_prefix(old, new);
        let rest = common_suffix(&old[same..], &new[same..]);
        let (lo, hi) = (base + same as u32, base + (old.len() - rest) as u32);
        moves.push(Move { from: base, to: self.new_base });
        if lo == hi && old.len() == new.len() {
            return Some((Change { ast: Ast::default(), bodies: vec![], edit: None }, from));
        }
        let newlines = |text: &[u8]| text.iter().filter(|b| **b == b'\n').count() as i32;
        let edit = Edit {
            start: lo,
            end: hi + old[old.len() - rest..].iter().position(|b| *b == b'\n').unwrap_or(rest) as u32 + 1,
            end_of_file: base + old.len() as u32,
            lines: newlines(&new[same..new.len() - rest]) - newlines(&old[same..old.len() - rest]),
        };
        let touched = |slots: &[Slot]| slots.partition_point(|s| s.hi < lo)..slots.partition_point(|s| s.lo <= hi);
        let mut slots = &self.outline.root[..];
        let mut bounds = (base, base + old.len() as u32);
        let mut range = touched(slots);
        if range.len() == 1
            && let Slot { inside, hi: end, what: What::Group { first, end: last }, .. } = slots[range.start]
            && lo > inside
            && hi < end
        {
            slots = &self.outline.members[first as usize..last as usize];
            bounds = (inside + 1, end - 1);
            range = touched(slots);
        }
        while range.start > 0 && old[(slots[range.start - 1].hi - base) as usize - 1] != b'}' {
            range.start -= 1;
        }
        let left = if range.start > 0 { slots[range.start - 1].hi } else { bounds.0 };
        let right = slots.get(range.end).map_or(bounds.1, |s| s.lo);
        let start = (left - base) as usize;
        let end = (right - base) as usize + new.len() - old.len();
        let text = self.new.get(start..end)?;
        let ends = text.trim_end_matches([' ', '\t']);
        if !ends.is_empty() && !ends.ends_with('\n') && end != new.len() {
            return None;
        }
        let file = SourceFile { path: Default::default(), module: String::new(), text: text.into(), base: from };
        let (ast, diags) = dream_parse::parse_file(self.id, &file);
        if !diags.is_empty() {
            return None;
        }
        let mut pairs = Pairs { of: self, ast: &ast, at: start as u32, from, moves, bodies: vec![] };
        pairs.pair(&slots[range], &ast.root)?;
        let bodies = pairs.bodies;
        moves.push(Move { from: right, to: self.new_base + end as u32 });
        later.push(Move { from, to: self.new_base + start as u32 });
        Some((Change { ast, bodies, edit: Some(edit) }, from + text.len() as u32 + 1))
    }
}

struct Pairs<'e> {
    of: &'e Edited<'e>,
    ast: &'e Ast,
    at: u32,
    from: u32,
    moves: &'e mut Vec<Move>,
    bodies: Vec<Written>,
}
impl Pairs<'_> {
    fn offset(&self, pos: u32) -> u32 {
        pos - self.from + self.at
    }
    fn keeps_its_name(&self, item: ItemId, old: &[u8], new: &[u8]) -> bool {
        let item = &self.ast.items[item];
        let start = self.ast.tokens[item.tokens.start as usize].lo;
        let end = (item.name.span.hi - start) as usize;
        let ends = |text: &[u8]| text.get(end).is_some_and(|b| !b.is_ascii_alphanumeric() && *b != b'_' && b.is_ascii());
        matches!(item.kind, ItemKind::Fn(_)) && !item.name.span.is_none() && old.get(..end) == new.get(..end) && ends(old) && ends(new)
    }
    fn pair(&mut self, slots: &[Slot], items: &[ItemId]) -> Option<()> {
        if slots.len() != items.len() {
            return None;
        }
        for (s, i) in slots.iter().zip(items) {
            let item = &self.ast.items[*i];
            let tokens = &self.ast.tokens[item.tokens.range()];
            let (lo, hi) = (self.offset(tokens.first()?.lo), self.offset(tokens.last()?.hi));
            self.moves.push(Move { from: s.lo, to: self.of.new_base + lo });
            let old = &self.of.old.text.as_bytes()[(s.lo - self.of.old.base) as usize..(s.hi - self.of.old.base) as usize];
            let new = &self.of.new.as_bytes()[lo as usize..hi as usize];
            if old == new {
                continue;
            }
            let inside = self.offset(self.ast.tokens[braces(self.ast, *i)?].lo);
            let head = (s.inside - s.lo) as usize;
            let header = (inside - lo) as usize != head || old[..head] != new[..head];
            if s.what == What::Fixed || header && !self.keeps_its_name(*i, old, new) {
                return None;
            }
            match (s.what, item.kind) {
                (What::Body { def, yields: before }, _) => {
                    let within = |x: &dream_ast::Item| x.tokens.start >= item.tokens.start && x.tokens.end <= item.tokens.end;
                    if !has_plain_body(self.ast, *i) || yields(self.ast, item.tokens) != before || self.ast.items.iter().filter(|x| within(x)).count() != 1 {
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_base::SourceMap;

    fn edited(old: &str, new: &str) -> Option<(Vec<u32>, Vec<String>)> {
        let mut sources = SourceMap::default();
        let id = sources.add("a.dream", "a", old);
        let (ast, diags) = dream_parse::parse_file(id, sources.file(id));
        assert!(diags.is_empty(), "{diags:?}");
        let outline = Outline::new(&ast, ast.tokens.len(), &Default::default(), |i| Some(DefId(i.0)));
        let (mut moves, mut later) = (vec![], vec![]);
        let e = Edited { id, outline: &outline, old: sources.file(id), new: new.into(), new_base: 1 };
        let (change, _) = e.change(1000, &mut moves, &mut later)?;
        moves.extend(later);
        assert!(moves.is_sorted_by_key(|m| m.from), "{moves:?}");
        let after = SourceMap { files: vec![SourceFile { text: new.into(), ..sources.file(id).clone() }], moves, ..SourceMap::default() };
        let changed: Vec<DefId> = change.bodies.iter().map(|b| b.def).collect();
        for (i, item) in ast.items.iter_enumerated() {
            if item.name.span.is_none() {
                continue;
            }
            assert_eq!(after.text(item.name.span), sources.text(item.name.span));
            if !changed.contains(&DefId(i.0)) && matches!(item.kind, ItemKind::Fn(_)) {
                assert_eq!(after.text(item.span), sources.text(item.span));
            }
        }
        let texts = change.bodies.iter().map(|b| after.text(change.ast.items[b.item].span).to_owned()).collect();
        Some((changed.iter().map(|d| d.0).collect(), texts))
    }

    const BEFORE: &str = "use a.b\nconst N: u32 = 3\nfn one() -> u32 { 1 }\n\n@inline\npub fn two(n: u32) -> u32\n    requires n > 0\n{\n    n\n}\nstruct S { a: u32 }\nimpl S {\n    fn get(self) -> u32 { self.a }\n\n    fn set(mut self) { self.a = 1 }\n}\nimpl T for S { fn f() {} }\ntest \"a\" { one() }\n";

    fn after(change: &[(&str, &str)]) -> Option<(Vec<u32>, Vec<String>)> {
        let new = change.iter().fold(BEFORE.to_owned(), |text, (from, to)| {
            assert_eq!(text.matches(from).count(), 1);
            text.replace(from, to)
        });
        edited(BEFORE, &new)
    }

    #[test]
    fn changed_bodies_are_found_and_everything_else_only_moves() {
        let bodies = |change| after(change).map(|c| c.1);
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
    fn other_edits_are_left_to_a_whole_build() {
        let changes = [
            ("fn one()", "fn uno()"),
            ("fn one()", "pub fn one()"),
            ("fn one()", "fn one2()"),
            ("@inline", "@noinline"),
            ("= 3", "= 4"),
            ("= 3", "= 3 + 1"),
            ("{ a: u32 }", "{ a: u64 }"),
            ("use a.b", "use a.c"),
            ("impl T for S {", "impl U for S {"),
            ("fn f() {}", "fn f() {} fn g() {}"),
            ("test \"a\"", "test \"b\""),
            ("{ 1 }", "{ m!(1) }"),
            ("{ 1 }", "{ fn inner() {}\n 1 }"),
            ("{ 1 }", "{ yield 1 }"),
            ("{ 1 }", "{ 1 "),
            ("{ 1 }\n", "{ 1 } fn new() {}\n"),
            ("struct S", "// struct S"),
            ("\n\n@inline", "\n/* @inline"),
            ("\n\n@inline", "\n\n@cold @inline"),
        ];
        for change in changes {
            assert!(after(&[change]).is_none(), "{change:?}");
        }
    }
}
