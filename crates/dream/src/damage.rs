use dream_ast::attribute::is_of_the_language;
use dream_ast::{Ast, Sheet, Attr, Item, ItemId, ItemKind, TokenKind, TokenRange};
use dream_base::par::par_map;
use dream_base::source::is_made;
use dream_base::{Diag, FileId, FxHashMap, FxHashSet, SourceMap, Span, Symbol};
use dream_thir::{Body, DefId, DefKind, Program, Ty, TyKind, flags};
use std::cell::{OnceCell, RefCell};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::rc::Rc;

const BODIES_PER_TASK: usize = 128;

struct Covered<K> {
    all: Vec<(K, K)>,
}

impl<K> Default for Covered<K> {
    fn default() -> Self {
        Covered { all: vec![] }
    }
}

impl<K: Ord + Clone> Covered<K> {
    fn settle(&mut self) {
        self.all.sort_unstable();
        for i in 1..self.all.len() {
            if self.all[i].1 < self.all[i - 1].1 {
                self.all[i].1 = self.all[i - 1].1.clone();
            }
        }
    }
    fn holds(&self, at: &K) -> bool {
        self.all.partition_point(|e| e.0 <= *at).checked_sub(1).is_some_and(|i| self.all[i].1 >= *at)
    }
}

#[derive(Clone, Copy, PartialEq)]
pub enum Stage {
    Parsed,
    Expanded,
}

#[derive(Default)]
pub struct Damage {
    written: Covered<u32>,
    made: Covered<Vec<u32>>,
    partly_made: Vec<Span>,
    is_damaged: bool,
    ends_early: bool,
    lost: FxHashSet<Span>,
    names: FxHashSet<String>,
    lacks_items: bool,
    left_out: FxHashSet<DefId>,
}

fn members(kind: ItemKind) -> dream_base::List<ItemId> {
    match kind {
        ItemKind::Trait { items, .. } | ItemKind::Service { items, .. } | ItemKind::Impl { items, .. } => items,
        _ => dream_base::List::EMPTY,
    }
}

fn holds(ast: &Ast, range: TokenRange, at: u32) -> bool {
    ast.extents(range).any(|s| s.lo <= at && at < s.hi)
}

type Order = (usize, usize);

#[derive(Default)]
struct Spread {
    from: Vec<(u32, Option<(Order, ItemId)>)>,
}

impl Spread {
    fn of(items: impl Iterator<Item = (Order, ItemId)>, asts: &[Sheet]) -> Spread {
        let mut all: Vec<_> = items.flat_map(|(n, i)| asts[n.0].extents(asts[n.0].items[i].tokens).map(move |s| (s, n, i))).collect();
        all.sort_unstable_by_key(|e| e.0.lo);
        let mut ends: Vec<u32> = all.iter().flat_map(|e| [e.0.lo, e.0.hi]).collect();
        ends.sort_unstable();
        ends.dedup();
        let mut next = all.iter().peekable();
        let mut open = BinaryHeap::new();
        let from = ends.into_iter().map(|at| {
            while let Some((s, n, i)) = next.next_if(|e| e.0.lo == at) {
                open.push(Reverse((*n, i.0, s.hi)));
            }
            while open.peek().is_some_and(|e| e.0.2 <= at) {
                open.pop();
            }
            (at, open.peek().map(|e| (e.0.0, ItemId(e.0.1))))
        });
        Spread { from: from.collect() }
    }
    fn around(&self, at: u32) -> Option<(Order, ItemId)> {
        self.from[..self.from.partition_point(|e| e.0 <= at)].last()?.1
    }
}

struct Written {
    ast: usize,
    items: Vec<(TokenRange, usize, ItemId)>,
}

struct Extents<'a> {
    asts: &'a [Sheet],
    sources: &'a SourceMap,
    stage: Stage,
    made: OnceCell<Spread>,
    files: RefCell<FxHashMap<FileId, Rc<(Vec<Written>, Spread)>>>,
}

impl<'a> Extents<'a> {
    fn of(asts: &'a [Sheet], sources: &'a SourceMap, stage: Stage) -> Extents<'a> {
        Extents { asts, sources, stage, made: OnceCell::new(), files: RefCell::default() }
    }
    fn items(&self, ast: usize) -> impl Iterator<Item = (Order, ItemId)> {
        outermost(&self.asts[ast], self.stage).enumerate().map(move |(k, i)| ((ast, k), i))
    }
    fn is_written(&self, (ast, k): Order, i: ItemId) -> bool {
        let a = &self.asts[ast];
        k < a.root.len() && a.items[i].tokens.end as usize <= a.written && a.items[i].tokens.start < a.items[i].tokens.end
    }
    fn of_file(&self, file: FileId) -> (Vec<Written>, Spread) {
        let of_file: Vec<usize> = (0..self.asts.len()).filter(|n| self.asts[*n].file.0 == file).collect();
        let written = |ast: usize| {
            let mut items: Vec<_> = self.items(ast).filter(|(n, i)| self.is_written(*n, *i)).map(|(n, i)| (self.asts[ast].items[i].tokens, n.1, i)).collect();
            items.sort_unstable_by_key(|i| i.0.start);
            Written { ast, items }
        };
        let others = of_file.iter().flat_map(|n| self.items(*n)).filter(|(n, i)| !self.is_written(*n, *i));
        (of_file.iter().map(|n| written(*n)).collect(), Spread::of(others, self.asts))
    }
    fn around(&self, at: u32) -> Option<(usize, ItemId)> {
        if is_made(at) {
            let made = self.made.get_or_init(|| Spread::of((0..self.asts.len()).flat_map(|n| self.items(n)).filter(|(n, i)| !self.is_written(*n, *i)), self.asts));
            return made.around(at).map(|(n, i)| (n.0, i));
        }
        let file = self.sources.file_of(at)?;
        let found = self.files.borrow().get(&file).cloned();
        let found = found.unwrap_or_else(|| {
            let new = Rc::new(self.of_file(file));
            self.files.borrow_mut().insert(file, new.clone());
            new
        });
        let within = |w: &Written| {
            let a = &self.asts[w.ast];
            let token = a.tokens[..a.written].partition_point(|t| t.lo <= at).checked_sub(1)?;
            let (range, k, i) = w.items[..w.items.partition_point(|i| i.0.start as usize <= token)].last()?;
            (token < range.end as usize && at < a.tokens[range.end as usize - 1].hi).then_some(((w.ast, *k), *i))
        };
        found.0.iter().filter_map(within).chain(found.1.around(at)).min_by_key(|e| e.0).map(|(n, i)| (n.0, i))
    }
}

fn outermost(ast: &Ast, stage: Stage) -> impl Iterator<Item = ItemId> {
    let calls = ast.items.iter_enumerated().filter(move |(_, i)| stage == Stage::Parsed && matches!(i.kind, ItemKind::MacroCall { .. })).map(|(i, _)| i);
    ast.root.iter().copied().chain(calls).filter(move |i| stage == Stage::Expanded || ast.items[*i].tokens.end as usize <= ast.written)
}

fn written_place(ast: &Ast, item: ItemId) -> Option<Span> {
    let Item { tokens, span, .. } = ast.items[item];
    let place = if tokens.end as usize <= ast.written { ast.extents(tokens).next()? } else { span };
    (!is_made(place.lo) && !is_made(place.hi)).then_some(place)
}

fn piece_with(asts: &[Sheet], sources: &SourceMap, at: u32) -> Option<usize> {
    let file = sources.file_of(at)?;
    let pieces = asts.iter().enumerate().filter(|(_, a)| a.file.0 == file && a.written > 0);
    let reaches = |a: &Ast| a.tokens[a.written - 1].hi >= at;
    pieces.clone().find(|(_, a)| reaches(a)).or_else(|| pieces.last()).map(|(i, _)| i)
}

fn names_in<'t>(text: &'t str) -> impl Iterator<Item = &'t str> {
    text.split('`').skip(1).step_by(2).flat_map(|quoted| quoted.split(|c: char| !(c.is_alphanumeric() || c == '_'))).filter(|w| !w.is_empty())
}

pub fn beyond_imports(diags: Vec<Diag>, asts: &[Sheet], sources: &SourceMap) -> Vec<Diag> {
    let mut never: FxHashSet<&'static str> = FxHashSet::default();
    let mut failed: FxHashSet<Span> = FxHashSet::default();
    for d in diags.iter().filter(|d| d.code == "E0101") {
        let file = sources.file_of(d.span.lo);
        for a in asts.iter().filter(|a| Some(a.file.0) == file) {
            for i in a.items.iter().filter(|i| i.span.lo <= d.span.lo && d.span.hi <= i.span.hi) {
                let ItemKind::Use(tree) = i.kind else { continue };
                failed.insert(d.span);
                let mut work = vec![tree];
                while let Some(t) = work.pop() {
                    work.extend(a.uses[t.children].iter().copied());
                    if !t.braced && d.span.lo <= t.alias.span.lo {
                        never.insert(t.alias.sym.as_str());
                    }
                }
            }
        }
    }
    if never.is_empty() {
        return diags;
    }
    let may_be_a_variant = |d: &Diag| d.code == "E0111" && names_in(&d.msg).next().is_some_and(|n| n.starts_with(|c: char| c.is_ascii_uppercase()));
    let is_left = |d: &Diag| failed.contains(&d.span) || !may_be_a_variant(d) && !names_in(&d.msg).any(|n| never.contains(n));
    let guessed_later = |mut d: Diag| {
        if !failed.contains(&d.span) || d.labels.iter().any(|l| l.1.starts_with("did you mean")) {
            d.fix.clear();
        }
        d
    };
    diags.into_iter().filter(is_left).map(guessed_later).collect()
}

pub fn unfinished(p: &Program, first: usize) -> Vec<DefId> {
    let has_errors = |b: &Body| b.exprs.iter().any(|e| e.ty.has(flags::ERROR)) || b.locals.iter().any(|l| l.ty.has(flags::ERROR));
    p.defs.ids().skip(first).filter(|d| p.contract(*d).is_some_and(has_errors)).collect()
}

impl Damage {
    pub fn is_empty(&self) -> bool {
        !self.is_damaged && self.names.is_empty()
    }

    fn damaged(&mut self, span: Span, sources: &SourceMap) {
        self.is_damaged = true;
        if !span.is_made() {
            self.damaged_text(sources.settled_span(span));
            return;
        }
        self.made.all.push((sources.path(span.lo), sources.path(span.hi.saturating_sub(1))));
        if !is_made(span.lo) || !is_made(span.hi) {
            self.partly_made.push(span);
        }
    }
    fn damaged_text(&mut self, settled: Span) {
        self.is_damaged = true;
        if settled.lo < settled.hi {
            self.written.all.push((settled.lo, settled.hi - 1));
        }
    }

    pub fn add<'d>(&mut self, diags: impl IntoIterator<Item = &'d Diag>, stage: Stage, asts: &[Sheet], sources: &SourceMap) {
        let mut diags = diags.into_iter().filter(|d| d.is_error()).peekable();
        if diags.peek().is_none() {
            return;
        }
        let items = Extents::of(asts, sources, stage);
        for d in diags {
            self.ends_early |= d.code == "E0313";
            self.damaged(d.span, sources);
            let around = |at: u32| items.around(at).map(|(a, i)| (&asts[a], i));
            let (mut at, mut found) = (d.span.lo, around(d.span.lo));
            if found.is_none() && d.span.is_made() {
                let site = sources.called(d.span);
                self.damaged(site, sources);
                (at, found) = (site.lo, around(site.lo));
            }
            if let Some((ast, outer)) = found {
                self.reach(ast, outer, at, sources);
            } else if let Some(i) = piece_with(asts, sources, at) {
                self.lose(&asts[i], stage, at, sources);
            }
        }
        self.written.settle();
        self.made.settle();
    }

    fn reach(&mut self, ast: &Ast, outer: ItemId, at: u32, sources: &SourceMap) {
        let inner = ast.item_lists[members(ast.items[outer].kind)].iter().copied().find(|i| holds(ast, ast.items[*i].tokens, at)).unwrap_or(outer);
        let item = &ast.items[inner];
        let of_the_program = |a: &Attr| a.span.lo <= at && at < a.span.hi && !is_of_the_language(a.name.sym);
        self.lacks_items |= matches!(item.kind, ItemKind::Error) || ast.attrs[item.attrs].iter().any(of_the_program);
        ast.extents(item.tokens).for_each(|s| self.damaged(s, sources));
        let in_body = matches!(item.kind, ItemKind::Fn(f) if holds(ast, f.body_tokens, at));
        if !in_body {
            self.names.insert(item.name.sym.to_string());
        }
        if matches!(item.kind, ItemKind::Trait { .. } | ItemKind::Service { .. } | ItemKind::Impl { .. } | ItemKind::Enum { .. } | ItemKind::Use(_)) {
            self.declared(ast, item.tokens.range());
        }
    }

    fn lose(&mut self, ast: &Ast, stage: Stage, at: u32, sources: &SourceMap) {
        let calls = ast.items.iter_enumerated().filter(|(_, i)| stage == Stage::Parsed && matches!(i.kind, ItemKind::MacroCall { .. })).map(|(i, _)| i);
        let places: Vec<Span> = ast.root.iter().copied().chain(calls).filter_map(|i| written_place(ast, i)).collect();
        let index = |at: u32| ast.tokens[..ast.written].partition_point(|t| t.lo < at);
        let from = places.iter().map(|s| s.hi).filter(|hi| *hi <= at).max().map_or(0, index);
        let to = places.iter().map(|s| s.lo).filter(|lo| *lo > at).min().map_or(ast.written, index);
        if let (Some(first), Some(last)) = (ast.tokens.get(from), ast.tokens.get(to.saturating_sub(1))) {
            let place = sources.settled_span(Span::new(first.lo, last.hi));
            if !self.lost.insert(place) {
                return;
            }
            self.damaged_text(place);
        }
        self.declared(ast, from..to.max(from));
    }

    fn declared(&mut self, ast: &Ast, range: std::ops::Range<usize>) {
        use TokenKind::*;
        let mut whole = false;
        for w in ast.tokens[range].windows(2) {
            whole = w[0].kind == KwUse || whole && !w[0].nl;
            let introduces = matches!(w[0].kind, KwFn | KwStruct | KwEnum | KwTrait | KwService | KwConst | KwType | KwMacro | KwImpl);
            if w[1].kind.can_be_a_name() && (introduces || whole || w[1].nl) {
                self.names.insert(w[1].sym().to_string());
            }
        }
    }

    pub fn caused(&self, d: &Diag, sources: &SourceMap) -> bool {
        self.ends_early || self.lacks_items && matches!(d.code, "E0101" | "E0104" | "E0110" | "E0111" | "E0112") || self.covers(d.span, sources) || std::iter::once(&d.msg).chain(d.labels.iter().map(|l| &l.1)).any(|t| names_in(t).any(|n| self.names.contains(n)))
    }

    fn covers(&self, span: Span, sources: &SourceMap) -> bool {
        if !self.is_damaged {
            return false;
        }
        if is_made(span.lo) {
            return !self.made.all.is_empty() && self.made.holds(&sources.path(span.lo));
        }
        self.written.holds(&sources.settled(span.lo)) || self.partly_made.iter().any(|p| sources.holds(*p, span.lo))
    }

    pub fn leave_out(&mut self, p: &mut Program, first: usize, unfinished: Option<&[DefId]>, sources: &SourceMap) -> Vec<DefId> {
        let named = |k: DefKind, name: Symbol| matches!(k, DefKind::Struct | DefKind::Enum) && self.names.contains(name.as_str());
        let lost: FxHashSet<DefId> = if self.names.is_empty() { FxHashSet::default() } else { p.defs.iter_enumerated().filter(|(_, d)| named(d.kind, d.name)).map(|(d, _)| d).collect() };
        let broken = |t: Ty| t.has(flags::ERROR) || !lost.is_empty() && t.any(&mut |t| matches!(t.kind(), TyKind::Adt(d, _) if lost.contains(&d)));
        let whole = |b: &Body| !b.exprs.iter().any(|e| broken(e.ty)) && !b.locals.iter().any(|l| broken(l.ty));
        let looked_at = |d: DefId| !lost.is_empty() || unfinished.is_none_or(|u| u.binary_search(&d).is_ok());
        let all: Vec<DefId> = match unfinished {
            Some(u) if lost.is_empty() && !self.is_damaged => u.iter().copied().filter(|d| d.0 as usize >= first).collect(),
            _ => (first as u32..p.defs.len() as u32).map(DefId).collect(),
        };
        let program = &*p;
        let unsound = |d: DefId| (self.covers(program.defs[d].span, sources) || looked_at(d)) && program.contract(d).is_some_and(|b| self.covers(program.defs[d].span, sources) || !whole(b));
        let found = par_map(all.len().div_ceil(BODIES_PER_TASK), 1, |i| {
            let some = &all[i * BODIES_PER_TASK..all.len().min((i + 1) * BODIES_PER_TASK)];
            some.iter().copied().filter(|d| unsound(*d)).collect::<Vec<_>>()
        });
        let unsound = found.concat();
        for d in &unsound {
            std::mem::forget(p.bodies[*d].take());
        }
        self.left_out.extend(&unsound);
        p.left_out.clone_from(&self.left_out);
        unsound
    }

    pub fn forget_caused(&self, p: &Program, unproven: &mut Vec<(DefId, Diag)>) {
        if !self.left_out.is_empty() && !unproven.is_empty() {
            let blamed: FxHashSet<DefId> = unproven.iter().map(|d| d.0).collect();
            let caused = dream_prove::rest_on(p, blamed.into_iter(), &self.left_out);
            unproven.retain(|d| !caused.contains(&d.0));
        }
    }
}
