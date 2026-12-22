use dream_ast::attribute::is_of_the_language;
use dream_ast::{Ast, Attr, ItemId, ItemKind, TokenKind, TokenRange};
use dream_base::{Diag, FxHashSet, SourceMap, Span};
use dream_thir::{Body, DefId, Program, Ty, TyKind, flags};

#[derive(Default)]
pub struct Damage {
    places: Vec<Span>,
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

struct Extents {
    all: Vec<(Span, usize, ItemId)>,
    reached: Vec<u32>,
}

impl Extents {
    fn of(asts: &[Ast]) -> Extents {
        let items = asts.iter().enumerate().flat_map(|(n, a)| a.root.iter().map(move |i| (n, a, *i)));
        let mut all: Vec<_> = items.flat_map(|(n, a, i)| a.extents(a.items[i].tokens).map(move |s| (s, n, i))).collect();
        all.sort_unstable_by_key(|e| e.0.lo);
        let reached = all.iter().scan(0, |most, e| {
            *most = e.0.hi.max(*most);
            Some(*most)
        });
        Extents { reached: reached.collect(), all }
    }
    fn around(&self, at: u32) -> Option<(usize, ItemId)> {
        let before = self.all.partition_point(|e| e.0.lo <= at);
        let near = (0..before).rev().take_while(|i| self.reached[*i] > at).map(|i| self.all[i]);
        near.filter(|e| at < e.0.hi).map(|(_, n, i)| (n, i)).min()
    }
}

fn names_in<'t>(text: &'t str) -> impl Iterator<Item = &'t str> {
    text.split('`').skip(1).step_by(2).flat_map(|quoted| quoted.split(|c: char| !(c.is_alphanumeric() || c == '_'))).filter(|w| !w.is_empty())
}

impl Damage {
    pub fn is_empty(&self) -> bool {
        self.places.is_empty() && self.names.is_empty()
    }

    pub fn add<'d>(&mut self, diags: impl IntoIterator<Item = &'d Diag>, asts: &[Ast], sources: &SourceMap) {
        let mut diags = diags.into_iter().filter(|d| d.is_error()).peekable();
        if diags.peek().is_none() {
            return;
        }
        let items = Extents::of(asts);
        for d in diags {
            self.places.push(d.span);
            let around = |at: u32| items.around(at).map(|(a, i)| (&asts[a], i));
            let (mut at, mut found) = (d.span.lo, around(d.span.lo));
            if found.is_none() && d.span.is_made() {
                let site = sources.called(d.span);
                self.places.push(site);
                (at, found) = (site.lo, around(site.lo));
            }
            if let Some((ast, outer)) = found {
                self.reach(ast, outer, at);
            } else if let Some(ast) = sources.file_of(at).and_then(|f| asts.iter().find(|a| a.file.0 == f)) {
                self.lose(ast, at);
            }
        }
    }

    fn reach(&mut self, ast: &Ast, outer: ItemId, at: u32) {
        let inner = ast.item_lists[members(ast.items[outer].kind)].iter().copied().find(|i| holds(ast, ast.items[*i].tokens, at)).unwrap_or(outer);
        let item = &ast.items[inner];
        let of_the_program = |a: &Attr| a.span.lo <= at && at < a.span.hi && !is_of_the_language(a.name.sym);
        self.lacks_items |= matches!(item.kind, ItemKind::Error) || ast.attrs[item.attrs].iter().any(of_the_program);
        self.places.extend(ast.extents(item.tokens));
        let in_body = matches!(item.kind, ItemKind::Fn(f) if holds(ast, f.body_tokens, at));
        if !in_body {
            self.names.insert(item.name.sym.to_string());
        }
        if matches!(item.kind, ItemKind::Trait { .. } | ItemKind::Service { .. } | ItemKind::Impl { .. } | ItemKind::Enum { .. } | ItemKind::Use(_)) {
            self.declared(ast, item.tokens.range());
        }
    }

    fn lose(&mut self, ast: &Ast, at: u32) {
        let from = ast.root.iter().filter(|i| ast.extents(ast.items[**i].tokens).next().is_some_and(|s| s.hi <= at)).map(|i| ast.items[*i].tokens.end as usize).max().unwrap_or(0);
        let to = ast.root.iter().filter(|i| ast.extents(ast.items[**i].tokens).next().is_some_and(|s| s.lo > at)).map(|i| ast.items[*i].tokens.start as usize).min().unwrap_or(ast.tokens.len());
        if let (Some(first), Some(last)) = (ast.tokens.get(from), ast.tokens.get(to.saturating_sub(1))) {
            let place = Span::new(first.lo, last.hi);
            if !self.lost.insert(place) {
                return;
            }
            self.places.push(place);
        }
        self.declared(ast, from..to.max(from));
    }

    fn declared(&mut self, ast: &Ast, range: std::ops::Range<usize>) {
        use TokenKind::*;
        let mut whole = false;
        for w in ast.tokens[range].windows(2) {
            whole = w[0].kind == KwUse || whole && !w[0].nl;
            let introduces = matches!(w[0].kind, KwFn | KwStruct | KwEnum | KwTrait | KwService | KwConst | KwType | KwMacro | KwImpl);
            if w[1].kind == Ident && (introduces || whole || w[1].nl) {
                self.names.insert(w[1].sym().to_string());
            }
        }
    }

    pub fn caused(&self, d: &Diag) -> bool {
        self.lacks_items && matches!(d.code, "E0101" | "E0104" | "E0110" | "E0111" | "E0112") || self.covers(d.span) || std::iter::once(&d.msg).chain(d.labels.iter().map(|l| &l.1)).any(|t| names_in(t).any(|n| self.names.contains(n)))
    }

    fn covers(&self, span: Span) -> bool {
        self.places.iter().any(|p| p.lo <= span.lo && span.lo < p.hi)
    }

    pub fn is_sound(&self, p: &Program, d: DefId) -> bool {
        let broken = |t: Ty| t.has(flags::ERROR) || t.any(&mut |t| matches!(t.kind(), TyKind::Adt(d, _) if self.names.contains(p.defs[d].name.as_str())));
        let whole = |b: &Body| !b.exprs.iter().any(|e| broken(e.ty)) && !b.locals.iter().any(|l| broken(l.ty));
        let in_place = |d: DefId| !self.covers(p.defs[d].span);
        in_place(d) && p.body(d).is_none_or(whole)
    }

    pub fn leave_out(&mut self, p: &mut Program, defs: impl Iterator<Item = DefId>) -> Vec<DefId> {
        let unsound: Vec<DefId> = defs.filter(|d| p.body(*d).is_some() && !self.is_sound(p, *d)).collect();
        for d in &unsound {
            p.bodies[*d] = None;
        }
        self.left_out.extend(&unsound);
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
