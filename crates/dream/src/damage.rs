use dream_ast::{Ast, ItemId, ItemKind, token::TokenKind};
use dream_base::{Diag, FxHashSet, SourceMap, Span};
use dream_thir::{Body, DefId, Program, Ty, TyKind, flags};

#[derive(Default)]
pub struct Damage {
    places: Vec<Span>,
    lost: FxHashSet<Span>,
    names: FxHashSet<String>,
    left_out: FxHashSet<DefId>,
}

fn members(kind: ItemKind) -> dream_base::List<ItemId> {
    match kind {
        ItemKind::Trait { items, .. } | ItemKind::Service { items, .. } | ItemKind::Impl { items, .. } => items,
        _ => dream_base::List::EMPTY,
    }
}

fn extent(ast: &Ast, item: ItemId) -> Option<Span> {
    let tokens = ast.tokens.get(ast.items[item].tokens.range())?;
    Some(Span::new(tokens.first()?.lo, tokens.last()?.hi))
}

fn names_in<'t>(text: &'t str) -> impl Iterator<Item = &'t str> {
    text.split('`').skip(1).step_by(2).flat_map(|quoted| quoted.split(|c: char| !(c.is_alphanumeric() || c == '_'))).filter(|w| !w.is_empty())
}

impl Damage {
    pub fn is_empty(&self) -> bool {
        self.places.is_empty() && self.names.is_empty()
    }

    pub fn add<'d>(&mut self, diags: impl IntoIterator<Item = &'d Diag>, asts: &[Ast], sources: &SourceMap) {
        for d in diags.into_iter().filter(|d| d.is_error()) {
            self.places.push(d.span);
            let at = d.span.lo;
            let holds = |ast: &Ast, i: &ItemId| extent(ast, *i).is_some_and(|s| s.lo <= at && at < s.hi);
            let found = asts.iter().find_map(|a| Some((a, a.root.iter().copied().find(|i| holds(a, i))?)));
            if let Some((ast, outer)) = found {
                self.reach(ast, outer, at);
            } else if let Some(ast) = sources.file_of(at).and_then(|f| asts.iter().find(|a| a.file.0 == f)) {
                self.lose(ast, at);
            }
        }
    }

    fn reach(&mut self, ast: &Ast, outer: ItemId, at: u32) {
        let holds = |i: &ItemId| extent(ast, *i).is_some_and(|s| s.lo <= at && at < s.hi);
        let inner = ast.item_lists[members(ast.items[outer].kind)].iter().copied().find(holds).unwrap_or(outer);
        let item = &ast.items[inner];
        self.places.extend(extent(ast, inner));
        let in_body = matches!(item.kind, ItemKind::Fn(f) if !f.body_tokens.is_empty() && ast.tokens[f.body_tokens.start as usize].lo <= at);
        if !in_body {
            self.names.insert(item.name.sym.to_string());
        }
        if matches!(item.kind, ItemKind::Trait { .. } | ItemKind::Service { .. } | ItemKind::Impl { .. } | ItemKind::Enum { .. } | ItemKind::Use(_)) {
            self.declared(ast, item.tokens.range());
        }
    }

    fn lose(&mut self, ast: &Ast, at: u32) {
        let from = ast.root.iter().filter(|i| extent(ast, **i).is_some_and(|s| s.hi <= at)).map(|i| ast.items[*i].tokens.end as usize).max().unwrap_or(0);
        let to = ast.root.iter().filter(|i| extent(ast, **i).is_some_and(|s| s.lo > at)).map(|i| ast.items[*i].tokens.start as usize).min().unwrap_or(ast.tokens.len());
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
        self.covers(d.span) || std::iter::once(&d.msg).chain(d.labels.iter().map(|l| &l.1)).any(|t| names_in(t).any(|n| self.names.contains(n)))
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
