mod effects;
mod headers;
mod uses;

pub use effects::{Cause, Step};
pub use uses::{How, Use};

use dream_ast::{Ast, Sheet, ItemId, ItemKind, token::TokenKind};
use dream_base::source::is_made;
use dream_base::{FxHashMap, SourceMap, Span, Symbol};
use dream_sema::Known;
use dream_thir::{Body, DefId, DefKind, ExprId, ExprKind, ImplOf, LocalId, PatKind, Program, Ty, TyKind};
use std::sync::OnceLock;

pub struct Index<'a> {
    pub program: &'a Program,
    pub asts: &'a [Sheet],
    pub sources: &'a SourceMap,
    pub first_user_file: usize,
    known: &'a Known,
    gone: &'a [DefId],
    items: OnceLock<FxHashMap<DefId, (usize, ItemId)>>,
    uses: OnceLock<Vec<Use>>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Thing {
    Def(DefId),
    Local { owner: DefId, local: LocalId },
    Field { of: DefId, variant: u32, field: u32, ty: Ty },
    Value { ty: Ty },
}

#[derive(Clone, Copy, Debug)]
pub struct Found {
    pub thing: Thing,
    pub span: Span,
}

pub fn peeled(t: Ty) -> Ty {
    match t.kind() {
        TyKind::View(inner) | TyKind::MutRef(inner) => peeled(inner),
        _ => t,
    }
}

pub fn members(kind: ItemKind) -> dream_base::List<ItemId> {
    match kind {
        ItemKind::Trait { items, .. } | ItemKind::Service { items, .. } | ItemKind::Impl { items, .. } | ItemKind::Foreign { items, .. } => items,
        _ => dream_base::List::EMPTY,
    }
}

impl<'a> Index<'a> {
    pub fn new(known: &'a Known, asts: &'a [Sheet], sources: &'a SourceMap, first_user_file: usize) -> Index<'a> {
        Index { program: known.program(), asts, sources, first_user_file, known, gone: &[], items: OnceLock::new(), uses: OnceLock::new() }
    }
    pub fn without(self, gone: &'a [DefId]) -> Index<'a> {
        Index { gone, ..self }
    }
    fn is_gone(&self, d: DefId) -> bool {
        self.gone.binary_search(&d).is_ok()
    }

    fn place_of(&self, d: DefId) -> Option<(usize, ItemId)> {
        self.known.written_as(d).filter(|(file, item)| self.known.def_of(*file, *item) == Some(d) && !self.is_gone(d))
    }

    fn items(&self) -> &FxHashMap<DefId, (usize, ItemId)> {
        self.items.get_or_init(|| self.program.defs.ids().filter_map(|d| Some((d, self.place_of(d)?))).collect())
    }

    pub fn item(&self, d: DefId) -> Option<(&'a Ast, ItemId)> {
        self.place_of(d).map(|(file, item)| (&*self.asts[file], item))
    }

    pub fn is_user(&self, d: DefId) -> bool {
        self.place_of(d).is_some_and(|i| i.0 >= self.first_user_file)
    }

    fn items_around(&self, position: u32) -> impl Iterator<Item = (DefId, &'a Ast, ItemId)> {
        let file = self.sources.file_of(position);
        let here = move |a: &Sheet| Some(a.file()) == file && a.written_tokens().first().zip(a.written_tokens().last()).is_some_and(|(first, last)| first.lo <= position && position <= last.hi);
        let asts = self.asts.iter().enumerate().filter(move |(_, a)| here(a));
        asts.flat_map(move |(i, a)| a.items.ids().filter_map(move |item| Some((self.known.def_of(i, item).filter(|d| !self.is_gone(*d))?, &**a, item))))
    }

    pub fn uses(&self) -> &[Use] {
        self.uses.get_or_init(|| uses::collect(self))
    }

    pub fn uses_of(&self, d: DefId) -> Vec<Use> {
        let mut out: Vec<Use> = self.uses().iter().filter(|u| u.def == d || self.stands_for(u, d)).copied().collect();
        out.sort_by_key(|u| u.span);
        out.dedup_by_key(|u| u.span);
        out
    }

    fn stands_for(&self, u: &Use, method: DefId) -> bool {
        let p = self.program;
        let parent = p.defs[method].parent;
        let Some(i) = p.impls.get(&parent) else { return false };
        let interface = match i.of {
            ImplOf::Trait(t) => t.def,
            ImplOf::Service(s, _) => s,
            ImplOf::Inherent => return false,
        };
        let same_type = || match (u.on, i.ty.as_adt()) {
            (Some(on), Some((d, _))) => on.as_adt().is_some_and(|(o, _)| o == d),
            (Some(on), None) => on == i.ty,
            (None, _) => true,
        };
        p.defs[u.def].parent == interface && p.defs[u.def].name == p.defs[method].name && same_type()
    }

    pub fn callers(&self, d: DefId) -> Vec<Use> {
        self.uses_of(d).into_iter().filter(|u| matches!(u.how, How::Called | How::Passed)).collect()
    }

    pub fn calls(&self, d: DefId) -> Vec<Use> {
        let mut out: Vec<Use> = self.uses().iter().filter(|u| u.by == Some(d) && u.how == How::Called).copied().collect();
        out.sort_by_key(|u| u.span);
        out
    }

    pub fn named(&self, path: &str) -> Vec<DefId> {
        let parts: Vec<&str> = path.split('.').filter(|s| !s.is_empty()).collect();
        let Some(last) = parts.last() else { return vec![] };
        let name = Symbol::intern(last);
        let mut out: Vec<DefId> = self.program.defs.iter_enumerated().filter(|(d, def)| def.name == name && self.items().contains_key(d) && self.lies_in(*d, &parts[..parts.len() - 1])).map(|(d, _)| d).collect();
        out.extend(self.modules(path));
        out.sort_by_key(|d| (!self.is_user(*d), !self.is_public(*d), *d));
        out
    }

    pub fn path(&self, d: DefId) -> String {
        self.sources.packages.plain(&self.program.path(d)).into_owned()
    }

    pub fn module(&self, path: &str) -> Option<DefId> {
        self.modules(path).next()
    }

    pub fn program_of(&self, d: DefId) -> Option<&str> {
        let packages = &self.sources.packages;
        packages.member_of(&self.program.path(self.program.module_of(d))).filter(|m| packages.merged && m.program.is_some()).map(|m| &m.from[..])
    }

    pub fn path_and_program(&self, d: DefId) -> String {
        let of_program = self.program_of(d).map_or(String::new(), |p| format!(" of {p}"));
        self.path(d) + &of_program
    }

    fn modules(&self, path: &str) -> impl Iterator<Item = DefId> {
        let same = move |d: DefId| {
            let own = self.path(d);
            own == path || own.strip_prefix("std.") == Some(path)
        };
        self.program.defs.iter_enumerated().filter(move |(d, def)| def.kind == DefKind::Module && same(*d)).map(|(d, _)| d)
    }

    fn lies_in(&self, d: DefId, outer: &[&str]) -> bool {
        let p = self.program;
        let mut at = p.defs[d].parent;
        for name in outer.iter().rev() {
            if at.is_none() {
                return false;
            }
            let here = match p.impls.get(&at) {
                Some(i) => self.head(i.ty),
                None => self.sources.packages.plain(p.defs[at].name.as_str()).into_owned(),
            };
            if here != *name {
                return false;
            }
            at = p.defs[at].parent;
        }
        true
    }

    pub fn head(&self, t: Ty) -> String {
        let shown = self.program.ty_str(t);
        shown.split('<').next().unwrap_or(&shown).to_owned()
    }

    pub fn is_public(&self, d: DefId) -> bool {
        let p = self.program;
        let def = &p.defs[d];
        let parent = def.parent;
        let by_interface = parent.is_some() && (matches!(p.defs[parent].kind, DefKind::Trait | DefKind::Service) || p.impls.get(&parent).is_some_and(|i| i.of != ImplOf::Inherent));
        !def.internal && (def.is_pub || by_interface)
    }

    fn covered(&self, s: Span) -> Span {
        if is_made(s.lo) == is_made(s.hi) {
            return s;
        }
        let whole = self.sources.called(s);
        if whole.lo == s.lo || whole.hi == s.hi {
            return whole;
        }
        let end = if is_made(s.lo) { s.hi } else { s.lo };
        Span::new(end, end)
    }

    fn token_in(&self, ast: &Ast, span: Span, name: Symbol, except: &[Span]) -> Option<Span> {
        let span = self.covered(span);
        let except: Vec<Span> = except.iter().map(|s| self.covered(*s)).collect();
        let tokens = ast.written_tokens();
        let from = tokens.partition_point(|t| t.lo < span.lo);
        let inside = tokens[from..].iter().take_while(|t| t.hi <= span.hi);
        let free = |t: &dream_ast::Token| !except.iter().any(|s| s.lo <= t.lo && t.hi <= s.hi);
        inside.filter(|t| t.kind == TokenKind::Ident && t.sym() == name && free(t)).map(|t| t.span()).next()
    }

    pub fn at(&self, position: u32) -> Option<Found> {
        let file = self.sources.file_of(position);
        let token = self.asts.iter().filter(|a| Some(a.file()) == file).find_map(|a| {
            let tokens = a.written_tokens();
            tokens[..tokens.partition_point(|t| t.lo <= position)].last().filter(|t| position < t.hi)
        })?;
        let here = |s: Span| s.lo <= position && position < s.hi;
        if token.kind == TokenKind::Ident || token.kind.is_keyword() {
            let declared = self.items_around(position).map(|i| i.0).filter(|d| here(self.program.defs[*d].span) && self.sources.text(self.program.defs[*d].span) == self.program.defs[*d].name.as_str()).min();
            if let Some(d) = declared {
                return Some(Found { thing: Thing::Def(d), span: token.span() });
            }
            if let Some(found) = self.inside_bodies(position) {
                return Some(found);
            }
            if let Some(u) = self.uses().iter().filter(|u| here(u.span)).min_by_key(|u| u.span.hi - u.span.lo) {
                return Some(Found { thing: Thing::Def(u.def), span: u.span });
            }
        }
        self.inside_bodies(position).or_else(|| self.value_at(position))
    }

    pub fn owner_at(&self, position: u32) -> Option<DefId> {
        let extent = |ast: &Ast, item: ItemId| ast.extents(ast.items[item].tokens).find(|s| s.lo <= position && position < s.hi);
        let around = self.items_around(position).filter_map(|(d, ast, item)| Some((d, extent(ast, item)?)));
        around.min_by_key(|(d, s)| (s.hi - s.lo, *d)).map(|(d, _)| d)
    }

    fn body_at(&self, position: u32) -> Option<(DefId, &'a Body)> {
        let owner = self.owner_at(position)?;
        Some((owner, self.program.body(owner)?))
    }

    fn inside_bodies(&self, position: u32) -> Option<Found> {
        let (owner, b) = self.body_at(position)?;
        let here = |s: Span| s.lo <= position && position < s.hi;
        let local = b.locals.iter_enumerated().find(|(_, l)| here(l.span) && self.sources.text(l.span) == l.name.as_str()).map(|(l, x)| (l, x.span));
        let read = b.exprs.iter().find_map(|e| match e.kind {
            ExprKind::Local(l) if here(e.span) && self.sources.text(e.span) == b.locals[l].name.as_str() => Some((l, e.span)),
            _ => None,
        });
        if let Some((local, span)) = local.or(read) {
            return Some(Found { thing: Thing::Local { owner, local }, span });
        }
        for e in b.exprs.iter() {
            let whole = self.covered(e.span);
            if let ExprKind::Field(base, field) = e.kind
                && here(whole)
                && b.exprs[base].span.hi <= position
                && let Some((of, _)) = peeled(b.ty(base)).as_adt()
            {
                return Some(Found { thing: Thing::Field { of, variant: 0, field, ty: e.ty }, span: Span::new(b.exprs[base].span.hi + 1, whole.hi) });
            }
        }
        None
    }

    pub fn value_at(&self, position: u32) -> Option<Found> {
        let (_, b) = self.body_at(position)?;
        let around = b.exprs.iter().map(|e| (e.ty, self.covered(e.span))).filter(|(_, s)| s.lo <= position && position < s.hi);
        let (ty, span) = around.min_by_key(|(_, s)| s.hi - s.lo)?;
        Some(Found { thing: Thing::Value { ty }, span })
    }

    pub fn uses_of_local(&self, owner: DefId, local: LocalId) -> Vec<Span> {
        let Some(b) = self.program.body(owner) else { return vec![] };
        let mut out: Vec<Span> = b.exprs.iter().filter(|e| matches!(e.kind, ExprKind::Local(l) if l == local)).map(|e| e.span).collect();
        out.sort();
        out.dedup();
        out
    }

    pub fn initial_value(&self, owner: DefId, local: LocalId) -> Option<ExprId> {
        let b = self.program.body(owner)?;
        b.stmts.raw.iter().find_map(|s| match s.kind {
            dream_thir::StmtKind::Let { pat, init, .. } if matches!(b.pats[pat].kind, PatKind::Bind { local: l, .. } if l == local) => Some(init),
            _ => None,
        })
    }
}
