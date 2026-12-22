use crate::cx::Cx;
use crate::headers::Head;
use crate::{Known, Rewritten};
use dream_ast::token::TokenKind;
use dream_ast::{Ast, ItemKind};
use dream_base::{SourceMap, Symbol};
use dream_thir::*;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mention {
    name: Symbol,
    by: DefId,
}

impl Known {
    pub fn index_mentions(&mut self, asts: &[Ast], first: usize) {
        let s = &mut self.0;
        let mut all = vec![];
        for (a, defs) in asts.iter().zip(&s.item_defs).skip(first) {
            let mut by: Vec<Option<DefId>> = vec![None; a.tokens.len()];
            let mut items: Vec<_> = a.items.iter_enumerated().filter(|(_, i)| !i.tokens.is_empty()).collect();
            items.sort_by_key(|(_, i)| (i.tokens.start, std::cmp::Reverse(i.tokens.end)));
            for (id, item) in items {
                let tokens = item.tokens.range();
                let has = |range: std::ops::Range<usize>, wanted: &[TokenKind]| a.tokens[range].iter().any(|t| wanted.contains(&t.kind));
                let checked = defs.get(&id).copied();
                let owner = match (item.kind, checked) {
                    (ItemKind::Use(_), _) => None,
                    (ItemKind::Fn(f), Some(d)) => {
                        let head = tokens.start..if f.body_tokens.is_empty() { tokens.end } else { f.body_tokens.start as usize };
                        Some(if has(head, &[TokenKind::Eq, TokenKind::Semi]) { DefId::NONE } else { d })
                    }
                    (ItemKind::Test { .. } | ItemKind::Law { .. }, Some(d)) => Some(d),
                    (ItemKind::Struct { .. } | ItemKind::Enum { .. }, _) if !has(tokens.clone(), &[TokenKind::Eq, TokenKind::Semi]) => None,
                    _ => Some(DefId::NONE),
                };
                by[tokens].fill(owner);
            }
            all.extend(a.tokens.iter().zip(by).filter(|(t, _)| t.kind == TokenKind::Ident).filter_map(|(t, by)| Some(Mention { name: t.sym(), by: by? })));
        }
        all.sort_unstable();
        all.dedup();
        s.mentions = all;
    }

    pub(crate) fn users(&self, d: DefId) -> Option<impl Iterator<Item = DefId> + '_> {
        let s = &self.0;
        let name = s.p.defs[d].name;
        let first = s.mentions.partition_point(|m| m.name < name);
        let users = &s.mentions[first..][..s.mentions[first..].partition_point(|m| m.name == name)];
        users.iter().all(|m| m.by.is_some()).then(|| users.iter().map(|m| m.by))
    }
}

pub(crate) fn may_change(p: &Program, d: DefId) -> bool {
    let def = &p.defs[d];
    let own = match p.defs[def.parent].kind {
        DefKind::Module => true,
        DefKind::Impl => p.impls[&def.parent].of == ImplOf::Inherent,
        _ => false,
    };
    own && def.kind == DefKind::Fn && !def.name.is_known() && p.main != Some(d) && !p.lang.items.values().any(|x| *x == d)
}

pub(crate) fn renewed(cx: &Cx, r: &Rewritten) -> Option<FnSig> {
    let a = &cx.asts[r.ast];
    let ItemKind::Fn(f) = a.items[r.item].kind else { return None };
    if a.params[f.params].iter().any(|p| p.default.is_some()) {
        return None;
    }
    let mut diags = vec![];
    let Head::Fn(new, None) = cx.header(r.def, &mut diags) else { return None };
    cx.check_signature_bounds(r.def, &new, &mut diags);
    let old = cx.p.sig(r.def);
    let is_plain = |s: &FnSig| s.flavor == FnFlavor::Normal && s.generator.is_none() && s.intrinsic.is_none() && s.params.iter().all(|p| p.default.is_none() && !p.ty.has(flags::VIEW)) && !s.ret.has(flags::VIEW | flags::OPAQUE);
    let same = old.generics == new.generics && old.has_self == new.has_self && old.has_body == new.has_body;
    (diags.is_empty() && same && is_plain(old) && is_plain(&new)).then_some(new)
}

pub(crate) fn with_users(known: &Known, bodies: &[Rewritten]) -> Option<Vec<Rewritten>> {
    let mut all = bodies.to_vec();
    for r in bodies.iter().filter(|r| r.header) {
        if !may_change(&known.0.p, r.def) {
            return None;
        }
        for user in known.users(r.def)? {
            let src = &known.0.src[user];
            all.push(Rewritten { def: user, ast: src.ast as usize, item: src.item, header: false });
        }
    }
    let mut seen = dream_base::FxHashSet::default();
    all.retain(|r| seen.insert(r.def));
    Some(all)
}

pub(crate) fn renew(known: &mut Known, asts: &[Ast], sm: &SourceMap, bodies: &[Rewritten]) -> Option<()> {
    if !bodies.iter().any(|r| r.header) {
        return Some(());
    }
    let cx = Cx { asts, sm, uses: None, numbers: crate::cx::Numbers::new(false), known: std::mem::take(&mut known.0) };
    let new: Option<Vec<(DefId, FnSig)>> = bodies.iter().filter(|r| r.header).map(|r| Some((r.def, renewed(&cx, r)?))).collect();
    let refused = cx.numbers.values.refused();
    known.0 = cx.known;
    if refused {
        return None;
    }
    for (d, sig) in new? {
        known.0.p.fns.insert(d, sig);
    }
    Some(())
}
