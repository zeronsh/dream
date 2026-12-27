use crate::{Index, members};
use dream_ast::attribute::C_NUMBER;
use dream_ast::{Ast, ItemId, ItemKind, token::TokenKind::*};
use dream_base::{Span, sym};
use dream_thir::{DefId, DefKind, ImplOf};

fn joined(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for line in text.lines() {
        let line = line.split(" //").next().unwrap_or("").trim();
        if line.is_empty() || line.starts_with("//") {
            continue;
        }
        if !out.is_empty() && !out.ends_with(['(', '[']) && !line.starts_with([')', ']']) {
            out.push(' ');
        }
        out += line;
    }
    out
}

fn in_order(ast: &Ast, from: usize, to: usize) -> bool {
    from < to && to <= ast.tokens.len() && (to > ast.written || ast.tokens[from].lo < ast.tokens[to - 1].hi)
}

impl Index<'_> {
    fn text_between(&self, ast: &Ast, from: usize, to: usize) -> String {
        if !in_order(ast, from, to) {
            return String::new();
        }
        if to > ast.written {
            return joined(&dream_base::written::render(&ast.tokens[from..to]));
        }
        joined(self.sources.text(Span::new(ast.tokens[from].lo, ast.tokens[to - 1].hi)))
    }

    fn after_attributes(&self, ast: &Ast, item: ItemId) -> usize {
        let it = &ast.items[item];
        let mut at = it.tokens.start as usize;
        if let Some(last) = ast.attrs[it.attrs].iter().rfind(|a| !a.applied) {
            while ast.tokens.get(at).is_some_and(|t| t.lo < last.span.hi) {
                at += 1;
            }
        }
        if ast.tokens.get(at).is_some_and(|t| t.kind == KwPub) { at + 1 } else { at }
    }

    fn head_range(&self, ast: &Ast, item: ItemId) -> (usize, usize) {
        let it = &ast.items[item];
        let from = if matches!(it.kind, ItemKind::Law { .. }) { it.tokens.start as usize } else { self.after_attributes(ast, item) };
        let end = it.tokens.end as usize;
        let to = match it.kind {
            ItemKind::Fn(f) if !f.body_tokens.is_empty() => f.body_tokens.start as usize,
            ItemKind::Fn(_) | ItemKind::Use(_) | ItemKind::Const { .. } | ItemKind::TypeAlias { .. } | ItemKind::Struct { tuple: true, .. } => end,
            _ => (from..end.min(ast.tokens.len())).find(|i| ast.tokens[*i].kind == LBrace).unwrap_or(end),
        };
        (from, to)
    }
    fn head_of(&self, ast: &Ast, item: ItemId) -> String {
        let (from, to) = self.head_range(ast, item);
        self.text_between(ast, from, to)
    }

    pub fn written(&self, d: DefId, whole: bool) -> Option<Span> {
        let (ast, item) = self.item(d)?;
        let (from, to) = self.head_range(ast, item);
        let to = if whole { ast.items[item].tokens.end as usize } else { to };
        in_order(ast, from, to).then(|| Span::new(ast.tokens[from].lo, ast.tokens[to - 1].hi))
    }

    fn made_for_c(&self, d: DefId, ast: &Ast, item: ItemId) -> Option<String> {
        let (from, _) = self.head_range(ast, item);
        let (p, name) = (self.program, self.program.defs[d].name);
        match ast.items[item].kind {
            ItemKind::Fn(_) if ast.tokens.get(from).is_some_and(|t| t.kind == KwEnum || t.kind == Ident && t.sym() == sym::UNION) => {
                let sig = p.fns.get(&d)?;
                let params: Vec<String> = sig.params.iter().map(|x| if x.name == sym::SELF_VALUE { "self".to_owned() } else { format!("{}: {}", x.name, p.ty_str(x.ty)) }).collect();
                let ret = if sig.ret == dream_thir::Ty::UNIT { String::new() } else { format!(" -> {}", p.ty_str(sig.ret)) };
                Some(format!("fn {name}({}){ret}", params.join(", ")))
            }
            ItemKind::Const { .. } if ast.tokens.get(from)?.kind == KwEnum => Some(format!("const {name}: {}", p.defs[p.impls.get(&p.defs[d].parent)?.ty.as_adt()?.0].name)),
            _ => None,
        }
    }
    pub fn header(&self, d: DefId) -> String {
        match self.item(d) {
            Some((ast, item)) if let Some(made) = self.made_for_c(d, ast, item) => made,
            Some((ast, item)) if !self.head_of(ast, item).is_empty() => self.head_of(ast, item),
            _ => self.path(d),
        }
    }

    pub fn declaration(&self, d: DefId) -> String {
        let Some((ast, item)) = self.item(d) else { return self.path(d) };
        match ast.items[item].kind {
            ItemKind::Struct { fields, invariants, tuple: false, .. } if !ast.attrs[ast.items[item].attrs].iter().any(|a| a.applied && a.name.sym == C_NUMBER) => {
                let open = self.brace(ast, item).unwrap_or(ast.items[item].tokens.end as usize);
                let head = self.text_between(ast, self.after_attributes(ast, item), open);
                let written = |t| joined(&self.sources.written(ast.tys[t].span));
                let hidden = |f: &&dream_ast::FieldDecl| !self.is_user(d) && (f.name.sym.as_str().starts_with('_') || written(f.ty).contains("ptr<"));
                let all = &ast.fields[fields];
                let mut shown: Vec<String> = all.iter().filter(|f| !hidden(f)).map(|f| format!("{}{}: {}{}", if f.ghost { "ghost " } else { "" }, f.name.sym, written(f.ty), if f.from.is_empty() { "" } else { " from ()" })).collect();
                shown.extend(ast.expr_lists[invariants].iter().map(|e| format!("invariant {}", joined(&self.sources.written(ast.exprs[*e].span)))));
                if shown.len() < all.len() || self.program.defs[d].sealed {
                    shown.retain(|f| f == "len: usize");
                    shown.push("..".to_owned());
                }
                if all.is_empty() || shown == [".."] { head } else { format!("{head} {{ {} }}", shown.join(", ")) }
            }
            ItemKind::Struct { tuple: false, .. } | ItemKind::Enum { .. } => {
                let from = self.after_attributes(ast, item);
                let open = self.brace(ast, item).unwrap_or(from);
                let cases = self.sources.written(Span::new(ast.tokens[open].hi, ast.tokens[ast.items[item].tokens.end as usize - 1].lo));
                let cases: Vec<&str> = cases.lines().map(|l| l.split(" //").next().unwrap_or("").trim().trim_end_matches(',')).filter(|l| !l.is_empty() && !l.starts_with(['@', '/'])).collect();
                format!("{} {{ {} }}", self.text_between(ast, from, open), cases.join(", "))
            }
            _ => self.head_of(ast, item),
        }
    }

    fn brace(&self, ast: &Ast, item: ItemId) -> Option<usize> {
        ast.items[item].tokens.range().find(|i| ast.tokens[*i].kind == LBrace)
    }

    pub fn members_of(&self, d: DefId) -> Vec<DefId> {
        let p = self.program;
        let mut out: Vec<DefId> = p.defs.iter_enumerated().filter(|(m, def)| def.parent == d && matches!(def.kind, DefKind::Fn | DefKind::Const) && self.items().contains_key(m)).map(|(m, _)| m).collect();
        if matches!(p.defs[d].kind, DefKind::Struct | DefKind::Enum | DefKind::Alias | DefKind::Module) {
            for i in self.impls_on(d).into_iter().filter(|i| p.impls[i].of == ImplOf::Inherent) {
                out.extend(p.defs.iter_enumerated().filter(|(m, def)| def.parent == i && self.items().contains_key(m)).map(|(m, _)| m));
            }
        }
        out
    }

    pub fn impls_on(&self, d: DefId) -> Vec<DefId> {
        let name = self.program.defs[d].name;
        let on = |i: &dream_thir::Impl| i.ty.as_adt().is_some_and(|(a, _)| a == d) || i.ty.as_adt().is_none() && self.head(i.ty) == name.as_str();
        let mut out: Vec<DefId> = self.program.impls.iter().filter(|(_, i)| on(i)).map(|(d, _)| *d).collect();
        out.sort();
        out
    }

    pub fn impls_on_primitive(&self, name: &str) -> Vec<DefId> {
        let of_lists = |i: &dream_thir::Impl| match i.ty.kind() {
            dream_thir::TyKind::Slice(_) => name == "[T]",
            dream_thir::TyKind::Array(..) => name == "[T; N]",
            dream_thir::TyKind::Simd(..) => name == "Simd<T, N>",
            _ => false,
        };
        let named = |i: &dream_thir::Impl| i.ty.as_adt().is_none() && self.program.ty_str(i.ty) == name;
        let mut out: Vec<DefId> = self.program.impls.iter().filter(|(_, i)| of_lists(i) || named(i)).map(|(d, _)| *d).collect();
        out.sort();
        out
    }

    pub fn methods_in(&self, i: DefId) -> Vec<DefId> {
        let Some((ast, item)) = self.item(i) else { return vec![] };
        let file = self.items()[&i].0;
        let by_item: Vec<ItemId> = ast.item_lists[members(ast.items[item].kind)].to_vec();
        let mut out: Vec<DefId> = self.program.defs.iter_enumerated().filter(|(d, def)| def.parent == i && self.items().get(d).is_some_and(|x| x.0 == file && by_item.contains(&x.1))).map(|(d, _)| d).collect();
        out.sort();
        out
    }

    pub fn traits_of(&self, d: DefId) -> Vec<String> {
        let p = self.program;
        let mut out: Vec<String> = self.impls_on(d).into_iter().filter_map(|i| match p.impls[&i].of {
            ImplOf::Trait(t) => Some(p.defs[t.def].name.to_string()),
            ImplOf::Service(s, _) => Some(p.defs[s].name.to_string()),
            ImplOf::Inherent => None,
        }).filter(|n| !n.contains('#')).collect();
        out.sort();
        out.dedup();
        out
    }
}
