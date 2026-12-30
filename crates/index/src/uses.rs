use crate::{Index, peeled};
use dream_ast::Ast;
use dream_base::{FxHashMap, Span, Symbol};
use dream_thir::{Body, Callee, DefId, DefKind, ErrorMap, ExprKind, InterpPart, PatKind, Ty};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum How {
    Called,
    Passed,
    Built,
    Matched,
    Read,
    Named,
}
impl How {
    pub fn name(self) -> &'static str {
        match self {
            How::Called => "call",
            How::Passed => "value",
            How::Built => "built",
            How::Matched => "pattern",
            How::Read => "read",
            How::Named => "type",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Use {
    pub def: DefId,
    pub by: Option<DefId>,
    pub span: Span,
    pub how: How,
    pub on: Option<Ty>,
}

fn in_body(ix: &Index, by: Option<DefId>, ast: &Ast, b: &Body, out: &mut Vec<Use>) {
    let name = |d: DefId| ix.program.defs[d].name;
    let place = |span: Span, name: Symbol, except: &[Span]| ix.token_in(ast, span, name, except).unwrap_or(span);
    for e in b.exprs.iter() {
        let mut add = |def: DefId, span: Span, how: How, on: Option<Ty>| {
            if def.is_some() {
                out.push(Use { def, by, span: ix.covered(span), how, on });
            }
        };
        match e.kind {
            ExprKind::Call { callee, args, .. } => {
                let (def, on) = match callee {
                    Callee::Fn { def, .. } => (def, None),
                    Callee::Trait { method, self_ty, .. } => (method, Some(self_ty)),
                    Callee::Service { method, .. } => (method, None),
                    Callee::Value(_) => continue,
                };
                if def.is_none() {
                    continue;
                }
                let args: Vec<Span> = b.args[args].iter().map(|a| b.exprs[a.value].span).filter(|s| *s != e.span).collect();
                add(def, place(e.span, name(def), &args), How::Called, on);
            }
            ExprKind::FnItem(d, _) => add(d, place(e.span, name(d), &[]), How::Passed, None),
            ExprKind::Const(d, _) => add(d, place(e.span, name(d), &[]), How::Read, None),
            ExprKind::Adt { variant, .. } => {
                if let Some((d, _)) = peeled(e.ty).as_adt() {
                    let own = ix.program.adts[&d].is_enum.then(|| ix.program.adts[&d].variants[variant as usize].name);
                    let span = own.and_then(|n| ix.token_in(ast, e.span, n, &[])).unwrap_or_else(|| place(e.span, name(d), &[]));
                    add(d, span, How::Built, None);
                }
            }
            ExprKind::Propagate { map: ErrorMap::From { def, .. }, .. } | ExprKind::PropagateResult { map: ErrorMap::From { def, .. }, .. } => add(def, e.span, How::Called, None),
            ExprKind::Interp { parts, .. } => {
                for p in &b.interp[parts] {
                    if let InterpPart::Expr { value, method: Callee::Fn { def, .. }, .. } = p {
                        add(*def, b.exprs[*value].span, How::Called, None);
                    } else if let InterpPart::Expr { value, method: Callee::Trait { method, self_ty, .. }, .. } = p {
                        add(*method, b.exprs[*value].span, How::Called, Some(*self_ty));
                    }
                }
            }
            _ => {}
        }
    }
    for pat in b.pats.iter() {
        if let PatKind::Variant { variant, .. } = pat.kind
            && let Some((def, _)) = peeled(pat.ty).as_adt()
            && let Some(v) = ix.program.adts[&def].variants.get(variant as usize)
        {
            out.push(Use { def, by, span: ix.covered(place(pat.span, v.name, &[])), how: How::Matched, on: None });
        }
    }
}

struct Types<'i, 'a> {
    ix: &'i Index<'a>,
    named: FxHashMap<Symbol, Vec<DefId>>,
}

impl Types<'_, '_> {
    fn find(&self, file: usize, name: Symbol) -> Option<DefId> {
        let all = self.named.get(&name)?;
        let here = |d: &&DefId| self.ix.items().get(d).is_some_and(|i| i.0 == file);
        all.iter().find(here).or_else(|| all.iter().find(|d| self.ix.is_user(**d))).or_else(|| all.iter().find(|d| self.ix.is_public(**d))).copied()
    }
}

fn owners(ast: &Ast, ix: &Index, file: usize) -> Vec<(Span, DefId)> {
    let mut out: Vec<(Span, DefId)> = ix.items().iter().filter(|(_, i)| i.0 == file).filter(|(d, _)| ix.program.defs[**d].kind != DefKind::Import).flat_map(|(d, (_, item))| ast.extents(ast.items[*item].tokens).map(|s| (s, *d))).collect();
    out.sort_by_key(|(s, d)| (s.hi - s.lo, *d));
    out
}

pub fn collect(ix: &Index) -> Vec<Use> {
    let mut out = vec![];
    for (d, (file, _)) in ix.items() {
        if *file >= ix.first_user_file
            && let Some(b) = ix.program.body(*d)
        {
            in_body(ix, Some(*d), &ix.asts[*file], b, &mut out);
        }
    }
    let mut named: FxHashMap<Symbol, Vec<DefId>> = FxHashMap::default();
    for (d, def) in ix.program.defs.iter_enumerated() {
        if matches!(def.kind, DefKind::Struct | DefKind::Enum | DefKind::Alias | DefKind::Trait | DefKind::Service) {
            named.entry(def.name).or_default().push(d);
        }
    }
    let types = Types { ix, named };
    for (file, ast) in ix.asts.iter().enumerate().skip(ix.first_user_file) {
        let owners = owners(ast, ix, file);
        for t in ast.tys.iter() {
            let dream_ast::TyKind::Path(path) = t.kind else { continue };
            let Some(seg) = ast.segs[path.segs].last() else { continue };
            let Some(def) = types.find(file, seg.name.sym) else { continue };
            let at = seg.name.span;
            let by = owners.iter().find(|(s, _)| s.lo <= at.lo && at.hi <= s.hi).map(|o| o.1);
            if by.is_none() && !ix.gone.is_empty() {
                continue;
            }
            out.push(Use { def, by, span: at, how: How::Named, on: None });
        }
    }
    out.sort_by_key(|u| (u.span, u.def, u.by.is_none()));
    out
}
