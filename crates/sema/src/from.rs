use crate::cx::{Cx, did_you_mean};
use dream_ast::{self as ast, Ast, Ident};
use dream_base::similar::Closest;
use dream_base::written::base_name;
use dream_base::{Diag, List, Span, Symbol, sym};
use dream_thir::{Bound, DefKind, FnKind, ImplOf, Mode, Origin, Ty, TyKind};
use dream_thir::{DefId, Program};

pub(crate) struct Stated {
    pub into: u32,
    pub name: Symbol,
    pub is_open: bool,
    pub is_text: bool,
    pub may_hold_places: bool,
    pub from: List<Ident>,
}

pub(crate) fn may_store(mode: Mode, t: Ty) -> bool {
    match t.kind() {
        TyKind::Slice(x) | TyKind::View(x) if mode != Mode::Mut => may_store(mode, x),
        _ => mode == Mode::Mut || !t.always_copy(),
    }
}

fn is_text(cx: &Cx, env: &[Bound], t: Ty) -> bool {
    match t.kind() {
        TyKind::Str => true,
        TyKind::Slice(x) => !is_stored_in(cx, env, x),
        TyKind::Adt(d, &[x]) if d == cx.lang.option => is_text(cx, env, x),
        _ => false,
    }
}
fn is_stored_in(cx: &Cx, env: &[Bound], t: Ty) -> bool {
    match t.kind() {
        TyKind::Slice(x) | TyKind::Array(x, _) => is_stored_in(cx, env, x),
        TyKind::Tuple(ts) => ts.iter().any(|t| is_stored_in(cx, env, *t)),
        TyKind::Adt(d, args) => cx.p.defs[d].sealed && ![cx.lang.vec, cx.lang.string].contains(&d) || args.iter().any(|t| is_stored_in(cx, env, *t)),
        TyKind::Fn(f) => f.kind != FnKind::Address,
        TyKind::Param(..) => !env.iter().any(|b| b.ty == t && crate::owned::asks(&cx.p, b.trait_.def)),
        TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::MutRef(_) | TyKind::View(_) | TyKind::Ptr(_) | TyKind::Service(..) | TyKind::Any(_) | TyKind::Assoc { .. } | TyKind::Infer(_) => true,
        _ => false,
    }
}
pub(crate) fn stated(cx: &Cx, env: &[Bound], into: u32, name: Symbol, (mode, t): (Mode, Ty), from: List<Ident>) -> Stated {
    if from.is_empty() {
        return Stated { into, name, is_open: false, is_text: false, may_hold_places: false, from };
    }
    Stated { into, name, is_open: may_store(mode, t), is_text: mode != Mode::Mut && is_text(cx, env, t), may_hold_places: may_hold_places(t), from }
}
fn may_hold_places(t: Ty) -> bool {
    t.any(&mut |t| matches!(t.kind(), TyKind::MutRef(_) | TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Any(_)))
}

pub(crate) fn clauses(a: &Ast, params: &[Stated], [result, error]: [List<Ident>; 2], of_service: bool, may_name_alloc: bool, diags: &mut Vec<Diag>) -> Vec<Origin> {
    let [result, error] = [(Origin::RESULT, result), (Origin::ERROR, error)].map(|(into, from)| Stated { into, name: sym::EMPTY, is_open: true, is_text: false, may_hold_places: false, from });
    let stated = params.iter().chain([&result, &error]).filter(|s| !s.from.is_empty());
    let mut out = vec![];
    for s in stated {
        let names = &a.idents[s.from];
        if s.is_text && names[0].sym == sym::EMPTY {
            out.push(Origin { into: s.into, from: 0 });
            continue;
        }
        if !s.is_open {
            let d = Diag::error("E0254", names[0].span.to(names[names.len() - 1].span), format!("`{}` is not a `mut` parameter, so nothing can be stored in it", s.name));
            let d = if s.name != sym::EMPTY && names[0].sym != sym::EMPTY && s.is_text { d.note(format!("`from ()` after its type says that `{}` takes only what is written in the program", s.name)) } else { d };
            diags.push(d.note("`from` tells where the views come from that the result, a `mut` parameter or something shared such as a `Channel` holds"));
            continue;
        }
        if names[0].sym == sym::EMPTY {
            if of_service {
                let d = Diag::error("E0254", names[0].span, "a function of a service hands out what its handler gives it, so its `from` is never empty");
                diags.push(d.note("`from self` says that it looks at nothing but the handler"));
            } else {
                out.push(Origin { into: s.into, from: if s.into >= Origin::ERROR { 0 } else { 1 << s.into } });
            }
            continue;
        }
        let mut from = 0u32;
        let is_handler = |n: &Ident| of_service && s.into >= Origin::ERROR && n.sym == sym::SELF_VALUE;
        for (i, n) in names.iter().enumerate() {
            match params.iter().find(|p| p.name == n.sym).or_else(|| params.iter().find(|p| base_name(p.name) == base_name(n.sym))) {
                Some(p) if p.into == s.into && names.len() > 1 && !s.may_hold_places => diags.push(Diag::error("E0254", n.span, format!("`{}` always keeps what it holds, `from` lists the other parameters", n.sym)).note("its own name alone says that nothing else is stored in it")),
                Some(p) if p.into as usize >= Origin::MOST => {}
                Some(p) if from >> p.into & 1 != 0 => diags.push(Diag::error("E0254", n.span, format!("`{}` is listed twice", n.sym))),
                Some(p) => from |= 1 << p.into,
                None if may_name_alloc && n.sym == sym::ALLOC => from |= Origin::ALLOC,
                None if is_handler(n) => {
                    if names[..i].iter().any(is_handler) {
                        diags.push(Diag::error("E0254", n.span, "`self` is listed twice"));
                    }
                }
                None => {
                    let mut near = Closest::new(n.sym.as_str());
                    params.iter().for_each(|p| near.offer(p.name));
                    let d = Diag::error("E0254", n.span, format!("there is no parameter `{}`", n.sym));
                    let d = if n.sym == sym::SELF_VALUE { d.note("only a method can name `self`, and the result of a function of a service, where it is the handler") } else if n.sym == sym::ALLOC { d.note("a function that does not say `needs Alloc` makes no memory that something could look at: leave the `Alloc` out here") } else { d };
                    diags.push(did_you_mean(d, near.get()));
                }
            }
        }
        if from != 0 || names.iter().any(is_handler) {
            out.push(Origin { into: s.into, from });
        }
    }
    out.sort_unstable();
    out
}

pub(crate) fn sink_at(a: &Ast, after: Span, from: List<Ident>) -> Span {
    let end = Span::new(after.hi, after.hi);
    let Some(last) = a.idents[from].last() else { return end };
    let at = a.tokens.partition_point(|t| t.lo < last.span.lo);
    let closed = a.idents[from].len() > 1 || at > 0 && a.tokens.get(at - 1).is_some_and(|t| t.kind == ast::TokenKind::LParen);
    let close = a.tokens.iter().skip(at + 1).find(|t| t.kind == ast::TokenKind::RParen).filter(|_| closed);
    end.to(close.map_or(last.span, |t| t.span()))
}

pub(crate) fn ends_of_silent_callback(a: &Ast, t: ast::TyId) -> [Span; 2] {
    let (mut next, mut found) = (vec![t], None);
    while let Some(t) = next.pop() {
        if t.is_none() {
            continue;
        }
        match a.tys[t].kind {
            ast::TyKind::Fn { params, ret, from, fails, fails_from, .. } if !params.is_empty() => {
                if found.is_some() {
                    return [Span::NONE; 2];
                }
                let behind = |t: Option<&ast::TyId>| t.map_or(Span::NONE, |t| Span::new(a.tys[*t].span.hi, a.tys[*t].span.hi));
                found = Some([behind(Some(&ret).filter(|r| r.is_some() && from.is_empty())), behind(a.ty_lists[fails].last().filter(|_| fails_from.is_empty()))]);
            }
            ast::TyKind::Slice(x) | ast::TyKind::Array(x, _) | ast::TyKind::Option(x) | ast::TyKind::Mut(x) | ast::TyKind::View(x) | ast::TyKind::Shared(x) => next.push(x),
            ast::TyKind::Tuple(all) => next.extend(a.ty_lists[all].iter().copied()),
            ast::TyKind::Path(path) => next.extend(a.segs[path.segs].iter().flat_map(|s| a.generic_args[s.args].iter()).filter_map(|x| if let ast::GenericArg::Ty(t) | ast::GenericArg::Is(_, t) = x { Some(*t) } else { None })),
            _ => {}
        }
    }
    found.unwrap_or([Span::NONE; 2])
}
pub(crate) fn declared(p: &Program, d: DefId) -> Option<(DefId, bool)> {
    let i = p.impls.get(&p.defs[d].parent).filter(|_| p.defs[d].kind == DefKind::Fn)?;
    let (methods, is_service) = match i.of {
        ImplOf::Trait(t) => (&p.traits.get(&t.def)?.methods, false),
        ImplOf::Service(s, _) => (&p.services.get(&s)?.methods, true),
        ImplOf::Inherent => return None,
    };
    methods.iter().find(|m| m.0 == p.defs[d].name).map(|m| (m.1, is_service))
}

pub(crate) fn of_handler(c: &Origin) -> Origin {
    let alloc = c.from & Origin::ALLOC;
    let params = (c.from & !alloc) << 1 & !Origin::ALLOC | alloc;
    if c.is_given_back() { Origin { into: c.into, from: params | 1 } } else { Origin { into: c.into + 1, from: params } }
}
