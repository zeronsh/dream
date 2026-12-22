mod body;
mod collect;
mod cx;
mod headers;
mod infer;
mod recursion;
pub mod print;
pub mod resolve;
mod session;
mod signatures;
#[cfg(test)]
mod tests;
mod types;
pub mod choices;
pub mod uses;
#[cfg(test)]
mod verify;
pub mod vocabulary;

use cx::{Cx, State};
pub use collect::{PROOF, PROOF_FILE};
pub use session::Session;
pub use types::PRIMITIVES;
use dream_ast::Ast;
use dream_base::{BitSet, Diag, SourceMap, sym};
use dream_thir::*;

#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    pub check_all: bool,
    pub tested_files: usize,
    pub hashes: bool,
}

pub fn check(asts: &[Ast], sm: &SourceMap, opts: Options) -> (Program, Vec<Diag>) {
    let (known, diags) = check_after(Known::default(), asts, sm, opts);
    (known.0.p, diags)
}

#[derive(Default)]
pub struct Known(State);
impl Known {
    pub fn program(&self) -> &Program {
        &self.0.p
    }
    pub fn program_mut(&mut self) -> &mut Program {
        &mut self.0.p
    }
    pub fn files(&self) -> usize {
        self.0.item_defs.len()
    }
    pub fn looked_into(&self) -> &[(u32, dream_ast::ItemId)] {
        &self.0.looked_into
    }
    pub fn prepare_for_more(&mut self) {
        let s = &mut self.0;
        s.p.impl_cache.forget_failures();
        s.p.tests.clear();
        let room = s.p.defs.len();
        s.p.reserve(room);
        s.src.raw.reserve(room);
        s.scopes.raw.reserve(room);
        s.item_defs.reserve(room);
        s.block_scopes.reserve(room);
        s.modules.reserve(s.modules.len());
        s.module_scope.reserve(s.module_scope.len());
        s.thunks.reserve(s.thunks.len());
        s.inherent.reserve(s.inherent.len());
        s.handler_methods.reserve(s.handler_methods.len());
        s.own_variants.reserve(s.own_variants.len());
        s.trait_methods.reserve(s.trait_methods.len());
    }
}

pub fn check_after(known: Known, asts: &[Ast], sm: &SourceMap, opts: Options) -> (Known, Vec<Diag>) {
    let (known, found) = check_by_owner(known, asts, sm, opts);
    (known, arrange(found.into_iter().map(|f| f.1).collect(), sm))
}

pub fn check_by_owner(known: Known, asts: &[Ast], sm: &SourceMap, opts: Options) -> (Known, Vec<(DefId, Diag)>) {
    check_noting(known, asts, sm, opts, None)
}

pub fn check_noting(known: Known, asts: &[Ast], sm: &SourceMap, opts: Options, uses: Option<&uses::Uses>) -> (Known, Vec<(DefId, Diag)>) {
    let (mut cx, diags) = headers(asts, sm, uses, known.0);
    let mut found = diags.into_iter().map(|d| (DefId::NONE, d)).collect();
    check_bodies(&mut cx, asts, opts, &mut found);
    check_numbers(&mut cx, &mut found);
    if opts.hashes {
        hash_defs(&mut cx);
    }
    let Cx { numbers, mut known, .. } = cx;
    known.looked_into = numbers.values.looked_into();
    (Known(known), found)
}

pub fn arrange(diags: Vec<Diag>, sm: &SourceMap) -> Vec<Diag> {
    let mut diags: Vec<Diag> = diags.into_iter().map(|d| d.explained(sm)).collect();
    diags.sort_by_key(|d| (d.span, d.code));
    once_per_file(diags, sm)
}

#[derive(Clone, Copy, Debug)]
pub struct Rewritten {
    pub def: DefId,
    pub ast: usize,
    pub item: dream_ast::ItemId,
    pub header: bool,
}

impl Known {
    pub fn def_of(&self, ast: usize, item: dream_ast::ItemId) -> Option<DefId> {
        self.0.item_defs.get(ast)?.get(&item).copied()
    }
    pub fn scoped_blocks(&self, ast: usize) -> impl Iterator<Item = dream_ast::ExprId> {
        self.0.block_scopes[ast].keys().copied()
    }

    pub fn recheck(&mut self, asts: &[Ast], sm: &SourceMap, bodies: &[Rewritten]) -> Option<(Vec<DefId>, Vec<(DefId, Diag)>)> {
        let bodies = &signatures::with_users(self, bodies)?;
        let s = &mut self.0;
        s.item_defs.resize_with(asts.len(), Default::default);
        s.block_scopes.resize_with(asts.len(), Default::default);
        for r in bodies {
            let item = &asts[r.ast].items[r.item];
            s.src[r.def].ast = r.ast as u32;
            s.src[r.def].item = r.item;
            s.p.defs[r.def].span = if item.name.span.is_none() { item.span } else { item.name.span };
        }
        signatures::renew(self, asts, sm, bodies)?;
        let s = &mut self.0;
        let cx = Cx { asts, sm, uses: None, numbers: crate::cx::Numbers::new(false), known: std::mem::take(s) };
        let checked = dream_base::par::par_map(bodies.len(), 1, |i| {
            let c = body::check_body(&cx, bodies[i].def, &mut Default::default());
            (c.body, c.diags, c.hidden, c.needs)
        });
        let refused = cx.numbers.values.refused();
        *s = cx.known;
        if refused {
            return None;
        }
        let mut found = vec![];
        for (r, (body, diags, hidden, needs)) in bodies.iter().zip(checked) {
            let d = r.def;
            if hidden != s.p.opaque.get(&d).and_then(|o| o.hidden) || s.p.defs[d].kind == DefKind::Test && needs != s.p.fns[&d].needs {
                return None;
            }
            found.extend(diags.into_iter().map(|x| (d, x)));
            s.p.bodies[d] = body;
        }
        let mut changed: Vec<DefId> = bodies.iter().map(|r| r.def).collect();
        changed.sort_unstable();
        Some((changed, found))
    }
}

fn headers<'a>(asts: &'a [Ast], sm: &'a SourceMap, uses: Option<&'a uses::Uses>, known: State) -> (Cx<'a>, Vec<Diag>) {
    let (mut cx, mut diags) = collect::Collector::new(asts, sm, uses, known).run();
    cx.build_headers(&mut diags);
    find_main(&mut cx, asts, &mut diags);
    (cx, diags)
}

fn once_per_file(diags: Vec<Diag>, sm: &SourceMap) -> Vec<Diag> {
    let mut first: dream_base::FxHashMap<(u32, String), (usize, u32)> = Default::default();
    let mut out: Vec<Diag> = vec![];
    for d in diags {
        if d.code == "E0110" {
            let file = sm.file_of(d.span.lo).map_or(u32::MAX, |f| f.0);
            match first.entry((file, d.msg.clone())) {
                std::collections::hash_map::Entry::Occupied(mut e) => {
                    e.get_mut().1 += 1;
                    continue;
                }
                std::collections::hash_map::Entry::Vacant(e) => drop(e.insert((out.len(), 0))),
            }
        }
        out.push(d);
    }
    for (i, more) in first.into_values().filter(|v| v.1 > 0) {
        out[i].notes.push(if more == 1 { "it is used once more in this file".to_string() } else { format!("it is used {more} more times in this file") });
    }
    out
}

fn find_main(cx: &mut Cx, asts: &[Ast], diags: &mut Vec<Diag>) {
    let module = |a: &Ast| if a.file.0.is_none() { "main".to_string() } else { cx.sm.file(a.file.0).module.clone() };
    let user = asts[cx.old.asts..].iter().position(|a| {
        let m = module(a);
        m != "std" && !m.starts_with("std.")
    });
    let Some(user) = user.map(|i| cx.old.asts + i) else { return };
    let found = asts[user].root.iter().find(|i| matches!(asts[user].items[**i].kind, dream_ast::ItemKind::Fn(_)) && asts[user].items[**i].name.sym == sym::MAIN);
    let Some(d) = found.and_then(|i| cx.item_defs[user].get(i)).copied() else { return };
    let sig = &cx.p.fns[&d];
    let span = cx.p.defs[d].span;
    let strs = |t: Ty| t == Ty::slice(Ty::STR);
    if sig.flavor != FnFlavor::Normal {
        diags.push(Diag::error("E0260", span, "`main` runs when the program starts, so it cannot be a ghost or compile-time function"));
    }
    if let dream_ast::ItemKind::Fn(f) = cx.item(d).kind
        && let [first, ..] = cx.ast(d).expr_lists[f.requires]
    {
        diags.push(Diag::error("E0260", cx.ast(d).exprs[first].span, "the system calls `main` and keeps no `requires`").note("test it inside `main` with `if`"));
    }
    if !sig.generics.params.is_empty() || sig.params.len() > 1 || sig.params.iter().any(|p| !strs(p.ty) || p.mode != Mode::Read) {
        let d = Diag::error("E0260", span, "`main` takes no parameters, or one `args: [str]`");
        let item = &asts[user].items[*found.unwrap()];
        let written = match item.kind {
            dream_ast::ItemKind::Fn(f) if f.generics.params.is_empty() => &asts[user].params[f.params],
            _ => &[],
        };
        diags.push(match written {
            [one] if one.ty.is_some() => d.replace(one.name.span.to(asts[user].tys[one.ty].span), "args: [str]"),
            _ => d,
        });
    } else if sig.ret != Ty::UNIT && sig.ret != Ty::NEVER && sig.ret != Ty::ERROR {
        diags.push(Diag::error("E0260", span, "`main` cannot return a value").note("`fail` with an error to exit with status 1, or call `Proc.exit(code)`"));
    }
    for n in &sig.needs {
        if let TyKind::Service(s, _) = n.kind()
            && cx.p.services[&s].root_handler.is_none()
        {
            diags.push(Diag::error("E0261", span, format!("`main` cannot need `{}`: the system does not provide it", cx.p.ty_str(*n))).note("`provide` a handler for it inside `main`"));
        }
    }
    cx.p.main = Some(d);
}

fn start_handlers(cx: &Cx, mut wanted: Vec<Ty>, seen: &mut BitSet, work: &mut Vec<DefId>) {
    let mut roots: Vec<DefId> = vec![];
    while let Some(s) = wanted.pop() {
        let TyKind::Service(s, _) = s.kind() else { continue };
        let Some(r) = cx.p.services[&s].root_handler.filter(|r| !roots.contains(r)) else { continue };
        roots.push(r);
        let handler = &cx.p.impls[&r];
        if let TyKind::Adt(d, _) = handler.ty.kind() {
            let defaults = cx.p.adts[&d].variants.iter().flat_map(|v| &v.fields).filter_map(|f| f.default);
            work.extend(defaults.filter(|f| seen.insert(f.0 as usize)));
        }
        for m in handler.methods.values() {
            wanted.extend(&cx.p.fns[m].needs);
            if seen.insert(m.0 as usize) {
                work.push(*m);
            }
        }
    }
}

#[derive(Default)]
struct Several {
    bodies: Vec<(DefId, Option<Box<Body>>)>,
    refs: Vec<DefId>,
    diags: Vec<(DefId, Diag)>,
    hidden: Vec<(DefId, Ty)>,
    needed: Vec<(DefId, Vec<Ty>)>,
}

fn check_numbers(cx: &mut Cx, diags: &mut Vec<(DefId, Diag)>) {
    let mut seen = dream_base::FxHashSet::default();
    loop {
        let mut used = std::mem::take(&mut *cx.numbers.used.lock().unwrap());
        used.retain(|n| seen.insert(*n));
        if used.is_empty() {
            return;
        }
        used.sort_by_key(|n| (n.ast, n.expr));
        for n in used {
            let span = cx.asts[n.ast as usize].exprs[n.expr].span;
            let parent = cx.scopes[n.scope].module;
            let src = cx::Src { ast: n.ast, item: dream_ast::ItemId::NONE, scope: n.scope, thunk: n.expr, thunk_ty: dream_ast::TyId::NONE };
            cx.src.push(src);
            let d = cx.p.defs.push(Def { kind: DefKind::Const, name: sym::LEN, parent, span, is_pub: false, internal: false, sealed: false, hash: Default::default() });
            cx.p.consts.insert(d, n.ty);
            let (body, found) = body::check_number(cx, d, src, n.ty);
            diags.extend(found.into_iter().map(|x| (d, x)));
            cx.p.bodies.raw.resize_with(d.0 as usize, || None);
            cx.p.bodies.push(body);
            cx.p.lengths.push((d, n.value));
        }
    }
}

fn check_bodies(cx: &mut Cx, asts: &[Ast], opts: Options, diags: &mut Vec<(DefId, Diag)>) {
    let n = cx.p.defs.len();
    let mut seen = BitSet::new(n);
    seen.fill_below(cx.old.defs);
    let mut work: Vec<DefId> = vec![];
    let std = cx.std_root();
    for d in cx.new_defs() {
        let has_code = matches!(cx.p.defs[d].kind, DefKind::Fn | DefKind::Const | DefKind::Law | DefKind::Test);
        if has_code && (opts.check_all || cx.package_of(d) != std) && seen.insert(d.0 as usize) {
            work.push(d);
        }
    }
    for (ast, defs) in asts.iter().zip(&cx.item_defs).skip(cx.old.asts).take(opts.tested_files) {
        let tests = ast.root.iter().filter(|i| matches!(ast.items[**i].kind, dream_ast::ItemKind::Test { .. }));
        work.extend(tests.map(|i| defs[i]).filter(|d| seen.insert(d.0 as usize)));
    }
    if !opts.check_all {
        let mut wanted = cx.p.main.map_or(vec![], |m| cx.p.fns[&m].needs.clone());
        wanted.extend(cx.p.lang.get("Alloc").map(|a| Ty::new(TyKind::Service(a, &[]))));
        start_handlers(cx, wanted, &mut seen, &mut work);
        let releases = cx.p.lang.get("Release").and_then(|t| cx.p.impls_of_trait.get(&t));
        for i in releases.into_iter().flatten() {
            work.extend(cx.p.impls[i].methods.values().filter(|m| seen.insert(m.0 as usize)));
        }
        work.extend(cx.p.adts.iter().filter_map(|a| a.1.invariant).filter(|d| seen.insert(d.0 as usize)));
        let mut lang: Vec<DefId> = cx.p.lang.items.values().copied().filter(|d| cx.p.defs[*d].kind == DefKind::Fn && seen.insert(d.0 as usize)).collect();
        lang.sort();
        work.extend(lang);
    }
    let mut bodies = std::mem::take(&mut cx.p.bodies);
    bodies.raw.resize_with(n, || None);
    let mut dispatched: Vec<(DefId, DefId)> = vec![];
    while !work.is_empty() {
        work.sort();
        let this = &*cx;
        let chunk = 32;
        let results = dream_base::par::par_map(work.len().div_ceil(chunk), 1, |i| {
            let mut scratch = body::Scratch::default();
            let mut all = Several::default();
            for d in &work[i * chunk..work.len().min((i + 1) * chunk)] {
                let c = body::check_body(this, *d, &mut scratch);
                all.bodies.push((*d, c.body));
                all.refs.extend(c.refs);
                all.diags.extend(c.diags.into_iter().map(|x| (*d, x)));
                all.hidden.extend(c.hidden.map(|h| (*d, h)));
                if !c.needs.is_empty() {
                    all.needed.push((*d, c.needs));
                }
            }
            all
        });
        work.clear();
        let mut reveal = vec![];
        let mut needed = vec![];
        for all in results {
            diags.extend(all.diags);
            needed.extend(all.needed);
            reveal.extend(all.hidden);
            for (d, body) in all.bodies {
                bodies[d] = body;
            }
            for r in all.refs {
                if !seen.insert(r.0 as usize) {
                    continue;
                }
                let parent = cx.p.defs[r].parent;
                if cx.p.fns.contains_key(&r) || cx.p.consts.contains_key(&r) {
                    work.push(r);
                }
                if parent.is_some() && matches!(cx.p.defs[parent].kind, DefKind::Trait) {
                    dispatched.push((parent, r));
                }
            }
        }
        for (t, m) in dispatched.drain(..) {
            let name = cx.p.defs[m].name;
            for i in cx.p.impls_of_trait.get(&t).into_iter().flatten() {
                if let Some(x) = cx.p.impls[i].methods.get(&name)
                    && seen.insert(x.0 as usize)
                {
                    work.push(*x);
                }
            }
        }
        for (d, needs) in needed {
            start_handlers(cx, needs.clone(), &mut seen, &mut work);
            cx.p.fns.get_mut(&d).unwrap().needs = needs;
        }
        for (d, h) in reveal {
            if let Some(o) = cx.p.opaque.get_mut(&d) {
                o.hidden = Some(h);
            }
        }
    }
    cx.p.bodies = bodies;
}

fn hash_defs(cx: &mut Cx) {
    let this = &*cx;
    let hashes = dream_base::par::par_map(cx.p.defs.len(), 256, |i| {
        let d = DefId(i as u32);
        let mut h = dream_base::StableHasher::default();
        h.str(&this.p.path(d));
        if this.p.defs[d].kind != DefKind::Module {
            let a = this.ast(d);
            for t in &a.tokens[this.item(d).tokens.range()] {
                h.u64(t.kind as u64);
                if !t.kind.is_open() {
                    h.u64(t.sym().stable_hash());
                }
            }
        }
        h.finish()
    });
    for (d, h) in cx.p.defs.iter_mut().zip(hashes) {
        d.hash = h;
    }
}
