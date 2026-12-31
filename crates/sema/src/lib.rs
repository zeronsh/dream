pub mod any;
mod associated;
mod body;
mod collect;
mod crossing;
mod cx;
mod endless;
mod headers;
mod from;
mod infer;
mod made_here;
mod mentions;
mod moved;
pub mod only_through_mut;
pub mod owned;
mod reshape;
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
mod zero;
#[cfg(test)]
mod verify;
pub use dream_base::vocabulary;

use cx::{Cx, State};
pub use collect::{PROOF, PROOF_FILE, blocks_with_items};
pub use mentions::aliases;
pub use reshape::{Reshaped, Shape, Unit, Was};
pub use session::Session;
pub use types::PRIMITIVES;
use dream_ast::{Ast, Sheet};
use dream_base::progress::{Work, counted};
use dream_base::{BitSet, Diag, SourceMap, Symbol, sym};
use dream_thir::*;

#[cfg(test)]
#[global_allocator]
static HEAP: dream_base::alloc::ThreadHeap = dream_base::alloc::ThreadHeap;

#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    pub check_all: bool,
    pub first_tested: usize,
    pub tested_files: usize,
    pub all_of_tested: bool,
    pub hashes: bool,
    pub for_wasm: bool,
    pub lacks: &'static [(&'static str, &'static str)],
    pub system: &'static str,
}

pub fn check(asts: &[Sheet], sm: &SourceMap, opts: Options) -> (Program, Vec<Diag>) {
    let (known, diags) = check_after(Known::default(), asts, sm, opts);
    (known.0.p, diags)
}

#[derive(Clone, Default)]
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
    pub fn looked_into(&self) -> (&[(u32, dream_ast::ItemId)], &[u32], &[dream_expand::InVain]) {
        (&self.0.looked_into.0, &self.0.looked_into.1, &self.0.looked_into.2)
    }
    pub fn prepare_for_more(&mut self, asts: &[Sheet], sm: &SourceMap) {
        let cx = Cx { asts, sm, uses: None, numbers: crate::cx::Numbers::new(false), known: std::mem::take(&mut self.0) };
        let is_literal = |l: &cx::Literal| matches!(l.kind, dream_ast::ExprKind::Int { .. } | dream_ast::ExprKind::Float { .. } | dream_ast::ExprKind::Bool(_) | dream_ast::ExprKind::Char(_) | dream_ast::ExprKind::Str(_));
        let declared = cx.p.defs.ids().filter_map(|d| Some((d, cx.declares(d)?))).collect();
        let literals = cx.p.defs.ids().filter(|d| cx.src[*d].thunk.is_some()).map(|d| (d, cx.literal_of(d))).filter(|(_, l)| is_literal(l)).collect();
        self.0 = cx.known;
        let s = &mut self.0;
        (s.declared, s.literals) = (declared, literals);
        s.p.impl_cache.forget_failures();
        s.p.tests.clear();
        s.p.note_library();
        s.p.pack_bodies();
        s.held = Some(recursion::held_params(&s.p, 0, None).new);
    }
    pub fn reserve(&mut self) {
        let s = &mut self.0;
        let room = s.p.defs.len() / 2;
        s.p.reserve(room);
        s.src.raw.reserve_exact(room);
        s.scopes.raw.reserve_exact(room);
        s.item_defs.reserve_exact(room);
        s.block_scopes.reserve_exact(room);
        s.modules.reserve(s.modules.len() / 8);
        s.module_scope.reserve(s.module_scope.len() / 8);
        s.thunks.reserve(s.thunks.len() / 8);
        s.inherent.reserve(s.inherent.len() / 8);
        s.handler_methods.reserve(s.handler_methods.len() / 8);
        s.own_variants.reserve(s.own_variants.len() / 8);
        s.trait_methods.reserve(s.trait_methods.len() / 8);
        s.traits_with_type.reserve(s.traits_with_type.len() / 8);
    }
}

pub const APART: &str = "APART";

fn is_of_its_own(p: &Program, d: DefId, i: &dream_thir::Impl, is_own: impl Fn(DefId) -> bool) -> bool {
    let has_own = |t: Ty| t.any(&mut |t| matches!(t.kind(), TyKind::Adt(d, _) | TyKind::Service(d, _) if is_own(d)));
    match i.of {
        ImplOf::Inherent => has_own(i.ty),
        ImplOf::Service(s, _) if p.services[&s].root_handler == Some(d) => is_own(s),
        ImplOf::Trait(dream_thir::TraitRef { def, args, .. }) | ImplOf::Service(def, args) => is_own(def) || has_own(i.ty) || args.iter().any(|t| has_own(*t)),
    }
}

pub fn check_after(known: Known, asts: &[Sheet], sm: &SourceMap, opts: Options) -> (Known, Vec<Diag>) {
    let (known, noted) = check_by_owner(known, asts, sm, opts);
    (known, arrange(noted.all().cloned().collect(), sm))
}

#[derive(Default)]
pub struct Noted {
    pub headers: Vec<(DefId, Diag)>,
    pub bodies: Vec<(DefId, Diag)>,
}
impl Noted {
    pub fn all(&self) -> impl Iterator<Item = &Diag> {
        self.headers.iter().chain(&self.bodies).map(|d| &d.1)
    }
}

pub fn check_by_owner(known: Known, asts: &[Sheet], sm: &SourceMap, opts: Options) -> (Known, Noted) {
    check_noting(known, asts, sm, opts, None)
}

pub fn check_noting(known: Known, asts: &[Sheet], sm: &SourceMap, opts: Options, uses: Option<&uses::Uses>) -> (Known, Noted) {
    let mut known = known;
    known.0.for_wasm = opts.for_wasm;
    known.0.lacks = opts.lacks;
    known.0.system = opts.system;
    let (mut cx, headers) = headers(asts, sm, uses, known.0);
    let mut bodies = vec![];
    check_bodies(&mut cx, asts, opts, &mut bodies);
    cx.p.made_here = made_here::types_of_c_made_here(&cx.p);
    check_numbers(&mut cx, &mut bodies);
    if opts.hashes {
        hash_defs(&mut cx);
    }
    let Cx { numbers, mut known, .. } = cx;
    known.looked_into = numbers.values.looked_into();
    (Known(known), Noted { headers, bodies })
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
    pub fn reaches_outside(&self, sm: &SourceMap) -> bool {
        let p = &self.0.p;
        let is_own = |d: DefId| !p.is_std(d) && sm.packages.number_of(&p.path(p.module_of(d))).is_none();
        p.impls.iter_from(self.0.old.impls).any(|(d, i)| i.ty != Ty::ERROR && is_own(*d) && !is_of_its_own(p, *d, i, is_own))
    }
    pub fn def_of(&self, ast: usize, item: dream_ast::ItemId) -> Option<DefId> {
        self.0.item_defs.get(ast)?.get(&item).copied()
    }
    pub fn written_as(&self, d: DefId) -> Option<(usize, dream_ast::ItemId)> {
        let src = self.0.src[d];
        src.item.is_some().then_some((src.ast as usize, src.item))
    }
    pub fn scoped_blocks(&self, ast: usize) -> impl Iterator<Item = dream_ast::ExprId> {
        self.0.block_scopes[ast].keys().copied()
    }

    fn has_length(&self, mut among: impl Iterator<Item = DefId>) -> bool {
        !self.0.p.lengths.is_empty() && among.any(|d| self.0.p.lengths.iter().any(|l| l.0 == d))
    }
    fn lengths_in<'k, I: Iterator<Item = dream_ast::ItemId>>(&'k self, asts: &'k [Sheet], sm: &'k SourceMap, items: impl Fn(u32) -> I + 'k) -> impl Iterator<Item = DefId> + 'k {
        self.0.p.lengths.iter().map(|l| l.0).filter(|d| *d >= self.0.p.changeable.first).filter(move |d| {
            let src = self.0.src[*d];
            let a = &asts[src.ast as usize];
            let at = a.exprs[src.thunk].span.lo;
            items(src.ast).any(|i| sm.holds(a.items[i].span, at))
        })
    }

    pub fn recheck(&mut self, asts: &[Sheet], sm: &SourceMap, bodies: &[Rewritten], left_out: &[DefId], uses: Option<&uses::Uses>) -> Option<(Vec<DefId>, Vec<(DefId, Diag)>)> {
        if !recursion::iterators_in_circles(&self.0.p).is_empty() {
            return None;
        }
        if self.has_length(left_out.iter().copied()) {
            return None;
        }
        let bodies = &signatures::with_users(self, asts, sm, bodies, left_out)?;
        if self.lengths_in(asts, sm, |ast| bodies.iter().map(|r| self.0.src[r.def]).filter(move |s| s.ast == ast).map(|s| s.item)).next().is_some() {
            return None;
        }
        let s = &mut self.0;
        s.item_defs.resize_with(asts.len(), Default::default);
        s.block_scopes.resize_with(asts.len(), Default::default);
        let before: Vec<_> = bodies.iter().map(|r| (r.def, s.src[r.def], s.p.defs[r.def].span)).collect();
        for r in bodies {
            let item = &asts[r.ast].items[r.item];
            s.src[r.def].ast = r.ast as u32;
            s.src[r.def].item = r.item;
            if s.src[r.def].thunk.is_none() {
                s.item_defs[r.ast].insert(r.item, r.def);
                s.p.defs[r.def].span = if item.name.span.is_none() { item.span } else { item.name.span };
            }
        }
        let again = |s: &mut State| {
            for (d, src, span) in &before {
                s.src[*d] = *src;
                s.p.defs[*d].span = *span;
            }
        };
        let Some(signatures) = signatures::renew(self, asts, sm, bodies, uses) else {
            again(&mut self.0);
            return None;
        };
        let s = &mut self.0;
        let cx = Cx { asts, sm, uses, numbers: crate::cx::Numbers::new(false), known: std::mem::take(s) };
        let checked = counted(Work::of(bodies.len(), "functions"), &|d| cx.p.path(DefId(d)), |count| dream_base::par::par_map(bodies.len(), 1, |i| {
            let _busy = count.at(bodies[i].def.0);
            let c = body::check_body(&cx, bodies[i].def, &mut Default::default());
            (c.body, c.diags, c.hidden, c.needs)
        }));
        let refused = cx.numbers.values.refused();
        *s = cx.known;
        let differs = |s: &State, d: DefId, hidden: Option<Ty>, needs: &Vec<Ty>| hidden != s.p.opaque.get(&d).and_then(|o| o.hidden) || s.p.defs[d].kind == DefKind::Test && **needs != *s.p.fns[&d].needs;
        if refused || bodies.iter().zip(&checked).any(|(r, c)| differs(s, r.def, c.2, &c.3)) {
            signatures.into_iter().for_each(|(d, sig)| _ = s.p.fns.insert(d, sig));
            again(s);
            return None;
        }
        let mut found = vec![];
        for (r, (body, diags, ..)) in bodies.iter().zip(checked) {
            found.extend(diags.into_iter().map(|x| (r.def, x)));
            s.p.bodies[r.def] = body.map(OwnBody::from);
        }
        let mut changed: Vec<DefId> = bodies.iter().map(|r| r.def).collect();
        changed.sort_unstable();
        made_here::stays_after(&mut s.p, &changed, &[], true).then_some((changed, found))
    }
}

fn headers<'a>(asts: &'a [Sheet], sm: &'a SourceMap, uses: Option<&'a uses::Uses>, known: State) -> (Cx<'a>, Vec<collect::Owned>) {
    let (mut cx, mut diags) = collect::Collector::new(asts, sm, uses, known).run();
    cx.place_members();
    cx.build_headers(&mut diags, false);
    find_main(&mut cx, asts, &mut diags);
    (cx, diags)
}

fn once_per_file(diags: Vec<Diag>, sm: &SourceMap) -> Vec<Diag> {
    let mut first: dream_base::FxHashMap<(u32, String), (usize, u32)> = Default::default();
    let mut places = dream_base::FxHashSet::default();
    let mut out: Vec<Diag> = vec![];
    for d in diags {
        if d.code == "E0110" {
            let file = sm.file_of(d.span.lo).map_or(u32::MAX, |f| f.0);
            let is_new = places.insert((sm.called(d.span).lo, d.msg.clone()));
            match first.entry((file, d.msg.clone())) {
                std::collections::hash_map::Entry::Occupied(mut e) => {
                    e.get_mut().1 += is_new as u32;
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

fn find_main(cx: &mut Cx, asts: &[Sheet], diags: &mut Vec<collect::Owned>) {
    let module = |a: &Ast| if a.file.0.is_none() { "main".to_string() } else { cx.sm.file(a.file.0).module.clone() };
    let is_main = |file: usize, i: &dream_ast::ItemId| matches!(asts[file].items[*i].kind, dream_ast::ItemKind::Fn(_)) && asts[file].items[*i].name.sym == sym::MAIN;
    let main_in = |cx: &Cx, file: usize| asts[file].root.iter().find(|i| is_main(file, i)).and_then(|i| cx.item_defs[file].get(i)).copied();
    if cx.sm.packages.merged {
        let roots: Vec<usize> = (cx.old.asts..asts.len()).filter(|i| cx.sm.packages.is_root_of_program(&module(&asts[*i]))).collect();
        for d in roots.into_iter().filter_map(|i| main_in(cx, i)).collect::<Vec<_>>() {
            cx.p.mains.push(d);
            judge_main(cx, d, diags);
        }
        return;
    }
    let user = asts[cx.old.asts..].iter().position(|a| {
        let m = module(a);
        m != "std" && !m.starts_with("std.")
    });
    let Some(user) = user.map(|i| cx.old.asts + i) else { return };
    let Some(d) = main_in(cx, user) else { return };
    cx.p.main = Some(d);
    judge_main(cx, d, diags);
}

fn main_again(cx: &Cx, a: &Ast) -> Option<DefId> {
    let module = cx.modules[&dream_base::Symbol::intern(&if a.file.0.is_none() { "main".to_string() } else { cx.sm.file(a.file.0).module.clone() })];
    let named = cx.scopes[cx.module_scope[&module]].names.get(&sym::MAIN).map(|n| n.val).filter(|d| d.is_some());
    let is_function = |d: &DefId| cx.p.defs[*d].kind == DefKind::Fn && cx.p.defs[*d].parent == module;
    let is_in_root = |d: &DefId| cx.ast(*d).file == a.file;
    let another = || cx.p.defs.iter_enumerated().filter(|(_, x)| x.name == sym::MAIN).map(|(d, _)| d).filter(|d| is_function(d) && is_in_root(d)).min_by_key(|d| cx.p.defs[*d].span.lo);
    named.filter(is_function).and_then(|d| if is_in_root(&d) { Some(d) } else { another() })
}

fn find_main_again(cx: &mut Cx, asts: &[Sheet], first_file: usize, before: (Option<DefId>, Vec<DefId>), diags: &mut Vec<collect::Owned>) {
    if cx.sm.packages.merged {
        let is_root = |a: &&Sheet| a.file.0.is_some() && cx.sm.files.get(a.file.0.0 as usize).is_some_and(|f| cx.sm.packages.is_root_of_program(&f.module));
        let mut seen = dream_base::FxHashSet::default();
        let mut roots: Vec<&Sheet> = asts[first_file..].iter().filter(is_root).filter(|a| seen.insert(a.file.0)).collect();
        roots.sort_by_key(|a| a.file.0);
        cx.p.mains = roots.into_iter().filter_map(|a| main_again(cx, a)).collect();
        for d in cx.p.mains.clone().into_iter().filter(|d| !before.1.contains(d)) {
            judge_main(cx, d, diags);
        }
        return;
    }
    let Some(a) = asts.get(first_file) else { return };
    let Some(d) = main_again(cx, a) else { return };
    cx.p.main = Some(d);
    if before.0 != Some(d) {
        judge_main(cx, d, diags);
    }
}

fn judge_main(cx: &mut Cx, main: DefId, owned: &mut Vec<collect::Owned>) {
    let d = main;
    let diags = &mut vec![];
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
        let a = cx.ast(main);
        let item = cx.item(main);
        let written = match item.kind {
            dream_ast::ItemKind::Fn(f) if f.generics.params.is_empty() => &a.params[f.params],
            _ => &[],
        };
        diags.push(match written {
            [one] if one.ty.is_some() => d.replace(one.name.span.to(a.tys[one.ty].span), "args: [str]"),
            _ => d,
        });
    } else if sig.ret != Ty::UNIT && sig.ret != Ty::NEVER && sig.ret != Ty::ERROR {
        diags.push(Diag::error("E0260", span, "`main` cannot return a value").note("`fail` with an error to exit with status 1, or call `Proc.exit(code)`"));
    }
    for n in &sig.needs {
        let TyKind::Service(s, _) = n.kind() else { continue };
        if let Some(why) = cx.p.why_missing(s, cx.lacks, cx.system) {
            let name = cx.p.defs[s].name;
            diags.push(Diag::error("E0261", span, format!("`main` cannot need `{name}`: {why}")).note(format!("`provide` a handler for `{name}` inside `main`, or build for another target")));
        } else if cx.p.services[&s].root_handler.is_none() {
            diags.push(Diag::error("E0261", span, format!("`main` cannot need `{}`: the system does not provide it", cx.p.ty_str(*n))).note("`provide` a handler for it inside `main`"));
        }
    }
    owned.extend(diags.drain(..).map(|d| (main, d)));
}

fn field_defaults(cx: &Cx, d: DefId) -> impl Iterator<Item = DefId> {
    cx.p.adts[&d].variants.iter().flat_map(|v| &v.fields).filter_map(|f| f.default)
}

fn shared_memory(cx: &Cx) -> impl Iterator<Item = DefId> {
    let arena = ["SharedArena", "SharedHeap"].into_iter().filter_map(|n| cx.p.lang.get(n));
    let methods = arena.clone().flat_map(|d| cx.p.impls_of_service.values().flatten().map(|i| &cx.p.impls[i]).filter(move |i| i.ty == Ty::adt(d, &[]))).flat_map(|i| i.methods.values().copied());
    arena.flat_map(|d| field_defaults(cx, d)).chain(methods)
}

fn start_handlers(cx: &Cx, mut wanted: Vec<Ty>, seen: &mut BitSet, work: &mut Vec<DefId>) {
    let mut roots: Vec<DefId> = vec![];
    while let Some(s) = wanted.pop() {
        let TyKind::Service(s, _) = s.kind() else { continue };
        let Some(r) = cx.p.services[&s].root_handler.filter(|r| !roots.contains(r)) else { continue };
        roots.push(r);
        let handler = &cx.p.impls[&r];
        if let TyKind::Adt(d, _) = handler.ty.kind() {
            work.extend(field_defaults(cx, d).filter(|f| seen.insert(f.0 as usize)));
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
            let d = cx.p.defs.push(Def { kind: DefKind::Const, name: sym::LEN, parent, span, is_pub: false, internal: false, sealed: false, trusted: false, small: false, raw: false, shared: false, exclusive: false, hash: Default::default() });
            cx.p.consts.insert(d, n.ty);
            let (body, found) = uses::read_by(uses::Reader::Body(d), || body::check_number(cx, d, src, n.ty));
            diags.extend(found.into_iter().map(|x| (d, x)));
            cx.p.bodies.raw.resize_with(d.0 as usize, || None);
            cx.p.bodies.push(body.map(OwnBody::from));
            cx.p.lengths.push((d, n.value));
        }
    }
}

fn check_bodies(cx: &mut Cx, asts: &[Sheet], opts: Options, diags: &mut Vec<(DefId, Diag)>) {
    let n = cx.p.defs.len();
    let mut seen = BitSet::new(n);
    seen.fill_below(cx.old.defs);
    let mut work: Vec<DefId> = vec![];
    let std = cx.std_root();
    let first_tested = cx.old.asts.max(opts.first_tested);
    let whole = first_tested..first_tested + if opts.all_of_tested { opts.tested_files } else { 0 };
    for d in cx.new_defs() {
        let has_code = matches!(cx.p.defs[d].kind, DefKind::Fn | DefKind::Const | DefKind::Law | DefKind::Test);
        if has_code && (opts.check_all || cx.package_of(d) != std || whole.contains(&(cx.src[d].ast as usize))) && seen.insert(d.0 as usize) {
            work.push(d);
        }
    }
    for (ast, defs) in asts.iter().zip(&cx.item_defs).skip(first_tested).take(opts.tested_files) {
        let tests = ast.root.iter().filter(|i| matches!(ast.items[**i].kind, dream_ast::ItemKind::Test { .. }));
        work.extend(tests.map(|i| defs[i]).filter(|d| seen.insert(d.0 as usize)));
    }
    if !opts.check_all {
        let mut wanted = cx.p.main.iter().chain(&cx.p.mains).flat_map(|m| cx.p.fns[m].needs.to_vec()).collect::<Vec<_>>();
        wanted.extend(cx.p.lang.get("Alloc").map(|a| Ty::new(TyKind::Service(a, &[]))));
        start_handlers(cx, wanted, &mut seen, &mut work);
        if cx.p.main.iter().chain(&cx.p.mains).any(|m| !cx.p.fns[m].shared.is_empty()) {
            work.extend(shared_memory(cx).filter(|f| seen.insert(f.0 as usize)));
        }
        let heap = cx.p.lang.get("Heap");
        work.extend(heap.into_iter().flat_map(|d| field_defaults(cx, d)).filter(|f| seen.insert(f.0 as usize)));
        let releases = ["Release", "ReleaseAtEnd"].into_iter().filter_map(|name| cx.p.impls_of_trait.get(&cx.p.lang.get(name)?));
        for i in releases.flatten() {
            work.extend(cx.p.impls[i].methods.values().filter(|m| seen.insert(m.0 as usize)));
        }
        work.extend(cx.p.adts.iter_from(cx.old.adts).filter_map(|a| a.1.invariant).filter(|d| seen.insert(d.0 as usize)));
        let mut lang: Vec<DefId> = cx.p.lang.items.values().copied().filter(|d| cx.p.defs[*d].kind == DefKind::Fn && seen.insert(d.0 as usize)).collect();
        lang.extend(cx.p.gives_back.values().copied().filter(|d| seen.insert(d.0 as usize)));
        lang.sort();
        work.extend(lang);
        let called: Vec<Ty> = cx.p.of_c().filter(|(_, s)| matches!(s.c, Some(CFn::Called { .. }))).flat_map(|(_, s)| s.needs.iter().copied()).collect();
        work.extend(cx.p.of_c().filter(|(_, s)| matches!(s.c, Some(CFn::Called { .. }))).map(|(d, _)| d).filter(|d| seen.insert(d.0 as usize)));
        start_handlers(cx, called, &mut seen, &mut work);
        let starts_with_a_heap = cx.p.main.is_some() || !cx.p.mains.is_empty() || cx.p.of_c().any(|(_, s)| cx.p.owner_of_the_call(s).is_some());
        let named_by_nobody = [cx.p.lang.get("Lent"), cx.p.lang.get("HeapElsewhere"), heap.filter(|_| starts_with_a_heap)];
        let allocs = cx.p.lang.get("Alloc").and_then(|a| cx.p.impls_of_service.get(&a)).into_iter().flatten().map(|i| &cx.p.impls[i]);
        let allocs = allocs.filter(|i| i.ty.as_adt().is_some_and(|a| named_by_nobody.contains(&Some(a.0))));
        work.extend(allocs.flat_map(|i| i.methods.values()).filter(|m| seen.insert(m.0 as usize)));
        work.extend(cx.new_defs().filter(|d| (cx.p.export(*d).is_some() || cx.p.is_called_by_the_system(*d)) && seen.insert(d.0 as usize)));
        let stated = cx.p.fns.iter_from(cx.old.fns).filter(|(_, s)| s.intrinsic.is_some() && s.has_contracts).map(|(d, _)| *d);
        work.extend(stated.filter(|d| seen.insert(d.0 as usize)));
        let promised = |i: &dream_thir::Impl| match i.of {
            ImplOf::Inherent => None,
            ImplOf::Trait(t) => cx.p.traits.get(&t.def).map(|t| &t.methods),
            ImplOf::Service(s, _) => cx.p.services.get(&s).map(|s| &s.methods),
        };
        let given = |(d, i): (&DefId, &dream_thir::Impl)| -> Vec<DefId> {
            let stated = |m: &&(Symbol, DefId)| cx.p.fns[&m.1].has_contracts && i.methods.contains_key(&m.0);
            let all: Vec<DefId> = promised(i).into_iter().flatten().filter(stated).map(|m| m.1).collect();
            if all.is_empty() || cx.package_of(*d) == std { vec![] } else { all }
        };
        let kept: Vec<DefId> = cx.p.impls.iter_from(cx.old.impls).flat_map(given).filter(|d| seen.insert(d.0 as usize)).collect();
        work.extend(kept);
    }
    let mut bodies = std::mem::take(&mut cx.p.bodies);
    bodies.raw.resize_with(n, || None);
    let mut dispatched: Vec<(DefId, DefId)> = vec![];
    let mut called = BitSet::new(n);
    called.fill_below(cx.old.defs);
    let mut checked = 0;
    while !work.is_empty() {
        work.sort();
        let this = &*cx;
        let all = Work { before: checked, ..Work::of(checked + work.len(), "functions") };
        checked = all.total;
        let chunk = 8;
        let results = counted(all, &|d| this.p.path(DefId(d)), |count| dream_base::par::par_map(work.len().div_ceil(chunk), 1, |i| {
            let mut scratch = body::Scratch::default();
            let mut all = Several::default();
            for d in &work[i * chunk..work.len().min((i + 1) * chunk)] {
                let _busy = count.at(d.0);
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
        }));
        work.clear();
        let mut reveal = vec![];
        let mut needed = vec![];
        for all in results {
            diags.extend(all.diags);
            needed.extend(all.needed);
            reveal.extend(all.hidden);
            for (d, body) in all.bodies {
                bodies[d] = body.map(OwnBody::from);
            }
            for r in all.refs {
                let parent = cx.p.defs[r].parent;
                if parent.is_some() && matches!(cx.p.defs[parent].kind, DefKind::Trait) && called.insert(r.0 as usize) {
                    dispatched.push((parent, r));
                }
                if seen.insert(r.0 as usize) && (cx.p.fns.contains_key(&r) || cx.p.consts.contains_key(&r)) {
                    work.push(r);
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
            cx.p.fns.get_mut(&d).unwrap().needs = needs.into();
        }
        for (d, h) in reveal {
            if let Some(o) = cx.p.opaque.get_mut(&d) {
                o.hidden = Some(h);
            }
        }
    }
    cx.p.bodies = bodies;
    for (d, through) in recursion::iterators_in_circles(&cx.p) {
        let through = if through == d { String::new() } else { format!(" through `{}`", cx.name(through)) };
        diags.push((d, Diag::error("E0901", cx.p.defs[d].span, format!("the iterator of `{}` would contain itself{through}", cx.name(d))).note("`yield` the values in a loop, or collect those of the inner call into a `Vec`")));
    }
}

fn hash_defs(cx: &mut Cx) {
    let this = &*cx;
    let hashes = dream_base::par::par_map(cx.p.defs.len(), 256, |i| {
        let d = DefId(i as u32);
        let mut h = dream_base::StableHasher::default();
        h.str(&this.p.path(d));
        if let Ok(length) = this.p.lengths.binary_search_by_key(&d, |l| l.0) {
            h.u64(this.p.lengths[length].1 as u64);
        } else if this.p.defs[d].kind != DefKind::Module && this.src[d].item.is_some() {
            let a = this.ast(d);
            for t in &a.tokens[this.item(d).tokens.range()] {
                h.u64(t.kind as u64);
                if !t.kind.is_open() {
                    h.u64(t.sym().stable_hash());
                }
            }
        }
        h.u64(this.trusts(d) as u64 | (this.p.made_here.types.contains(&d) as u64) << 1);
        h.finish()
    });
    for (d, h) in cx.p.defs.iter_mut().zip(hashes) {
        d.hash = h;
    }
}
