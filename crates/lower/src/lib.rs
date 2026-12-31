mod abi;
mod again;
mod asm;
mod begun;
mod behind;
mod boxed;
mod c;
pub mod codes;
mod call;
mod card;
mod choose;
mod claims;
mod compare;
mod consts;
mod crossing;
mod cx;
mod dispose;
mod entry;
mod expr;
mod finish;
mod finished;
mod forbidden;
mod freebsd;
mod grows;
mod fx;
mod homes;
mod intrin;
mod jump;
mod iter;
mod kept;
mod lanes;
mod laws;
mod lean;
mod layout;
mod leaks;
mod lent;
mod raw;
mod hands;
mod machine;
mod made;
mod names;
mod notes;
mod parts;
mod pat;
mod points;
mod ready;
mod refill;
mod rest;
mod scan;
mod shape;
mod show;
mod ssa;
mod stops;
mod text;
mod told;
mod turns;
mod until;
mod values;
mod watch;

pub use c::conv_of;
pub use consts::constants_of_std;
pub use cx::{Opts, Returning, Told};
use cx::{Cx, InstKey, OwnHeap, Part, StackNeeds};
pub use watch::{COVER_TABLE, ORDER_TABLE};
pub use homes::{Home, Inside, Mark, Presence, Record, scopes};
pub use kept::{Checked, Kept, Test};
pub use lean::needs_no_laws;
pub use ready::prepared;
pub use points::{Event, Point, Points};
pub use show::{Made, Memory, Recorded};
pub use values::{Known as KnownValue, Values};
use kept::{Known, Numbering};
use dream_base::progress::{Work, counted};
use dream_base::{BitSet, Diag, FxHashMap, IndexVec, SourceMap};
use dream_ir::*;
use dream_obj::{Form, OwnPlace, SELECTOR_PREFIX, THREAD_SIZES, THREAD_START, Target};
use dream_thir::{Bodies, CFn, DefId, ExprKind, FnFlavor, FnSig, ImplOf, Program};
use dream_borrow::Answers;
use entry::Compiled;
use std::sync::atomic::Ordering::Relaxed;

pub fn lower(p: &Program, sources: &SourceMap, opts: Opts) -> (Module, Vec<Diag>) {
    lower_with(p, p, sources, opts)
}

pub fn lower_with(p: &Program, bodies: &dyn Bodies, sources: &SourceMap, opts: Opts) -> (Module, Vec<Diag>) {
    let (module, _, diags) = lower_and_keep(p, bodies, Answers::default(), sources, opts);
    (module, diags)
}

pub fn lower_and_keep(p: &Program, bodies: &dyn Bodies, noticed: Answers, sources: &SourceMap, opts: Opts) -> (Module, Option<Kept>, Vec<Diag>) {
    let lean = lean::Lean::new(p, bodies, &opts);
    let mut cx = Cx::new(p, &lean, sources, with_own_heap(p, opts)).knowing(noticed);
    (cx.omits.is_on, cx.omits.parks) = (true, true);
    let (part, def) = match p.main {
        _ if opts.tests => (Part::TestEntry, DefId::NONE),
        _ if opts.target.form == Form::Library => {
            if let Some(d) = wrong_exports(&cx, p) {
                return (Module::default(), None, vec![d]);
            }
            (Part::Exports, DefId::NONE)
        }
        Some(main) => {
            if let Some(d) = called_by_nobody(p) {
                return (Module::default(), None, vec![d]);
            }
            (Part::Entry, main)
        }
        None if opts.target.is_wasm() && cx.exports().next().is_some() => (Part::Exports, DefId::NONE),
        None => return (Module::default(), None, vec![Diag::error("E0904", dream_base::Span::NONE, "the program has no `main` function")]),
    };
    if opts.target.is_wasm()
        && let Some(d) = two_of_one_name(&cx, p)
    {
        return (Module::default(), None, vec![d]);
    }
    let (root, mut bodies) = run_from(&mut cx, InstKey { def, part, args: &[] });
    let warnings = warnings_of(&mut bodies);
    forbidden::check(&cx, &bodies, sources);
    check_lengths(&cx, p, sources);
    let errors = std::mem::take(&mut *cx.diags.lock().unwrap());
    if !errors.is_empty() {
        return (Module::default(), None, grows::told(in_order(errors.into_iter().chain(warnings.into_iter().map(|w| w.1)).collect())));
    }
    let Assembled { mut module, numbering, .. } = assemble(&cx, bodies, root);
    let warnings: Warnings = warnings.into_iter().map(|(f, d)| (numbering.func[f.0 as usize], d)).filter(|w| w.0.is_some()).collect();
    let told = grows::told(in_order(warnings.iter().map(|w| w.1.clone()).collect()));
    if cx.opts.target.is_bare() {
        module.image = consts::image_shape(&cx);
    }
    let kept = (!cx.opts.target.os.is_ios() && !cx.opts.target.is_bare()).then(|| Kept::new(cx, numbering, warnings));
    (module, kept, told)
}

pub fn scalar_size(t: dream_thir::Ty) -> u64 {
    use dream_thir::{FloatTy, TyKind};
    match t.kind() {
        TyKind::Int(i) => i.bits() as u64 / 8,
        TyKind::Float(FloatTy::F32) => 4,
        TyKind::Float(FloatTy::F64) => 8,
        _ => 1,
    }
}

pub fn numbers(p: &Program, sources: &SourceMap, target: Target, of: &[DefId]) -> Vec<Option<i64>> {
    let opts = Opts { target, without_program: is_without_program(p), ..Opts::default() };
    let lean = lean::Lean::new(p, p, &opts);
    let cx = Cx::new(p, &lean, sources, opts);
    let value = |d: &DefId| {
        let bytes = consts::bytes_of(&cx, (*d, &[], consts::WHOLE), p.consts[d]).ok()?;
        let mut all = [if bytes.last()? >> 7 != 0 { 0xff } else { 0 }; 8];
        all[..bytes.len()].copy_from_slice(&bytes);
        Some(i64::from_le_bytes(all))
    };
    of.iter().map(value).collect()
}

fn two_of_one_name(cx: &Cx, p: &Program) -> Option<Diag> {
    let mut seen: FxHashMap<dream_base::Symbol, DefId> = FxHashMap::default();
    for (d, name) in cx.exports().chain(cx.places()) {
        let name = dream_base::Symbol::intern(name.as_str().trim_end_matches(dream_obj::MAY_BE_MISSING));
        if cx.opts.asks_ready == Some(name) {
            let of_its_own = Diag::error("E0722", p.defs[d].span, format!("every library has a function of its own named after it, and here that is `{name}`; `@symbol(\"..\")` gives yours another name"));
            return Some(of_its_own.note("a program asks it whether the thread it runs on can call the library: `dream guide library`"));
        }
        if let Some(old) = seen.insert(name, d) {
            let what = if p.shown_place(d).is_some() || p.shown_place(old).is_some() { "names" } else { "functions" };
            return Some(Diag::error("E0722", p.defs[d].span, format!("two {what} leave the library as `{name}`; `@symbol(\"..\")` gives one of them another name")).label(p.defs[old].span, "the other one"));
        }
    }
    None
}

fn called_by_nobody(p: &Program) -> Option<Diag> {
    let mut all: Vec<DefId> = p.of_c().map(|f| f.0).filter(|d| p.is_called_by_the_system(*d) && !p.is_std(*d)).collect();
    all.sort();
    let d = *all.first()?;
    Some(Diag::error("E0909", p.defs[d].span, format!("`{}` would run when a library is loaded or unloaded, and this is a program", p.defs[d].name)).note("a program begins in `main`: call it there; constants are computed while compiling"))
}

fn wrong_exports(cx: &Cx, p: &Program) -> Option<Diag> {
    let nothing = || Diag::error("E0904", dream_base::Span::NONE, "the library has no function that others can call").note("a function leaves a library when it is declared with `pub foreign fn`");
    two_of_one_name(cx, p).or_else(|| cx.exports().next().is_none().then(nothing))
}

pub(crate) type Warnings = Vec<(FuncId, Diag)>;

pub(crate) fn warnings_of(bodies: &mut Lowered) -> Warnings {
    bodies.iter_mut().flat_map(|(f, c)| std::mem::take(&mut c.warnings).into_iter().map(|d| (*f, d))).collect()
}

pub(crate) fn in_order(mut diags: Vec<Diag>) -> Vec<Diag> {
    diags.sort_by(|a, b| (a.span, a.code, &a.msg).cmp(&(b.span, b.code, &b.msg)));
    diags.dedup_by(|a, b| a.span == b.span && a.code == b.code && a.msg == b.msg);
    diags
}

pub fn check(p: &Program, sources: &SourceMap, target: Target) -> Vec<Diag> {
    check_and_keep(p, Answers::default(), sources, target, Told::Nothing, false).diags
}

pub struct Looked {
    pub diags: Vec<Diag>,
    pub kept: Option<Checked>,
    pub leaves_some: bool,
}

pub fn check_and_keep(p: &Program, noticed: Answers, sources: &SourceMap, target: Target, tells_leaks: Told, builds_each: bool) -> Looked {
    let looked = look(p, noticed, sources, target, tells_leaks, builds_each, true);
    if dream_base::crash::checks_itself() && looked.kept.as_ref().is_some_and(Checked::only_looked) {
        let shown = |diags: Vec<Diag>| -> Vec<String> { diags.into_iter().map(|d| d.settled(sources)).filter(|d| d.is_shown(&sources.as_written())).map(|d| d.msg).collect() };
        let (told, exact) = (shown(looked.diags.clone()), shown(look(p, Answers::default(), sources, target, tells_leaks, builds_each, false).diags));
        assert!(told.is_empty() && exact.is_empty(), "a first look says {told:?} and a close one {exact:?}");
    }
    looked
}

fn look(p: &Program, noticed: Answers, sources: &SourceMap, target: Target, tells_leaks: Told, builds_each: bool, is_quick: bool) -> Looked {
    let opts = with_own_heap(p, Opts { target, tells_leaks, tests: tells_leaks == Told::WhatMayStay, without_program: is_without_program(p), ..Opts::default() });
    let constants = constants_of(p, sources, p.defs.ids().skip(p.library.defs), &[]);
    let (left, constants): (Vec<_>, Vec<_>) = constants.into_iter().partition(|c| builds_each && is_of_program(p, sources, c.0));
    let lean = lean::Lean::new(p, p, &opts);
    let mut cx = Cx::new(p, &lean, sources, opts).knowing(noticed);
    cx.opts.only_uses = !forbidden::reads_code(&cx);
    cx.opts.splices_small = !is_quick || !cx.opts.only_uses;
    cx.omits = cx::Omits::of_a_check(Default::default());
    cx.guess_the_heap();
    let (by_constants, roots, mut bodies) = loop {
        check_constants(&cx, &constants, true);
        if cx.diags.lock().unwrap().iter().any(|d| d.code == consts::DEPENDS_ON_ITSELF) {
            cx.with_no_tables();
            check_constants(&cx, &constants, false);
        }
        check_lengths(&cx, p, sources);
        let first = cx.inst_count();
        let roots = check_instances(&cx, p, sources, p.fns.iter_from(p.library.fns).map(|f| *f.0));
        let mut seen = 0;
        let mut bodies = cx.run_beside_the_proof(|cx| run_apart(cx, &mut seen));
        let known = cx.inst_count();
        if !left.is_empty() {
            let told = std::mem::take(&mut *cx.diags.lock().unwrap());
            check_constants(&cx, &left, true);
            bodies.extend(run_apart(&mut cx, &mut seen));
            let of_left = std::mem::replace(&mut *cx.diags.lock().unwrap(), told);
            cx.leaves_some.fetch_or(!of_left.is_empty(), std::sync::atomic::Ordering::Relaxed);
        }
        if !cx.begins_again(&bodies) && !cx.says_it_exactly(&bodies, opts.heap) {
            cx.lay_out_again();
            break ((0..first).chain(known..cx.inst_count()), roots, bodies);
        }
    };
    let (errors, mut warnings): (Warnings, Warnings) = warnings_of(&mut bodies).into_iter().partition(|w| w.1.is_error());
    let (of_assembly, of_target): (Warnings, Warnings) = errors.into_iter().partition(|w| w.1.code == asm::REFUSED);
    if !warnings.is_empty() {
        let mut reached = reached_from(&cx, roots.iter().copied(), &bodies);
        by_constants.clone().for_each(|f| _ = reached.insert(f));
        warnings.retain(|w| reached.contains(w.0.0 as usize));
    }
    forbidden::check(&cx, &bodies, sources);
    if !of_target.is_empty() {
        let reached = reached_from_programs(&cx, p, sources, &bodies, builds_each);
        let mut diags = cx.diags.lock().unwrap();
        let is_told = !builds_each || !diags.is_empty();
        let (told, others): (Warnings, Warnings) = of_target.into_iter().partition(|w| is_told && reached.contains(w.0.0 as usize));
        diags.extend(told.into_iter().map(|w| w.1));
        cx.leaves_some.fetch_or(!others.is_empty(), std::sync::atomic::Ordering::Relaxed);
    }
    let mut is_silent = false;
    if !of_assembly.is_empty() {
        let mut reached = reached_from(&cx, roots.iter().copied().filter(|f| is_open(&cx, p, *f)), &bodies);
        reached.union_with(&reached_from_programs(&cx, p, sources, &bodies, false));
        by_constants.clone().for_each(|f| _ = reached.insert(f));
        let (told, others): (Warnings, Warnings) = of_assembly.into_iter().partition(|w| reached.contains(w.0.0 as usize));
        cx.diags.lock().unwrap().extend(told.into_iter().map(|w| w.1));
        is_silent = !others.is_empty();
    }
    let errors = std::mem::take(&mut *cx.diags.lock().unwrap());
    let has_errors = !errors.is_empty();
    let diags = grows::told(in_order(errors.into_iter().chain(warnings.iter().map(|w| w.1.clone())).collect()));
    let leaves_some = !p.mains.is_empty() && (cx.leaves_some.load(std::sync::atomic::Ordering::Relaxed) || builds_each && has_errors);
    let entries = roots.iter().copied().filter(|f| cx.inst_of(*f).key.part == Part::Entry).collect();
    let kept = (!has_errors && !leaves_some && !is_silent && !target.os.is_ios()).then(|| Checked::new(cx, bodies, Known { entries, roots, of_constants: by_constants.count(), warnings }));
    Looked { diags, kept, leaves_some }
}

pub(crate) fn is_without_program(p: &Program) -> bool {
    p.main.is_none() && p.mains.is_empty()
}

fn is_of_program(p: &Program, sources: &SourceMap, d: DefId) -> bool {
    sources.packages.has_programs() && sources.packages.member_of(&p.path(d)).is_some_and(|m| m.program.is_some())
}

fn is_open(cx: &Cx, p: &Program, f: FuncId) -> bool {
    let InstKey { def, part, .. } = cx.inst_of(f).key;
    if !matches!(part, Part::Fn | Part::Chained) {
        return true;
    }
    let is_of_a_trait = p.impls.get(&p.defs[def].parent).is_some_and(|i| !matches!(i.of, ImplOf::Inherent));
    (p.defs[def].is_pub || is_of_a_trait || p.tests.contains(&def)) && cx.face(def).machine.is_none()
}

fn reached_from_programs(cx: &Cx, p: &Program, sources: &SourceMap, bodies: &Lowered, builds_each: bool) -> BitSet {
    let tests: dream_base::FxHashSet<DefId> = cx.tests().into_iter().filter(|d| is_of_program(p, sources, *d)).collect();
    let is_root = |f: &FuncId| {
        let key = cx.inst_of(*f).key;
        key.part == Part::Entry || !builds_each && tests.contains(&key.def) || key.part == Part::Called && is_of_program(p, sources, key.def)
    };
    reached_from(cx, (0..cx.inst_count() as u32).map(FuncId).filter(is_root), bodies)
}

fn reached_from(cx: &Cx, roots: impl Iterator<Item = FuncId>, bodies: &Lowered) -> BitSet {
    let mut uses: Vec<&[Sym]> = vec![&[]; cx.inst_count()];
    bodies.iter().for_each(|(f, c)| uses[f.0 as usize] = &c.uses);
    kept::all_reached(cx, roots, &BitSet::new(0), |f| uses[f.0 as usize]).expect("nothing is gone")
}

pub(crate) fn check_instances(cx: &Cx, p: &Program, sources: &SourceMap, of: impl Iterator<Item = DefId>) -> Vec<FuncId> {
    let of: Vec<DefId> = of.collect();
    let is_called = |d: &DefId| p.fns.get(d).is_some_and(|s| matches!(s.c, Some(CFn::Called { .. }))) && p.body(*d).is_some() && !is_generic(p, *d) && is_users(p, sources, *d);
    let of_c: Vec<DefId> = of.iter().copied().filter(is_called).collect();
    let mut roots = vec![];
    for main in p.main.iter().chain(&p.mains) {
        roots.push(cx.inst(InstKey { def: *main, part: Part::Entry, args: &[] }).0);
    }
    if p.main.is_none() {
        let alone = |d: DefId, s: &FnSig| s.flavor == FnFlavor::Normal && s.generator.is_none() && s.intrinsic.is_none() && s.needs.is_empty() && !is_generic(p, d) && is_users(p, sources, d) && !p.services.contains_key(&p.defs[d].parent);
        for d in of.into_iter().filter(|d| !is_of_program(p, sources, *d) && p.has_body(*d) && p.fns.get(d).is_some_and(|s| alone(*d, s)) && cx.of_another_processor(*d).is_none()) {
            roots.push(cx.inst(cx.whole(d, &[])).0);
        }
    }
    for d in of_c {
        roots.push(cx.inst(InstKey { def: d, part: Part::Called, args: &[] }).0);
    }
    if cx.has_tests() {
        roots.push(cx.inst(InstKey { def: DefId::NONE, part: Part::TestEntry, args: &[] }).0);
    }
    roots
}

fn is_generic(p: &Program, d: DefId) -> bool {
    p.fns.get(&d).is_some_and(|s| !s.generics.params.is_empty()) || p.impls.get(&p.defs[d].parent).is_some_and(|i| !i.generics.params.is_empty()) || p.traits.contains_key(&p.defs[d].parent)
}
pub(crate) fn is_users(p: &Program, sources: &SourceMap, d: DefId) -> bool {
    let span = p.defs[d].span;
    !span.is_none() && !sources.file_of(span.lo).is_some_and(|f| {
        let module = &sources.file(f).module;
        module.starts_with("std.") || !sources.packages.owns(module)
    })
}

fn check_lengths(cx: &Cx, p: &Program, sources: &SourceMap) {
    for &(d, value) in p.lengths.iter().filter(|(d, _)| p.body(*d).is_some() && is_users(p, sources, *d)) {
        let span = p.defs[d].span;
        match consts::bytes_of(cx, (d, &[], consts::WHOLE), p.consts[&d]) {
            Ok(b) if b[..] == value.to_le_bytes()[..b.len()] => {}
            Ok(_) => cx.error("E0221", span, format!("the compiler took {value} for this constant, but it is another number when it runs; give the numbers in it a type, as in `1u8`")),
            Err(f) => cx.error(f.code, if f.span.is_none() { span } else { f.span }, if f.message.is_empty() { "this constant cannot be computed".to_string() } else { f.message }),
        }
    }
}

type Constant = (DefId, u32, dream_thir::Ty, dream_base::Span);

pub(crate) fn constants_of(p: &Program, sources: &SourceMap, of: impl Iterator<Item = DefId>, again: &[cx::ConstKey]) -> Vec<Constant> {
    let mut keys = vec![];
    let whole = |d: DefId| Some((d, consts::WHOLE, *p.consts.get(&d)?, p.body(d).map(|b| b.exprs[b.value.0].span)?));
    for d in of {
        let Some(body) = p.body(d) else { continue };
        if is_generic(p, d) || !is_users(p, sources, d) {
            continue;
        }
        keys.extend(whole(d));
        keys.extend(body.exprs.iter().filter_map(|x| match x.kind {
            ExprKind::Comptime(v) => Some((d, v.0, x.ty, x.span)),
            _ => None,
        }));
    }
    let comptime = |d: DefId, part: u32| p.body(d)?.exprs.iter().find_map(|x| matches!(x.kind, ExprKind::Comptime(v) if v.0 == part).then_some((d, part, x.ty, x.span)));
    keys.extend(again.iter().filter_map(|(d, _, part)| if *part == consts::WHOLE { whole(*d) } else { comptime(*d, *part) }));
    keys
}

pub(crate) fn place_of_constant(cx: &Cx, (d, args, part): cx::ConstKey) -> Option<dream_base::Span> {
    let body = cx.p.body(d).filter(|_| args.is_empty() && is_users(cx.p, cx.sources, d))?;
    let is_it = |x: &&dream_thir::Expr| matches!(x.kind, ExprKind::Comptime(v) if v.0 == part);
    if part == consts::WHOLE { Some(body.exprs[body.value.0].span) } else { body.exprs.iter().find(is_it).map(|x| x.span) }
}

const CONSTANTS_PER_TASK: usize = 8;

pub(crate) fn check_constants(cx: &Cx, constants: &[Constant], at_once: bool) {
    let check = |i: usize| {
        let (d, part, ty, span) = constants[i];
        if let Err(why) = dream_base::crash::catch(|| consts::global_of(cx, (d, &[], part), ty, span)) {
            cx.error("E0999", span, format!("internal compiler error while evaluating this constant: {why}"));
        }
    };
    if at_once { dream_base::par::par_for(constants.len(), CONSTANTS_PER_TASK, check) } else { (0..constants.len()).for_each(check) }
}

const FUNCTIONS_PER_TASK: usize = 64;
pub(crate) type Lowered = Vec<(FuncId, Box<Compiled>)>;

pub(crate) fn run_queue(cx: &Cx) -> Lowered {
    let mut all = run_pairs(cx);
    all.extend(run_tables(cx));
    all
}
pub(crate) fn run_apart(cx: &mut Cx, seen: &mut usize) -> Lowered {
    let mut all = vec![];
    loop {
        all.extend(run_pairs(cx));
        if !cx.takes_back(seen) {
            all.extend(run_tables(cx));
            if !cx.takes_back(seen) {
                return all;
            }
        }
    }
}
fn run_pairs(cx: &Cx) -> Lowered {
    let mut all = run_all(cx);
    while cx.pair_up() {
        all.extend(run_all(cx));
    }
    all
}
fn run_tables(cx: &Cx) -> Lowered {
    if cx.is_left() {
        return vec![];
    }
    crossing::check_hidden(cx);
    let dispatched = cx.fill_tables();
    if dispatched.is_empty() {
        return vec![];
    }
    dispatched.into_iter().for_each(|f| cx.queue.push(f));
    run_all(cx)
}
pub(crate) fn run_all(cx: &Cx) -> Lowered {
    let done = counted(Work::of(Work::UNKNOWN, "functions"), &|f| cx.name_of(&cx.inst_of(FuncId(f)).key), |count| cx.queue.run_dear(Default::default, |(out, cache): &mut (Lowered, fx::Cache), id| {
        if cx.is_left() {
            return;
        }
        let _busy = count.at(id.0);
        let key = cx.inst_of(id).key;
        match dream_base::crash::catch(|| entry::compile(cx, cache, key)) {
            Ok(c) => {
                if cx.opts.heap == OwnHeap::WhenItGrows && c.warnings.iter().any(grows::is_growth) {
                    cx.outgrown.store(true, Relaxed);
                }
                if cx.opts.heap != OwnHeap::WhenItGrows && cx.may_show_one_of(c.warnings.iter()) {
                    cx.speaks.store(true, Relaxed);
                }
                out.push((id, Box::new(c)))
            }
            Err(why) => {
                let span = cx.p.defs.get(key.def).map_or(dream_base::Span::NONE, |d| d.span);
                cx.error("E0999", span, format!("internal compiler error while lowering `{}`: {why}", cx.name_of(&key)));
            }
        }
    }));
    done.into_iter().flat_map(|(out, _)| out).collect()
}

fn with_own_heap(p: &Program, opts: Opts) -> Opts {
    let allocates = |main: &DefId| p.fns.get(main).is_some_and(|s| s.needs.iter().any(|n| matches!(n.kind(), dream_thir::TyKind::Service(d, _) if p.is_named_in_std(d, "Alloc"))));
    let is_a_program = !opts.tests && opts.target.form != Form::Library && p.main.iter().chain(&p.mains).any(allocates);
    Opts { heap: if is_a_program { OwnHeap::WhenItGrows } else { OwnHeap::Never }, ..opts }
}

fn run_from(cx: &mut Cx, key: InstKey) -> (FuncId, Lowered) {
    cx.guess_the_heap();
    loop {
        let (root, _) = cx.inst(key);
        if cx.opts.target.is_wasm() {
            cx.exports().for_each(|(def, _)| _ = cx.inst(InstKey { def, part: Part::Called, args: &[] }));
        }
        let bodies = cx.run_beside_the_proof(|cx| run_to_the_end(cx, root));
        if !cx.begins_again(&bodies) {
            cx.lay_out_again();
            return (root, bodies);
        }
    }
}

fn run_to_the_end(cx: &mut Cx, root: FuncId) -> Lowered {
    let mut bodies = run_pairs(cx);
    while !*cx.outgrown.get_mut() && !cx.omits.parked.get_mut().unwrap().is_empty() {
        let mut uses: Vec<&[Sym]> = vec![&[]; cx.inst_count()];
        bodies.iter().for_each(|(f, c)| uses[f.0 as usize] = &c.uses);
        let called = cx.reached_from(root, |f| uses[f.0 as usize]).0;
        let companions = &cx.shared.companions;
        let reached: Vec<DefId> = called.iter().map(|f| cx.inst_of(FuncId(f as u32)).key.def).filter(|d| d.is_some() && companions.contains(d.0 as usize)).collect();
        let known = cx.omits.reached.len();
        cx.omits.reached.extend(reached);
        let is_last = cx.omits.reached.len() == known;
        for f in std::mem::take(cx.omits.parked.get_mut().unwrap()) {
            let stays = !is_last && cx.leaves_out(&cx.inst_of(f).key);
            if stays { cx.omits.parked.get_mut().unwrap().push(f) } else { cx.queue.push(f) }
        }
        bodies.extend(run_pairs(cx));
    }
    if !cx.is_left() && !cx.t.behind.get_mut().unwrap().is_empty() {
        let mut uses: Vec<&[Sym]> = vec![&[]; cx.inst_count()];
        bodies.iter().for_each(|(f, c)| uses[f.0 as usize] = &c.uses);
        let (called, taken) = cx.reached_from(root, |f| uses[f.0 as usize]);
        cx.t.behind.get_mut().unwrap().keep(|f| called.contains(f.0 as usize), |g| taken.contains(g.0 as usize));
    }
    bodies.extend(run_tables(cx));
    bodies
}

pub(crate) fn callees(f: &mut Function, mut each: impl FnMut(&mut Callee)) {
    for i in f.insts.iter_mut() {
        if let Inst::Call(c, _) = &mut i.op {
            each(c);
        }
    }
    for b in f.blocks.iter_mut() {
        if let Term::Invoke { callee: c, .. } | Term::TailCall(c, _) = &mut b.term {
            each(c);
        }
    }
}

pub(crate) fn renumber(f: &mut Function, moved: impl Fn(Sym) -> Option<Sym>) -> Option<()> {
    let func = |f: &mut FuncId| match moved(Sym::Func(*f)) {
        Some(Sym::Func(new)) => Some(*f = new),
        _ => None,
    };
    for i in f.insts.iter_mut() {
        match &mut i.op {
            Inst::Call(Callee::Func(f), _) | Inst::FuncAddr(f) => func(f)?,
            Inst::GlobalAddr(g, _) => {
                let Some(Sym::Global(new)) = moved(Sym::Global(*g)) else { return None };
                *g = new;
            }
            _ => {}
        }
    }
    for b in f.blocks.iter_mut() {
        if let Term::Invoke { callee: Callee::Func(f), .. } | Term::TailCall(Callee::Func(f), _) = &mut b.term {
            func(f)?;
        }
    }
    Some(())
}

pub(crate) fn uses_of(f: &Function) -> Vec<Sym> {
    uses_of_these(f, f.blocks.ids(), |_| true)
}
pub(crate) fn uses_of_these(f: &Function, blocks: impl Iterator<Item = dream_ir::Block>, stays: impl Fn(&dream_ir::InstNode) -> bool) -> Vec<Sym> {
    let mut found = vec![];
    for b in blocks.map(|b| &f.blocks[b]) {
        for node in b.insts.iter().map(|i| &f.insts[*i]).filter(|n| stays(n)) {
            match node.op {
                Inst::Call(Callee::Func(f), _) | Inst::FuncAddr(f) => found.push(Sym::Func(f)),
                Inst::GlobalAddr(g, _) => found.push(Sym::Global(g)),
                _ => {}
            }
        }
        if let Term::Invoke { callee: Callee::Func(f), .. } | Term::TailCall(Callee::Func(f), _) = b.term {
            found.push(Sym::Func(f));
        }
    }
    found
}

pub(crate) fn order(root: FuncId, functions: usize, globals: &[Global], needs: &StackNeeds, mut each: impl FnMut(FuncId, &mut Vec<Sym>)) -> (Vec<FuncId>, Vec<GlobalId>) {
    let (mut order, mut kept) = (vec![], vec![]);
    let mut seen = (BitSet::new(functions), BitSet::new(globals.len()));
    let mut work = vec![Sym::Func(root)];
    while let Some(s) = work.pop() {
        let below = work.len();
        match s {
            Sym::Func(f) if seen.0.insert(f.0 as usize) => {
                order.push(f);
                each(f, &mut work);
            }
            Sym::Global(g) if seen.1.insert(g.0 as usize) => {
                kept.push(g);
                work.extend(globals[g.0 as usize].relocs.iter().map(|r| r.1));
                work.extend(needs.function(g).map(Sym::Func));
            }
            _ => {}
        }
        work[below..].reverse();
    }
    (order, kept)
}

pub(crate) fn need_name(function: &str) -> String {
    format!("stack_need.{function}")
}

pub(crate) struct Assembled {
    pub module: Module,
    pub order: Vec<FuncId>,
    pub numbering: Numbering,
}

pub(crate) fn is_entry(cx: &Cx, f: FuncId) -> bool {
    is_an_entry(cx.inst_of(f))
}
pub(crate) fn is_an_entry(of: &cx::Inst) -> bool {
    matches!(of.key.part, Part::Attaches(..))
}
pub(crate) fn say_who_enters(globals: &mut [Global], is_entered: bool) {
    for g in globals.iter_mut().filter(|g| g.name == dream_ir::ENTERED_BY_C) {
        g.data = vec![is_entered as u8];
        g.writable = false;
    }
}

fn has_its_own_name(d: &Global) -> bool {
    d.name == COVER_TABLE || d.name == ORDER_TABLE || dream_ir::TOLD_AT_THE_END.contains(&&*d.name) || d.name.starts_with(SELECTOR_PREFIX) || [THREAD_START, THREAD_SIZES].contains(&&*d.name) || OwnPlace::read(&d.name).is_some()
}

fn declared(cx: &Cx, f: FuncId) -> FuncDecl {
    let inst = cx.inst_of(f);
    let span = cx.placed(cx.p.defs.get(inst.key.def).map_or(dream_base::Span::NONE, |d| d.span));
    FuncDecl { name: cx.name_of(&inst.key), sig: inst.abi.sig.passed_in_halves(dream_ir::Type::MAX_PASSED_BYTES), attrs: dream_ir::FuncAttrs { narrow: cx.opts.target.is_narrow(), ..cx.attrs_of(f, inst) }, span, given: vec![] }
}

pub(crate) fn alone(cx: &Cx, f: FuncId, of: Compiled) -> Option<Module> {
    let Compiled { f: mut body, sigs, .. } = of;
    cx.t.behind.lock().unwrap().codes().settle(f, &mut body);
    let (mut functions, mut globals) = (vec![f], vec![]);
    for s in uses_of(&body) {
        match s {
            Sym::Func(f) if !functions.contains(&f) => functions.push(f),
            Sym::Global(g) if !globals.contains(&g) => globals.push(g),
            _ => {}
        }
    }
    renumber(&mut body, |s| match s {
        Sym::Func(f) => functions.iter().position(|x| *x == f).map(|k| Sym::Func(FuncId(k as u32))),
        Sym::Global(g) => globals.iter().position(|x| *x == g).map(|k| Sym::Global(GlobalId(k as u32))),
    })?;
    let mut m = Module { narrow: cx.opts.target.is_narrow(), entry: Some(FuncId(0)), ..Module::default() };
    sigs.into_iter().for_each(|s| _ = m.sigs.push(s));
    m.decls = IndexVec::from_raw(functions.iter().map(|f| declared(cx, *f)).collect());
    m.bodies = IndexVec::from_raw([Some(body)].into_iter().chain(functions.iter().skip(1).map(|_| None)).collect());
    let list = &cx.t.globals.lock().unwrap().list;
    for (k, g) in globals.iter().enumerate() {
        let d = &list[g.0 as usize];
        m.globals.push(Global { name: if has_its_own_name(d) { d.name.clone() } else { format!("data{k}") }, relocs: vec![], ..d.clone() });
    }
    Some(m)
}

pub(crate) fn assemble(cx: &Cx, bodies: Lowered, root: FuncId) -> Assembled {
    let mut table: Vec<Option<Box<Compiled>>> = (0..cx.inst_count()).map(|_| None).collect();
    for (id, c) in bodies {
        table[id.0 as usize] = Some(c);
    }
    let globals = &cx.t.globals.lock().unwrap().list;
    let needs = cx.t.stack_needs.lock().unwrap().clone();
    let (mut uses, mut starts, mut with_sigs) = (vec![], vec![0], vec![]);
    let (order, kept) = order(root, table.len(), globals, &needs, |f, work| {
        if let Some(c) = &table[f.0 as usize] {
            if !c.sigs.is_empty() {
                with_sigs.push(f);
            }
            uses.extend_from_slice(&c.uses);
            work.extend_from_slice(&c.uses);
        }
        starts.push(uses.len() as u32);
    });
    let mut func: Vec<FuncId> = vec![FuncId::NONE; table.len()];
    let mut global: Vec<GlobalId> = vec![GlobalId::NONE; globals.len()];
    order.iter().enumerate().for_each(|(k, f)| func[f.0 as usize] = FuncId(k as u32));
    kept.iter().enumerate().for_each(|(k, g)| global[g.0 as usize] = GlobalId(k as u32));

    let mut m = Module { narrow: cx.opts.target.is_narrow(), ..Module::default() };
    let mut sigs: FxHashMap<Sig, SigId> = FxHashMap::default();
    let mut sig_ids: FxHashMap<FuncId, Vec<SigId>> = FxHashMap::default();
    for f in with_sigs {
        let ids = table[f.0 as usize].iter().flat_map(|c| &c.sigs).map(|s| *sigs.entry(s.clone()).or_insert_with(|| m.sigs.push(s.clone())));
        sig_ids.insert(f, ids.collect());
    }
    let mut codes = cx.t.behind.lock().unwrap().codes().clone();
    codes.put_into(&kept.iter().map(|g| (*g, &globals[g.0 as usize])).collect::<Vec<_>>());
    let ordered: Vec<(FuncId, Option<Box<Compiled>>)> = order.iter().map(|f| (*f, table[f.0 as usize].take())).collect();
    let (decls, bodies, reads) = dream_base::par::par_unzip(ordered, FUNCTIONS_PER_TASK, |_, (f, c)| {
        let decl = declared(cx, f);
        let Some(c) = c else { return (decl, None, Default::default()) };
        let Compiled { f: mut body, reads, .. } = *c;
        codes.settle(f, &mut body);
        renumber(&mut body, |s| {
            Some(match s {
                Sym::Func(f) => Sym::Func(func[f.0 as usize]),
                Sym::Global(g) => Sym::Global(global[g.0 as usize]),
            })
        });
        if let Some(ids) = sig_ids.get(&f) {
            callees(&mut body, |c| {
                if let Callee::Indirect(_, s) = c {
                    *s = ids[s.0 as usize];
                }
            });
        }
        (decl, Some(body), reads)
    });
    let mut written = FxHashMap::default();
    (m.decls, m.bodies) = (IndexVec::from_raw(decls), IndexVec::from_raw(bodies));
    for (f, number) in entry::repeated(&m.decls) {
        let name = &mut m.decls[f].name;
        written.insert(f, name.len());
        *name += &format!("#{number}");
    }
    for (k, g) in kept.iter().enumerate() {
        let mut d = globals[g.0 as usize].clone();
        for r in &mut d.relocs {
            r.1 = match codes.code_of(r.1) {
                Sym::Func(f) => Sym::Func(func[f.0 as usize]),
                Sym::Global(g) => Sym::Global(global[g.0 as usize]),
            };
        }
        d.name = match needs.function(*g) {
            Some(f) => need_name(&m.decls[func[f.0 as usize]].name),
            None if has_its_own_name(&d) => d.name,
            None => format!("data{k}"),
        };
        m.globals.push(d);
    }
    *cx.t.behind.lock().unwrap().codes_mut() = codes;
    let is_entered = order.iter().any(|f| is_entry(cx, *f));
    say_who_enters(&mut m.globals.raw, is_entered);
    m.entry = Some(func[root.0 as usize]);
    Assembled { module: m, order, numbering: Numbering { func, global, reads, uses, starts, written } }
}
