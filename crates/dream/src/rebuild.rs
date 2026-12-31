use dream_base::located::Located;
use dream_base::Text;
use crate::analysis::Texts;
use crate::asked::Asked;
use crate::backend;
use crate::cli::{Command, Engine, Options};
use crate::damage::Damage;
use crate::foreign::{self, Linked};
use crate::driver::{Built, Project, Proofs, Recorded, Whole, asks_what_it_trusts, keep_ledger, lower_options, must_see_everything, prove_options, verify};
use crate::front::{Judge, Judged};
use crate::modules::{Found, Loaded, Loader, Stamp, fewest, imports, imports_within, of_units, package_of};
use crate::packages::{self, Access};
use crate::proofs::{Trailed, as_they_are};
use crate::outline::{Change, Edited, Outline, Reproduced, made_again};
use crate::state::{Generated, Lowered, Macros, Renewed, State, imports_of, names_in};
use crate::timing::Timings;
use crate::{debugger, diagnostics, generate, tested};
use dream_ast::{Ast, Sheet, FileIdOpt, FnFlavor, ItemId, ItemKind, TyId, TyKind, UseTree};
use dream_base::package::Package;
use dream_base::packages::Packages;
use dream_base::par::par_map;
use dream_base::source::TEXTS;
use dream_base::unread::Unread;
use dream_base::{Diag, FileId, FxHashMap, FxHashSet, List, Move, SourceFile, SourceMap, Span, Symbol};
use dream_expand::Known;
use dream_ir::FuncId;
use dream_link::{Edit, Program};
use dream_prove::trails::Trails;
use dream_obj::Form;
use dream_sema::choices::Choices;
use dream_sema::uses::Uses;
use dream_sema::{Noted, Reshaped, Rewritten, Shape, Unit, Was};
use dream_store::Store;
use dream_thir::DefId;
use dream_thir::reads::Read;
use std::io::Read as _;
use std::mem::{Discriminant, ManuallyDrop};
use std::path::{Path, PathBuf};
use std::sync::Arc;

const GONE: u32 = 1 << 31;
const STAMPS_AT_ONCE: usize = 64;
const WORTH_PROVING_AHEAD: usize = 1000;
const MOST_PROVEN_AHEAD: usize = 4;

fn read_text(path: &Path) -> Option<Text> {
    let mut file = std::fs::File::open(path.located()).ok()?;
    let mut text: Arc<[u8]> = std::iter::repeat_n(0, file.metadata().ok()?.len() as usize).collect();
    file.read_exact(Arc::get_mut(&mut text)?).ok()?;
    std::str::from_utf8(&text).ok()?;
    let at_end = file.read(&mut [0]).ok()? == 0;
    at_end.then(|| unsafe { Text::from(Arc::from_raw(Arc::into_raw(text) as *const str)) })
}

#[derive(Default)]
struct Changed {
    changed: Vec<(usize, Text)>,
    vanished: Vec<usize>,
    others_changed: bool,
    listing: Option<Vec<(String, Found)>>,
    unread: Option<Arc<Unread>>,
}

fn listed_now(project: &Project, texts: &Texts, before: &Packages, own: Package) -> Option<Packages> {
    let root = &project.modules_root;
    let now = match project.merged() {
        Some(m) => packages::merged(m, Access::Look, texts),
        None => packages::open(package_of(root), root, &before.roots, own, Access::Look),
    };
    now.ok()
}

pub fn move_here(project: &Project, texts: &Texts, state: &mut State) -> bool {
    let sources = &mut state.loaded.sources;
    let own = Package::new(package_of(&project.modules_root), std::iter::empty());
    listed_now(project, texts, &sources.packages, own).is_some_and(|now| Arc::get_mut(&mut sources.packages).is_some_and(|p| p.move_to(now)))
}

fn is_named_otherwise(file: &Path) -> bool {
    dream_base::package::Spellings::default().differs_in(file.parent().unwrap_or(Path::new("")), file).is_some()
}

fn changed_files(state: &State, job: &Job, stamps: &mut Vec<Stamp>) -> Option<Changed> {
    let mut out = Changed { others_changed: state.all_roots != crate::state::hash_of_roots(job.files), ..Changed::default() };
    let packages = &state.loaded.sources.packages;
    let (read, of_descriptions) = (packages.read_while_compiling(), packages.stamps_of_descriptions());
    let is_given = |s: &Stamp| {
        let is_below = || state.given.iter().chain(job.texts.keys()).any(|given| given.starts_with(&s.path));
        state.given.contains(&s.path) || job.texts.contains_key(&s.path) || s.state.is_none() && is_below()
    };
    let has_changed = |s: &Stamp| if state.is_from_elsewhere { !s.is_current() } else { state.may_have_changed(s) };
    if read.iter().any(|s| is_given(s) || has_changed(s) && !packages.reads_the_same(&s.path)) || of_descriptions.iter().any(is_given) {
        return None;
    }
    if of_descriptions.iter().any(|s| state.may_have_changed(s)) {
        packages.take_stamps_of(listed_now(job.project, job.texts, packages, Package::default()).filter(|now| now.lists_the_same(packages))?);
    }
    if state.is_partly_read {
        return changed_views(state, job, stamps);
    }
    let all = &state.loaded.stamps;
    let may_have_changed = par_map(all.len(), STAMPS_AT_ONCE, |i| state.may_have_changed(&all[i]) || is_given(&all[i]));
    let files_at = |path: &Path| -> Vec<usize> {
        let all = state.loaded.sources.files.iter().enumerate().skip(state.first_file);
        let found: Vec<usize> = all.clone().filter(|(_, f)| f.path.as_os_str() == path.as_os_str()).map(|(i, _)| i).collect();
        if found.is_empty() { all.filter(|(_, f)| f.path == *path).map(|(i, _)| i).collect() } else { found }
    };
    let (mut seen, mut gone) = (FxHashSet::default(), FxHashSet::default());
    for (s, may_have_changed) in all.iter().zip(may_have_changed) {
        if !may_have_changed {
            stamps.push(s.clone());
            continue;
        }
        let now = s.again();
        let given = job.texts.get(&s.path);
        let files = files_at(&s.path);
        let (is_same, is_there) = (now == *s && given.is_some() == state.given.contains(&s.path), now.state.is_some() || given.is_some());
        stamps.push(now);
        if files.is_empty() {
            out.others_changed |= !is_same;
        } else if !is_there || !is_same && given.is_none() && !job.files.iter().any(|f| f.0 == s.path) && is_named_otherwise(&s.path) {
            out.vanished.extend(files.iter().filter(|f| gone.insert(**f)));
        } else if files.iter().all(|f| seen.insert(*f)) {
            let text = given.cloned().map_or_else(|| read_text(&s.path), Some)?;
            out.changed.extend(files.iter().map(|f| (*f, text.clone())));
        }
    }
    out.changed.retain(|(i, text)| state.loaded.sources.files[*i].text != *text);
    out.changed.sort_by_key(|c| c.0);
    Some(out)
}

fn changed_views(state: &State, job: &Job, stamps: &mut Vec<Stamp>) -> Option<Changed> {
    let mut out = Changed { others_changed: state.all_roots != crate::state::hash_of_roots(job.files), ..Changed::default() };
    let all = &state.loaded.stamps;
    let may_have_changed = par_map(all.len(), STAMPS_AT_ONCE, |i| state.may_have_changed(&all[i])).contains(&true);
    if !may_have_changed && !out.others_changed && state.hints.is_none() {
        let files = &state.read_in_part;
        let texts = par_map(files.len(), 1, |i| read_text(&files[i]));
        let written = files.iter().cloned().zip(texts).filter_map(|(path, text)| Some((path, text?))).collect();
        out.unread = Some(Arc::new(Unread::of_a_part(written, state.not_checked)));
        *stamps = all.clone();
        return Some(out);
    }
    let root = job.files.iter().map(|(path, module)| Some((module.clone(), Found { text: read_text(path)?, path: path.clone() }))).collect::<Option<_>>()?;
    let loader = Loader::new(&job.project.modules_root, None, Loaded::default()).with_opened(state.loaded.sources.packages.clone());
    let (listing, loaded) = loader.reached_again(root)?;
    *stamps = fewest(loaded.stamps);
    stamps.extend(crate::driver::given_stamps(job.files));
    let has_errors_outside_of_bodies = state.found.expanded.iter().chain(state.found.headers.iter().map(|d| &d.1)).any(Diag::is_error);
    if has_errors_outside_of_bodies && state.hints.is_some_and(|before| loaded.sources.unread.hints.as_ref().is_none_or(|h| h.fingerprint() != before)) {
        return None;
    }
    let files = &state.loaded.sources.files[state.first_file..];
    let places: FxHashMap<&Path, usize> = listing.iter().enumerate().map(|(i, l)| (&*l.1.path, i)).collect();
    for (i, f) in (state.first_file..).zip(files) {
        match places.get(&*f.path) {
            None => out.vanished.push(i),
            Some(at) if listing[*at].1.text != f.text => out.changed.push((i, listing[*at].1.text.clone())),
            Some(_) => {}
        }
    }
    out.others_changed = !listing.iter().map(|l| &*l.1.path).eq(files.iter().map(|f| &*f.path));
    out.unread = Some(loaded.sources.unread);
    out.listing = Some(listing);
    Some(out)
}

#[derive(Default)]
struct Taken {
    sources: SourceMap,
    asts: Vec<Sheet>,
    bodies: Vec<Rewritten>,
    shape: Shape,
    edits: Vec<Edit>,
    parsed: Vec<Diag>,
    regions: Vec<Span>,
    next: u32,
    numbers: Option<Vec<u32>>,
    reproduced: Vec<Reproduced>,
}

impl Taken {
    fn is_by_units(&self) -> bool {
        self.shape.iter().any(Option::is_some)
    }
}

fn take_in(state: &State, changed: &[(usize, Text)], by_units: bool) -> Option<Taken> {
    let State { loaded, outlines, first_file, found, .. } = state;
    let Loaded { sources, asts, .. } = &**loaded;
    let mut files = Vec::clone(&sources.files);
    for (i, text) in changed {
        if dream_parse::marks(&files[*i].text) != dream_parse::marks(text) {
            return None;
        }
        files[*i].text = text.clone();
    }
    let old_end = sources.end();
    for i in *first_file..files.len() {
        files[i].base = SourceMap::end_of(&files[..i]);
    }
    let mut next = old_end.max(SourceMap::end_of(&files)) + 1;
    let mut out = Taken { shape: vec![None; files.len() - first_file], ..Taken::default() };
    let mut moves = vec![];
    for i in *first_file..files.len() {
        let new_index = asts.len() + out.asts.len();
        let edited = Edited { id: FileId(i as u32), outline: &outlines[i - *first_file], old: &sources.files[i], old_ast: &asts[i], old_index: i, new_index, diags: &found.parsed, new: files[i].text.clone(), new_base: files[i].base };
        let (Change { ast, bodies, edits, diags, regions, units, reproduced }, end) = edited.change(next, &mut moves, by_units)?;
        next = end;
        out.edits.extend(edits);
        let is_read = !bodies.is_empty() || units.is_some() || !diags.is_empty();
        out.parsed.extend(diags);
        out.regions.extend(regions);
        out.reproduced.extend(reproduced);
        out.bodies.extend(bodies.into_iter().map(|w| Rewritten { def: w.def, ast: new_index, item: w.item, header: w.header }));
        out.shape[i - *first_file] = units;
        if is_read {
            out.asts.push(ast.into());
        }
    }
    if next >= TEXTS {
        return None;
    }
    moves.sort_by_key(|m| m.from);
    out.next = next;
    out.sources = SourceMap { files: files.into(), moves, ..sources.clone() };
    Some(out)
}

fn is_macro(a: &Ast, item: ItemId) -> bool {
    matches!(a.items[item].kind, ItemKind::Fn(f) if matches!(f.flavor, FnFlavor::Macro | FnFlavor::Comptime))
}

fn gives_what_macros_missed(macros: &Macros, known: &Known, asts: &[Sheet], a: &Ast, item: ItemId) -> bool {
    if macros.in_vain.is_empty() {
        return false;
    }
    let is_of = |name: Symbol| macros.in_vain.iter().any(|v| v.of == name);
    let (of, ty, items) = match a.items[item].kind {
        ItemKind::Impl { of, ty, items, .. } => (of, ty, items),
        ItemKind::TypeAlias { .. } => return names_in(a, item).any(is_of),
        ItemKind::Use(tree) => return renames(a, &tree, &is_of),
        _ => return false,
    };
    let last = |ty: TyId| if let TyKind::Path(p) = a.tys[ty].kind { a.segs[p.segs].last().map(|s| s.name.sym) } else { None };
    let is_declared = |name: Symbol| known.asts_with(asts, name).any(|a| a.root.iter().any(|i| a.items[*i].name.sym == name && matches!(a.items[*i].kind, ItemKind::Struct { .. } | ItemKind::Enum { .. })));
    let of_type = last(ty).filter(|n| is_of(*n) || is_declared(*n));
    let is_missed = |a: &Ast, items: List<ItemId>| a.item_lists[items].iter().any(|m| macros.in_vain.iter().any(|v| v.method == a.items[*m].name.sym && of_type.is_none_or(|n| n == v.of)));
    if of.is_none() || is_missed(a, items) || of_type.is_some_and(|n| !is_of(n)) {
        return is_missed(a, items);
    }
    let Some(name) = last(of) else { return true };
    let defaults = |a: &Ast, item: ItemId| match a.items[item].kind {
        ItemKind::Trait { items, .. } if a.items[item].name.sym == name => Some(is_missed(a, items)),
        _ => None,
    };
    let mut found = known.asts_with(asts, name).flat_map(|a| a.root.iter().filter_map(|item| defaults(a, *item))).peekable();
    found.peek().is_none() || found.any(|is_missed| is_missed)
}

fn renames(a: &Ast, tree: &UseTree, is_of: &impl Fn(Symbol) -> bool) -> bool {
    if tree.braced {
        return a.uses[tree.children].iter().any(|t| renames(a, t, is_of));
    }
    a.idents[tree.path].last().is_some_and(|i| i.sym != tree.alias.sym && is_of(i.sym))
}

fn matters_to_macros(macros: &Macros, known: &Known, asts: &[Sheet], a: &Ast, item: ItemId) -> bool {
    if gives_what_macros_missed(macros, known, asts, a, item) {
        return true;
    }
    let mut names = vec![];
    match a.items[item].kind {
        ItemKind::Use(u) => dream_sema::aliases(a, &u, &mut names),
        ItemKind::Impl { items, .. } | ItemKind::Trait { items, .. } | ItemKind::Service { items, .. } if a.item_lists[items].iter().any(|m| matters_to_macros(macros, known, asts, a, *m)) => return true,
        ItemKind::Impl { .. } => {}
        _ => names.push(a.items[item].name.sym),
    }
    names.iter().any(|n| macros.called.contains(n) || macros.read.contains(n) || n.as_str().starts_with("derive_"))
}

type Binding = (FileId, Symbol, Discriminant<ItemKind>, Vec<Symbol>);

fn bound(asts: &[Sheet], items: impl Iterator<Item = (usize, ItemId)>, named: &FxHashSet<Symbol>) -> FxHashSet<Binding> {
    let mut out = FxHashSet::default();
    for (i, item) in items {
        let (a, it) = (&asts[i], &asts[i].items[item]);
        let kind = std::mem::discriminant(&it.kind);
        match it.kind {
            ItemKind::Use(tree) => imports_of(a, &tree, &mut vec![], &mut |name, path| {
                if named.contains(&name) {
                    out.insert((a.file.0, name, kind, path.to_vec()));
                }
            }),
            _ if !named.contains(&it.name.sym) => {}
            ItemKind::TypeAlias { .. } => _ = out.insert((a.file.0, it.name.sym, kind, names_in(a, item).collect())),
            ItemKind::Struct { .. } | ItemKind::Enum { .. } | ItemKind::Trait { .. } | ItemKind::Service { .. } | ItemKind::Fn(_) | ItemKind::Const { .. } => _ = out.insert((a.file.0, it.name.sym, kind, vec![])),
            _ => {}
        }
    }
    out
}

fn binds_anew(macros: &Macros, asts: &[Sheet], gone: impl Iterator<Item = (usize, ItemId)>, fresh: impl Iterator<Item = (usize, ItemId)>) -> bool {
    !macros.named.is_empty() && bound(asts, gone, &macros.named) != bound(asts, fresh, &macros.named)
}

fn brings_other_names(macros: &Macros, asts: &[Sheet], gone: &[(usize, ItemId)], fresh: &[(usize, ItemId)]) -> bool {
    let brought = |of: &[(usize, ItemId)]| {
        let mut out: FxHashSet<(FileId, Symbol, Vec<Symbol>, bool)> = FxHashSet::default();
        for (i, item) in of {
            let a = &asts[*i];
            if let ItemKind::Use(tree) = a.items[*item].kind && macros.uses_read.contains(&a.file.0.0) {
                imports_of(a, &tree, &mut vec![], &mut |name, path| _ = out.insert((a.file.0, name, path.to_vec(), a.items[*item].is_pub)));
            }
        }
        out
    };
    !macros.uses_read.is_empty() && brought(gone) != brought(fresh)
}

fn made_before<'a>(asts: &'a [Sheet], r: &Reproduced) -> &'a [ItemId] {
    &asts[r.old].root[r.made.0 as usize..r.made.1 as usize]
}

fn stand_as_before(state: &State, file: usize, units: &[Unit], reproduced: &[Reproduced]) -> bool {
    let places: FxHashMap<ItemId, usize> = state.loaded.asts[file].root.iter().enumerate().map(|(at, item)| (*item, at)).collect();
    let place = |u: &Unit| match u.was {
        Was::Same(a, old) | Was::Extended(a, old) if a == file => places.get(&old).copied(),
        Was::Rewritten(d) => state.checked.written_as(d).filter(|w| w.0 == file).and_then(|w| places.get(&w.1).copied()),
        _ => reproduced.iter().find(|r| (r.ast, r.item) == (u.ast, u.item) && r.old == file && r.made.0 < r.made.1).map(|r| r.made.0 as usize),
    };
    units.iter().filter_map(place).is_sorted()
}

fn missed_by_macros<'a>(macros: &Macros, asts: &'a [Sheet], sources: &'a SourceMap) -> impl Fn(usize) -> bool + use<'a> {
    let (packages, worlds) = (&sources.packages, &sources.worlds);
    let home = move |a: usize| sources.files.get(asts[a].file.0.0 as usize).and_then(|f| worlds.of_std.get(&f.module).copied().or_else(|| packages.number_of(&f.module).map(|n| n as u32)));
    let mut missed: Vec<Option<u32>> = macros.missed.iter().map(|f| home(*f as usize)).collect();
    missed.dedup();
    move |a| !missed.is_empty() && missed.iter().any(|f| worlds.sees(*f, home(a)))
}

fn rewrites_what_was_read(state: &State, macros: &Macros, u: &Unit) -> bool {
    let is_read = |d: DefId| state.checked.written_as(d).is_some_and(|(file, item)| macros.looked_into.contains(&(file as u32, item)));
    matches!(u.was, Was::Rewritten(d) if is_read(d)) || u.members.iter().any(|m| rewrites_what_was_read(state, macros, m))
}

fn leaves_all_alone(state: &State, macros: &Macros, taken: &Taken, reproduced: &[Reproduced]) -> bool {
    let is_read = |b: &Rewritten| rewrites_what_was_read(state, macros, &Unit { ast: b.ast, item: b.item, was: Was::Rewritten(b.def), members: vec![] });
    if taken.is_by_units() { leaves_alone(state, macros, &taken.shape, reproduced) } else { !taken.bodies.iter().any(is_read) }
}

fn leaves_alone(state: &State, macros: &Macros, shape: &Shape, reproduced: &[Reproduced]) -> bool {
    let asts = &state.loaded.asts;
    let mut stays: FxHashSet<(usize, ItemId)> = FxHashSet::default();
    let (mut all, mut gone) = (vec![], vec![]);
    for (i, units) in shape.iter().enumerate().filter_map(|(i, u)| Some((state.first_file + i, u.as_ref()?))) {
        if macros.missed.contains(&(i as u32)) && !stand_as_before(state, i, units, reproduced) {
            return false;
        }
        if units.iter().any(|u| rewrites_what_was_read(state, macros, u)) {
            return false;
        }
        for u in units {
            match u.was {
                Was::Same(a, old) => _ = stays.insert((a, old)),
                Was::Rewritten(d) => stays.extend(state.checked.written_as(d)),
                Was::New | Was::Extended(..) => all.push((u.ast, u.item)),
            }
        }
        stays.extend(reproduced.iter().filter(|r| r.old == i).flat_map(|r| made_before(asts, r).iter().map(|item| (i, *item))));
        gone.extend(asts[i].root.iter().map(|item| (i, *item)).filter(|at| !stays.contains(at)));
    }
    let is_named = |macro_: Symbol| shape.iter().enumerate().any(|(i, units)| {
        let names_it = |a: &Ast, item: ItemId| a.tokens[a.items[item].tokens.range()].iter().any(|t| t.kind.can_be_a_name() && t.sym() == macro_);
        match units {
            Some(units) => units.iter().any(|u| names_it(&asts[u.ast], u.item)),
            None => asts.get(state.first_file + i).is_some_and(|a| a.root.iter().any(|item| names_it(a, *item))),
        }
    });
    let is_needed = |at: &(usize, ItemId)| {
        let item = &asts[at.0].items[at.1];
        !is_macro(&asts[at.0], at.1) || item.name.sym.as_str().starts_with("derive_") || is_named(item.name.sym)
    };
    let is_reproduced = |at: &(usize, ItemId)| reproduced.iter().any(|r| (r.ast, r.item) == *at);
    let is_missed = missed_by_macros(macros, asts, &state.loaded.sources);
    if binds_anew(macros, asts, gone.iter().copied(), all.iter().filter(|at| !is_reproduced(at)).copied()) || brings_other_names(macros, asts, &gone, &all) {
        return false;
    }
    let is_unseen = !all.iter().filter(|at| !is_reproduced(at)).chain(&gone).any(|(a, _)| is_missed(*a));
    all.extend(gone.into_iter().filter(is_needed));
    is_unseen && all.iter().all(|(a, item)| !matters_to_macros(macros, &state.names, asts, &asts[*a], *item) && !macros.looked_into.contains(&(*a as u32, *item)))
}

fn expand(state: &mut State, sources: &mut SourceMap, old: usize, shape: &mut Shape, reproduced: &[Reproduced], must_ask: &mut bool) -> Option<()> {
    let State { loaded, checked, first_file, names, written, macros, .. } = state;
    let asts = &mut loaded.asts;
    if asts[old..].iter().all(|a| a.sites.is_empty()) {
        return Some(());
    }
    let first_file = *first_file;
    let is_written = |a: &Ast, item: ItemId| !a.items[item].tokens.is_empty() && a.items[item].tokens.end as usize <= a.written;
    let of_units = |units: &Option<Vec<Unit>>, is_there: &dyn Fn(&Unit) -> bool| Some(units.as_ref()?.iter().filter(|u| is_there(u)).map(|u| (u.ast as u32, u.item)).collect());
    let roots: Vec<Option<Vec<(u32, ItemId)>>> = shape.iter().map(|units| of_units(units, &|u| is_written(&asts[u.ast], u.item))).collect();
    let settled: Vec<Option<Vec<(u32, ItemId)>>> = shape.iter().map(|units| of_units(units, &|_| true)).collect();
    let pieces: Vec<usize> = asts[old..].iter().map(|a| asts[first_file..old].iter().position(|b| b.file == a.file).unwrap_or(0)).collect();
    let extent = |a: &Ast, item: ItemId| {
        let tokens = &a.tokens[a.items[item].tokens.range()];
        tokens.first().map_or(Span::NONE, |first| Span::new(first.lo, tokens[tokens.len() - 1].hi))
    };
    let mut fresh: Vec<(Span, usize, ItemId)> = shape.iter().flatten().flatten().filter(|u| u.ast >= old && u.was == Was::New).map(|u| (extent(&asts[u.ast], u.item), u.ast, u.item)).collect();
    fresh.sort_by_key(|f| f.0.lo);
    let expanded = dream_expand::expand_pieces(asts, sources, names, written.as_ref(), &roots, &settled, &pieces)?;
    if expanded.diags.iter().any(Diag::is_error) {
        return None;
    }
    *must_ask |= expanded.has_waited || !expanded.missed.is_empty() || !expanded.uses_read.is_empty();
    let mut made: FxHashMap<(usize, ItemId), Vec<ItemId>> = FxHashMap::default();
    for (i, a) in asts.iter().enumerate().skip(old) {
        for item in a.root.iter().filter(|item| !is_written(a, **item) && !a.items[**item].tokens.is_empty()) {
            let at = sources.called(extent(a, *item)).lo;
            let owner = fresh[..fresh.partition_point(|f| f.0.lo <= at)].last().filter(|f| at < f.0.hi && f.1 == i && f.2 != *item);
            if let Some((_, ast, by)) = owner {
                made.entry((*ast, *by)).or_default().push(*item);
            }
        }
    }
    let is_missed = missed_by_macros(macros, asts, sources);
    let rooted: FxHashSet<(usize, ItemId)> = asts.iter().enumerate().skip(old).flat_map(|(i, a)| a.root.iter().map(move |item| (i, *item))).collect();
    for units in shape.iter_mut().flatten() {
        let mut all = Vec::with_capacity(units.len());
        for u in std::mem::take(units) {
            let a = &asts[u.ast];
            if u.ast >= old && !u.members.is_empty() {
                let (ItemKind::Impl { items, .. } | ItemKind::Trait { items, .. } | ItemKind::Service { items, .. }) = a.items[u.item].kind else { return None };
                if !a.item_lists[items].iter().eq(u.members.iter().map(|m| &m.item)) {
                    return None;
                }
            }
            let (at, by) = (u.ast, u.item);
            let more = made.remove(&(at, by)).into_iter().flatten();
            let is_there = at < old || rooted.contains(&(at, by));
            if let Some(r) = reproduced.iter().find(|r| (r.ast, r.item) == (at, by)) {
                let items: Vec<ItemId> = is_there.then_some(by).into_iter().chain(more).collect();
                let found = made_again(r, asts, sources, &items, |item| checked.def_of(r.old, item));
                let units = found.unwrap_or_else(|| items.iter().map(|item| Unit { ast: at, item: *item, was: Was::New, members: vec![] }).collect());
                let stays = |old: ItemId| units.iter().any(|u| match u.was {
                    Was::Same(_, item) | Was::Extended(_, item) => item == old,
                    Was::Rewritten(d) => checked.def_of(r.old, old) == Some(d),
                    _ => false,
                });
                let gone = made_before(asts, r).iter().filter(|old| !stays(**old)).map(|old| (r.old, *old));
                let fresh = units.iter().filter(|u| matches!(u.was, Was::New | Was::Extended(..))).map(|u| (u.ast, u.item));
                let reads = |file: usize, item: ItemId| macros.looked_into.contains(&(file as u32, item));
                let is_read = |u: &Unit| matches!(u.was, Was::Rewritten(d) if checked.written_as(d).is_some_and(|(file, item)| reads(file, item)));
                *must_ask |= units.iter().any(|u| is_read(u) || u.members.iter().any(is_read) || matches!(u.was, Was::Extended(file, item) if reads(file, item)));
                let is_seen = |(a, item): (usize, ItemId)| is_missed(a) || matters_to_macros(macros, names, asts, &asts[a], item) || macros.looked_into.contains(&(a as u32, item));
                *must_ask |= binds_anew(macros, asts, gone.clone(), fresh.clone()) || gone.chain(fresh).any(is_seen);
                all.extend(units);
                continue;
            }
            if is_there {
                all.push(u);
            }
            all.extend(more.map(|item| Unit { ast: at, item, was: Was::New, members: vec![] }));
        }
        if let Some(a) = asts[old..].iter().position(|a| all.iter().any(|u| u.ast >= old && asts[u.ast].file == a.file)) {
            let made = asts[old + a].root.iter().filter(|i| asts[old + a].items[**i].tokens.is_empty() && matches!(asts[old + a].items[**i].kind, ItemKind::Use(_)));
            all.extend(made.map(|i| Unit { ast: old + a, item: *i, was: Was::New, members: vec![] }));
        }
        *units = all;
    }
    Some(())
}

fn is_made_import(a: &Ast, item: ItemId) -> bool {
    a.items[item].tokens.is_empty() && matches!(a.items[item].kind, ItemKind::Use(_))
}

fn made_imports(a: &Ast, root: &[ItemId]) -> FxHashMap<Symbol, (ItemId, Vec<Symbol>)> {
    let named = |item: ItemId| match a.items[item].kind {
        ItemKind::Use(u) if is_made_import(a, item) => Some((u.alias.sym, (item, a.idents[u.path].iter().map(|i| i.sym).collect()))),
        _ => None,
    };
    root.iter().filter_map(|item| named(*item)).collect()
}

fn forget_unused_imports(asts: &[Sheet], sources: &SourceMap, old: usize, first_file: usize, shape: &mut Shape, regions: &[Span]) -> Option<bool> {
    let mut has_lost_some = false;
    for (i, units) in shape.iter_mut().enumerate().filter_map(|(i, units)| Some((first_file + i, units.as_mut()?))) {
        let Some(before) = asts.get(i).filter(|_| i < old && !units.is_empty()) else { continue };
        let behind = before.root.iter().rposition(|item| !is_made_import(before, *item)).map_or(0, |at| at + 1);
        let imports = made_imports(before, &before.root[behind..]);
        if imports.is_empty() {
            continue;
        }
        let is_gone = |at: u32| regions.iter().any(|r| r.lo <= at && at < r.hi);
        let named = before.segs.raw.iter().map(|s| s.name).filter(|name| imports.contains_key(&name.sym));
        let stays: FxHashSet<Symbol> = named.filter(|name| !is_gone(sources.called(name.span).lo)).map(|name| name.sym).collect();
        let mut again: FxHashSet<Symbol> = FxHashSet::default();
        for a in asts[old..].iter().filter(|a| a.file == before.file) {
            for (name, (_, path)) in made_imports(a, &a.root) {
                match imports.get(&name) {
                    Some((_, was)) if *was != path && stays.contains(&name) => return None,
                    Some((_, was)) if *was != path => {}
                    _ => _ = again.insert(name),
                }
            }
        }
        let is_used = |name: &Symbol| stays.contains(name) || again.contains(name);
        let unused: FxHashSet<ItemId> = imports.iter().filter(|(name, _)| !is_used(name)).map(|(_, (item, _))| *item).collect();
        has_lost_some |= !unused.is_empty();
        units.retain(|u| !matches!(u.was, Was::Same(file, item) if file == i && unused.contains(&item)));
    }
    Some(has_lost_some)
}

fn written_imports(a: &Ast, items: &[ItemId]) -> Vec<Vec<&'static str>> {
    imports(a, &items.iter().copied().filter(|item| !is_made_import(a, *item)).collect::<Vec<_>>())
}

fn drop_owned(all: &mut Vec<(DefId, Diag)>, gone: &[DefId]) {
    all.retain(|f| f.0.is_some() && gone.binary_search(&f.0).is_err());
}

fn only_rewritten(state: &State, shape: &Shape) -> Option<Vec<Rewritten>> {
    let asts = &state.loaded.asts;
    let is_one_more = |u: &Unit| u.was == Was::New && !is_made_import(&asts[u.ast], u.item);
    if shape.iter().flatten().flatten().any(is_one_more) {
        return None;
    }
    let mut bodies = vec![];
    for (file, units) in shape.iter().enumerate().filter_map(|(i, units)| Some((state.first_file + i, units.as_ref()?))) {
        let old = &asts[file];
        let brought = |a: &Ast, item: ItemId| if let ItemKind::Use(u) = a.items[item].kind { Some((u.alias.sym, a.idents[u.path].iter().map(|i| i.sym).collect::<Vec<Symbol>>())) } else { None };
        let mut stood = |u: &Unit| match u.was {
            Was::Same(f, item) | Was::Extended(f, item) => Some(item).filter(|_| f == file),
            Was::Rewritten(d) => {
                let (f, item) = state.checked.written_as(d)?;
                bodies.push(Rewritten { def: d, ast: u.ast, item: u.item, header: false });
                Some(item).filter(|_| f == file)
            }
            Was::New => None,
        };
        let (mut written, mut made) = (vec![], vec![]);
        for u in units.iter() {
            if u.was == Was::New && is_made_import(&asts[u.ast], u.item) {
                let new = brought(&asts[u.ast], u.item);
                if !old.root.iter().any(|item| is_made_import(old, *item) && brought(old, *item) == new) {
                    return None;
                }
                continue;
            }
            let item = stood(u)?;
            if let Was::Extended(..) = u.was {
                let (ItemKind::Impl { items, .. } | ItemKind::Trait { items, .. } | ItemKind::Service { items, .. }) = old.items[item].kind else { return None };
                let members: Vec<ItemId> = u.members.iter().map(&mut stood).collect::<Option<_>>()?;
                if members != old.item_lists[items] {
                    return None;
                }
            }
            if !is_made_import(old, item) {
                if old.items[item].tokens.end as usize <= old.written { &mut written } else { &mut made }.push(item);
            }
        }
        let (had_written, had_made): (Vec<ItemId>, Vec<ItemId>) = old.root.iter().filter(|item| !is_made_import(old, **item)).partition(|item| old.items[**item].tokens.end as usize <= old.written);
        if written != had_written || made != had_made {
            return None;
        }
    }
    Some(bodies)
}

struct Remade {
    changed: Vec<DefId>,
    reads_names: Vec<DefId>,
    around: Vec<DefId>,
    is_reshaped: bool,
}

fn changes_an_import(state: &State, shape: &Shape) -> bool {
    let asts = &state.loaded.asts;
    let is_import = |i: usize, item: ItemId| matches!(asts[i].items[item].kind, ItemKind::Use(_));
    shape.iter().enumerate().filter_map(|(i, units)| Some((state.first_file + i, units.as_ref()?))).any(|(file, units)| {
        let before = asts[file].root.iter().filter(|i| is_import(file, **i)).map(|i| Was::Same(file, *i));
        !units.iter().filter(|u| is_import(u.ast, u.item)).map(|u| u.was).eq(before) || of_units(asts, units, imports_within) != imports_within(&asts[file], &asts[file].root)
    })
}

fn speaks_c(state: &State, texts: &Changed, shape: &Shape, first_piece: usize) -> bool {
    let Loaded { asts, sources, .. } = &*state.loaded;
    let is_of_c = |ast: usize, item: ItemId| match &asts[ast].items[item].kind {
        ItemKind::Foreign { library, .. } => !dream_parse::is_of_the_page(*library),
        ItemKind::Use(tree) => dream_parse::is_of_c(&asts[ast].idents[tree.path]),
        _ => false,
    };
    asts.iter().enumerate().skip(state.first_file).filter(|a| a.1.speaks_c).any(|(i, a)| {
        if i >= first_piece || !texts.changed.iter().any(|c| c.0 == i) && !texts.vanished.contains(&i) {
            return true;
        }
        let keeps_an_item = match &shape[i - state.first_file] {
            Some(units) => units.iter().any(|u| is_of_c(u.ast, u.item)),
            None => a.root.iter().any(|item| is_of_c(i, *item)),
        };
        keeps_an_item || sources.files.get(a.file.0.0 as usize).is_some_and(|f| dream_parse::parse_file(a.file.0, f).0.speaks_c)
    })
}

fn still_moves_tasks(state: &State, shape: &Shape, texts: &Changed, before: &[bool]) -> bool {
    let Loaded { asts, sources, .. } = &*state.loaded;
    let known = |ast: usize| before.get(ast.checked_sub(state.first_file)?).copied();
    shape.iter().enumerate().any(|(i, units)| !texts.vanished.contains(&(state.first_file + i)) && match units {
        Some(units) => units.chunk_by(|a, b| a.ast == b.ast).any(|units| {
            known(units[0].ast) != Some(false) && foreign::names_cores(&asts[units[0].ast], &units.iter().map(|u| u.item).collect::<Vec<_>>(), sources)
        }),
        None => known(state.first_file + i).unwrap_or_else(|| asts.get(state.first_file + i).is_some_and(|a| foreign::names_cores(a, &a.root, sources))),
    })
}

fn imports_alike(state: &State, shape: &Shape) -> bool {
    let Loaded { asts, sources, .. } = &*state.loaded;
    let first = state.first_file;
    let imports = |i: usize| match &shape[i] {
        Some(units) => of_units(asts, units, imports),
        None => imports(&asts[first + i], &asts[first + i].root),
    };
    let files: Vec<_> = (0..shape.len()).filter_map(|i| Some((&sources.files.get(asts.get(first + i)?.file.0.0 as usize)?.module[..], imports(i)))).collect();
    crate::space::worlds(sources, &files).0 == *sources.worlds
}

struct Listed {
    files: Vec<(String, Found)>,
    fresh: Vec<(Ast, u32)>,
    parsed: Vec<Diag>,
}

fn list_views(state: &State, taken: &Taken, listing: &[(String, Found)]) -> Option<Listed> {
    let known: FxHashSet<&Path> = taken.sources.files[state.first_file..].iter().map(|f| &*f.path).collect();
    let (mut fresh, mut parsed, mut next) = (vec![], vec![], taken.next);
    for (module, f) in listing.iter().filter(|l| !known.contains(&*l.1.path)) {
        let source = SourceFile { path: dream_base::system::shown(&f.path).into(), module: module.clone(), text: f.text.clone(), base: next };
        next = source.base.checked_add(f.text.len() as u32 + 1).filter(|n| *n < TEXTS)?;
        let (ast, diags) = dream_parse::parse_file(FileId::NONE, &source);
        if !ast.damaged.is_none() && !ast.sites.is_empty() {
            return None;
        }
        fresh.push((ast, source.base));
        parsed.extend(diags);
    }
    let files = listing.iter().map(|(module, f)| (module.clone(), Found { path: f.path.clone(), text: f.text.clone() })).collect();
    Some(Listed { files, fresh, parsed })
}

fn places_of(files: &[SourceFile]) -> FxHashMap<(&str, &Path), usize> {
    files.iter().enumerate().rev().map(|(i, f)| ((&*f.module, &*f.path), i)).collect()
}

fn list_files(job: &Job, state: &State, taken: &Taken, vanished: &[usize], stamps: &mut Vec<Stamp>) -> Option<Listed> {
    let files = &taken.sources.files[state.first_file..];
    let places = places_of(files);
    let known = |module: &str, path: &Path| places.get(&(module, path)).copied();
    let texts: Texts = files.iter().enumerate().filter(|(i, _)| !vanished.contains(&(state.first_file + i))).map(|(_, f)| (f.path.clone(), f.text.clone())).chain(job.texts.iter().map(|(path, text)| (path.clone(), text.clone()))).collect();
    let text_of = |path: &Path| texts.get(path).cloned().or_else(|| read_text(path));
    let root = job.files.iter().map(|(path, module)| Some((module.clone(), Found { text: text_of(path)?, path: path.clone() }))).collect::<Option<_>>()?;
    let mut loader = Loader::new(&job.project.modules_root, None, Loaded::default()).with_opened(state.loaded.sources.packages.clone()).with_texts(texts);
    let asts = &state.loaded.asts;
    let (mut fresh, mut parsed, mut next) = (vec![], vec![], taken.next);
    let imports_of = |module: &str, f: &Found| {
        if let Some(i) = known(module, &f.path) {
            return Some(match &taken.shape[i] {
                Some(units) => of_units(asts, units, written_imports),
                None => written_imports(&asts[state.first_file + i], &asts[state.first_file + i].root),
            });
        }
        let source = SourceFile { path: dream_base::system::shown(&f.path).into(), module: module.to_owned(), text: f.text.clone(), base: next };
        next = source.base.checked_add(f.text.len() as u32 + 1).filter(|n| *n < TEXTS)?;
        let (ast, diags) = dream_parse::parse_file(FileId::NONE, &source);
        if !ast.damaged.is_none() && !ast.sites.is_empty() {
            return None;
        }
        let paths = imports(&ast, &ast.root);
        fresh.push((ast, source.base));
        parsed.extend(diags);
        Some(paths)
    };
    let files = loader.follow_again(root, imports_of)?;
    *stamps = fewest(std::mem::take(&mut loader.loaded.stamps));
    stamps.extend(crate::driver::given_stamps(job.files));
    Some(Listed { files, fresh, parsed })
}

fn take_files(state: &mut State, taken: &mut Taken, listed: Listed, first_piece: usize) -> Option<usize> {
    let State { loaded, first_file, outlines, .. } = state;
    let first_file = *first_file;
    let Loaded { asts, sources: SourceMap { files: old, .. }, .. } = &mut **loaded;
    let Listed { files, fresh, parsed } = listed;
    let before = std::mem::take(&mut taken.sources.files);
    let mut after: Vec<SourceFile> = before[..first_file].to_vec();
    let mut numbers: Vec<u32> = (0..before.len() as u32).map(|i| if (i as usize) < first_file { i } else { u32::MAX }).collect();
    let mut added = vec![];
    let places = places_of(&before[first_file..]);
    for (module, Found { path, text }) in files {
        let number = after.len() as u32;
        match places.get(&(&*module, &*path)) {
            Some(i) => numbers[first_file + i] = number,
            None => added.push(FileId(number)),
        }
        let base = SourceMap::end_of(&after);
        after.push(SourceFile { path: dream_base::system::shown(&path).into(), module, text, base });
    }
    for m in &mut taken.sources.moves {
        let file = before.partition_point(|f| f.base <= m.to) - 1;
        m.to = after.get(numbers[file] as usize).map_or(GONE, |f| f.base) + (m.to - before[file].base);
    }
    let count = added.len();
    taken.reproduced.clear();
    let shift = |at: &mut usize| *at += if *at >= first_piece { count } else { 0 };
    for u in taken.shape.iter_mut().flatten().flatten() {
        shift(&mut u.ast);
        u.members.iter_mut().for_each(|m| shift(&mut m.ast));
    }
    for a in &mut asts[first_file..] {
        let file = numbers[a.file.0.0 as usize];
        if file == u32::MAX {
            std::mem::forget(std::mem::take(&mut a.sites));
        }
        a.file.0 = FileId(file);
    }
    asts.splice(first_piece..first_piece, added.iter().zip(&fresh).map(|(file, (a, _))| Ast { file: FileIdOpt(*file), trusted: a.trusted, ..Ast::default() }.into()));
    outlines.extend(added.iter().map(|_| Outline::default()));
    for i in (first_file..before.len()).filter(|i| numbers[*i] == u32::MAX) {
        let (start, end) = (old[i].base, old[i].base + old[i].text.len() as u32);
        taken.shape[i - first_file] = Some(vec![]);
        taken.regions.push(Span::new(start, end));
        taken.edits.retain(|e| !(start..=end).contains(&e.start));
        taken.edits.push(Edit { start, end: end + 1, end_of_file: end, lines: 0 });
    }
    taken.edits.sort_by_key(|e| e.start);
    taken.sources.files = after.into();
    let SourceMap { files, moves, .. } = &mut taken.sources;
    for (file, (mut a, start)) in added.into_iter().zip(fresh) {
        a.file.0 = file;
        taken.next = start + files[file.0 as usize].text.len() as u32 + 1;
        moves.push(Move { from: start, to: files[file.0 as usize].base });
        taken.shape.push(Some(a.root.iter().map(|item| Unit { ast: asts.len(), item: *item, was: Was::New, members: vec![] }).collect()));
        asts.push(a.into());
    }
    let sources = &taken.sources;
    taken.parsed.extend(parsed);
    taken.parsed.retain(|d| sources.settled(d.span.lo) < GONE);
    numbers.extend((0..taken.sources.texts.len()).map(|i| (taken.sources.files.len() + i) as u32));
    let is_new_order = numbers.iter().enumerate().any(|(i, n)| *n != i as u32);
    taken.numbers = is_new_order.then_some(numbers);
    Some(count)
}

fn front(job: &Job, state: &mut State, stamps: &mut Vec<Stamp>, texts: &Changed, timings: &mut Timings, asking: &mut Asking) -> Option<(Remade, Taken)> {
    let first_piece = state.loaded.asts.len();
    let mut made = std::mem::take(&mut state.loaded.sources.made);
    let mut before = std::mem::take(&mut state.loaded.sources);
    if let Some(unread) = &texts.unread {
        state.not_checked = unread.not_checked;
        before.unread = unread.clone();
    }
    state.loaded.sources = before.clone();
    for by_units in [false, true] {
        let mut taken = timings.phase("parse", || take_in(state, &texts.changed, by_units))?;
        if taken.is_by_units() {
            dream_base::kept::expect_other_items();
        }
        let only = if let ([body], false) = (&taken.bodies[..], taken.is_by_units()) { Some(body.def) } else { None };
        only.into_iter().for_each(|d| dream_base::kept::expect_what_was_missed(crate::state::number_of(d)));
        if taken.is_by_units() && !by_units && !taken.bodies.is_empty() {
            continue;
        }
        let headers: Vec<DefId> = taken.bodies.iter().filter(|r| r.header).map(|r| r.def).collect();
        if !headers.is_empty() && !state.found.headers.is_empty() {
            continue;
        }
        let mut old = first_piece;
        state.loaded.asts.append(&mut taken.asts);
        if texts.others_changed || !texts.vanished.is_empty() || texts.listing.is_none() && taken.is_by_units() && changes_an_import(state, &taken.shape) {
            let listed = match &texts.listing {
                Some(listing) => list_views(state, &taken, listing)?,
                None => list_files(job, state, &taken, &texts.vanished, stamps)?,
            };
            if !listed.files.iter().map(|f| (&f.0, &f.1.path)).eq(taken.sources.files[state.first_file..].iter().map(|f| (&f.module, &f.path))) {
                if !taken.bodies.is_empty() {
                    state.loaded.asts.truncate(first_piece);
                    continue;
                }
                let modules = |files: &[SourceFile]| -> FxHashSet<String> { files.iter().map(|f| f.module.clone()).collect() };
                let had = modules(&taken.sources.files);
                old += take_files(state, &mut taken, listed, first_piece)?;
                let has = modules(&taken.sources.files);
                let mut names = had.symmetric_difference(&has).flat_map(|m| m.split('.')).map(Symbol::intern);
                if names.any(|n| state.macros.called.contains(&n) || state.macros.read.contains(&n) || state.numbers.read.contains(&n)) {
                    return None;
                }
            }
        }
        let mut is_reshaped = taken.is_by_units();
        let mut must_ask = !leaves_all_alone(state, &state.macros, &taken, &taken.reproduced);
        let known = made.len();
        taken.sources.made = std::mem::take(&mut made);
        taken.sources.moves.push(Move { from: taken.next, to: GONE });
        timings.phase("expand", || expand(state, &mut taken.sources, old, &mut taken.shape, &taken.reproduced, &mut must_ask))?;
        if !state.numbers.looks_at_nothing() && !leaves_all_alone(state, &state.numbers, &taken, &[]) {
            return None;
        }
        if must_ask {
            let is_changed = |file: usize| file >= first_piece || texts.changed.iter().any(|c| c.0 == file);
            let State { loaded, names, written, first_file, .. } = &mut *state;
            let asked = Asked { asts: &mut loaded.asts, first_file: *first_file, first_piece: old, before: &before, sources: &taken.sources, names, written: written.as_ref(), shape: &taken.shape, is_changed: &is_changed, next: taken.next, known };
            if !timings.phase("ask", || asked.is_answered_alike()) {
                return None;
            }
        }
        let has_lost_some = forget_unused_imports(&state.loaded.asts, &taken.sources, old, state.first_file, &mut taken.shape, &taken.regions)?;
        let rewritten = if is_reshaped && !has_lost_some && taken.numbers.is_none() { only_rewritten(state, &taken.shape) } else { None };
        state.loaded.sources = std::mem::take(&mut taken.sources);
        let noting = state.read.is_some().then(|| asking.uses(&state.loaded.sources));
        let State { loaded, checked, left_out, first_file, found, .. } = &mut *state;
        let (asts, sources) = (&loaded.asts, &loaded.sources);
        let (mut lost, mut around) = (vec![], vec![]);
        let rechecked = rewritten.and_then(|bodies| {
            let found = timings.phase("check", || checked.recheck(asts, sources, &bodies, left_out, noting.as_ref()))?;
            taken.shape.iter_mut().for_each(|units| *units = None);
            taken.bodies = bodies;
            is_reshaped = false;
            Some(found)
        });
        let changed = if let Some((changed, diags)) = rechecked {
            replace(&mut found.checked, &changed, diags);
            changed
        } else if is_reshaped {
            let noted = Noted { headers: std::mem::take(&mut found.headers), bodies: std::mem::take(&mut found.checked) };
            let by_names: Vec<DefId> = found.borrowed.iter().filter(|f| f.1.code == "W0528").map(|f| f.0).collect();
            let Reshaped { changed, gone, around: near, noted: new } = timings.phase("check", || checked.reshape(asts, sources, &taken.shape, *first_file, &noted, &by_names, left_out, noting.as_ref()))?;
            (found.headers, found.checked) = (noted.headers, noted.bodies);
            for all in [&mut found.headers, &mut found.checked, &mut found.borrowed, &mut found.proven] {
                drop_owned(all, &gone);
            }
            found.assumptions.retain(|a| gone.binary_search(&a.owner).is_err());
            found.headers.extend(new.headers);
            replace(&mut found.checked, &changed, new.bodies);
            (lost, around) = (gone, near);
            changed
        } else {
            let Some((changed, diags)) = timings.phase("check", || checked.recheck(asts, sources, &taken.bodies, left_out, noting.as_ref())) else {
                state.loaded.asts.truncate(first_piece);
                made = std::mem::replace(&mut state.loaded.sources, before.clone()).made;
                continue;
            };
            replace(&mut found.checked, &changed, diags);
            changed
        };
        timings.work(changed.len(), "bodies");
        let is_same = |u: &Unit| matches!(u.was, Was::Same(..));
        state.edited.items = taken.bodies.len() + taken.shape.iter().flatten().flatten().filter(|u| !is_same(u)).count();
        state.edited.only = only;
        state.edited.bytes = taken.regions.iter().map(|r| (r.hi - r.lo) as usize).sum();
        let found = &mut state.found;
        let in_region = |d: &Diag| taken.regions.iter().any(|r| r.lo <= d.span.lo && (d.span.lo < r.hi || d.span.lo == r.hi && before.files.iter().any(|f| f.base + f.text.len() as u32 == r.hi)));
        found.parsed.retain(|d| !in_region(d));
        found.parsed.extend(std::mem::take(&mut taken.parsed));
        let owned = [&found.headers, &found.checked, &found.borrowed, &found.proven].into_iter().flatten().map(|d| &d.1);
        if found.parsed.iter().chain(&found.expanded).chain(owned).any(|d| state.loaded.sources.would_add_a_use_elsewhere(d)) {
            return None;
        }
        if must_see_everything(&state.loaded.sources.unread, found) {
            return None;
        }
        if let (Some(read), Some(new)) = (&mut state.read, noting) {
            asking.choices = new.take_choices();
            read.renewed = Renewed { names: new.take_names(), gone: lost, changed: changed.clone(), headers: headers.clone(), regions: if is_reshaped { std::mem::take(&mut taken.regions) } else { vec![] }, ..Renewed::default() };
        }
        return Some((Remade { changed, reads_names: headers, around, is_reshaped }, taken));
    }
    None
}

fn replace(all: &mut Vec<(DefId, Diag)>, again: &[DefId], new: Vec<(DefId, Diag)>) {
    all.retain(|f| again.binary_search(&f.0).is_err());
    all.extend(new);
}

fn taken(to_keep: &mut Lowered, (built, lowered): (Built, Lowered)) -> Option<Built> {
    if matches!(lowered, Lowered::Program(_)) {
        *to_keep = lowered;
    }
    Some(built)
}

pub struct Job<'a> {
    pub o: &'a Options,
    pub project: &'a Project,
    pub files: &'a [(PathBuf, String)],
    pub texts: &'a Texts,
    pub ledger: Option<Recorded<'a>>,
    pub store: Option<&'a Store>,
    pub output: &'a Path,
}

const EMPTY_BLOCK: &str = "{};";

const PRETENDED_ITEM: &str = "fn pretended_item() {}\n\n";
const PRETENDED_CALL: &str = "pretended_item()\n";

#[derive(Clone, Copy)]
pub enum Pretended {
    Body,
    Item,
}

pub struct Typical {
    file: usize,
    body: usize,
    item: usize,
}
impl Typical {
    pub fn of(outlines: &[Outline], first_file: usize, sources: &SourceMap) -> Option<Typical> {
        let is_edited = |i: usize| sources.packages.is_alone() || sources.packages.owns(&sources.files[first_file + i].module);
        let (i, outline) = outlines.iter().enumerate().max_by_key(|(i, o)| (is_edited(*i) && o.typical_body().is_some(), o.bodies().count()))?;
        let (file, body) = (first_file + i, outline.typical_body()? + 1);
        let base = sources.files[file].base;
        Some(Typical { file, body: (body - base) as usize, item: outline.start_of_item(body).map_or(0, |start| (start - base) as usize) })
    }
}

fn pretended(text: &str, typical: &Typical, what: Pretended) -> String {
    let mut text = text.to_owned();
    match what {
        Pretended::Body => text.insert_str(typical.body, EMPTY_BLOCK),
        Pretended::Item => {
            text.insert_str(typical.body, PRETENDED_CALL);
            text.insert_str(typical.item, PRETENDED_ITEM);
        }
    }
    text
}

fn pretend_an_edit(state: &State, texts: &mut Changed, what: Pretended) {
    let Some(typical) = &state.typical else { return };
    let text = pretended(&state.loaded.sources.files[typical.file].text, typical, what);
    texts.changed = vec![(typical.file, text.into())];
}

pub fn try_out(job: &Job, state: &mut State, what: Pretended) {
    if state.found.proven.iter().any(|(_, d)| d.is_error()) {
        return;
    }
    dream_thir::ty::forget_the_recent();
    dream_parse::forget_the_recent();
    let mut stamps = vec![];
    if let Some(mut texts) = changed_files(state, job, &mut stamps) {
        pretend_an_edit(state, &mut texts, what);
        let _ = rebuild_with(job, state, texts, &mut Timings::start(false), &mut stamps, &Trails::default());
    }
}

#[derive(Default)]
struct Asking<'a> {
    cursor: Option<(&'a Path, usize)>,
    choices: Option<Choices>,
}
impl Asking<'_> {
    fn uses(&self, sources: &SourceMap) -> Uses {
        let place = self.cursor.and_then(|(path, at)| Some(sources.files.iter().rfind(|f| f.path == path)?.base + at as u32));
        place.map_or_else(Uses::default, |at| Uses::asking(sources.unsettled_all(at).collect()))
    }
}

pub fn look(job: &Job, state: &mut State, cursor: Option<(&Path, usize)>) -> Option<Option<Choices>> {
    let (mut stamps, mut timings) = (vec![], Timings::start(false));
    let texts = changed_files(state, job, &mut stamps)?;
    let form = foreign::form(job.o, &state.loaded.asts[state.first_file..]);
    let is_same = texts.changed.is_empty() && texts.vanished.is_empty() && !texts.others_changed;
    if form == Form::Library || !state.left_out.is_empty() || !is_same && state.found.expanded.iter().any(Diag::is_error) {
        return None;
    }
    dream_thir::ty::rank_from(state.checked.program().changeable.first, state.ranks.clone());
    if is_same {
        return Some(None);
    }
    let mut asking = Asking { cursor, choices: None };
    front(job, state, &mut stamps, &texts, &mut timings, &mut asking)?;
    Some(asking.choices)
}

pub fn rebuild(job: &Job, state: &mut State, timings: &mut Timings, stamps: &mut Vec<Stamp>) -> Result<Option<Built>, String> {
    if state.is_partly_read {
        state.loaded.sources.unread = Arc::new(Unread::of_a_part(FxHashMap::default(), state.not_checked));
    }
    let files = Trailed::new(job.o, job.project, &state.loaded.sources).files;
    let compared = timings.phase("compare", || if as_they_are(&files) == state.trails { changed_files(state, job, stamps) } else { None });
    let Some(texts) = compared else { return Ok(None) };
    let proofs = Trailed::new(job.o, job.project, &state.loaded.sources);
    let built = rebuild_with(job, state, texts, timings, stamps, &proofs.trails)?;
    let Some(built) = built else { return Ok(None) };
    let built = Ok(built);
    if job.store.is_some() {
        proofs.keep(job.o, &built)?;
    }
    built.map(Some)
}

pub fn in_another_mode(job: &Job, state: &mut State, timings: &mut Timings, stamps: &mut Vec<Stamp>) -> Result<Option<Built>, String> {
    if state.is_partly_read {
        state.loaded.sources.unread = Arc::new(Unread::of_a_part(FxHashMap::default(), state.not_checked));
    }
    let files = Trailed::new(job.o, job.project, &state.loaded.sources).files;
    let compared = timings.phase("compare", || if as_they_are(&files) == state.trails { changed_files(state, job, stamps) } else { None });
    let Some(texts) = compared.filter(|t| t.changed.is_empty() && t.vanished.is_empty() && !t.others_changed) else { return Ok(None) };
    if let Some(unread) = &texts.unread {
        state.not_checked = unread.not_checked;
        state.loaded.sources.unread = unread.clone();
    }
    dream_thir::ty::rank_from(state.checked.program().changeable.first, state.ranks.clone());
    state.loaded.sources.is_released = job.o.engine == Engine::Optimizing;
    state.of_another_mode = Some(std::mem::replace(&mut state.lowered, Lowered::Nothing));
    std::mem::forget(std::mem::take(&mut state.proofs));
    let State { loaded, checked, found, first_file, .. } = &mut *state;
    let loaded = &**loaded;
    let o = &foreign::formed(job.o, &loaded.asts[*first_file..], &loaded.sources)?;
    if o.target.form == Form::Library {
        return Ok(None);
    }
    let program = checked.program_mut();
    program.forget_what_was_proven();
    std::mem::forget((std::mem::take(&mut found.proven), std::mem::take(&mut found.assumptions), found.rights.take()));
    let mut judge = Judge { asts: &loaded.asts[*first_file..], sources: &loaded.sources, real: None, first: program.changeable.first.0 as usize, damage: Damage::default() };
    judge.text(found);
    let proofs = Trailed::new(job.o, job.project, &loaded.sources);
    let borrowed = std::mem::take(&mut found.borrowed);
    let whole = Whole { o, first_file: *first_file, tested: job.files.len(), loaded, store: job.store, output: job.output, keep: true, shows_at_once: true, project: Some(job.project), trails: Some(&proofs.trails) };
    let (built, proven, lowered, _) = whole.judged(job.ledger, program, judge, timings, found, |_, _| (borrowed, dream_borrow::Answers::default()), |_| {})?;
    (state.proofs, state.lowered) = (proven, lowered);
    state.is_broken = matches!(state.lowered, Lowered::Nothing);
    let built = Ok(built);
    if job.ledger.is_some() {
        proofs.keep(job.o, &built)?;
    }
    built.map(Some)
}

fn rebuild_with(job: &Job, state: &mut State, texts: Changed, timings: &mut Timings, stamps: &mut Vec<Stamp>, trails: &Trails) -> Result<Option<Built>, String> {
    let Job { ledger, store, output, .. } = *job;
    let form = foreign::form(job.o, &state.loaded.asts[state.first_file..]);
    if form == Form::Library {
        return Ok(None);
    }
    let own = &state.loaded.asts[state.first_file..];
    let names_cores = Some(std::mem::take(&mut state.names_cores)).filter(|n| n.len() == own.len()).unwrap_or_else(|| foreign::name_cores(own, &state.loaded.sources));
    let moves_tasks = names_cores.contains(&true);
    let o = &foreign::with_form(job.o, form, moves_tasks);
    if !(texts.changed.is_empty() && texts.vanished.is_empty() && !texts.others_changed) && state.found.expanded.iter().any(Diag::is_error) {
        return Ok(None);
    }
    let mut old = state.loaded.sources.as_written();
    let first_piece = state.loaded.asts.len();
    dream_thir::ty::rank_from(state.checked.program().changeable.first, state.ranks.clone());
    let (had_main, defs_before, had_tests) = (state.checked.program().main, state.checked.program().defs.len(), state.checked.program().tests.clone());
    let Some((Remade { mut changed, reads_names: headers, around, is_reshaped }, Taken { edits, numbers, shape, .. })) = front(job, state, stamps, &texts, timings, &mut Asking::default()) else { return Ok(None) };
    if job.project.merged().is_some() && is_reshaped && !imports_alike(state, &shape) {
        return Ok(None);
    }
    if foreign::form(job.o, &state.loaded.asts[state.first_file..]) != form || form == Form::Hosted && !speaks_c(state, &texts, &shape, first_piece) {
        return Ok(None);
    }
    if still_moves_tasks(state, &shape, &texts, &names_cores) != moves_tasks {
        return Ok(None);
    }
    let is_apart = |m: &crate::space::Merged| m.finds_apart(&state.found.headers) || m.is_apart_for_tests(o, &state.loaded, state.first_file);
    if job.project.merged().is_some_and(is_apart) {
        return Ok(None);
    }
    if crate::space::look_again(o, job.project, &state.checked, &state.loaded, state.first_file) {
        return Ok(Some(Built::Apart));
    }
    let State { loaded, checked, found, borrows, proofs, lowered, first_file, unfinished, read, left_out: left_out_before, .. } = state;
    let (asts, sources) = (&loaded.asts, &loaded.sources);
    (old.made, old.texts) = (sources.made.clone(), sources.texts.clone());
    let real = sources.as_written();
    let first = checked.program().changeable.first.0 as usize;
    let mut judge = Judge { asts: &asts[*first_file..], sources, real: Some(&real), first, damage: Damage::default() };
    judge.text(found);
    let program = checked.program_mut();
    let timings = std::cell::RefCell::new(timings);
    let with = |more: &[DefId]| {
        let mut all = [&changed[..], more].concat();
        all.sort_unstable();
        all.dedup();
        all
    };
    let mut borrowed = std::mem::take(&mut found.borrowed);
    let mut stale: FxHashSet<DefId> = FxHashSet::default();
    let mut trusted = vec![];
    let mut noticed = dream_borrow::Answers::default();
    let looked_at = with(unfinished);
    program.forget_what_rests_on(&looked_at, is_reshaped);
    let not_looked_at = proofs.not_looked_at_for(left_out_before);
    let prove = |program: &dream_thir::Program, left_out: &[DefId]| {
        let cache = store.map(Proofs);
        proofs.redo(program, &[&with(left_out)[..], left_out_before, &not_looked_at].concat(), is_reshaped.then_some(&around), prove_options(o, loaded, first), &|p, d| asks_what_it_trusts(o, sources, p, d), cache.as_ref().map(|p| p as _), Some(trails))
    };
    let ahead = std::cell::Cell::new(None);
    let judged = judge.bodies(
        program,
        found,
        Some(&looked_at),
        |program, left_out| {
            let mut t = timings.borrow_mut();
            let changed = with(left_out);
            let is_large = changed.len() <= MOST_PROVEN_AHEAD && changed.iter().filter_map(|d| program.body(*d)).any(|b| b.exprs.len() > WORTH_PROVING_AHEAD);
            let (again, new) = t.phase("borrow", || {
                let borrow = || borrows.redo(program, &changed, &around);
                if is_large {
                    let (checked, proven) = dream_base::par::both(borrow, || dream_base::crash::catch(|| prove(program, left_out)));
                    ahead.set(proven.ok().map(|proven| (left_out.to_vec(), proven)));
                    checked
                } else {
                    borrow()
                }
            });
            t.work(again.len(), "bodies");
            noticed = new.noticed;
            replace(&mut borrowed, &again, new.diags);
            if let Some(read) = read {
                (read.renewed.borrowed, read.renewed.moves) = (again, new.moves);
            }
            borrowed
        },
        |program, left_out, found| {
            let changed = with(left_out);
            stale.extend(&changed);
            let mut t = timings.borrow_mut();
            let redone = t.phase("prove", || ahead.take().filter(|a| a.0 == left_out).map_or_else(|| prove(program, left_out), |a| a.1))?;
            t.work(redone.stats.checks as usize, "checks");
            trusted = redone.trusted;
            if let Some(unlawful) = redone.unlawful {
                program.unlawful = unlawful;
            }
            let mut again = changed;
            let mut diags = vec![];
            for (d, proof) in redone.proofs {
                again.push(d);
                diags.extend(proof.diags.into_iter().map(|x| (d, x)));
                found.assumptions.retain(|a| a.owner != d);
                found.assumptions.extend(proof.assumptions);
                if let (Some(new), Some(old)) = (&proof.law, program.laws.get(&d))
                    && (d.0 as usize) < defs_before
                    && (new.proven != old.proven || new.shapes != old.shapes || new.shapes.iter().any(|s| s.kind.has_a_value()))
                {
                    return None;
                }
                if let (Some(new), true) = (proof.law, d.0 as usize >= defs_before) {
                    program.laws.insert(d, new);
                }
                let Some(body) = program.bodies[d].as_mut() else { continue };
                if body.facts != proof.facts {
                    body.facts = proof.facts;
                    stale.insert(d);
                }
            }
            again.sort_unstable();
            replace(&mut found.proven, &again, diags);
            Some(())
        },
    );
    let Some(Judged { failed, .. }) = judged else { return Ok(None) };
    let timings = timings.into_inner();
    let looked_at = [&changed[..], left_out_before].concat();
    let only_bodies = !is_reshaped && headers.is_empty() && !failed;
    let unassumed = if failed { vec![] } else { keep_ledger(ledger, program, (&loaded.asts, sources), (&found.assumptions, &trusted), o, &mut found.rights, only_bodies.then_some(&looked_at))? };
    if failed {
        found.rights = None;
    }
    if failed || judge.hold(unassumed) {
        return Ok(Some(Built::Nothing));
    }
    changed = with(&stale.iter().copied().collect::<Vec<_>>());
    let to_keep = lowered;
    let whole = Whole { o, first_file: 0, tested: 0, loaded, store, output, keep: false, shows_at_once: false, project: None, trails: None };
    if program.main.is_some() != had_main.is_some() {
        return whole.lower(program, noticed, sources, first, timings).map(|b| taken(to_keep, b));
    }
    let mut reads: Vec<Read> = changed.iter().map(|d| Read::body(*d)).chain(around.iter().map(|d| Read::around(*d))).collect();
    if program.main != had_main {
        reads.extend(had_main.iter().flat_map(|d| [Read::body(*d), Read::around(*d)]));
    }
    if program.tests != had_tests {
        reads.push(Read::tests());
    }
    let tell = |warnings: Vec<Diag>| {
        diagnostics::separate();
        diagnostics::hold(warnings.into_iter().map(|d| d.settled(sources)).collect(), &real);
    };
    let mut generated = match std::mem::replace(to_keep, Lowered::Nothing) {
        Lowered::Program(generated) => ManuallyDrop::new(generated),
        Lowered::Checked(kept) => {
            if let Some(warnings) = timings.phase("lower", || kept.redo(program, std::mem::take(&mut noticed), sources, o.target, &changed, &headers, &reads, only_bodies)) {
                tell(warnings);
                return Ok(Some(Built::Printed));
            }
            return whole.lower(program, noticed, sources, first, timings).map(|b| taken(to_keep, b));
        }
        Lowered::Nothing => return whole.lower(program, noticed, sources, first, timings).map(|b| taken(to_keep, b)),
    };

    let Generated { module, code, pieces, lowered, optimized } = &mut **generated;
    let place_differs = |at: u32| match (old.loc(at), sources.loc(at)) {
        (Some(a), Some(b)) => a.line != b.line || a.file.path.as_os_str() != b.file.path.as_os_str(),
        (a, b) => a.is_some() != b.is_some(),
    };
    let mut last = None;
    let kept = lowered;
    for at in kept.lines() {
        if last.replace(at) != Some(at) && place_differs(at) {
            reads.push(Read::line(at));
        }
    }
    let Some(lowered) = timings.phase("lower", || kept.redo(program, &generate::WithShaders::of(program, whole.store), std::mem::take(&mut noticed), sources, lower_options(o, program), module, &reads, &headers, only_bodies, optimized.is_some())) else { return Ok(None) };
    let functions = lowered.functions;
    timings.work(functions.len(), "functions");
    for (f, body) in &functions {
        verify(|| dream_ir::verify::function(module, body).map_err(|e| format!("in {}: {e}", module.decls[*f].name)))?;
    }
    let link = || {
        let changed: Vec<FuncId> = match (optimized, lowered.order) {
            (Some(optimized), Some((functions_in_order, globals))) => {
                let order = dream_opt::Order { functions: functions_in_order, globals };
                let again = timings.phase("optimize", || optimized.redo(module, &generate::opt_options(o), functions, &order));
                let changed = timings.phase("codegen", || backend::optimized_again(module, optimized, &again, code, o.target, o.cpu.get(), o.small));
                timings.work(changed.len(), "functions");
                backend::keep_promises(module, o.target, o.engine, code)?;
                changed
            }
            _ => {
                let again = timings.phase("codegen", || backend::compile_again(module, o.target, o.cpu, &functions));
                code.resize_with(module.decls.len(), || None);
                for ((f, _), c) in functions.iter().zip(again) {
                    code[f.0 as usize] = Some(c);
                }
                functions.iter().map(|f| f.0).collect()
            }
        };
        let linked = Linked::of(o, module, output)?;
        let made = Program { target: o.target, module, code, cut: &[], sources, needs: linked.needs() };
        timings.phase("index", || pieces.update(&made, &changed, &edits, lowered.renamed || is_reshaped || !headers.is_empty(), numbers));
        let stamp = generate::link(o, &made, pieces, output, timings)?;
        Ok((stamp, generate::is_built_anew_as_fast(o, &made, output, timings)?))
    };
    let made: Result<_, String> = link();
    if made.as_ref().is_ok_and(|m| m.1) {
        return whole.lower(program, noticed, sources, first, timings).map(|b| taken(to_keep, b));
    }
    tell(lowered.warnings);
    let (made, _) = made?;
    if o.command == Command::Test && job.project.is_of_all() {
        timings.phase("tests", || tested::note(o, checked.program(), &lowered.tests, module, code, &made))?;
    }
    if debugger::watches(o) {
        *to_keep = Lowered::Program(ManuallyDrop::into_inner(generated));
    }
    Ok(Some(Built::Program(made)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_pretended_edit_leaves_a_program_that_can_be_read() {
        for text in ["fn main() { f(1) }\n", "fn main() {}\n", "fn main() {\n    f(1)\n}\n", "fn f(x: i32) -> i32 { -x }\n", "fn f() -> (i32, i32) { (1, 2) }\n", "fn f() -> [i32; 1] {\n    [1]\n}\n"] {
            for what in [Pretended::Body, Pretended::Item] {
                let new = pretended(text, &Typical { file: 0, body: text.find('{').unwrap() + 1, item: 0 }, what);
                let mut sources = SourceMap::default();
                let id = sources.add("a.dream", "a", new.as_str());
                let (_, diags) = dream_parse::parse_whole(id, sources.file(id));
                assert!(diags.is_empty(), "{new}: {}", diags[0].msg);
            }
        }
    }
}
