use crate::backend;
use crate::cli::Options;
use crate::damage::Damage;
use crate::driver::{Built, Proofs, keep_ledger, lower_options, prove_options, verify, without_owners};
use crate::modules::Stamp;
use crate::outline::{Change, Edited};
use crate::state::{Found, State};
use crate::timing::Timings;
use crate::{diagnostics, generate};
use dream_base::source::MADE;
use dream_base::{Diag, FileId, FxHashSet, SourceMap};
use dream_ir::FuncId;
use dream_link::{Edit, Program};
use dream_sema::Rewritten;
use dream_store::Store;
use dream_thir::DefId;
use dream_thir::reads::Read;
use std::io::Read as _;
use std::path::Path;
use std::sync::Arc;

struct Shown<'a> {
    sources: &'a SourceMap,
    real: SourceMap,
    waiting: Vec<Vec<Diag>>,
}
impl Shown<'_> {
    fn add(&mut self, diags: &[Diag]) -> bool {
        if diags.is_empty() {
            return false;
        }
        self.waiting.push(diags.iter().map(|d| d.clone().settled(self.sources)).collect());
        self.waiting.last().unwrap().iter().any(Diag::is_error)
    }
    fn report(&mut self) {
        self.waiting.drain(..).for_each(|w| _ = diagnostics::hold(w, &self.real));
        diagnostics::release();
    }
}

fn read_text(path: &Path) -> Option<Arc<str>> {
    let mut file = std::fs::File::open(path).ok()?;
    let mut text: Arc<[u8]> = std::iter::repeat_n(0, file.metadata().ok()?.len() as usize).collect();
    file.read_exact(Arc::get_mut(&mut text)?).ok()?;
    std::str::from_utf8(&text).ok()?;
    let at_end = file.read(&mut [0]).ok()? == 0;
    at_end.then(|| unsafe { Arc::from_raw(Arc::into_raw(text) as *const str) })
}

fn changed_files(state: &State, stamps: &mut Vec<Stamp>) -> Option<Vec<(usize, Arc<str>)>> {
    let mut changed: Vec<(usize, Arc<str>)> = vec![];
    let read = state.loaded.sources.package.stamps();
    if read.iter().any(|s| state.may_have_changed(s)) {
        return None;
    }
    for s in &state.loaded.stamps {
        if !state.may_have_changed(s) {
            stamps.push(s.clone());
            continue;
        }
        let now = Stamp::of(&s.path);
        let file = state.loaded.sources.files.iter().skip(state.first_file).position(|f| f.path == s.path);
        let unchanged = now == *s && now.state.is_none();
        stamps.push(now);
        if unchanged {
            continue;
        }
        let file = file? + state.first_file;
        if !changed.iter().any(|c| c.0 == file) {
            changed.push((file, read_text(&s.path)?));
        }
    }
    changed.retain(|(i, text)| state.loaded.sources.files[*i].text != *text);
    changed.sort_by_key(|c| c.0);
    Some(changed)
}

fn take_in(state: &mut State, changed: Vec<(usize, Arc<str>)>) -> Option<(Vec<Rewritten>, Vec<Edit>)> {
    let State { loaded, outlines, first_file, .. } = state;
    let crate::modules::Loaded { sources, asts, .. } = &mut **loaded;
    let mut files = sources.files.clone();
    for (i, text) in changed {
        files[i].text = text;
    }
    let old_end = sources.end();
    for i in *first_file..files.len() {
        files[i].base = SourceMap::end_of(&files[..i]);
    }
    let mut next = old_end.max(SourceMap::end_of(&files)) + 1;
    let (mut moves, mut later, mut bodies, mut edits) = (vec![], vec![], vec![], vec![]);
    for i in *first_file..files.len() {
        let edited = Edited { id: FileId(i as u32), outline: &outlines[i - *first_file], old: &sources.files[i], new: files[i].text.clone(), new_base: files[i].base };
        let (Change { ast, bodies: found, edit }, end) = edited.change(next, &mut moves, &mut later)?;
        next = end;
        edits.extend(edit);
        if !found.is_empty() {
            bodies.extend(found.into_iter().map(|w| Rewritten { def: w.def, ast: asts.len(), item: w.item, header: w.header }));
            asts.push(ast);
        }
    }
    if next >= MADE {
        return None;
    }
    moves.extend(later);
    sources.files = files;
    sources.moves = moves;
    Some((bodies, edits))
}

fn replace(all: &mut Vec<(DefId, Diag)>, again: &[DefId], new: Vec<(DefId, Diag)>) {
    all.retain(|f| again.binary_search(&f.0).is_err());
    all.extend(new);
}

pub fn rebuild(o: &Options, state: &mut State, ledger: &Path, store: &Store, output: &Path, timings: &mut Timings, stamps: &mut Vec<Stamp>) -> Result<Option<Built>, String> {
    let Some(edited) = timings.phase("compare", || changed_files(state, stamps)) else { return Ok(None) };
    let old = SourceMap { files: state.loaded.sources.files.clone(), ..SourceMap::default() };
    let Some((rewritten, edits)) = timings.phase("parse", || take_in(state, edited)) else { return Ok(None) };
    timings.work(rewritten.len(), "bodies");
    let State { loaded, checked, module, code, pieces, found, borrows, proofs, lowered, optimized, first_file, .. } = state;
    let (asts, sources) = (&loaded.asts, &loaded.sources);
    let real = SourceMap { files: sources.files.clone(), ..SourceMap::default() };
    let mut shown = Shown { sources, real, waiting: vec![] };
    let Found { parsed, expanded, checked: in_types, borrowed, proven, assumptions } = found;
    shown.add(parsed);
    shown.add(expanded);

    let Some((mut changed, diags)) = timings.phase("check", || checked.recheck(asts, sources, &rewritten)) else { return Ok(None) };
    timings.work(changed.len(), "bodies");
    let tops: Vec<u32> = rewritten.iter().filter_map(|r| Some(asts[r.ast].tokens.first()?.span().lo)).collect();
    if diags.iter().any(|(_, d)| d.fix.iter().any(|(s, _)| tops.contains(&s.lo) && s.hi == s.lo)) {
        return Ok(None);
    }
    let headers: Vec<DefId> = rewritten.iter().filter(|r| r.header).map(|r| r.def).collect();
    replace(in_types, &changed, diags);
    let settled = without_owners(in_types).into_iter().map(|d| d.settled(sources)).collect();
    shown.waiting.push(dream_sema::arrange(settled, &shown.real));
    let program = checked.program_mut();
    let mut damage = Damage::default();
    damage.add(in_types.iter().map(|f| &f.1), &asts[*first_file..], sources);
    if !damage.is_empty() {
        let users: Vec<DefId> = program.defs.ids().skip(program.changeable.first.0 as usize).collect();
        changed.extend(damage.leave_out(program, users.into_iter()));
        changed.sort_unstable();
        changed.dedup();
    }
    let (again, diags) = timings.phase("borrow", || borrows.redo(program, &changed));
    timings.work(again.len(), "bodies");
    replace(borrowed, &again, diags);
    shown.add(&without_owners(borrowed));
    if borrowed.iter().any(|f| f.1.is_error()) {
        damage.add(borrowed.iter().map(|f| &f.1), &asts[*first_file..], sources);
        let owners: Vec<DefId> = borrowed.iter().map(|f| f.0).collect();
        changed.extend(damage.leave_out(program, owners.into_iter()));
        changed.sort_unstable();
        changed.dedup();
    }
    let mut stale: FxHashSet<DefId> = changed.iter().copied().collect();
    let options = prove_options(o, program.changeable.first.0 as usize);
    let Some(redone) = timings.phase("prove", || proofs.redo(program, &changed, options, Some(&Proofs(store)))) else { return Ok(None) };
    timings.work(redone.stats.checks as usize, "checks");
    let mut again: Vec<DefId> = changed.clone();
    let mut diags = vec![];
    for (d, proof) in redone.proofs {
        again.push(d);
        diags.extend(proof.diags.into_iter().map(|x| (d, x)));
        assumptions.retain(|a| a.owner != d);
        assumptions.extend(proof.assumptions);
        if let (Some(new), Some(old)) = (proof.law, program.laws.get(&d))
            && (new.proven != old.proven || new.shapes != old.shapes || new.shapes.iter().any(|s| s.kind.has_a_value()))
        {
            return Ok(None);
        }
        let Some(body) = program.bodies[d].as_mut() else { continue };
        if body.facts != proof.facts {
            body.facts = proof.facts;
            stale.insert(d);
        }
    }
    again.sort_unstable();
    replace(proven, &again, diags);
    damage.forget_caused(program, proven);
    let failed = shown.add(&without_owners(proven)) || !damage.is_empty();
    if failed || shown.add(&keep_ledger(ledger, program, assumptions, o)?) {
        shown.report();
        return Ok(Some(Built::Nothing));
    }

    let mut reads: Vec<Read> = stale.into_iter().map(Read::body).collect();
    let line_of = |s: &SourceMap, at: u32| s.loc(at).map(|l| l.line);
    let mut last = None;
    for at in lowered.lines() {
        if last.replace(at) != Some(at) && line_of(&old, at) != line_of(sources, at) {
            reads.push(Read::line(at));
        }
    }
    let Some(lowered) = timings.phase("lower", || lowered.redo(program, sources, lower_options(o), module, &reads, &headers, optimized.is_some())) else { return Ok(None) };
    let functions = lowered.functions;
    timings.work(functions.len(), "functions");
    shown.report();
    for (f, body) in &functions {
        verify(|| dream_ir::verify::function(module, body).map_err(|e| format!("in {}: {e}", module.decls[*f].name)))?;
    }
    let changed: Vec<FuncId> = match (optimized, lowered.order) {
        (Some(optimized), Some((functions_in_order, globals))) => {
            let order = dream_opt::Order { functions: functions_in_order, globals };
            let again = timings.phase("optimize", || optimized.redo(module, &generate::opt_options(o), functions, &order));
            let changed = timings.phase("codegen", || backend::optimized_again(module, optimized, &again, code, o.target, o.cpu.get()));
            timings.work(changed.len(), "functions");
            changed
        }
        _ => {
            let again = timings.phase("codegen", || backend::compile_again(module, o.target, &functions));
            code.resize_with(module.decls.len(), || None);
            for ((f, _), c) in functions.iter().zip(again) {
                code[f.0 as usize] = Some(c);
            }
            functions.iter().map(|f| f.0).collect()
        }
    };
    let program = Program { target: o.target, module, code, sources };
    timings.phase("index", || pieces.update(&program, &changed, &edits, lowered.renamed || !headers.is_empty()));
    generate::link(o, &program, pieces, output, timings).map(|program| Some(Built::Program(program)))
}
