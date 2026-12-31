mod apply;
mod compile;
mod declared;
pub mod elsewhere;
mod eval;
mod formats;
mod iter;
mod native;
mod numbers;
mod ops;
mod quote;
mod reflect;
mod settle;
#[cfg(test)]
mod tests;
mod types;
mod value;
mod world;

pub use apply::{called, snake};
use apply::{Batch, FileState, Outcome, Prepared};
use dream_ast::{ItemId, Sheet, Token};
use dream_base::alloc::on_a_heap_used_again;
use dream_base::source::MADE;
use dream_base::par::{par_convert, par_map, par_map_large};
use dream_base::{Diag, FileId, FxHashMap, FxHashSet, SourceMap, Span, Symbol};
use eval::Evaluator;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use world::{Layer, World};

pub use eval::Limits;
pub use formats::{Functions, Piece, with_functions};
pub use numbers::Numbers;
pub use world::InVain;

pub const MAX_DEPTH: u32 = 128;
pub const MAX_EXPANSIONS: usize = 1 << 20;
pub const MAX_TOKENS: usize = 1 << 23;

#[derive(Clone, Copy)]
pub struct Options {
    pub fuel: i64,
    pub memory: i64,
    pub record: bool,
}
impl Default for Options {
    fn default() -> Options {
        Options { fuel: 400_000_000, memory: 1 << 29, record: false }
    }
}

pub struct Expansion {
    pub name: Symbol,
    pub file: FileId,
    pub site: Span,
    pub depth: u32,
    pub tokens: Vec<Token>,
}
impl Expansion {
    pub fn text(&self) -> String {
        dream_base::written::render_indented(&self.tokens)
    }
}
#[derive(Default)]
pub struct Expanded {
    pub diags: Vec<Diag>,
    pub expansions: Vec<Expansion>,
    pub count: usize,
    pub looked_into: Vec<(u32, ItemId)>,
    pub missed: Vec<u32>,
    pub uses_read: Vec<u32>,
    pub looked_up: FxHashSet<Symbol>,
    pub in_vain: FxHashSet<InVain>,
    pub named: FxHashSet<Symbol>,
    pub has_waited: bool,
}

pub fn expand(asts: &mut [Sheet], sm: &mut SourceMap) -> Vec<Diag> {
    expand_with(asts, sm, &Known::default(), Options::default()).diags
}

#[derive(Clone, Default)]
pub struct Known(Layer);
impl Known {
    pub fn new(asts: &[Sheet], sm: &SourceMap) -> Known {
        Known(World::new(asts, sm, &Layer::default(), None).into_layer())
    }
    pub fn asts_with<'a>(&'a self, asts: &'a [Sheet], name: Symbol) -> impl Iterator<Item = &'a Sheet> {
        asts.iter().enumerate().rev().filter(move |(i, _)| self.0.may_have(*i, name)).map(|(_, a)| a)
    }
}

pub struct Written(Layer);
impl Written {
    pub fn new(asts: &[Sheet], sm: &SourceMap, known: &Known) -> Written {
        Written(World::written_layer(asts, sm, &known.0))
    }
}

pub fn expand_with(asts: &mut [Sheet], sm: &mut SourceMap, known: &Known, o: Options) -> Expanded {
    expand_what_changed(asts, sm, known, None, o)
}

pub fn expand_what_changed(asts: &mut [Sheet], sm: &mut SourceMap, known: &Known, written: Option<(&Written, &[bool])>, o: Options) -> Expanded {
    let written = written.map(|(w, is_anew)| (&w.0, is_anew));
    let mut out = Expanded::default();
    let mut work: Vec<FileState> = first_states(asts, known.0.files());
    let mut asleep: Vec<FileState> = vec![];
    let mut may_be_made = false;
    let mut has_failed = false;
    let mut depth = 0;
    loop {
        let settled = work.is_empty();
        if settled {
            wake(&mut asleep, &mut work, |s| std::mem::take(&mut s.waiting));
            if work.is_empty() {
                break;
            }
        }
        depth += 1;
        if depth > MAX_DEPTH {
            for s in &work {
                let site = s.sites[0].span(&asts[s.file as usize]);
                out.diags.push(Diag::error("E0313", site, format!("macros expand into macros more than {MAX_DEPTH} levels deep")));
            }
            break;
        }
        out.count += work.iter().map(|w| w.sites.len()).sum::<usize>();
        if out.count > MAX_EXPANSIONS {
            let site = work[0].sites[0].span(&asts[work[0].file as usize]);
            out.diags.push(Diag::error("E0313", site, format!("this program needs more than {MAX_EXPANSIONS} macro expansions")));
            break;
        }
        let at = work[0].sites[0].span(&asts[work[0].file as usize]);
        let mut round = Round::default();
        let results = loop {
            let mut world = World::new(asts, sm, &known.0, written);
            world.is_settled = settled;
            if round.files.is_empty() {
                work.iter_mut().for_each(|s| s.prepare(&world));
                asleep.extend(work.extract_if(.., |s| s.sites.is_empty()));
                round = Round::new(std::mem::take(&mut work));
            }
            let is_too_much = !round.run(&world, &o);
            out.missed.extend(world.missed());
            out.uses_read.extend(world.uses_read());
            out.in_vain.extend(world.looked_for_in_vain());
            out.named.extend(world.names_of_types());
            let wanted = world.wanted();
            if wanted.is_empty() {
                let results = if is_too_much { None } else { Some(round.finish(&world)) };
                out.looked_into.extend(world.looked_into().into_iter().map(|r| (r.file, r.item)));
                break results;
            }
            out.looked_into.extend(world.looked_into().into_iter().map(|r| (r.file, r.item)));
            wanted.into_iter().for_each(|((path, module), text)| sm.add_text(path, module, text));
        };
        work = vec![];
        let results = results.map(|prepared| attach_all(asts, prepared, depth, &o));
        let Some(results) = results else {
            out.diags.push(Diag::error("E0313", at, format!("macros make more than {MAX_TOKENS} tokens of code")).note("each expansion makes more macro calls, or the code of one is very large"));
            break;
        };
        let mut made_macros = false;
        for Outcome { made, made_macros: more, lost_items, is_special, state, diags, expansions, .. } in results {
            out.looked_up.extend(&state.names.looked_up);
            made_macros |= more;
            out.missed.extend(Some(state.file).filter(|_| is_special));
            may_be_made |= lost_items;
            if !made.is_empty() {
                Arc::make_mut(&mut sm.made).extend(made);
            }
            out.diags.extend(diags.into_iter().filter(|_| !has_failed));
            out.expansions.extend(expansions);
            if !state.is_done() {
                asleep.push(state);
            }
        }
        if has_failed {
            break;
        }
        if out.diags.iter().any(Diag::is_error) {
            has_failed = true;
            may_be_made |= made_macros || asleep.iter().flat_map(|s| s.sites.iter().chain(&s.waiting)).any(|s| s.may_make_macros());
            for s in &mut asleep {
                std::mem::take(&mut s.sites).into_iter().for_each(|site| apply::silence(&mut asts[s.file as usize], site));
            }
            continue;
        }
        wake(&mut asleep, &mut work, |s| {
            let known = if made_macros { std::mem::take(&mut s.unknown).into_iter().map(|u| u.site).collect() } else { vec![] };
            [std::mem::take(&mut s.sites), known].concat()
        });
    }
    asleep.append(&mut work);
    asleep.sort_by_key(|s| s.file);
    let missing = |d: &Diag| d.code == "E0314";
    may_be_made |= asleep.iter().flat_map(|s| &s.unknown).any(|u| u.site.may_make_macros() && u.diag.as_ref().is_some_and(|d| !missing(d)));
    if !may_be_made && asleep.iter().flat_map(|s| &s.unknown).any(|u| u.wanted.is_some()) {
        tell_where(&World::new(asts, sm, &known.0, written), &mut asleep);
    }
    for s in &asleep {
        let sites = s.sites.iter().chain(&s.waiting).chain(s.unknown.iter().filter(|u| u.diag.is_some()).map(|u| &u.site));
        sites.for_each(|site| apply::silence(&mut asts[s.file as usize], *site));
        if may_be_made {
            s.unknown.iter().for_each(|u| apply::silence(&mut asts[s.file as usize], u.site));
        }
    }
    let unknown = asleep.into_iter().flat_map(|s| s.unknown).filter_map(|u| u.diag);
    out.diags.extend(unknown.filter(|d| !may_be_made || !missing(d)));
    out
}

fn tell_where(world: &World, asleep: &mut [FileState]) {
    for s in asleep {
        let here = world::ModId(s.file);
        let mut found: FxHashMap<elsewhere::Wanted, Vec<String>> = FxHashMap::default();
        for u in &mut s.unknown {
            if let (Some(wanted), Some(d)) = (u.wanted, &mut u.diag) {
                let paths = found.entry(wanted).or_insert_with(|| world.elsewhere(here, wanted));
                *d = elsewhere::with_the_way_to(world, here, wanted, paths, d.clone());
            }
        }
    }
}

fn wake(asleep: &mut Vec<FileState>, work: &mut Vec<FileState>, sites: impl Fn(&mut FileState) -> Vec<apply::Site>) {
    for mut s in std::mem::take(asleep) {
        s.sites = sites(&mut s);
        if s.sites.is_empty() { &mut *asleep } else { &mut *work }.push(s);
    }
    work.sort_by_key(|s| s.file);
}

pub fn expand_pieces(asts: &mut [Sheet], sm: &mut SourceMap, known: &Known, written: Option<&Written>, roots: &world::Roots, settled: &world::Roots, pieces: &[usize]) -> Option<Expanded> {
    let first = known.0.files() + roots.len();
    let mut work: Vec<FileState> = first_states(asts, first);
    let mut asleep: Vec<FileState> = vec![];
    let mut out = Expanded { count: work.iter().map(|w| w.sites.len()).sum(), ..Expanded::default() };
    for depth in 1..=MAX_DEPTH {
        let is_settled = work.is_empty();
        if is_settled {
            wake(&mut asleep, &mut work, |s| std::mem::take(&mut s.waiting));
            if work.is_empty() {
                return Some(out);
            }
        }
        let all;
        let roots = if depth == 1 {
            roots
        } else {
            out.has_waited = true;
            all = with_what_was_made(asts, first, settled, pieces);
            &all
        };
        let results = one_round(asts, sm, known, written, roots, pieces, std::mem::take(&mut work), is_settled)?;
        for Outcome { made, state, diags, is_special, takes_from_afar, .. } in attach_all(asts, results, depth, &Options::default()) {
            if is_special || takes_from_afar || state.unknown.iter().any(|u| u.diag.is_some()) {
                return None;
            }
            if !made.is_empty() {
                Arc::make_mut(&mut sm.made).extend(made);
            }
            out.diags.extend(diags);
            asleep.push(state);
        }
        wake(&mut asleep, &mut work, |s| std::mem::take(&mut s.sites));
    }
    None
}

fn with_what_was_made(asts: &[Sheet], first: usize, settled: &world::Roots, pieces: &[usize]) -> Vec<Option<Vec<(u32, ItemId)>>> {
    let is_there = |(ast, item): &&(u32, ItemId)| (*ast as usize) < first || asts[*ast as usize].root.contains(item);
    let mut all: Vec<Option<Vec<(u32, ItemId)>>> = settled.iter().map(|units| Some(units.as_ref()?.iter().filter(is_there).copied().collect())).collect();
    for (i, of) in pieces.iter().enumerate() {
        let a = &asts[first + i];
        let is_made = |item: &&ItemId| a.items[**item].tokens.end as usize > a.written;
        all[*of].get_or_insert_default().extend(a.root.iter().filter(is_made).map(|item| ((first + i) as u32, *item)));
    }
    all
}

fn one_round(asts: &[Sheet], sm: &mut SourceMap, known: &Known, written: Option<&Written>, roots: &world::Roots, pieces: &[usize], mut work: Vec<FileState>, is_settled: bool) -> Option<Vec<apply::Prepared>> {
    let mut round = Round::default();
    loop {
        let mut world = World::of_pieces(asts, sm, &known.0, written.map(|w| &w.0), roots, pieces);
        if is_settled {
            world.settle(roots, pieces);
        }
        if round.files.is_empty() {
            work.iter_mut().for_each(|s| s.prepare(&world));
            work.retain(|s| !s.sites.is_empty());
            round = Round::new(std::mem::take(&mut work));
        }
        let is_too_much = !round.run(&world, &Options::default());
        let wanted = world.wanted();
        if wanted.is_empty() {
            return if is_too_much { None } else { Some(round.finish(&world)) };
        }
        for ((path, module), text) in wanted {
            if !sm.has_room_for(&text) {
                return None;
            }
            sm.add_text(path, module, text);
        }
    }
}

const BATCH: usize = 32;

struct FileWork {
    state: FileState,
    batches: Vec<Mutex<Option<Batch>>>,
}

#[derive(Default)]
struct Round {
    files: Vec<FileWork>,
    starts: Vec<usize>,
    runaway: apply::Runaway,
}

fn first_states(asts: &[Sheet], first: usize) -> Vec<FileState> {
    let of: Vec<usize> = (first..asts.len()).filter(|i| !asts[*i].sites.is_empty()).collect();
    let all = par_map(of.len(), 1, |i| FileState::first(of[i] as u32, &asts[of[i]]));
    all.into_iter().filter(|s| !s.sites.is_empty()).collect()
}

fn attach_all(asts: &mut [Sheet], prepared: Vec<Prepared>, depth: u32, o: &Options) -> Vec<Outcome> {
    let mut left = asts;
    let mut first = 0;
    let work: Vec<(&mut Sheet, Prepared)> = prepared.into_iter().map(|p| {
        let at = p.state.file as usize;
        let (sheet, rest) = std::mem::take(&mut left)[at - first..].split_first_mut().expect("the files are in order");
        (left, first) = (rest, at + 1);
        (sheet, p)
    }).collect();
    par_convert(work, 1, |_, (sheet, p)| {
        let was_folded = sheet.is_folded();
        let done = apply::attach(sheet, p, depth, o);
        if was_folded {
            sheet.fold();
        }
        done
    })
}

impl Round {
    fn new(work: Vec<FileState>) -> Round {
        let starts = work.iter().scan(0, |at, s| Some(std::mem::replace(at, *at + s.sites.len()))).collect();
        let of = |s: FileState| FileWork { batches: s.sites.chunks(BATCH).map(|_| Mutex::default()).collect(), state: s };
        Round { files: work.into_iter().map(of).collect(), starts, runaway: apply::Runaway::default() }
    }

    fn run(&mut self, world: &World, o: &Options) -> bool {
        let Round { files, starts, runaway } = &*self;
        let is_open = |f: usize, b: usize| files[f].batches[b].lock().unwrap().is_none();
        let jobs: Vec<(usize, usize)> = files.iter().enumerate().flat_map(|(f, w)| (0..w.batches.len()).map(move |b| (f, b))).filter(|(f, b)| is_open(*f, *b)).collect();
        let threads = dream_base::par::threads().min(jobs.len());
        let next = AtomicUsize::new(0);
        let done = files.iter().flat_map(|f| &f.batches).map(|b| b.lock().unwrap().as_ref().map_or(0, Batch::size)).sum::<usize>();
        let end = AtomicUsize::new(world.sm.end_of_made() as usize + done);
        let is_too_much = |end: usize| end - MADE as usize > MAX_TOKENS;
        let wants_a_text = AtomicBool::new(false);
        dream_base::stack::on_threads("expand", eval::STACK_SIZE, threads, || {
            on_a_heap_used_again(|| {
                let mut ev = Evaluator::new(world);
                while !is_too_much(end.load(Ordering::Relaxed))
                    && let Some(&(f, b)) = jobs.get(next.fetch_add(1, Ordering::Relaxed))
                {
                    let file = &files[f];
                    let batch = apply::evaluate(&mut ev, &file.state, b * BATCH..((b + 1) * BATCH).min(file.state.sites.len()), o, starts[f], runaway);
                    end.fetch_add(batch.size(), Ordering::Relaxed);
                    if ev.wants_a_text {
                        wants_a_text.store(true, Ordering::Relaxed);
                    } else {
                        *file.batches[b].lock().unwrap() = Some(batch);
                    }
                }
            })
        });
        if wants_a_text.into_inner() && self.runaway.is_noted() {
            self.runaway = apply::Runaway::default();
            self.files.iter().flat_map(|f| &f.batches).for_each(|b| *b.lock().unwrap() = None);
        }
        !is_too_much(end.into_inner())
    }

    fn finish(self, world: &World) -> Vec<Prepared> {
        let mut position = world.sm.end_of_made() as usize;
        let runaway = &self.runaway;
        let evaluated: Vec<_> = self
            .files
            .into_iter()
            .zip(self.starts)
            .map(|(f, start)| {
                let all = f.state.sites.len();
                let batches: Vec<Batch> = f.batches.into_iter().enumerate().map(|(i, b)| apply::without_later(b.into_inner().unwrap().unwrap_or_default(), world, &f.state, i * BATCH..((i + 1) * BATCH).min(all), start, runaway)).collect();
                let first = position;
                position += batches.iter().map(Batch::size).sum::<usize>();
                Mutex::new(Some((f.state, batches, first as u32)))
            })
            .collect();
        par_map_large(evaluated.len(), |i| {
            let (state, batches, first) = evaluated[i].lock().unwrap().take().unwrap();
            apply::prepare(world, state, batches, first)
        })
    }
}
