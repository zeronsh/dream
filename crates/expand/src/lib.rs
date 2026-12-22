mod apply;
mod compile;
mod declared;
mod eval;
mod iter;
mod native;
mod ops;
mod quote;
mod reflect;
mod settle;
#[cfg(test)]
mod tests;
mod value;
mod world;

use apply::{Batch, FileState, Outcome};
use dream_ast::{Ast, ItemId, Token};
use dream_base::{Diag, FileId, SourceMap, Span, Symbol};
use eval::Evaluator;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, RwLock};
use world::{Layer, World};

pub use eval::Limits;

pub const MAX_DEPTH: u32 = 128;
pub const MAX_EXPANSIONS: usize = 1 << 20;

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
        quote::render_indented(&self.tokens)
    }
}
#[derive(Default)]
pub struct Expanded {
    pub diags: Vec<Diag>,
    pub expansions: Vec<Expansion>,
    pub count: usize,
    pub looked_into: Vec<(u32, ItemId)>,
}

pub fn expand(asts: &mut [Ast], sm: &SourceMap) -> Vec<Diag> {
    expand_with(asts, sm, &Known::default(), Options::default()).diags
}

#[derive(Default)]
pub struct Known(Layer);
impl Known {
    pub fn new(asts: &[Ast], sm: &SourceMap) -> Known {
        Known(World::new(asts, sm, &Layer::default()).into_layer())
    }
}

pub fn expand_with(asts: &mut [Ast], sm: &SourceMap, known: &Known, o: Options) -> Expanded {
    let mut out = Expanded::default();
    let mut work: Vec<FileState> = (known.0.files()..asts.len()).filter(|i| !asts[*i].sites.is_empty()).map(|i| FileState::first(i as u32, &asts[i])).filter(|s| !s.sites.is_empty()).collect();
    let mut asleep: Vec<FileState> = vec![];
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
        let results = {
            let mut world = World::new(asts, sm, &known.0);
            world.is_settled = settled;
            work.iter_mut().for_each(|s| s.prepare(&world));
            asleep.extend(work.extract_if(.., |s| s.sites.is_empty()));
            let results = on_workers(&world, work, depth, &o);
            out.looked_into.extend(world.looked_into().into_iter().map(|r| (r.file, r.item)));
            results
        };
        work = vec![];
        let mut made_macros = false;
        for Outcome { ast, made_macros: more, state, diags, expansions } in results {
            asts[state.file as usize] = ast;
            made_macros |= more;
            out.diags.extend(diags);
            out.expansions.extend(expansions);
            if !state.is_done() {
                asleep.push(state);
            }
        }
        if out.diags.iter().any(Diag::is_error) {
            break;
        }
        wake(&mut asleep, &mut work, |s| {
            let known = if made_macros { std::mem::take(&mut s.unknown).into_iter().map(|u| u.0).collect() } else { vec![] };
            [std::mem::take(&mut s.sites), known].concat()
        });
    }
    asleep.append(&mut work);
    asleep.sort_by_key(|s| s.file);
    for s in &asleep {
        let sites = s.sites.iter().chain(&s.waiting).chain(s.unknown.iter().filter(|u| u.1.is_some()).map(|u| &u.0));
        sites.for_each(|site| apply::silence(&mut asts[s.file as usize], *site));
    }
    out.diags.extend(asleep.into_iter().flat_map(|s| s.unknown).filter_map(|u| u.1));
    out
}

fn wake(asleep: &mut Vec<FileState>, work: &mut Vec<FileState>, sites: impl Fn(&mut FileState) -> Vec<apply::Site>) {
    for mut s in std::mem::take(asleep) {
        s.sites = sites(&mut s);
        if s.sites.is_empty() { &mut *asleep } else { &mut *work }.push(s);
    }
    work.sort_by_key(|s| s.file);
}

const BATCH: usize = 32;

struct FileWork {
    state: RwLock<Option<FileState>>,
    batches: Vec<Mutex<Batch>>,
    left: AtomicUsize,
    outcome: Mutex<Option<Outcome>>,
}

fn on_workers(world: &World, work: Vec<FileState>, depth: u32, o: &Options) -> Vec<Outcome> {
    let files: Vec<FileWork> = work
        .into_iter()
        .map(|s| {
            let n = s.sites.len().div_ceil(BATCH);
            FileWork { batches: (0..n).map(|_| Mutex::default()).collect(), left: AtomicUsize::new(n), state: RwLock::new(Some(s)), outcome: Mutex::default() }
        })
        .collect();
    let jobs: Vec<(usize, usize)> = files.iter().enumerate().flat_map(|(f, w)| (0..w.batches.len()).map(move |b| (f, b))).collect();
    let threads = dream_base::par::threads().min(jobs.len());
    let next = AtomicUsize::new(0);
    std::thread::scope(|s| {
        let start = |_| {
            let worker = || {
                let mut ev = Evaluator::new(world);
                while let Some(&(f, b)) = jobs.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let file = &files[f];
                    let batch = {
                        let state = file.state.read().unwrap();
                        let state = state.as_ref().unwrap();
                        apply::evaluate(&mut ev, state, b * BATCH..((b + 1) * BATCH).min(state.sites.len()), o)
                    };
                    *file.batches[b].lock().unwrap() = batch;
                    if file.left.fetch_sub(1, Ordering::AcqRel) == 1 {
                        let state = file.state.write().unwrap().take().unwrap();
                        let batches = file.batches.iter().map(|b| std::mem::take(&mut *b.lock().unwrap())).collect();
                        *file.outcome.lock().unwrap() = Some(apply::rebuild(world, state, batches, depth, o));
                    }
                }
            };
            std::thread::Builder::new().name("expand".into()).stack_size(eval::STACK_SIZE).spawn_scoped(s, worker).expect("a thread for macro expansion")
        };
        let started: Vec<_> = (0..threads).map(start).collect();
        started.into_iter().for_each(|t| t.join().unwrap_or_else(|why| std::panic::resume_unwind(why)));
    });
    files.into_iter().map(|f| f.outcome.into_inner().unwrap().unwrap()).collect()
}
