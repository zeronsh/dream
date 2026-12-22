mod apply;
mod compile;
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

use apply::{FileState, Outcome};
use dream_ast::{Ast, Token};
use dream_base::{Diag, FileId, SourceMap, Span, Symbol};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use world::World;

pub use eval::Limits;

pub const MAX_DEPTH: u32 = 128;
pub const MAX_EXPANSIONS: usize = 1 << 20;

#[derive(Clone, Copy)]
pub struct Options {
    pub fuel: i64,
    pub memory: i64,
    pub record: bool,
    pub first: usize,
}
impl Default for Options {
    fn default() -> Options {
        Options { fuel: 400_000_000, memory: 1 << 29, record: false, first: 0 }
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
}

pub fn expand(asts: &mut [Ast], sm: &SourceMap) -> Vec<Diag> {
    expand_with(asts, sm, Options::default()).diags
}

pub fn expand_with(asts: &mut [Ast], sm: &SourceMap, o: Options) -> Expanded {
    let mut out = Expanded::default();
    let mut work: Vec<FileState> = (o.first..asts.len()).filter(|i| !asts[*i].sites.is_empty()).map(|i| FileState::first(i as u32, &asts[i])).filter(|s| !s.sites.is_empty()).collect();
    let mut depth = 0;
    while !work.is_empty() {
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
            let world = World::new(asts, sm);
            on_workers(work, |state| apply::expand_file(&world, state, depth, &o))
        };
        work = vec![];
        for Outcome { ast, state, diags, expansions } in results {
            asts[state.file as usize] = ast;
            out.diags.extend(diags);
            out.expansions.extend(expansions);
            if !state.sites.is_empty() {
                work.push(state);
            }
        }
        if out.diags.iter().any(Diag::is_error) {
            break;
        }
    }
    out
}

fn on_workers(work: Vec<FileState>, run: impl Fn(FileState) -> Outcome + Sync) -> Vec<Outcome> {
    let n = work.len();
    let threads = dream_base::par::threads().clamp(1, n);
    let next = AtomicUsize::new(0);
    let jobs: Vec<Mutex<(Option<FileState>, Option<Outcome>)>> = work.into_iter().map(|w| Mutex::new((Some(w), None))).collect();
    std::thread::scope(|s| {
        for _ in 0..threads {
            let worker = || {
                while let Some(job) = jobs.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let state = job.lock().unwrap().0.take().unwrap();
                    let outcome = run(state);
                    job.lock().unwrap().1 = Some(outcome);
                }
            };
            std::thread::Builder::new().name("expand".into()).stack_size(eval::STACK_SIZE).spawn_scoped(s, worker).expect("a thread for macro expansion");
        }
    });
    jobs.into_iter().map(|j| j.into_inner().unwrap().1.unwrap()).collect()
}
