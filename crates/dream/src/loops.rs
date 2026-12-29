use dream_base::{FxHashSet, SourceMap, Span};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{Function, InstId};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::sync::Mutex;

const PASS: &str = "loops";
const WIDEST_EXCERPT: usize = 100;

#[derive(Default)]
struct Kinds {
    vectors: u32,
    single: u32,
    gone: u32,
}

#[derive(Default)]
pub struct Seen(Mutex<BTreeMap<Span, Kinds>>);

fn turned(f: &Function) -> Vec<Span> {
    let cfg = Cfg::compute(f);
    Loops::compute(f, &cfg).loops.iter().map(|l| f.blocks[l.latches[0]].term_span).collect()
}

fn with_vectors(f: &Function) -> FxHashSet<Span> {
    let cfg = Cfg::compute(f);
    let insts = f.blocks.iter_enumerated().filter(|b| cfg.reachable(b.0)).flat_map(|b| &b.1.insts);
    let is_wide = |i: &InstId| {
        let mut found = f.insts[*i].results().any(|v| f.ty(v).is_vector());
        f.operands(&f.insts[*i].op, |v| found |= f.ty(v).is_vector());
        found
    };
    insts.filter(|i| is_wide(i)).map(|i| f.spans[*i]).collect()
}

impl Seen {
    pub fn look(&self, pass: &str, before: &Function, after: &Function) {
        if pass != PASS {
            return;
        }
        let (old, made) = (with_vectors(before), with_vectors(after));
        let left: FxHashSet<Span> = turned(after).into_iter().collect();
        let places: FxHashSet<Span> = turned(before).into_iter().chain(made.iter().filter(|s| !old.contains(s)).copied()).collect();
        let mut seen = self.0.lock().unwrap();
        for s in places {
            let kinds = seen.entry(s).or_default();
            let kind = if made.contains(&s) && !old.contains(&s) {
                &mut kinds.vectors
            } else if left.contains(&s) {
                &mut kinds.single
            } else {
                &mut kinds.gone
            };
            *kind += 1;
        }
    }

    pub fn told(self, sources: &SourceMap) -> String {
        let mut out = String::new();
        for (span, Kinds { vectors, single, gone }) in self.0.into_inner().unwrap() {
            let place = sources.loc(span.lo).map_or("?".into(), |l| format!("{}:{}:{}", l.file.path.display(), l.line, l.col));
            let text: String = sources.text(span).lines().next().unwrap_or_default().chars().take(WIDEST_EXCERPT).collect();
            let _ = writeln!(out, "{vectors} vectorized, {single} not, {gone} gone, {place}: {text}");
        }
        out
    }
}
