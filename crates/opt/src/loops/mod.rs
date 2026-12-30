pub mod alias;
pub mod bounds;
pub mod canon;
pub mod carry;
pub mod checks;
pub mod edit;
mod fixed;
pub mod ends;
pub mod fits;
pub mod forms;
pub mod ivs;
pub mod known;
pub mod licm;
pub mod limits;
pub mod part;
pub mod poly;
pub mod records;
pub mod room;
pub mod scev;
pub mod shares;
pub mod small;
pub mod turns;
pub mod unroll;
pub mod unswitch;
pub mod ways;

use crate::pm::{Body, Change, Pass};
use dream_base::FxHashSet;
use dream_cpu::Cpu;
use dream_ir::claims::Claims;
use dream_ir::{Block, Function, Inst, InstId, Module, Value};
use known::Known;
use scev::Scev;

pub const EARLY: Pass = Pass { name: "loops-early", run: |b| with_loops(b, |b, k| early(&mut b.f, k, b.cx.m)) };
pub const PART: Pass = Pass { name: "part-loops", run: |b| {
        if b.cx.opts.small || b.f.attrs.small || !part::is_worth_it(b) {
            return Change::None;
        }
        with_loops(b, |b, k| part::run(&mut b.f, k, b.cx.m))
    } };
pub const MAIN: Pass = Pass { name: "loops", run: |b| with_loops(b, |b, k| {
        if b.is_small() {
            return small(b, k);
        }
        let cpu = b.cpu();
        main(&mut b.f, k, b.cx.m, cpu)
    }) };
pub const WRITE_OUT: Pass = Pass { name: "write-out-loops", run: |b| with_loops(b, |b, k| write_out(&mut b.f, k, b.cx.m)) };
fn folds_away(b: &mut Body) -> bool {
    let mut tried = Body::new(b.cx, b.id, b.f.clone());
    let unrolled = with_loops(&mut tried, |b, k| canon::run(&mut b.f, k) | unroll::full_where(&mut b.f, k, |_| true));
    tried.invalidate(unrolled);
    crate::pipeline::scalar(&mut tried);
    if unrolled == Change::None || unroll::size(&tried.f) >= unroll::size(&b.f) {
        return false;
    }
    b.f = tried.f;
    b.invalidate(Change::Cfg);
    true
}

fn write_out(f: &mut Function, k: &mut Known, m: &Module) -> bool {
    let mut c = early(f, k, m);
    for _ in 0..CHECKS_IN_A_ROW {
        if !bounds::hoist(f, k) {
            break;
        }
        c = true;
        licm::run(f, k, m);
        canon::simplify(f, k);
    }
    for _ in 0..LEVELS_UNROLLED {
        if !unroll::full_on_a_card(f, k, m) {
            break;
        }
        c = true;
        canon::run(f, k);
        licm::run(f, k, m);
    }
    c
}

fn with_loops(b: &mut Body, mut run: impl FnMut(&mut Body, &mut Known) -> bool) -> Change {
    if b.loops().loops.is_empty() {
        return Change::None;
    }
    let mut k = Known::of(b);
    let changed = run(b, &mut k);
    if changed && let Some(graph) = k.graph() {
        b.leave(graph);
    }
    Change::cfg(changed)
}

pub fn early(f: &mut Function, k: &mut Known, m: &Module) -> bool {
    let mut c = canon::run(f, k);
    c |= ivs::run(f, k);
    c |= licm::run(f, k, m);
    c
}

const CHECKS_IN_A_ROW: usize = 4;
const LEVELS_UNROLLED: usize = 3;
const MOST_TRIED: usize = 600;

fn small(b: &mut Body, k: &mut Known) -> bool {
    let mut c = canon::run(&mut b.f, k);
    for _ in 0..LEVELS_UNROLLED {
        if b.f.has_more_than(MOST_TRIED) || !(unroll::has_known_turns(&b.f, k) && folds_away(b)) {
            break;
        }
        c = true;
        k.blocks();
        canon::run(&mut b.f, k);
    }
    let (f, m) = (&mut b.f, b.cx.m);
    c |= licm::run(f, k, m);
    c |= forms::run(f, k, m);
    c | canon::simplify(f, k)
}

fn forget_claims(f: &mut Function, k: &mut Known) -> bool {
    let n = k.nest(f);
    if !n.assumes || n.loops.loops.is_empty() {
        return false;
    }
    let chosen = |b: Block| n.loops.of[b].is_some() && n.loops.loops[n.loops.of[b]].header != b;
    let mut carried: Vec<Value> = n.cfg.rpo.iter().filter(|b| chosen(**b)).flat_map(|b| &f.blocks[*b].params).copied().collect();
    let mut s = Scev::new(f, &n);
    for l in n.loops.loops.ids() {
        s.focus(l);
        for &p in &f.blocks[n.loops.loops[l].header].params {
            let steps = s.poly(p).split_iter(l).is_some_and(|(start, step)| n.invariant(l, &start) && n.invariant(l, &step));
            if !steps {
                carried.push(p);
            }
        }
    }
    let mut bends = |b: Block, i: InstId| {
        let (l, Inst::Assume(c)) = (n.loops.of[b], f.insts[i].op) else { return false };
        let Some(Inst::Cmp(_, x, y)) = f.def_inst(c).filter(|_| l.is_some()) else { return false };
        s.focus(l);
        let made = |v: &&Value| !matches!(f.def_inst(**v), Some(Inst::Load(..)));
        [x, y].iter().filter(made).any(|v| s.poly(*v).split_iter(l).is_none_or(|(start, step)| !n.invariant(l, &start) || !n.invariant(l, &step)))
    };
    let mut speaks = Claims::that_speak_of(f, &carried);
    let claims = Claims::such(f, |b, i| speaks(i) || bends(b, i));
    drop(speaks);
    let changed = claims.forget(f);
    if changed {
        k.insts();
    }
    changed
}

pub fn main(f: &mut Function, k: &mut Known, m: &Module, cpu: &Cpu) -> bool {
    let mut c = canon::run(f, k);
    c |= forget_claims(f, k);
    c |= ends::run(f, k);
    c |= room::run(f, k, m);
    c |= shares::run(f, k);
    c |= small::run(f, k);
    if unroll::slanted_nests(f, k) {
        c = true;
        licm::run(f, k, m);
    }
    for _ in 0..CHECKS_IN_A_ROW {
        if !bounds::hoist(f, k) {
            break;
        }
        c = true;
        let moved = licm::run(f, k, m);
        canon::simplify(f, k);
        if !moved {
            break;
        }
    }
    c |= forms::run(f, k, m);
    c |= fixed::run(f, k);
    c |= unswitch::run(f, k);
    if cpu.has_vectors() {
        c |= records::chunk(f, k, m, cpu);
    }
    let mut done = FxHashSet::default();
    if !f.attrs.scalar && cpu.has_vectors() {
        if crate::vec::flags::widen(f, k, m, cpu) {
            c = true;
            canon::simplify(f, k);
        }
        if crate::vec::arms::spread(f, k, m, cpu) {
            c = true;
            canon::simplify(f, k);
        }
        c |= crate::vec::open_nests(f, k, m, cpu);
        let nested = crate::vec::outer::run(f, k, m, cpu);
        let v = crate::vec::run(f, k, m, cpu);
        done.extend(v.remainders.into_iter().chain(v.vector_headers).chain(nested.kept));
        c |= !done.is_empty();
    }
    c |= canon::simplify(f, k);
    c |= records::branches(f, k, &done);
    c |= carry::run(f, k, m, &done);
    c |= limits::run(f, k);
    if bounds::split(f, k, &mut done, cpu) {
        c = true;
        canon::simplify(f, k);
    }
    for _ in 0..LEVELS_UNROLLED {
        if !unroll::full(f, k, m, &done) {
            break;
        }
        c = true;
        canon::run(f, k);
        licm::run(f, k, m);
    }
    c |= canon::simplify(f, k);
    if ways::run(f, k, &done) {
        c = true;
        canon::run(f, k);
        licm::run(f, k, m);
    }
    c
}

pub fn optimize(f: &mut Function, m: &Module) -> bool {
    optimize_for(f, m, Cpu::baseline())
}

pub fn optimize_for(f: &mut Function, m: &Module, cpu: &Cpu) -> bool {
    let k = &mut Known::default();
    let early = early(f, k, m);
    early | main(f, k, m, cpu)
}
