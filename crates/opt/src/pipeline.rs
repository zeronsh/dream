use crate::ipo::graph::CallGraph;
use crate::ipo::{inline, merge, schedule, signature, summarize, tail};
use crate::pm::{Body, ModCx, Pass, Shared, Timing};
use crate::summary::Summaries;
use crate::{Opts, bits, control, dce, leaps, loops, memory, nests, promote, ranges, settle, simplify, sink, states, steps};
use dream_base::{BitSet, IndexVec, par};
use dream_ir::*;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, OnceLock};

pub const ALL: &[Pass] = &[
    control::CLEAN_CFG,
    control::THREAD,
    control::IF_CONVERT,
    control::IF_CONVERT_LATE,
    control::FORM_SWITCHES,
    control::MERGE_TAILS,
    simplify::SIMPLIFY,
    simplify::SIMPLIFY_LATE,
    promote::PROMOTE,
    ranges::RANGES,
    memory::MEMORY,
    dce::DCE,
    inline::INLINE,
    tail::TAIL_RECURSION,
    tail::TAIL_CALLS,
    bits::BIT_ORDERS,
    nests::JOIN_NESTS,
    settle::SETTLE_STATES,
    leaps::LEAP,
    states::SPLIT_KNOWN,
    states::SPLIT_STATES,
    steps::REUSE_STEPS,
    sink::SINK,
    loops::EARLY,
    loops::MAIN,
    dce::DROP_FACTS,
];

const EARLY: &[Pass] = &[control::CLEAN_CFG, promote::PROMOTE, simplify::SIMPLIFY, control::CLEAN_CFG];

const SCALAR: &[Pass] = &[
    promote::PROMOTE,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    control::THREAD,
    memory::MEMORY,
    ranges::RANGES,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    control::THREAD,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
];

const LATE: &[Pass] = &[
    loops::EARLY,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    control::IF_CONVERT,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    loops::MAIN,
    promote::PROMOTE,
    memory::MEMORY,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    control::IF_CONVERT_LATE,
    control::FORM_SWITCHES,
    dce::DROP_FACTS,
    simplify::SIMPLIFY,
    simplify::SIMPLIFY_LATE,
    control::MERGE_TAILS,
    control::CLEAN_CFG,
    sink::SINK,
    steps::REUSE_STEPS,
    tail::TAIL_CALLS,
];

const INLINE_ROUNDS: usize = 4;
const SIGNATURE_ROUNDS: usize = 3;

type Bodies = Vec<Option<Function>>;

fn take(m: &mut Module) -> Bodies {
    let n = m.bodies.len();
    std::mem::replace(&mut m.bodies, IndexVec::from_raw((0..n).map(|_| None).collect())).raw
}

fn each(bodies: Bodies, run: impl Fn(FuncId, Function) -> Function + Sync) -> Bodies {
    let bodies: Vec<Mutex<Option<Function>>> = bodies.into_iter().map(Mutex::new).collect();
    par::par_for(bodies.len(), 4, |i| {
        let mut slot = bodies[i].lock().unwrap();
        if let Some(f) = slot.take() {
            *slot = Some(run(FuncId(i as u32), f));
        }
    });
    bodies.into_iter().map(|b| b.into_inner().unwrap()).collect()
}

pub fn run(m: &mut Module, opts: &Opts, timing: &mut Timing) {
    let graph = CallGraph::build(m);
    merge::merge(m, &graph.components(m));
    let graph = CallGraph::build(m);
    let comps = graph.components(m);
    let n = m.bodies.len();
    let mut reference = opts.validate.map(|_| m.clone());
    let bodies: Vec<Mutex<Option<Function>>> = take(m).into_iter().map(Mutex::new).collect();
    let shared = Shared { graph, bodies: (0..n).map(|_| OnceLock::new()).collect(), costs: (0..n).map(|_| OnceLock::new()).collect() };
    let mut cx = ModCx { m, opts, reference: reference.as_ref(), timing: Mutex::new(std::mem::take(timing)), summaries: Summaries::unknown(n), shared: Some(shared) };
    schedule::bottom_up(&comps, |c| {
        for &id in comps.members(c) {
            let f = bodies[id.0 as usize].lock().unwrap().take().unwrap();
            let f = middle(&cx, id, f);
            let _ = cx.shared.as_ref().unwrap().bodies[id.0 as usize].set(f);
        }
    });
    let mut bodies: Bodies = cx.shared.take().unwrap().bodies.into_iter().map(OnceLock::into_inner).collect();
    let (mut summaries, mut spent) = (cx.summaries, cx.timing);
    let stale: Vec<AtomicBool> = (0..n).map(|_| AtomicBool::new(false)).collect();
    for _ in 0..SIGNATURE_ROUNDS {
        let live = reachable(m, &bodies);
        bodies.iter_mut().enumerate().filter(|(i, _)| !live.contains(*i)).for_each(|(_, b)| *b = None);
        let cx = ModCx { m, opts, reference: None, timing: spent, summaries, shared: None };
        let changes = signature::plan(&cx, &bodies);
        (summaries, spent) = (cx.summaries, cx.timing);
        if changes.iter().all(|c| c.is_none()) {
            break;
        }
        for (i, c) in changes.iter().enumerate() {
            if let Some(c) = c {
                m.decls.raw[i].sig = c.sig().clone();
            }
        }
        summaries = summaries.map(|g, s| changes[g.0 as usize].as_ref().map_or_else(|| s.clone(), |c| signature::adjust(s, c)));
        let touched: Vec<AtomicBool> = (0..n).map(|_| AtomicBool::new(false)).collect();
        bodies = each(bodies, |id, mut f| {
            touched[id.0 as usize].store(signature::apply(&mut f, id, &changes), Ordering::Relaxed);
            f
        });
        reference = opts.validate.map(|_| Module { bodies: IndexVec::from_raw(bodies.clone()), ..m.clone() });
        let cx = ModCx { m, opts, reference: reference.as_ref(), timing: spent, summaries, shared: None };
        bodies = each(bodies, |id, f| {
            if !touched[id.0 as usize].load(Ordering::Relaxed) {
                return f;
            }
            let mut b = Body::new(&cx, id, f);
            b.run_all(EARLY);
            b.f.compact();
            b.finish()
        });
        stale.iter().zip(&touched).filter(|(_, t)| t.load(Ordering::Relaxed)).for_each(|(s, _)| s.store(true, Ordering::Relaxed));
        (summaries, spent) = (cx.summaries, cx.timing);
    }
    let cx = ModCx { m, opts, reference: reference.as_ref(), timing: spent, summaries, shared: None };
    bodies = each(bodies, |id, f| {
        let mut b = if stale[id.0 as usize].load(Ordering::Relaxed) { Body::after(&cx, id, f, EARLY) } else { Body::after(&cx, id, f, SCALAR) };
        b.run_all(SCALAR);
        if b.run(nests::JOIN_NESTS) | b.run(settle::SETTLE_STATES) {
            b.run_all(SCALAR);
        }
        if b.run(leaps::LEAP) | b.run(states::SPLIT_STATES) {
            b.run_all(SCALAR);
        }
        b.run_all(LATE);
        b.f.compact();
        b.finish()
    });
    *timing = cx.timing.into_inner().unwrap();
    m.bodies.raw = bodies;
    let comps = CallGraph::build(m).components(m);
    merge::merge(m, &comps);
}

fn middle(cx: &ModCx, id: FuncId, f: Function) -> Function {
    let mut b = Body::new(cx, id, f);
    b.run_all(EARLY);
    for _ in 0..INLINE_ROUNDS {
        if !b.run(inline::INLINE) {
            break;
        }
        b.run_all(EARLY);
    }
    b.run_all(SCALAR);
    if b.run(tail::TAIL_RECURSION) {
        b.run_all(EARLY);
        b.run_all(SCALAR);
    }
    if b.run(bits::BIT_ORDERS) {
        b.run_all(EARLY);
    }
    if b.run(nests::JOIN_NESTS) | b.run(settle::SETTLE_STATES) {
        b.run_all(SCALAR);
    }
    if b.run(leaps::LEAP) | b.run(states::SPLIT_KNOWN) {
        b.run_all(SCALAR);
    }
    let (summary, cost) = summarize::finish(&mut b);
    cx.summaries.set(id, summary);
    let _ = cx.shared.as_ref().unwrap().costs[id.0 as usize].set(cost);
    b.finish()
}

fn reachable(m: &Module, bodies: &[Option<Function>]) -> BitSet {
    let nf = bodies.len();
    let mut seen = BitSet::new(nf + m.globals.len());
    let mut work: Vec<usize> = (0..nf).filter(|i| m.decls.raw[*i].attrs.export || m.entry == Some(FuncId(*i as u32))).collect();
    if work.is_empty() {
        work = (0..nf).collect();
    }
    work.iter().for_each(|i| {
        seen.insert(*i);
    });
    while let Some(i) = work.pop() {
        let mut visit = |s: Sym| {
            let k = match s {
                Sym::Func(f) => f.0 as usize,
                Sym::Global(g) => nf + g.0 as usize,
            };
            if seen.insert(k) {
                work.push(k);
            }
        };
        if i >= nf {
            m.globals.raw[i - nf].relocs.iter().for_each(|r| visit(r.1));
            continue;
        }
        let Some(f) = &bodies[i] else { continue };
        for b in f.blocks.iter() {
            for i in &b.insts {
                match f.insts[*i].op {
                    Inst::Call(Callee::Func(g), _) | Inst::FuncAddr(g) => visit(Sym::Func(g)),
                    Inst::GlobalAddr(g, _) => visit(Sym::Global(g)),
                    _ => {}
                }
            }
            if let Term::Invoke { callee: Callee::Func(g), .. } | Term::TailCall(Callee::Func(g), _) = b.term {
                visit(Sym::Func(g));
            }
        }
    }
    seen
}
