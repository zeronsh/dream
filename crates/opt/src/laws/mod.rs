mod calls;
mod check;
mod find;
mod power;
mod split;

use crate::loops::known::Known;
use crate::loops::scev::{Nest, Scev};
use crate::loops::{canon, unroll};
use crate::pipeline;
use crate::pm::{Body, Change, ModCx, Pass};
use crate::summary::{Codes, Summary, Touch};
use crate::vec::Costs;
use dream_ir::*;
use find::{Site, sites};

pub const LAWS: Pass = Pass { name: "laws", run };

const MOST_INSTS: usize = 4000;
const MOST_LOOPS: usize = 8;
const LANE_BYTES: u32 = 128;
const FEW_LANES: u32 = 8;
const MOST_LANES: u32 = 64;

#[derive(Clone, Copy)]
pub struct Op {
    pub g: FuncId,
    pub laws: Laws,
    pub n: usize,
    pub fails: Codes,
}

pub fn quiet(s: &Summary) -> bool {
    !s.io && !s.diverges && s.returns && s.reads == Touch::Nothing && s.writes == Touch::Nothing
}

impl Op {
    pub fn of(cx: &ModCx, c: Callee) -> Option<Op> {
        let Callee::Func(g) = c else { return None };
        let d = &cx.m.decls[g];
        let n = d.sig.rets.len();
        if d.attrs.laws.hold == 0 || n == 0 || d.sig.errs.is_some() || d.sig.params.len() != 2 * n {
            return None;
        }
        let closed = (0..n).all(|k| d.sig.params[k].ty == d.sig.rets[k] && d.sig.params[n + k].ty == d.sig.rets[k]);
        let s = cx.summary(g);
        (closed && quiet(s)).then_some(Op { g, laws: d.attrs.laws, n, fails: s.fails })
    }
    pub fn may(&self, wanted: u8) -> bool {
        let reorders = wanted & (Laws::ASSOCIATIVE | Laws::COMMUTATIVE) != 0;
        self.laws.usable(wanted, self.fails.some()) && !(reorders && self.fails.several())
    }
}

pub fn is_lawful(cx: &ModCx, c: Callee) -> bool {
    matches!(c, Callee::Func(g) if cx.m.decls[g].attrs.laws.name != 0)
}

pub fn is_step(f: &Function, results: &[Value], args: &[Value]) -> bool {
    let entry = &f.blocks[Function::ENTRY].params;
    let n = results.len();
    if n == 0 || args.len() != 2 * n || ![&args[..n], &args[n..]].iter().any(|side| side.iter().all(|v| entry.contains(v))) {
        return false;
    }
    let returned = |v: Value| f.blocks.iter().any(|b| matches!(b.term, Term::Ret(l) if f.vals[l].contains(&v)));
    results.iter().all(|r| {
        let mut out = returned(*r);
        for b in f.blocks.ids() {
            f.successors(b, |t| {
                let skip = f.blocks[t.block].params.len() - t.args.len();
                out |= f.vals[t.args].iter().enumerate().any(|(k, v)| v == r && returned(f.blocks[t.block].params[k + skip]));
            });
        }
        out
    })
}

pub fn has_lawful_calls(b: &Body) -> bool {
    b.f.blocks.iter().any(|x| x.insts.iter().any(|i| matches!(b.f.insts[*i].op, Inst::Call(c, _) if is_lawful(b.cx, c))))
}

fn run(b: &mut Body) -> Change {
    b.lawful = true;
    if !has_lawful_calls(b) {
        return Change::None;
    }
    let mut changed = calls::rewrite(b);
    if !b.loops().loops.is_empty() && b.f.live_insts() < MOST_INSTS {
        b.invalidate(Change::Cfg);
        changed |= reduce(b);
    }
    if changed { Change::Cfg } else { Change::Insts }
}

fn reduce(b: &mut Body) -> bool {
    let mut k = Known::default();
    let any = {
        let n = k.nest(&b.f);
        n.loops.loops.ids().any(|l| n.loops.loops[l].blocks.iter().any(|x| b.f.blocks[*x].insts.iter().any(|i| matches!(b.f.insts[*i].op, Inst::Call(c, _) if Op::of(b.cx, c).is_some_and(|o| o.may(Laws::ASSOCIATIVE))))))
    };
    if !any {
        return false;
    }
    let mut changed = canon::run(&mut b.f, &mut k);
    let mut done: Vec<Block> = vec![];
    for _ in 0..MOST_LOOPS {
        let n = k.nest(&b.f);
        let Some(site) = sites(&b.f, &n, b.cx, &done).into_iter().next() else { break };
        let blocks = b.f.blocks.len() as u32;
        let h = site.shape.header;
        if b.cx.opts.check_laws {
            if effects(b, &site) > Effects::Loads || !apply(b, &n, &site, &mut b.f.clone()) {
                done.push(h);
                continue;
            }
            done.push(check::witness(&mut b.f, &site));
            k.blocks();
            let n = k.nest(&b.f);
            let mine: Vec<Block> = (0..b.f.blocks.len() as u32).map(Block).filter(|x| *x != h).collect();
            let site = sites(&b.f, &n, b.cx, &mine).into_iter().next().expect("the loop is still there");
            let mut f = b.f.clone();
            if apply(b, &n, &site, &mut f) {
                b.f = f;
            }
        } else {
            let mut f = b.f.clone();
            if !apply(b, &n, &site, &mut f) {
                done.push(h);
                continue;
            }
            b.f = f;
        }
        changed = true;
        done.push(h);
        done.extend((blocks..b.f.blocks.len() as u32).map(Block));
        k.blocks();
    }
    changed
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Effects {
    None,
    Loads,
    Traps,
    Other,
}

fn effects(b: &Body, site: &Site) -> Effects {
    let f = &b.f;
    let mut most = Effects::None;
    let mut seen = |e: Effects| most = most.max(e);
    for x in &site.blocks {
        for i in &f.blocks[*x].insts {
            if site.reds.iter().any(|r| r.calls.iter().any(|c| c.1 == *i)) {
                continue;
            }
            match f.insts[*i].op {
                Inst::Load(.., m) if !m.has(Mem::VOLATILE) => seen(Effects::Loads),
                Inst::Call(Callee::Func(g), _) => {
                    let s = b.cx.summary(g);
                    seen(match quiet(s) {
                        true if s.fails.some() => Effects::Traps,
                        true => Effects::None,
                        false => Effects::Other,
                    });
                }
                Inst::Ck(..) | Inst::Check(..) => seen(Effects::Traps),
                Inst::Assume(_) | Inst::Valid(..) | Inst::MemEq(..) | Inst::MemCmp(..) => seen(Effects::Loads),
                op if op.has_effect() => seen(Effects::Other),
                _ => {}
            }
        }
    }
    most
}

fn apply(b: &Body, n: &Nest, site: &Site, f: &mut Function) -> bool {
    let effects = effects(b, site);
    if site.fails().some() && effects > Effects::Loads || site.fails().several() {
        return false;
    }
    if site.trip.known.is_some_and(|k| k < split::CHAINS as u64) {
        return false;
    }
    if site.reds.iter().any(|r| power::raise(f, n, site, r)) {
        return true;
    }
    let innermost = n.shape[site.l].as_ref().is_some_and(|s| s.innermost);
    if !innermost || b.cx.inliner.is_none() || site.reds.iter().any(|r| !r.every_turn && !r.has_unit()) {
        return false;
    }
    if site.fails().some() && effects == Effects::Loads && !site.loads_are_mapped(f, n, b.cx.m) {
        return false;
    }
    let as_it_is = tried(b, f.clone());
    let mut known = Known::default();
    let nest = known.nest(&as_it_is);
    let same = nest.loops.loops.ids().find(|l| nest.loops.loops[*l].header == site.shape.header);
    if same.is_some_and(|_| Costs::new(&as_it_is, nest.clone(), b.cx.m).cycles(b.cx.opts.cpu, site.shape.header).is_some()) {
        return false;
    }
    if site.reds.iter().all(|r| r.op.may(Laws::COMMUTATIVE)) {
        let widest = |f: &Function| site.reds.iter().flat_map(|r| &r.at).map(|p| f.ty(f.blocks[site.shape.header].params[*p])).fold(Some(0), |w: Option<u32>, t| (t != Type::B1 && !t.is_vector()).then_some(w?.max(t.bytes())));
        if let Some(w) = widest(f) {
            let parts: usize = site.reds.iter().map(|r| r.op.n).sum();
            let k = (LANE_BYTES / w / (parts as u32).div_ceil(2).next_power_of_two()).clamp(FEW_LANES, MOST_LANES);
            let mut wide = f.clone();
            let slots = split::lanes(&mut wide, site, k);
            if is_vectorized(b, wide.clone(), slots[0][0], k) {
                *f = wide;
                return true;
            }
        }
    }
    let Some(l) = same.filter(|l| nest.shape[*l].as_ref().is_some_and(|s| s.innermost)) else { return false };
    if effects > Effects::Loads || !unroll::is_bound_by_latency(&as_it_is, &nest, l, b.cx.opts.cpu) {
        return false;
    }
    let Some(steps) = split::steps(f, n, site) else { return false };
    split::chains(f, site, &steps);
    true
}

fn tried(b: &Body, f: Function) -> Function {
    let mut t = Body::new(b.cx, b.id, f);
    t.lawful = true;
    pipeline::try_out(&mut t);
    t.finish()
}

fn is_vectorized(b: &Body, f: Function, slot: Slot, k: u32) -> bool {
    let f = tried(b, f);
    let mut known = Known::default();
    let nest = known.nest(&f);
    let uses = |x: &Block| {
        f.blocks[*x].insts.iter().any(|i| match f.insts[*i].op {
            Inst::Store(_, p, ..) => match f.def_inst(p) {
                Some(Inst::Addr { base, .. }) => matches!(f.def_inst(base), Some(Inst::SlotAddr(s, _)) if s == slot),
                _ => false,
            },
            _ => false,
        })
    };
    let mut s = Scev::new(&f, &nest);
    let mut found: Vec<Block> = vec![];
    for l in nest.loops.loops.ids() {
        let Some(shape) = nest.shape[l].as_ref().filter(|x| x.innermost) else { continue };
        if nest.loops.loops[l].parent.is_none() || !nest.loops.loops[l].blocks.iter().any(uses) {
            continue;
        }
        s.focus(l);
        if shape.exits.iter().any(|x| s.exit_trip(l, x.0).is_some_and(|t| t.known == Some(k as u64))) {
            found.push(shape.header);
        }
    }
    let mut costs = Costs::new(&f, nest.clone(), b.cx.m);
    found.iter().any(|h| costs.cycles(b.cx.opts.cpu, *h).is_some())
}

pub fn waits(b: &Body, c: Callee, results: &[Value], args: &[Value]) -> bool {
    is_lawful(b.cx, c) && (!b.lawful || is_step(&b.f, results, args))
}
