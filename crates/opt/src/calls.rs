use crate::alias::{Pointers, Reach};
use crate::loops::canon;
use crate::loops::edit::*;
use crate::loops::known::Known;
use crate::loops::licm;
use crate::loops::scev::Nest;
use crate::pm::{Body, Change, ModCx, Noted, Pass, Read};
use crate::summary::{Codes, Summary, Touch};
use dream_base::{FxHashMap, List};
use dream_interp::{Limits, Machine, NoHost, Outcome, Val};
use dream_ir::cfg::{Cfg, LoopId};
use dream_ir::*;
use std::rc::Rc;

pub const CALLS: Pass = Pass { name: "calls", run };
pub const HOIST_CALLS: Pass = Pass { name: "hoist-calls", run: hoist };

const MOST_STEPS: u64 = 200_000;
const MOST_STEPS_IN_ALL: u64 = 500_000;
const MOST_MEMORY: u64 = 1 << 20;
const MOST_DEPTH: u32 = 2_000;
const MOST_REMEMBERED: usize = 16;
const MOST_FUNCTIONS: usize = 40;
const MOST_INSTS: usize = 5_000;

fn changes_nothing(s: &Summary) -> bool {
    !s.io && s.returns && s.writes == Touch::Nothing
}

fn callee(cx: &ModCx, f: &Function, i: InstId) -> Option<(FuncId, List<Value>)> {
    match f.insts[i].op {
        Inst::Call(Callee::Func(g), args) if f.insts[i].count > 0 && changes_nothing(cx.summary(g)) => Some((g, args)),
        _ => None,
    }
}

pub fn has_calls(f: &Function) -> bool {
    f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(Callee::Func(_), _)) && f.insts[*i].count > 0))
}

struct Answer {
    call: (FuncId, Vec<Value>),
    read: Reach,
    results: Vec<Value>,
}

fn may_know_an_answer(cx: &ModCx, f: &Function, cfg: &Cfg) -> bool {
    let mut called = vec![];
    let mut settled = false;
    for i in cfg.rpo.iter().flat_map(|b| &f.blocks[*b].insts) {
        if let Some((g, args)) = callee(cx, f, *i) {
            settled |= f.vals[args].iter().all(|v| matches!(f.def_inst(*v), Some(Inst::Iconst(..) | Inst::Fconst(..))));
            called.push(g);
        }
    }
    called.sort_unstable();
    settled || called.windows(2).any(|w| w[0] == w[1])
}

fn run(b: &mut Body) -> Change {
    if !has_calls(&b.f) {
        return Change::None;
    }
    let cfg = b.cfg();
    let cx = b.cx;
    let f = &mut b.f;
    if !may_know_an_answer(cx, f, &cfg) {
        return Change::None;
    }
    let mut always: FxHashMap<(FuncId, Vec<Value>), Vec<(Block, Vec<Value>)>> = FxHashMap::default();
    let mut ends: FxHashMap<Block, Rc<Vec<Rc<Answer>>>> = FxHashMap::default();
    let (mut map, mut consts) = (Subst::default(), vec![]);
    let mut ptrs: Option<Pointers> = None;
    let mut machines = Machines { cx, made: FxHashMap::default(), steps: MOST_STEPS_IN_ALL };
    for &b in &cfg.rpo {
        let mut now = match cfg.preds[b][..] {
            [p] if !matches!(f.blocks[p].term, Term::Invoke { .. }) => ends.get(&p).cloned().unwrap_or_default(),
            _ => Rc::default(),
        };
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            let Some((g, args)) = callee(cx, f, i) else {
                if let Some(p) = ptrs.as_ref().filter(|_| !now.is_empty() && f.insts[i].op.has_effect()) {
                    let written = p.written_by(f, &f.insts[i].op);
                    if now.iter().any(|a| written.changes(f, &a.read)) {
                        Rc::make_mut(&mut now).retain(|a| !written.changes(f, &a.read));
                    }
                }
                continue;
            };
            let given = args;
            let args: Vec<Value> = f.vals[args].iter().map(|v| get(&map, *v)).collect();
            let results: Vec<Value> = f.insts[i].results().collect();
            let reads = cx.summary(g).reads != Touch::Nothing;
            if !reads && let Some(answer) = machines.answer(f, g, &args, &results) {
                f.insts[i] = InstNode { op: Inst::Nop, first: Value::NONE, count: 0 };
                let at = f.spans[i];
                for (r, op) in results.into_iter().zip(answer) {
                    let c = f.make_inst(op, &[f.ty(r)], at);
                    map.insert(r, f.insts[c].first);
                    consts.push(c);
                }
                continue;
            }
            let key = (g, args);
            let earlier = if reads { now.iter().find(|a| a.call == key).map(|a| a.results.clone()) } else { always.get(&key).and_then(|all| all.iter().find(|e| cfg.dominates(e.0, b))).map(|e| e.1.clone()) };
            match earlier {
                Some(e) => {
                    f.insts[i] = InstNode { op: Inst::Nop, first: Value::NONE, count: 0 };
                    map.extend(results.into_iter().zip(e));
                }
                None if reads => {
                    let read = ptrs.get_or_insert_with(|| Pointers::compute(f, &cfg, cx)).read_by_call(f, g, given);
                    if now.len() < MOST_REMEMBERED {
                        Rc::make_mut(&mut now).push(Rc::new(Answer { call: key, read, results }));
                    }
                }
                None => always.entry(key).or_default().push((b, results)),
            }
        }
        if !now.is_empty() {
            ends.insert(b, now);
        }
    }
    if map.is_empty() {
        return Change::None;
    }
    f.blocks[Function::ENTRY].insts.splice(0..0, consts);
    resolve_map(&mut map);
    replace_uses(f, cfg.rpo.iter().copied(), &map);
    Change::Insts
}

struct Machines<'a> {
    cx: &'a ModCx<'a>,
    made: FxHashMap<FuncId, Option<Module>>,
    steps: u64,
}

impl Machines<'_> {
    fn answer(&mut self, f: &Function, g: FuncId, args: &[Value], results: &[Value]) -> Option<Vec<Inst>> {
        let given: Vec<Val> = args
            .iter()
            .map(|v| match f.def_inst(*v) {
                Some(Inst::Iconst(ty, c)) if ty.is_int() => Some(Val::new(ty, c as u64 & crate::fold::mask(ty.scalar_bits()))),
                Some(Inst::Fconst(ty, c)) => Some(Val::new(ty, c)),
                _ => None,
            })
            .collect::<Option<_>>()?;
        let scalar = |v: &Value| !f.ty(*v).is_vector() && (f.ty(*v).is_int() || f.ty(*v).is_float());
        if self.steps == 0 || !results.iter().all(scalar) {
            return None;
        }
        let cx = self.cx;
        let m = self.made.entry(g).or_insert_with(|| alone(cx, g)).as_ref()?;
        let limits = Limits { fuel: self.steps.min(MOST_STEPS), memory: MOST_MEMORY, depth: MOST_DEPTH, ..Limits::default() };
        let mut machine = Machine::with(m, limits, Box::new(NoHost)).ok()?;
        machine.hide_addresses();
        let outcome = machine.call(FuncId(0), &given);
        self.steps -= limits.fuel - machine.fuel.min(limits.fuel);
        let Outcome::Returned(values) = outcome else { return None };
        values
            .iter()
            .map(|v| match v.ty {
                _ if v.undef[0] != 0 || v.prov != 0 => None,
                Type::F64 => Some(Inst::Fconst(v.ty, v.w[0])).filter(|_| !f64::from_bits(v.w[0]).is_nan()),
                Type::F32 => Some(Inst::Fconst(v.ty, v.w[0])).filter(|_| !f32::from_bits(v.w[0] as u32).is_nan()),
                ty => Some(Inst::Iconst(ty, wrap(ty, v.w[0] as i64))),
            })
            .collect()
    }
}

fn alone(cx: &ModCx, g: FuncId) -> Option<Module> {
    let finished = cx.inliner?.finished;
    let mut m = Module::default();
    let mut places: FxHashMap<FuncId, FuncId> = FxHashMap::default();
    let mut globals: FxHashMap<GlobalId, GlobalId> = FxHashMap::default();
    let mut todo = vec![g];
    places.insert(g, m.declare("", cx.m.decls[g].sig.clone(), FuncAttrs::default()));
    let mut size = 0;
    while let Some(g) = todo.pop() {
        let Some(body) = finished.body(g) else {
            cx.note(Noted::Finished(g, false));
            return None;
        };
        let mut f = body.clone();
        cx.read(Read::Body(g));
        size += f.live_insts();
        if size > MOST_INSTS || places.len() > MOST_FUNCTIONS {
            return None;
        }
        let mut place = |m: &mut Module, c: Callee| {
            let Callee::Func(h) = c else { return None };
            Some(Callee::Func(*places.entry(h).or_insert_with(|| {
                todo.push(h);
                m.declare("", cx.m.decls[h].sig.clone(), FuncAttrs::default())
            })))
        };
        for b in f.blocks.ids() {
            for k in 0..f.blocks[b].insts.len() {
                match &mut f.insts[f.blocks[b].insts[k]].op {
                    Inst::Call(c, _) => *c = place(&mut m, *c)?,
                    Inst::FuncAddr(_) => return None,
                    Inst::GlobalAddr(at, _) => {
                        *at = match globals.get(at) {
                            Some(x) => *x,
                            None => {
                                let data = cx.global(*at);
                                if data.writable || !data.relocs.is_empty() || data.data.len() as u64 + data.zeroed > MOST_MEMORY / 4 {
                                    return None;
                                }
                                let x = m.globals.push(data.clone());
                                globals.insert(*at, x);
                                x
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let Term::Invoke { callee, .. } | Term::TailCall(callee, _) = &mut f.blocks[b].term {
                *callee = place(&mut m, *callee)?;
            }
        }
        let own = places[&g];
        m.bodies[own] = Some(f);
    }
    Some(m)
}

fn hoist(b: &mut Body) -> Change {
    if !has_calls(&b.f) || b.loops().loops.is_empty() {
        return Change::None;
    }
    let loops = b.loops();
    let in_loop = |x: Block| loops.of[x].is_some();
    if !b.f.blocks.ids().any(|x| in_loop(x) && b.f.blocks[x].insts.iter().any(|i| callee(b.cx, &b.f, *i).is_some())) {
        return Change::None;
    }
    let mut k = Known::of(b);
    let mut changed = canon::run(&mut b.f, &mut k);
    let mut n = k.take(&b.f);
    let ptrs = Pointers::compute(&b.f, &n.cfg, b.cx);
    let mut moved = false;
    for l in n.loops.loops.ids().rev() {
        moved |= hoist_from(&ptrs, &mut b.f, &mut n, l);
    }
    if moved {
        k.insts();
        licm::run(&mut b.f, &mut k, b.cx.m);
        changed = true;
    }
    Change::cfg(changed)
}

fn all_written(ptrs: &Pointers, f: &Function, blocks: &[Block]) -> Vec<Reach> {
    let mut all = vec![];
    for b in blocks {
        all.extend(f.blocks[*b].insts.iter().map(|i| ptrs.written_by(f, &f.insts[*i].op)).filter(|r| !r.is_nothing()));
        if let Term::Invoke { callee, args, .. } = f.blocks[*b].term {
            all.push(ptrs.written_by(f, &Inst::Call(callee, args)));
        }
    }
    all
}

fn hoist_from(ptrs: &Pointers, f: &mut Function, n: &mut Nest, l: LoopId) -> bool {
    let cx = ptrs.cx;
    let Some(shape) = n.shape[l].clone() else { return false };
    let blocks = n.loops.loops[l].blocks.clone();
    let mut written: Option<Vec<Reach>> = None;
    let (mut stops, mut before) = (false, Codes::default());
    let mut shown = false;
    let mut moved: Vec<(Block, InstId)> = vec![];
    let mut inner_seen: Vec<LoopId> = vec![];
    for &b in &blocks {
        let own = n.loops.of[b];
        if own != l && !inner_seen.contains(&own) {
            inner_seen.push(own);
            stops |= !licm::finite(f, n, own);
        }
        let each_turn = own == l && n.cfg.dominates(b, shape.latch);
        let must = each_turn && shape.exits.iter().all(|(x, _)| n.cfg.dominates(b, *x));
        for &i in &f.blocks[b].insts {
            let op = f.insts[i].op;
            if let Some((g, args)) = callee(cx, f, i) {
                let s = cx.summary(g);
                let reads = s.reads != Touch::Nothing;
                let first = must && !stops && !before.some();
                let fails_alike = must && !stops && !s.diverges && !s.fails.may_tell_another(before);
                let invariant = f.vals[args].iter().all(|v| !n.defined_in(l, *v));
                let steady = |written: &mut Option<Vec<Reach>>| {
                    let read = ptrs.read_by_call(f, g, args);
                    written.get_or_insert_with(|| all_written(ptrs, f, &blocks)).iter().all(|w| !w.changes(f, &read))
                };
                let ok = if !invariant || shown && s.fails.some() {
                    false
                } else if reads {
                    first && steady(&mut written)
                } else { s.harmless && (s.removable && each_turn || fails_alike) || first };
                if ok {
                    moved.push((b, i));
                    for r in f.insts[i].results() {
                        n.home[r] = shape.pre;
                    }
                    continue;
                }
                before = before.union(s.fails);
                stops |= s.diverges;
                continue;
            }
            shown |= cx.opts.traps_return && op.writes_mem();
            match op {
                Inst::Check(_, c) => before = before.union(Codes::of(c)),
                Inst::Ck(..) => before = before.union(Codes::of(TrapCode::Overflow)),
                Inst::Store(.., m) => stops |= m.has(Mem::VOLATILE),
                Inst::MaskStore(..) | Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MemSet(..) | Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_) => {}
                _ => stops |= op.has_effect(),
            }
        }
        stops |= matches!(f.blocks[b].term, Term::Invoke { .. });
    }
    for &(b, i) in &moved {
        f.blocks[b].insts.retain(|x| *x != i);
        f.blocks[shape.pre].insts.push(i);
    }
    !moved.is_empty()
}
