use crate::fetched::home;
use crate::shader::{Access, Input};
use dream_base::{FxHashMap, Span};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::entries::block_that_jumps;
use dream_ir::{Block, CastOp, Def, Function, Inst, InstId, Mem, Slot, SlotData, Term, Type, Value};

const MOST_WAYS_OUT: usize = 8;
const PIECE: u32 = 4;

#[derive(Clone, Copy)]
struct Touch {
    block: Block,
    inst: InstId,
    word: u32,
    ty: Type,
    stores: bool,
}

struct Element {
    all: Vec<Touch>,
    index: Value,
    base: Value,
    size: u32,
}

fn own_run(f: &Function, inputs: &[Input], v: Value) -> Option<Value> {
    let v = if let Some(Inst::Cast(CastOp::Zext, _, word)) = f.def_inst(v) { word } else { v };
    matches!(f.values[v].def, Def::Param(Function::ENTRY, k) if inputs.get(k as usize) == Some(&Input::Index)).then_some(v)
}

fn root(f: &Function, mut p: Value) -> Value {
    while let Some(Inst::Addr { base, .. }) = f.def_inst(p) {
        p = base;
    }
    p
}

fn own_element(f: &Function, inputs: &[Input], base: Value, size: u32) -> Option<Element> {
    let mut all = vec![];
    let mut index = Value::NONE;
    for (block, b) in f.blocks.iter_enumerated() {
        for &inst in &b.insts {
            let op = f.insts[inst].op;
            let (p, off, ty, stores, mem) = match op {
                Inst::Load(ty, p, off, mem) => (p, off, ty, false, mem),
                Inst::Store(v, p, off, mem) if root(f, v) != base => (p, off, f.ty(v), true, mem),
                Inst::Addr { .. } => continue,
                _ => {
                    let mut is_met = false;
                    f.operands(&op, |v| is_met |= root(f, v) == base);
                    if is_met {
                        return None;
                    }
                    continue;
                }
            };
            if root(f, p) != base {
                continue;
            }
            let (_, terms, at) = home(f, p, off as i64)?;
            let [(v, scale)] = terms[..] else { return None };
            index = own_run(f, inputs, v)?;
            if scale != size || !(0..size as i64).contains(&at) || at % 4 != 0 || ty.bytes() != 4 || mem.has(Mem::VOLATILE) {
                return None;
            }
            all.push(Touch { block, inst, word: at as u32 / 4, ty: if ty == Type::F32 { ty } else { Type::I32 }, stores });
        }
        let mut leaks = false;
        f.term_operands(&b.term, |v| leaks |= root(f, v) == base);
        if leaks {
            return None;
        }
    }
    (!all.is_empty()).then_some(Element { all, index, base, size })
}

fn next_of(f: &Function, b: Block) -> Vec<Block> {
    let mut all = vec![];
    f.successors(b, |t| all.push(t.block));
    all
}

fn counts_the_runs(f: &Function, inputs: &[Input], b: Block) -> bool {
    let Term::Br { cond, .. } = f.blocks[b].term else { return false };
    matches!(f.def_inst(cond), Some(Inst::Cmp(_, x, y)) if own_run(f, inputs, x).is_some() || own_run(f, inputs, y).is_some())
}

fn met_on_every_way(f: &Function, cfg: &Cfg, inputs: &[Input], mut met: Vec<bool>) -> Vec<bool> {
    let mut goes_on = true;
    while goes_on {
        goes_on = false;
        for &b in cfg.rpo.iter().rev() {
            let next = next_of(f, b);
            let mut all = next.iter().map(|t| met[t.0 as usize]);
            let now = !next.is_empty() && if b == Function::ENTRY && counts_the_runs(f, inputs, b) { all.any(|x| x) } else { all.all(|x| x) };
            if now && !met[b.0 as usize] {
                met[b.0 as usize] = true;
                goes_on = true;
            }
        }
    }
    met
}

fn blocks_of(f: &Function, all: &[Touch], has: impl Fn(&Touch) -> bool) -> Vec<bool> {
    let mut here = vec![false; f.blocks.len()];
    all.iter().filter(|t| has(t)).for_each(|t| here[t.block.0 as usize] = true);
    here
}

fn stored_behind(f: &Function, cfg: &Cfg, home: Block, all: &[Touch], on_every_way: bool) -> Vec<bool> {
    let own: Vec<Block> = cfg.rpo.iter().copied().filter(|b| cfg.dominates(home, *b)).collect();
    let here = blocks_of(f, all, |t| t.stores);
    let mut stored = here.clone();
    if on_every_way {
        own.iter().for_each(|b| stored[b.0 as usize] = true);
    }
    let mut goes_on = true;
    while goes_on {
        goes_on = false;
        for &b in &own {
            let mut before = cfg.preds[b].iter().map(|p| cfg.dominates(home, *p) && stored[p.0 as usize]);
            let comes = b != home && if on_every_way { before.all(|x| x) } else { before.any(|x| x) };
            let now = here[b.0 as usize] || comes;
            goes_on |= now != stored[b.0 as usize];
            stored[b.0 as usize] = now;
        }
    }
    stored
}

struct Plan {
    first: u32,
    ty: Type,
    home: Block,
    ways_out: Vec<(Block, Option<Block>)>,
}

fn plan(f: &Function, cfg: &Cfg, loops: &Loops, inputs: &[Input], stops: &[bool], e: &Element, first: u32) -> Option<Plan> {
    let own: Vec<Touch> = e.all.iter().copied().filter(|t| t.word / PIECE * PIECE == first).collect();
    let words = |has: &dyn Fn(&Touch) -> bool| (first..first + PIECE).filter(|w| own.iter().any(|t| t.word == *w && has(t))).count() as u32;
    let is_in_part = |t: &Touch| words(&|o| o.stores == t.stores && o.block == t.block) < PIECE;
    if !own.iter().any(|t| t.stores) || !own.iter().any(is_in_part) {
        return None;
    }
    let home = own.iter().map(|t| t.block).reduce(|a, b| cfg.common_dominator(a, b))?;
    let reads = blocks_of(f, &own, |t| !t.stores).iter().zip(stops).map(|(a, b)| *a || *b).collect();
    let is_there = blocks_of(f, &e.all, |_| true);
    let is_read = met_on_every_way(f, cfg, inputs, reads)[home.0 as usize];
    if loops.depth(home) > 0 || home == Function::ENTRY && !is_there[0] || !is_read || !met_on_every_way(f, cfg, inputs, is_there)[home.0 as usize] {
        return None;
    }
    let (always, some) = (stored_behind(f, cfg, home, &e.all, true), stored_behind(f, cfg, home, &own, false));
    let within: Vec<Block> = cfg.rpo.iter().copied().filter(|b| cfg.dominates(home, *b)).collect();
    let leaves = |b: Block| matches!(f.blocks[b].term, Term::Ret(_)) || next_of(f, b).iter().any(|t| !cfg.dominates(home, *t));
    let is_apart = within.iter().any(|b| leaves(*b) && !always[b.0 as usize] && !stops[b.0 as usize]);
    let sure = stored_behind(f, cfg, home, &own, true);
    let is_mixed = |b: Block| some[b.0 as usize] && !sure[b.0 as usize];
    let fills = own.iter().any(|t| t.stores && is_in_part(t));
    if is_apart && (fills || within.iter().any(|b| is_mixed(*b) && next_of(f, *b).iter().any(|t| cfg.dominates(home, *t) && !is_mixed(*t)))) {
        return None;
    }
    let stored = if is_apart { &sure } else { &some };
    let mut ways_out = vec![];
    for &b in &within {
        let ends: Vec<Option<Block>> = match f.blocks[b].term {
            Term::Ret(_) => vec![None],
            Term::Jump(_) | Term::Br { .. } => {
                let mut next = next_of(f, b);
                next.dedup();
                next.into_iter().filter(|t| !cfg.dominates(home, *t) || is_apart && is_mixed(*t)).map(Some).collect()
            }
            Term::Unreachable => vec![],
            _ => return None,
        };
        if stored[b.0 as usize] {
            ways_out.extend(ends.into_iter().map(|t| (b, t)));
        }
    }
    let ty = if words(&|_| true) == PIECE && own.iter().all(|t| t.ty == Type::F32) { Type::F32 } else { Type::I32 };
    (ways_out.len() <= MOST_WAYS_OUT).then_some(Plan { first, ty, home, ways_out })
}

fn on_the_way(f: &mut Function, made: &mut FxHashMap<(Block, Block), Vec<Block>>, from: Block, to: Option<Block>) -> Vec<Block> {
    let Some(to) = to else { return vec![from] };
    if let Some(all) = made.get(&(from, to)) {
        return all.clone();
    }
    let Term::Br { cond, mut then, mut els, hint } = f.blocks[from].term else { return vec![from] };
    let mut all = vec![];
    for t in [&mut then, &mut els] {
        if t.block == to {
            *t = block_that_jumps(f, *t, &[], from);
            all.push(t.block);
        }
    }
    f.blocks[from].term = Term::Br { cond, then, els, hint };
    made.insert((from, to), all.clone());
    all
}

struct Writer<'a> {
    f: &'a mut Function,
    out: Vec<InstId>,
    span: Span,
}

impl Writer<'_> {
    fn one(&mut self, op: Inst, ty: Type) -> Value {
        let i = self.f.make_inst(op, &[ty], self.span);
        self.out.push(i);
        self.f.insts[i].first
    }
    fn load(&mut self, ty: Type, p: Value) -> Value {
        self.one(Inst::Load(ty, p, 0, Mem::align(4)), ty)
    }
    fn store(&mut self, v: Value, p: Value) {
        let i = self.f.make_inst(Inst::Store(v, p, 0, Mem::align(4)), &[], self.span);
        self.out.push(i);
    }
    fn slot(&mut self, s: Slot) -> Value {
        let ptr = self.f.pointer();
        self.one(Inst::SlotAddr(s, 0), ptr)
    }
    fn word(&mut self, e: &Element, word: u32) -> Value {
        let ptr = self.f.pointer();
        let index = if self.f.ty(e.index) == Type::I64 { e.index } else { self.one(Inst::Cast(CastOp::Zext, Type::I64, e.index), Type::I64) };
        self.one(Inst::Addr { base: e.base, index, scale: e.size, disp: word as i32 * 4 }, ptr)
    }
}

fn load_all(f: &mut Function, e: &Element, p: &Plan, slots: &[Slot]) {
    let own = &f.blocks[p.home].insts;
    let at = own.iter().position(|i| e.all.iter().any(|t| t.inst == *i)).unwrap_or(own.len());
    let span = f.spans[e.all[0].inst];
    let mut w = Writer { f, out: vec![], span };
    for (word, slot) in (p.first..).zip(slots) {
        let from = w.word(e, word);
        let v = w.load(p.ty, from);
        let to = w.slot(*slot);
        w.store(v, to);
    }
    let out = w.out;
    f.blocks[p.home].insts.splice(at..at, out);
}

fn use_slots(f: &mut Function, e: &Element, p: &Plan, slots: &[Slot]) {
    for t in &e.all {
        let Some(slot) = t.word.checked_sub(p.first).and_then(|k| slots.get(k as usize)) else { continue };
        let (op, span) = (f.insts[t.inst].op, f.spans[t.inst]);
        let mut w = Writer { f, out: vec![], span };
        if let Inst::Store(v, ..) = op {
            let v = if w.f.ty(v) == p.ty { v } else { w.one(Inst::Cast(CastOp::Bitcast, p.ty, v), p.ty) };
            let to = w.slot(*slot);
            w.store(v, to);
        } else {
            let from = w.slot(*slot);
            let own = w.f.ty(w.f.insts[t.inst].first);
            w.f.insts[t.inst].op = if own == p.ty {
                Inst::Load(own, from, 0, Mem::align(4))
            } else {
                let v = w.load(p.ty, from);
                Inst::Cast(CastOp::Bitcast, own, v)
            };
            w.out.push(t.inst);
        }
        let out = w.out;
        let own = &mut f.blocks[t.block].insts;
        let at = own.iter().position(|i| *i == t.inst).unwrap();
        own.splice(at..at + 1, out);
    }
}

fn store_all(f: &mut Function, e: &Element, p: &Plan, slots: &[Slot], made: &mut FxHashMap<(Block, Block), Vec<Block>>) {
    let span = f.spans[e.all[0].inst];
    for (from, to) in &p.ways_out {
        for b in on_the_way(f, made, *from, *to) {
            let mut w = Writer { f, out: vec![], span };
            for (word, slot) in (p.first..).zip(slots) {
                let from = w.slot(*slot);
                let v = w.load(p.ty, from);
                let to = w.word(e, word);
                w.store(v, to);
            }
            let out = w.out;
            f.blocks[b].insts.extend(out);
        }
    }
}

pub fn own_elements_at_once(f: &mut Function, inputs: &[Input], apart: &[u32], stop: &dyn Fn(InstId) -> bool) -> bool {
    let mut is_any = false;
    for (k, input) in inputs.iter().enumerate() {
        let Input::Buffer { access: Access::Writes, size, place } = *input else { continue };
        if size == 0 || size % (PIECE * 4) != 0 || apart.contains(&place) {
            continue;
        }
        let base = f.blocks[Function::ENTRY].params[k];
        let Some(e) = own_element(f, inputs, base, size) else { continue };
        let cfg = Cfg::compute(f);
        let loops = Loops::compute(f, &cfg);
        let stops: Vec<bool> = f.blocks.iter().map(|b| b.insts.iter().any(|i| stop(*i))).collect();
        let plans: Vec<Plan> = (0..size / 4).step_by(PIECE as usize).filter_map(|first| plan(f, &cfg, &loops, inputs, &stops, &e, first)).collect();
        let slots: Vec<Vec<Slot>> = plans.iter().map(|_| (0..PIECE).map(|_| f.slots.push(SlotData { size: 4, align_log2: 2, lent: false })).collect()).collect();
        plans.iter().zip(&slots).for_each(|(p, own)| load_all(f, &e, p, own));
        plans.iter().zip(&slots).for_each(|(p, own)| use_slots(f, &e, p, own));
        let mut made = FxHashMap::default();
        plans.iter().zip(&slots).for_each(|(p, own)| store_all(f, &e, p, own, &mut made));
        is_any |= !plans.is_empty();
    }
    is_any
}
