use crate::legal::{Refusal, TROUBLE};
use crate::near;
use crate::shader::{Access, Input};
use dream_base::{FxHashMap, FxHashSet, IndexVec, Span};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, Builder, Callee, Def, FuncDecl, FuncId, Function, Inst, InstId, Mem, Module, Param, Target, Term, Type, Value};

pub const MEET: &str = "gpu.meet";
pub const MEET_FAR: &str = "gpu.meet_far";
pub const ROOM: &str = "gpu.room";
pub const START: &str = "gpu.start";
pub const SKIPS: &str = "gpu.skips";
const MOST_SHARED: u64 = 16384;

fn calls(m: &Module, op: &Inst, name: &str) -> bool {
    matches!(op, Inst::Call(Callee::Func(g), _) if m.decls[*g].name == name)
}

pub fn takes_rooms(m: &Module, f: &Function) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| calls(m, &f.insts[*i].op, ROOM))
}

pub fn rooms(m: &Module, f: &Function) -> Vec<Value> {
    f.blocks.iter().flat_map(|b| &b.insts).filter(|i| calls(m, &f.insts[**i].op, ROOM)).map(|i| f.insts[*i].first).collect()
}

pub fn is_meeting(decls: &IndexVec<FuncId, FuncDecl>, op: &Inst) -> bool {
    matches!(op, Inst::Call(Callee::Func(g), _) if matches!(decls[*g].name.as_str(), MEET | MEET_FAR))
}

pub fn meets(m: &Module, f: &Function) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| is_meeting(&m.decls, &f.insts[*i].op))
}

fn wrong<T>(message: impl Into<String>, span: Span) -> Result<T, Refusal> {
    Err(Refusal { message: message.into(), span })
}

pub fn give_rooms(m: &mut Module, id: FuncId) -> Result<(), Refusal> {
    let mut f = m.bodies[id].take().unwrap();
    let cfg = Cfg::compute(&f);
    let loops = Loops::compute(&f, &cfg);
    let sites: Vec<(Block, InstId)> = cfg.rpo.iter().flat_map(|b| f.blocks[*b].insts.iter().map(|i| (*b, *i))).filter(|(_, i)| calls(m, &f.insts[*i].op, ROOM)).collect();
    let mut rooms = FxHashMap::default();
    for &(b, i) in &sites {
        let Inst::Call(_, args) = f.insts[i].op else { unreachable!() };
        let known: Vec<Option<i64>> = f.vals[args].iter().map(|v| f.as_iconst(*v)).collect();
        let [Some(size), Some(one)] = known[..] else { return wrong("shares memory of a size that is known only while it runs", f.spans[i]) };
        if one % 4 != 0 {
            return wrong("shares values of a group that are no whole words; `u32` instead of `u8` or `bool` can be shared", f.spans[i]);
        }
        let own = f.insts[i].first;
        if loops.depth(b) > 0 && is_kept(&f, own) {
            return wrong("keeps what a group shared in one round of a loop beside that of the next; share both in front of the loop and change them", f.spans[i]);
        }
        let ty = f.ty(own);
        let room = f.add_param(Function::ENTRY, ty);
        f.sig.params.push(Param { flags: Param::NOALIAS | Param::NONNULL, align_log2: 2, deref: size as u32, ..Param::new(ty) });
        rooms.insert(own, room);
    }
    let to = |v: Value| rooms.get(&v).copied().unwrap_or(v);
    let gone: FxHashSet<InstId> = sites.iter().map(|s| s.1).collect();
    f.blocks.iter_mut().for_each(|b| b.insts.retain(|i| !gone.contains(i)));
    for b in &cfg.rpo {
        for i in f.blocks[*b].insts.clone() {
            f.map_operands(i, to);
        }
        f.map_term_operands(*b, to);
    }
    let mut given: Vec<Value> = rooms.values().copied().collect();
    given.sort();
    for b in cfg.rpo {
        for i in f.blocks[b].insts.clone() {
            if let Inst::Call(Callee::Func(g), _) = f.insts[i].op
                && matches!(&m.decls[g].name[..], MEET | near::NEAR_MEET)
            {
                f.insts[i].op = Inst::Call(Callee::Func(g), f.vals.extend(given.iter().copied()));
                m.decls[g].sig.params = given.iter().map(|v| Param::new(f.ty(*v))).collect();
            }
        }
    }
    m.decls[id].sig = f.sig.clone();
    m.bodies[id] = Some(f);
    Ok(())
}

fn is_kept(f: &Function, room: Value) -> bool {
    let mut own: FxHashSet<Value> = [room].into_iter().collect();
    loop {
        let before = own.len();
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            let node = &f.insts[*i];
            match node.op {
                Inst::Addr { base, .. } if own.contains(&base) => {
                    own.insert(node.first);
                }
                Inst::Cast(_, _, a) if own.contains(&a) => {
                    own.insert(node.first);
                }
                Inst::Store(v, ..) if own.contains(&v) => return true,
                Inst::Select(_, a, b) if own.contains(&a) || own.contains(&b) => return true,
                _ => {}
            }
        }
        if own.len() == before {
            break;
        }
    }
    f.blocks.iter().any(|b| {
        let mut found = false;
        f.term_operands(&b.term, |v| found |= own.contains(&v));
        found
    })
}

pub(crate) struct Ends {
    after: Vec<Vec<bool>>,
}

impl Ends {
    pub(crate) fn of(f: &Function, rpo: &[Block], leaves_out: &dyn Fn(Block) -> bool) -> Ends {
        let n = f.blocks.len();
        let mut after = vec![vec![true; n]; n];
        let next: Vec<Vec<Block>> = f.blocks.ids().map(|b| {
            let mut all = vec![];
            f.successors(b, |t| if !leaves_out(t.block) { all.push(t.block) });
            all
        }).collect();
        let mut changed = true;
        while changed {
            changed = false;
            for &b in rpo.iter().rev() {
                let mut own = vec![!next[b.0 as usize].is_empty(); n];
                for t in &next[b.0 as usize] {
                    own.iter_mut().zip(&after[t.0 as usize]).for_each(|(o, x)| *o &= *x);
                }
                own[b.0 as usize] = true;
                if own != after[b.0 as usize] {
                    after[b.0 as usize] = own;
                    changed = true;
                }
            }
        }
        Ends { after }
    }
    pub(crate) fn nearest(&self, b: Block, wanted: impl Fn(Block) -> bool) -> Option<Block> {
        let own = &self.after[b.0 as usize];
        let depth = |x: usize| self.after[x].iter().filter(|a| **a).count();
        (0..own.len()).filter(|x| own[*x] && *x != b.0 as usize && wanted(Block(*x as u32))).max_by_key(|x| depth(*x)).map(|x| Block(x as u32))
    }
}

fn meets_first(m: &Module, f: &Function, b: Block) -> bool {
    f.blocks[b].insts.first().is_some_and(|i| calls(m, &f.insts[*i].op, MEET))
}

fn stand_first(m: &Module, f: &mut Function) {
    for b in f.blocks.ids().collect::<Vec<_>>() {
        let mut b = b;
        while let Some(k) = f.blocks[b].insts.iter().enumerate().position(|(k, i)| calls(m, &f.insts[*i].op, MEET) && (k > 0 || !f.blocks[b].params.is_empty())) {
            let next = f.add_block();
            let later = f.blocks[b].insts.split_off(k);
            f.blocks[next].insts = later;
            f.blocks[next].term = std::mem::replace(&mut f.blocks[b].term, Term::Jump(Target { block: next, args: Default::default() }));
            f.blocks[next].term_span = f.blocks[b].term_span;
            f.blocks[next].cold = f.blocks[b].cold;
            b = next;
        }
    }
}

pub(crate) fn doomed(f: &Function, cfg: &Cfg) -> Vec<bool> {
    let mut lost = vec![true; f.blocks.len()];
    let mut open: Vec<Block> = cfg.rpo.iter().copied().filter(|b| matches!(f.blocks[*b].term, Term::Ret(_))).collect();
    while let Some(b) = open.pop() {
        if std::mem::replace(&mut lost[b.0 as usize], false) {
            open.extend(&cfg.preds[b]);
        }
    }
    lost
}

fn out_of_place(m: &Module, f: &Function, cfg: &Cfg) -> Result<(), Refusal> {
    let mut inside: FxHashSet<Block> = FxHashSet::default();
    loop {
        let before = inside.len();
        let mut alone = None;
        for &b in &cfg.rpo {
            let mut is_in = inside.contains(&b);
            for i in &f.blocks[b].insts {
                let op = &f.insts[*i].op;
                if calls(m, op, START) && std::mem::replace(&mut is_in, true) {
                    return wrong("asks a group to do something together while each of its runs is at work by itself: do it before, and give the runs what comes out", f.spans[*i]);
                }
                is_in &= !calls(m, op, MEET);
                if !is_in && matches!(op, Inst::AtomicLoad(..) | Inst::AtomicStore(..) | Inst::AtomicRmw(..) | Inst::CmpXchg(..)) {
                    alone = alone.or(Some(f.spans[*i]));
                }
            }
            if is_in {
                f.successors(b, |t| _ = inside.insert(t.block));
            }
        }
        if inside.len() == before {
            return alone.map_or(Ok(()), |span| wrong("uses an atomic outside of what the runs of a group do, where each of them would do it and see something else: let one of them do it, as in `group.share(|k| if k.index == 0 { … } else { 0 }).at(0)`", span));
        }
    }
}

pub fn let_phases_be_skipped(m: &mut Module, f: &mut Function) -> Result<(), Refusal> {
    stand_first(m, f);
    let cfg = Cfg::compute(f);
    out_of_place(m, f, &cfg)?;
    let lost = doomed(f, &cfg);
    let ends = Ends::of(f, &cfg.rpo, &|b| lost[b.0 as usize]);
    let skips = crate::legal::declared(m, SKIPS, &[Type::I32], &[Type::B1], false);
    let mut around = vec![];
    for &b in &cfg.rpo {
        let Some(k) = f.blocks[b].insts.iter().position(|i| calls(m, &f.insts[*i].op, START)) else { continue };
        let later = f.blocks[b].insts.split_off(k + 1);
        f.blocks[b].insts.pop();
        let Some(to) = ends.nearest(b, |x| meets_first(m, f, x)) else {
            f.blocks[b].insts.extend(later);
            continue;
        };
        let (body, way) = (f.add_block(), f.add_block());
        f.blocks[body].insts = later;
        f.blocks[body].term = std::mem::replace(&mut f.blocks[b].term, Term::None);
        (f.blocks[body].term_span, f.blocks[body].cold) = (f.blocks[b].term_span, f.blocks[b].cold);
        f.blocks[way].cold = true;
        f.blocks[way].term = Term::Jump(Target { block: to, args: Default::default() });
        let mut at = Builder::at(f, b);
        let n = at.iconst(Type::I32, around.len() as i64);
        let is_skipped = at.call(Callee::Func(skips), &[Type::B1], &[n])[0];
        at.br(is_skipped, way, &[], body, &[]);
        around.push(way);
    }
    mend(f, &around);
    Ok(())
}

fn when_skipped(f: &Function, v: Value, asked: &dyn Fn(Value) -> bool) -> Option<bool> {
    if asked(v) {
        return Some(true);
    }
    let Some(Inst::Bin(op, x, y)) = f.def_inst(v) else { return None };
    let either = [x, y].map(|v| f.as_iconst(v).map(|k| k & 1 != 0).or_else(|| when_skipped(f, v, asked)));
    match (op, either) {
        (BinOp::Or, [Some(true), _] | [_, Some(true)]) => Some(true),
        (BinOp::And, [Some(false), _] | [_, Some(false)]) => Some(false),
        (BinOp::Xor, [Some(a), Some(b)]) => Some(a != b),
        _ => None,
    }
}

pub fn skip_what_failed(m: &Module, f: &mut Function) {
    let cfg = Cfg::compute(f);
    let holds = |b: Block, what: &str| f.blocks[b].insts.iter().any(|i| calls(m, &f.insts[*i].op, what));
    let ends_at_once = |b: Block| matches!(f.blocks[b].term, Term::Ret(_)) && holds(b, TROUBLE) && !holds(b, MEET);
    let fails: Vec<bool> = f.blocks.ids().map(ends_at_once).collect();
    let mut asked: FxHashMap<Value, InstId> = FxHashMap::default();
    for i in cfg.rpo.iter().flat_map(|b| &f.blocks[*b].insts).filter(|i| calls(m, &f.insts[**i].op, SKIPS)) {
        asked.insert(f.insts[*i].first, *i);
    }
    let mut phases: FxHashMap<Block, (Target, Block)> = FxHashMap::default();
    for &b in &cfg.rpo {
        if let Term::Br { cond, then, els, .. } = f.blocks[b].term
            && let Some(holds) = when_skipped(f, cond, &|v| asked.contains_key(&v))
        {
            phases.insert(b, if holds { (then, els.block) } else { (els, then.block) });
        }
    }
    let end_of = |f: &Function, t: Target| {
        let mut t = t;
        while f.blocks[t.block].params.is_empty() && f.blocks[t.block].insts.iter().all(|i| f.insts[*i].op.is_const()) {
            let Term::Jump(next) = f.blocks[t.block].term else { break };
            t = next;
        }
        t.block
    };
    let mut twins: FxHashMap<(Block, Block), Block> = FxHashMap::default();
    for &p in &cfg.rpo {
        let mut all = vec![];
        f.successors(p, |t| if fails[t.block.0 as usize] { all.push(t.block) });
        if all.is_empty() {
            continue;
        }
        let mut s = p;
        let found = loop {
            if let Some((to, body)) = phases.get(&s) {
                if s == p && all.contains(body) {
                    all.retain(|fail| fail == body);
                    break Some(s);
                }
                let end = end_of(f, *to);
                break (s != p && cfg.dominates(*body, p) && !cfg.dominates(end, p)).then_some(s);
            }
            if s == Function::ENTRY {
                break None;
            }
            s = cfg.idom[s];
        };
        let Some(s) = found else { continue };
        for fail in all {
            twins.entry((fail, s)).or_insert_with(|| {
                let mut c = dream_opt::clone::Cloner::default();
                c.region(f, &[fail]);
                let own = c.block(fail);
                let to = phases[&s].0;
                f.blocks[own].term = Term::Jump(Target { block: to.block, args: f.vals.extend(f.vals[to.args].to_vec()) });
                own
            });
        }
        f.map_targets(p, |t| twins.get(&(t.block, s)).map_or(t, |own| Target { block: *own, args: t.args }));
    }
    for i in asked.values() {
        f.insts[*i].op = Inst::Iconst(Type::B1, 0);
    }
}

fn mend(f: &mut Function, fails: &[Block]) {
    let cfg = Cfg::compute(f);
    let mut home: IndexVec<Value, Block> = IndexVec::from_elem(Block::NONE, f.values.len());
    for &b in &cfg.rpo {
        f.blocks[b].params.iter().for_each(|v| home[*v] = b);
        f.blocks[b].insts.iter().flat_map(|i| f.insts[*i].results()).for_each(|v| home[v] = b);
    }
    let mut m = Mender { cfg: &cfg, home, copy_of: FxHashMap::default(), slots: vec![], slot_of: FxHashMap::default() };
    for &b in &cfg.rpo {
        let mut made = FxHashMap::default();
        let old = std::mem::take(&mut f.blocks[b].insts);
        for i in old {
            let mut wanted = vec![];
            f.operands(&f.insts[i].op, |v| wanted.push(v));
            wanted.retain(|v| m.is_lost(*v, b));
            let lost: Vec<(Value, Value)> = wanted.into_iter().map(|v| (v, m.brought(f, v, b, &mut made))).collect();
            if !lost.is_empty() {
                f.map_operands(i, |v| lost.iter().find(|l| l.0 == v).map_or(v, |l| l.1));
            }
            f.blocks[b].insts.push(i);
        }
        let mut wanted = vec![];
        f.term_operands(&f.blocks[b].term, |v| wanted.push(v));
        wanted.retain(|v| m.is_lost(*v, b));
        let lost: Vec<(Value, Value)> = wanted.into_iter().map(|v| (v, m.brought(f, v, b, &mut made))).collect();
        if !lost.is_empty() {
            f.map_term_operands(b, |v| lost.iter().find(|l| l.0 == v).map_or(v, |l| l.1));
        }
    }
    let slots = m.slots;
    for (v, s) in slots {
        let b = m.home[v];
        let at = match f.values[v].def {
            Def::Param(..) => 0,
            Def::Inst(i, _) => f.blocks[b].insts.iter().position(|x| *x == i).unwrap() + 1,
        };
        let ptr = f.pointer();
        let place = f.make_inst(Inst::SlotAddr(s, 0), &[ptr], Span::NONE);
        let to = f.insts[place].first;
        let store = f.make_inst(Inst::Store(v, to, 0, Mem::natural(f.ty(v))), &[], Span::NONE);
        f.blocks[b].insts.splice(at..at, [place, store]);
        let ty = f.ty(v);
        for own in fails {
            let nothing = if ty.is_vector() {
                Inst::Vconst(ty, f.consts.push(vec![0; ty.bytes() as usize].into()))
            } else if ty.is_float() {
                Inst::Fconst(ty, 0)
            } else {
                Inst::Iconst(ty, 0)
            };
            let nothing = f.make_inst(nothing, &[ty], Span::NONE);
            let place = f.make_inst(Inst::SlotAddr(s, 0), &[ptr], Span::NONE);
            let (zero, to) = (f.insts[nothing].first, f.insts[place].first);
            let store = f.make_inst(Inst::Store(zero, to, 0, Mem::natural(ty)), &[], Span::NONE);
            f.blocks[*own].insts.extend([nothing, place, store]);
        }
    }
}

struct Mender<'a> {
    cfg: &'a Cfg,
    home: IndexVec<Value, Block>,
    copy_of: FxHashMap<Value, Value>,
    slots: Vec<(Value, dream_ir::Slot)>,
    slot_of: FxHashMap<Value, dream_ir::Slot>,
}

impl Mender<'_> {
    fn is_lost(&self, v: Value, at: Block) -> bool {
        self.home.get(v).is_some_and(|h| *h != at && !self.cfg.dominates(*h, at))
    }
    fn brought(&mut self, f: &mut Function, v: Value, at: Block, made: &mut FxHashMap<Value, Value>) -> Value {
        let v = self.copy_of.get(&v).copied().unwrap_or(v);
        if !self.is_lost(v, at) {
            return v;
        }
        if let Some(v) = made.get(&v) {
            return *v;
        }
        let new = match f.values[v].def {
            Def::Inst(i, 0) if f.insts[i].count == 1 && f.insts[i].op.is_pure() && !f.insts[i].op.may_ub() && !matches!(f.insts[i].op, Inst::Call(..)) => {
                let op = f.insts[i].op;
                let mut wanted = vec![];
                f.operands(&op, |v| wanted.push(v));
                let all: Vec<(Value, Value)> = wanted.into_iter().map(|x| (x, if self.is_lost(x, at) { self.brought(f, x, at, made) } else { x })).collect();
                let ty = f.ty(v);
                let i = f.make_inst(op, &[ty], f.spans[i]);
                f.map_operands(i, |v| all.iter().find(|l| l.0 == v).map_or(v, |l| l.1));
                f.blocks[at].insts.push(i);
                f.insts[i].first
            }
            _ => {
                let slot = *self.slot_of.entry(v).or_insert_with(|| {
                    let bytes = f.ty(v).bytes().max(4);
                    let s = f.slots.push(dream_ir::SlotData { size: bytes, align_log2: bytes.trailing_zeros() as u8, lent: false });
                    self.slots.push((v, s));
                    s
                });
                let (ptr, ty) = (f.pointer(), f.ty(v));
                let place = f.make_inst(Inst::SlotAddr(slot, 0), &[ptr], Span::NONE);
                let from = f.insts[place].first;
                let load = f.make_inst(Inst::Load(ty, from, 0, Mem::natural(ty)), &[ty], Span::NONE);
                f.blocks[at].insts.extend([place, load]);
                f.insts[load].first
            }
        };
        while self.home.len() < f.values.len() {
            self.home.push(at);
        }
        self.copy_of.insert(new, v);
        made.insert(v, new);
        new
    }
}

#[derive(Clone, Copy)]
struct Touch {
    room: u32,
    is_far: bool,
    writes: bool,
    own: Option<u32>,
    at: (Block, usize),
}

struct Look<'a> {
    m: &'a Module,
    f: &'a Function,
    inputs: &'a [Input],
    cfg: Cfg,
    ends: Ends,
    varies: Vec<bool>,
    apart: Vec<bool>,
    dirty: Vec<FxHashSet<u32>>,
}

pub(crate) fn root(f: &Function, mut p: Value) -> Option<u32> {
    while let Some(Inst::Addr { base, .. }) = f.def_inst(p) {
        p = base;
    }
    match f.values[p].def {
        Def::Param(Function::ENTRY, k) => Some(k),
        _ => None,
    }
}

impl Look<'_> {
    fn shared(&self, p: Value) -> Option<u32> {
        root(self.f, p).filter(|k| matches!(self.inputs[*k as usize], Input::Shared { .. }))
    }
    fn place_varies(&self, mut p: Value) -> bool {
        while let Some(Inst::Addr { base, index, .. }) = self.f.def_inst(p) {
            if index.is_some() && self.varies[index.0 as usize] {
                return true;
            }
            p = base;
        }
        false
    }
    fn is_one_for_all(&self, p: Value, dirty: &FxHashSet<u32>) -> bool {
        if self.place_varies(p) {
            return false;
        }
        let Some(k) = root(self.f, p) else { return false };
        match self.inputs[k as usize] {
            Input::Given => true,
            Input::Buffer { access, .. } => access == Access::Reads,
            Input::Shared { .. } => !dirty.contains(&k),
            _ => false,
        }
    }
    fn result_varies(&self, op: &Inst, dirty: &FxHashSet<u32>) -> bool {
        let any = |op: &Inst| {
            let mut any = false;
            self.f.operands(op, |v| any |= if self.f.ty(v).is_ptr() { self.place_varies(v) } else { self.varies[v.0 as usize] });
            any
        };
        match op {
            Inst::Load(_, p, ..) => match self.slot(*p) {
                Some(s) => self.place_varies(*p) || self.slot_varies(s),
                None => !self.is_one_for_all(*p, dirty),
            },
            Inst::AtomicLoad(_, p, _) => !self.is_one_for_all(*p, dirty),
            Inst::AtomicRmw(..) | Inst::CmpXchg(..) => true,
            op => near::varies(self.m, op).unwrap_or_else(|| any(op)),
        }
    }
    fn slot(&self, mut p: Value) -> Option<dream_ir::Slot> {
        while let Some(Inst::Addr { base, .. }) = self.f.def_inst(p) {
            p = base;
        }
        match self.f.def_inst(p) {
            Some(Inst::SlotAddr(s, _)) => Some(s),
            _ => None,
        }
    }
    fn slot_varies(&self, s: dream_ir::Slot) -> bool {
        self.cfg.rpo.iter().any(|b| self.f.blocks[*b].insts.iter().any(|i| matches!(self.f.insts[*i].op, Inst::Store(v, p, ..) if self.slot(p) == Some(s) && (self.apart[b.0 as usize] || self.varies[v.0 as usize] || self.place_varies(p)))))
    }
    fn part_ways(&mut self, b: Block) {
        let end = self.ends.nearest(b, |_| true);
        let mut open = vec![];
        self.f.successors(b, |t| open.push(t.block));
        let mut seen: FxHashSet<Block> = FxHashSet::default();
        while let Some(x) = open.pop() {
            for v in &self.f.blocks[x].params {
                self.varies[v.0 as usize] = true;
            }
            if Some(x) == end || !seen.insert(x) {
                continue;
            }
            self.apart[x.0 as usize] = true;
            self.f.successors(x, |t| open.push(t.block));
        }
    }
    fn writes_until_here(&mut self) {
        let n = self.f.blocks.len();
        self.dirty = vec![FxHashSet::default(); n];
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &self.cfg.rpo {
                let mut now = self.dirty[b.0 as usize].clone();
                for i in &self.f.blocks[b].insts {
                    self.step(&self.f.insts[*i].op, &mut now);
                }
                self.f.successors(b, |t| {
                    for k in &now {
                        changed |= self.dirty[t.block.0 as usize].insert(*k);
                    }
                });
            }
        }
    }
    fn step(&self, op: &Inst, now: &mut FxHashSet<u32>) {
        if calls(self.m, op, MEET) {
            now.clear();
        }
        if let Inst::Store(_, p, ..) | Inst::AtomicStore(_, p, _) | Inst::AtomicRmw(_, p, ..) | Inst::CmpXchg(p, ..) = op
            && let Some(k) = self.shared(*p)
        {
            now.insert(k);
        }
    }
    fn find(&mut self) {
        self.writes_until_here();
        let entry = self.f.blocks[Function::ENTRY].params.iter().zip(self.inputs);
        entry.for_each(|(v, i)| self.varies[v.0 as usize] = !matches!(i, Input::Group | Input::Given | Input::Buffer { .. } | Input::Shared { .. } | Input::Picture { .. } | Input::Shadow { .. } | Input::Numbers { .. } | Input::Canvas { .. }));
        loop {
            let (before, apart) = (self.varies.clone(), self.apart.clone());
            for b in self.cfg.rpo.clone() {
                let mut dirty = self.dirty[b.0 as usize].clone();
                for i in &self.f.blocks[b].insts {
                    let node = &self.f.insts[*i];
                    if node.count > 0 && self.result_varies(&node.op, &dirty) {
                        node.results().for_each(|v| self.varies[v.0 as usize] = true);
                    }
                    self.step(&node.op, &mut dirty);
                }
                let f = self.f;
                f.successors(b, |t| {
                    for (p, a) in f.blocks[t.block].params.iter().zip(&f.vals[t.args]) {
                        self.varies[p.0 as usize] |= self.varies[a.0 as usize];
                    }
                });
                if let Term::Br { cond, .. } = f.blocks[b].term
                    && self.varies[cond.0 as usize]
                {
                    self.part_ways(b);
                }
            }
            if self.varies == before && self.apart == apart {
                return;
            }
        }
    }
    fn touches(&self) -> Vec<Touch> {
        let f = self.f;
        let mut all = vec![];
        for &b in &self.cfg.rpo {
            for (k, i) in f.blocks[b].insts.iter().enumerate() {
                let (p, off, ty, writes) = match f.insts[*i].op {
                    Inst::Load(ty, p, off, _) => (p, off, ty, false),
                    Inst::AtomicLoad(ty, p, _) => (p, 0, ty, false),
                    Inst::Store(v, p, off, _) => (p, off, f.ty(v), true),
                    Inst::AtomicStore(v, p, _) | Inst::AtomicRmw(_, p, v, _) | Inst::CmpXchg(p, v, ..) => (p, 0, f.ty(v), true),
                    _ => continue,
                };
                let touch = Touch { room: 0, is_far: false, writes, own: self.own_part(p, off as i64, ty.bytes() as i64), at: (b, k) };
                if let Some(room) = self.shared(p) {
                    all.push(Touch { room, ..touch });
                } else if let Some(room) = root(f, p).filter(|_| matches!(f.insts[*i].op, Inst::AtomicLoad(..) | Inst::AtomicStore(..) | Inst::AtomicRmw(..) | Inst::CmpXchg(..))) {
                    all.push(Touch { room, is_far: true, ..touch });
                }
            }
        }
        all
    }
    fn own_part(&self, p: Value, off: i64, bytes: i64) -> Option<u32> {
        let f = self.f;
        let Some(Inst::Addr { base, index, scale, disp }) = f.def_inst(p) else { return None };
        if index.is_none() {
            return None;
        }
        let index = match f.def_inst(index) {
            Some(Inst::Cast(_, _, word)) => word,
            _ => index,
        };
        let is_lane = matches!(f.values[index].def, Def::Param(Function::ENTRY, k) if self.inputs[k as usize] == Input::Lane);
        let first = disp as i64 + off;
        (f.def_inst(base).is_none() && is_lane && first >= 0 && first + bytes <= scale as i64).then_some(scale as u32)
    }
    fn is_needed(&self, touches: &[Touch], gone: &FxHashSet<(Block, usize)>) -> bool {
        touches.iter().any(|a| {
            let mut seen = FxHashSet::default();
            let mut open = vec![(a.at.0, a.at.1 + 1, false)];
            while let Some((b, from, mut has_met)) = open.pop() {
                let insts = &self.f.blocks[b].insts;
                let mut stops = false;
                for (k, i) in insts.iter().enumerate().skip(from) {
                    if calls(self.m, &self.f.insts[*i].op, MEET) {
                        if !gone.contains(&(b, k)) {
                            stops = true;
                            break;
                        }
                        has_met = true;
                    }
                    if has_met && touches.iter().any(|t| t.at == (b, k) && t.room == a.room && (t.writes || a.writes) && !(t.own.is_some() && t.own == a.own)) {
                        return true;
                    }
                }
                if !stops {
                    self.f.successors(b, |t| if seen.insert((t.block, has_met)) { open.push((t.block, 0, has_met)) });
                }
            }
            false
        })
    }
}

pub fn settle(module: &mut Module, f: &mut Function, inputs: &[Input]) -> Result<(), Refusal> {
    let cfg = Cfg::compute(f);
    let ends = Ends::of(f, &cfg.rpo, &|_| false);
    let (n, blocks) = (f.values.len(), f.blocks.len());
    let m = &*module;
    let mut l = Look { m, f, inputs, cfg, ends, varies: vec![false; n], apart: vec![false; blocks], dirty: vec![] };
    l.find();
    let all: Vec<(Block, usize)> = l.cfg.rpo.iter().flat_map(|b| f.blocks[*b].insts.iter().enumerate().filter(|(_, i)| calls(m, &f.insts[**i].op, MEET)).map(|(k, _)| (*b, k))).collect();
    let together = l.cfg.rpo.iter().flat_map(|b| f.blocks[*b].insts.iter().enumerate().filter(|(_, i)| near::works_together(m, &f.insts[**i].op)).map(|(k, _)| (*b, k))).collect::<Vec<_>>();
    if let Some((b, k)) = all.iter().chain(&together).find(|x| l.apart[x.0.0 as usize]) {
        let mut plain = f.clone();
        if dream_opt::pause::drop_needless_params(&mut plain) {
            *f = plain;
            return settle(module, f, inputs);
        }
        return wrong("lets some runs of a group do together what others leave out: whether a group goes on has to depend on what is the same for all of its runs, not on a lane, on what a lane made, or on what others change", f.spans[f.blocks[*b].insts[*k]]);
    }
    let touches = l.touches();
    let mut gone = FxHashSet::default();
    for x in all.iter().rev() {
        gone.insert(*x);
        if l.is_needed(&touches, &gone) {
            gone.remove(x);
        }
    }
    let far: Vec<Touch> = touches.into_iter().filter(|t| t.is_far).collect();
    let mut near = gone.clone();
    for x in all.iter().rev().filter(|x| !gone.contains(x)) {
        near.insert(*x);
        if l.is_needed(&far, &near) {
            near.remove(x);
        }
    }
    let orders_far: Vec<InstId> = all.iter().filter(|x| !near.contains(x)).map(|(b, k)| f.blocks[*b].insts[*k]).collect();
    let lost: FxHashSet<InstId> = gone.iter().map(|(b, k)| f.blocks[*b].insts[*k]).collect();
    f.blocks.iter_mut().for_each(|b| b.insts.retain(|i| !lost.contains(i)));
    if !orders_far.is_empty() {
        let to = Callee::Func(crate::legal::declared(module, MEET_FAR, &[], &[], false));
        for i in orders_far {
            f.insts[i].op = Inst::Call(to, Default::default());
        }
    }
    Ok(())
}

struct Room {
    param: u32,
    size: u32,
    span: Span,
    types: FxHashSet<(Type, bool)>,
    reads: Vec<usize>,
    writes: Vec<usize>,
    holds: Vec<bool>,
    near: Vec<bool>,
    is_open: bool,
}

struct Pieces {
    first: Vec<usize>,
    next: Vec<(Vec<usize>, bool)>,
    before: Vec<Vec<usize>>,
}

impl Pieces {
    fn of(m: &Module, f: &Function) -> Pieces {
        let is_meeting = |i: &InstId| calls(m, &f.insts[*i].op, MEET) || calls(m, &f.insts[*i].op, MEET_FAR);
        let mut first = vec![];
        let mut count = 0;
        for b in f.blocks.ids() {
            first.push(count);
            count += 1 + f.blocks[b].insts.iter().filter(|i| is_meeting(i)).count();
        }
        let mut next = vec![];
        for b in f.blocks.ids() {
            let last = first.get(b.0 as usize + 1).copied().unwrap_or(count) - 1;
            next.extend((next.len()..last).map(|k| (vec![k + 1], true)).collect::<Vec<_>>());
            let mut all = vec![];
            f.successors(b, |t| all.push(first[t.block.0 as usize]));
            next.push((all, false));
        }
        let mut before = vec![vec![]; count];
        for (k, (all, _)) in next.iter().enumerate() {
            all.iter().for_each(|t| before[*t].push(k));
        }
        Pieces { first, next, before }
    }
    fn after(&self, from: &[usize], passes_meetings: bool) -> Vec<bool> {
        let mut seen = vec![false; self.next.len()];
        let mut open = from.to_vec();
        while let Some(k) = open.pop() {
            if !std::mem::replace(&mut seen[k], true) && (passes_meetings || !self.next[k].1) {
                open.extend(&self.next[k].0);
            }
        }
        seen
    }
    fn until(&self, to: &[usize]) -> Vec<bool> {
        let mut seen = vec![false; self.next.len()];
        let mut open = to.to_vec();
        while let Some(k) = open.pop() {
            if !std::mem::replace(&mut seen[k], true) {
                open.extend(&self.before[k]);
            }
        }
        seen
    }
}

pub fn share_rooms(m: &Module, f: &mut Function, inputs: &mut [Input]) -> Result<(), Refusal> {
    let pieces = Pieces::of(m, f);
    let mut rooms: Vec<Room> = vec![];
    for (k, i) in inputs.iter().enumerate() {
        if let Input::Shared { size, .. } = i {
            rooms.push(Room { param: k as u32, size: *size, span: Span::NONE, types: FxHashSet::default(), reads: vec![], writes: vec![], holds: vec![], near: vec![], is_open: false });
        }
    }
    let room_of = |v: Value| root(f, v).and_then(|k| rooms.iter().position(|r| r.param == k));
    let mut touched = vec![];
    let mut order = Cfg::compute(f).rpo;
    order.extend(f.blocks.ids().filter(|b| !order.contains(b)).collect::<Vec<_>>());
    for b in order {
        let mut piece = pieces.first[b.0 as usize];
        for i in &f.blocks[b].insts {
            let op = &f.insts[*i].op;
            if calls(m, op, MEET) || calls(m, op, MEET_FAR) {
                piece += 1;
                continue;
            }
            if calls(m, op, near::NEAR_MEET) {
                continue;
            }
            let (place, reads, writes, ty) = match *op {
                Inst::Load(ty, p, ..) => (p, true, false, (ty, false)),
                Inst::Store(v, p, ..) => (p, false, true, (f.ty(v), false)),
                Inst::AtomicLoad(ty, p, _) => (p, true, false, (ty, true)),
                Inst::AtomicStore(v, p, _) => (p, false, true, (f.ty(v), true)),
                Inst::AtomicRmw(_, p, v, _) => (p, true, true, (f.ty(v), true)),
                Inst::CmpXchg(p, v, ..) => (p, true, true, (f.ty(v), true)),
                _ => (Value::NONE, false, false, (Type::I32, false)),
            };
            let is_step = matches!(op, Inst::Addr { .. });
            f.operands(op, |v| {
                if f.ty(v).is_ptr()
                    && let Some(r) = room_of(v)
                {
                    touched.push((r, (v == place && !is_step).then_some((piece, reads, writes, ty)), is_step, f.spans[*i]));
                }
            });
        }
        f.term_operands(&f.blocks[b].term, |v| {
            if f.ty(v).is_ptr()
                && let Some(r) = room_of(v)
            {
                touched.push((r, None, false, f.blocks[b].term_span));
            }
        });
    }
    for (r, touch, is_step, span) in touched {
        let r = &mut rooms[r];
        match touch {
            Some((piece, reads, writes, ty)) => {
                if r.span == Span::NONE {
                    r.span = span;
                }
                r.types.insert(ty);
                r.reads.extend(reads.then_some(piece));
                r.writes.extend(writes.then_some(piece));
            }
            None => r.is_open |= !is_step,
        }
    }
    let settle = |r: &mut Room| {
        [&mut r.reads, &mut r.writes].into_iter().for_each(|x| {
            x.sort();
            x.dedup();
        });
        let (from, to) = (pieces.after(&r.writes, true), pieces.until(&r.reads));
        r.holds = from.iter().zip(&to).map(|(a, b)| *a && *b).collect();
        let all = [&r.reads[..], &r.writes[..]].concat();
        r.near = pieces.after(&all, false);
    };
    rooms.iter_mut().for_each(settle);
    rooms.retain(|r| r.is_open || !r.reads.is_empty() || !r.writes.is_empty());
    let all_of = |r: &Room| [&r.reads[..], &r.writes[..]].concat();
    let is_free = |a: &Room, b: &Room| !a.is_open && !b.is_open && !all_of(b).iter().any(|k| a.near[*k]) && !all_of(a).iter().any(|k| b.near[*k]) && !b.writes.iter().any(|k| a.holds[*k]) && !a.writes.iter().any(|k| b.holds[*k]);
    let mut given: Vec<(u32, u32)> = vec![];
    for must in [false, true] {
        let total: u64 = rooms.iter().map(|r| r.size as u64).sum();
        if must && total <= MOST_SHARED {
            break;
        }
        let mut kept: Vec<Room> = vec![];
        for r in std::mem::take(&mut rooms) {
            let Some(to) = kept.iter_mut().find(|k| (must || k.types == r.types) && is_free(k, &r)) else {
                kept.push(r);
                continue;
            };
            given.push((r.param, to.param));
            to.size = to.size.max(r.size);
            to.types.extend(r.types);
            to.reads.extend(r.reads);
            to.writes.extend(r.writes);
            settle(to);
        }
        rooms = kept;
    }
    let total: u64 = rooms.iter().map(|r| r.size as u64).sum();
    if total > MOST_SHARED {
        return wrong(format!("shares {total} bytes in a group; it can share {MOST_SHARED}"), rooms.last().unwrap().span);
    }
    for r in &rooms {
        if let Input::Shared { size, .. } = &mut inputs[r.param as usize] {
            *size = r.size;
        }
    }
    if given.is_empty() {
        return Ok(());
    }
    let params = f.blocks[Function::ENTRY].params.clone();
    let mut to: FxHashMap<Value, Value> = FxHashMap::default();
    for (from, into) in &given {
        let into = params[*into as usize];
        to.insert(params[*from as usize], into);
        to.values_mut().filter(|v| **v == params[*from as usize]).for_each(|v| *v = into);
    }
    let accesses: Vec<(u32, u32, Access)> = given.iter().filter_map(|(a, b)| if let Input::Shared { access, .. } = inputs[*a as usize] { Some((*a, *b, access)) } else { None }).collect();
    for (_, into, own) in accesses {
        if let Input::Shared { access, .. } = &mut inputs[into as usize] {
            *access = match (*access, own) {
                (Access::Shares, _) | (_, Access::Shares) => Access::Shares,
                (Access::Writes, _) | (_, Access::Writes) => Access::Writes,
                _ => Access::Reads,
            };
        }
    }
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, |v| to.get(&v).copied().unwrap_or(v));
        }
    }
    for (_, into) in &given {
        if let Input::Shared { size, .. } = inputs[*into as usize] {
            f.sig.params[*into as usize].deref = size;
        }
    }
    Ok(())
}

pub fn read_by_all(m: &Module, f: &Function, inputs: &[Input]) -> FxHashSet<InstId> {
    let mut found = FxHashSet::default();
    if !meets(m, f) && !near::asks(m, f) {
        return found;
    }
    let cfg = Cfg::compute(f);
    let ends = Ends::of(f, &cfg.rpo, &|_| false);
    let forks: Vec<(Value, FxHashSet<Block>, Option<Block>)> = cfg.rpo.iter().filter_map(|&b| {
        let Term::Br { cond, .. } = f.blocks[b].term else { return None };
        let end = ends.nearest(b, |_| true);
        let mut within = FxHashSet::default();
        let mut open = vec![];
        f.successors(b, |t| open.push(t.block));
        while let Some(x) = open.pop() {
            if Some(x) != end && within.insert(x) {
                f.successors(x, |t| open.push(t.block));
            }
        }
        Some((cond, within, end))
    }).collect();
    let holds_meeting = |b: &Block| f.blocks[*b].insts.iter().any(|i| calls(m, &f.insts[*i].op, MEET) || calls(m, &f.insts[*i].op, MEET_FAR) || near::works_together(m, &f.insts[*i].op));
    let mut open: Vec<Value> = forks.iter().filter(|(_, within, _)| within.iter().any(holds_meeting)).map(|x| x.0).collect();
    let mut seen: FxHashSet<Value> = FxHashSet::default();
    let of_slot = |mut p: Value| {
        while let Some(Inst::Addr { base, .. }) = f.def_inst(p) {
            p = base;
        }
        match f.def_inst(p) {
            Some(Inst::SlotAddr(s, _)) => Some(s),
            _ => None,
        }
    };
    while let Some(v) = open.pop() {
        if !seen.insert(v) {
            continue;
        }
        match f.values[v].def {
            Def::Param(Function::ENTRY, _) => {}
            Def::Param(b, k) => {
                for p in &cfg.preds[b] {
                    f.successors(*p, |t| if t.block == b { open.push(f.vals[t.args][k as usize]) });
                }
                open.extend(forks.iter().filter(|(_, within, end)| within.contains(&b) || *end == Some(b)).map(|x| x.0));
            }
            Def::Inst(i, _) => {
                let op = &f.insts[i].op;
                if near::is_whole(m, op) {
                    found.insert(i);
                    continue;
                }
                f.operands(op, |v| open.push(v));
                let Inst::Load(_, p, ..) = *op else { continue };
                if root(f, p).is_some_and(|k| matches!(inputs[k as usize], Input::Shared { .. })) {
                    found.insert(i);
                }
                let Some(slot) = of_slot(p) else { continue };
                for &b in &cfg.rpo {
                    for i in &f.blocks[b].insts {
                        if let Inst::Store(v, p, ..) = f.insts[*i].op
                            && of_slot(p) == Some(slot)
                        {
                            open.push(v);
                            open.extend(forks.iter().filter(|x| x.1.contains(&b)).map(|x| x.0));
                        }
                    }
                }
            }
        }
    }
    found
}
