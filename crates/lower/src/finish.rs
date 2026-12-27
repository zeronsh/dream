use dream_base::{FxHashMap, IndexVec, List};
use crate::again::Again;
use crate::choose::Choices;
use crate::homes::Record;
use dream_ir::*;
use std::cell::RefCell;

pub fn successors(f: &Function, t: &Term, mut each: impl FnMut(Target)) {
    match *t {
        Term::Jump(t) => each(t),
        Term::Br { then, els, .. } => {
            each(then);
            each(els);
        }
        Term::Switch { cases, default, .. } => {
            each(default);
            f.cases[cases].iter().for_each(|c| each(c.1));
        }
        Term::Invoke { ok, err, .. } => {
            each(ok);
            each(err);
        }
        _ => {}
    }
}

pub const NOWHERE: u32 = u32::MAX;

#[derive(Clone, Copy)]
pub struct Edge {
    pub from: Block,
    pub args: List<Value>,
    pub next: u32,
}
#[derive(Clone, Copy)]
pub struct Spot {
    pub edges: u32,
    reached: bool,
    absorbed: bool,
    pub next: Block,
    end: Block,
    pub becomes: Block,
    homes: u32,
}
#[derive(Clone, Copy)]
pub struct Fate {
    name: Value,
    live: bool,
}
#[derive(Default)]
pub struct Room {
    pub real: Vec<Value>,
    fates: Vec<Fate>,
    pub spots: Vec<Spot>,
    pub edges: Vec<Edge>,
    pub order: Vec<Block>,
    work: Vec<Value>,
    late: Vec<(InstId, InstId)>,
    moved: Vec<(Value, Value)>,
    targets: Vec<(i64, Target)>,
    bound: Vec<u32>,
}
thread_local!(static ROOM: RefCell<Room> = const {
    RefCell::new(Room { real: vec![], fates: vec![], spots: vec![], edges: vec![], order: vec![], work: vec![], late: vec![], moved: vec![], targets: vec![], bound: vec![] })
});

thread_local!(static AGAIN: RefCell<Again> = RefCell::default());

fn real(all: &[Value], v: Value) -> Value {
    if all.is_empty() || v.is_none() { v } else { all[v.0 as usize] }
}

impl Room {
    fn real(&self, v: Value) -> Value {
        real(&self.real, v)
    }
    fn name(&self, v: Value) -> Value {
        let v = self.real(v);
        if v.is_none() { v } else { self.fates[v.0 as usize].name }
    }
    fn target(&self, f: &Function, vals: &mut dream_base::Pool<Value>, t: Target) -> Target {
        let params = &f.blocks[t.block].params;
        let args = vals.extend(params.iter().zip(&f.vals[t.args]).filter(|(p, _)| self.fates[p.0 as usize].live).map(|(_, a)| self.name(*a)));
        Target { block: self.spots[t.block.0 as usize].becomes, args }
    }

    pub fn settled(&self, mut v: Value) -> Value {
        while v.is_some() && let Some(to) = self.real.get(v.0 as usize) && *to != v {
            v = *to;
        }
        v
    }
    pub fn owner(&mut self, mut b: Block) -> Block {
        while let to = self.spots[b.0 as usize].becomes
            && to.is_some()
        {
            let beyond = self.spots[to.0 as usize].becomes;
            if beyond.is_some() {
                self.spots[b.0 as usize].becomes = beyond;
            }
            b = to;
        }
        b
    }
    pub fn end(&self, b: Block) -> Block {
        let end = self.spots[b.0 as usize].end;
        if end.is_none() { b } else { end }
    }
    pub fn link(&mut self, head: Block, at: Block, join: Block, held_by: Block) {
        let after = self.spots[join.0 as usize];
        if held_by == join {
            self.spots[at.0 as usize].next = join;
            self.spots[head.0 as usize].end = self.end(join);
        } else if after.next.is_some() {
            self.spots[at.0 as usize].next = after.next;
            self.spots[head.0 as usize].end = after.end;
        }
    }
    pub fn map_all(&mut self, values: usize) {
        self.real.extend((self.real.len() as u32..values as u32).map(Value));
    }

    fn follow(&mut self, forward: &FxHashMap<Value, Value>, values: usize) {
        self.real.clear();
        if forward.is_empty() {
            return;
        }
        self.map_all(values);
        for (v, to) in forward {
            self.real[v.0 as usize] = *to;
        }
        for v in forward.keys() {
            last(&mut self.real, *v);
        }
    }

    fn find_blocks(&mut self, f: &Function) {
        self.spots.clear();
        self.spots.resize(f.blocks.len(), Spot { edges: NOWHERE, reached: false, absorbed: false, next: Block::NONE, end: Block::NONE, becomes: Block::NONE, homes: NOWHERE });
        self.edges.clear();
        self.order.clear();
        self.order.push(Function::ENTRY);
        self.spots[0].reached = true;
        let mut at = 0;
        while let Some(&from) = self.order.get(at) {
            at += 1;
            successors(f, &f.blocks[from].term, |t| {
                let spot = &mut self.spots[t.block.0 as usize];
                self.edges.push(Edge { from, args: t.args, next: spot.edges });
                spot.edges = self.edges.len() as u32 - 1;
                if !spot.reached {
                    spot.reached = true;
                    self.order.push(t.block);
                }
            });
        }
    }
    pub fn only_edge(&self, b: Block) -> Option<Edge> {
        let e = *self.edges.get(self.spots[b.0 as usize].edges as usize)?;
        (e.next == NOWHERE).then_some(e)
    }

    fn mark(&mut self, v: Value) {
        let v = self.real(v);
        if v.is_some() && !self.fates[v.0 as usize].live {
            self.fates[v.0 as usize].live = true;
            self.work.push(v);
        }
    }
    fn find_live(&mut self, f: &Function) {
        self.fates.clear();
        self.fates.resize(f.values.len(), Fate { name: Value::NONE, live: false });
        self.work.clear();
        for at in 0..self.order.len() {
            let b = &f.blocks[self.order[at]];
            for i in &b.insts {
                let op = &f.insts[*i].op;
                if op.has_effect() {
                    f.operands(op, |v| self.mark(v));
                }
            }
            match b.term {
                Term::Br { cond, .. } => self.mark(cond),
                Term::Switch { val, .. } => self.mark(val),
                Term::Ret(l) | Term::Fail(l) => f.vals[l].iter().for_each(|v| self.mark(*v)),
                Term::Invoke { callee, args, .. } | Term::TailCall(callee, args) => {
                    if let Callee::Indirect(v, _) = callee {
                        self.mark(v);
                    }
                    f.vals[args].iter().for_each(|v| self.mark(*v));
                }
                _ => {}
            }
        }
        while let Some(v) = self.work.pop() {
            match f.values[v].def {
                Def::Inst(i, _) => {
                    let op = &f.insts[i].op;
                    if !op.has_effect() {
                        f.operands(op, |v| self.mark(v));
                    }
                }
                Def::Param(b, n) => {
                    let mut at = self.spots[b.0 as usize].edges;
                    while at != NOWHERE {
                        let e = self.edges[at as usize];
                        if !e.args.is_empty() {
                            self.mark(f.vals[e.args][n as usize]);
                        }
                        at = e.next;
                    }
                }
            }
        }
    }

    fn join_blocks(&mut self, f: &Function) {
        for i in 1..f.blocks.len() as u32 {
            let b = Block(i);
            if !self.spots[i as usize].reached {
                continue;
            }
            let Some(e) = self.only_edge(b) else { continue };
            if matches!(f.blocks[e.from].term, Term::Jump(_)) && e.from != b {
                self.spots[i as usize].absorbed = true;
                self.spots[e.from.0 as usize].next = b;
            }
        }
    }
}

pub fn uses(f: &Function, forward: &FxHashMap<Value, Value>) -> Vec<Sym> {
    ROOM.with_borrow_mut(|room| {
        room.follow(forward, f.values.len());
        room.find_blocks(f);
        room.find_live(f);
        crate::uses_of_these(f, room.order.iter().copied(), |node| node.op.has_effect() || node.results().any(|v| room.fates[v.0 as usize].live))
    })
}

pub fn finish(f: Function, forward: &FxHashMap<Value, Value>, tracked: &mut [Block], homes: &mut Vec<(Value, u32)>) -> Function {
    finish_with(f, forward, tracked, homes, None, None)
}

pub fn finish_with(f: Function, forward: &FxHashMap<Value, Value>, tracked: &mut [Block], homes: &mut Vec<(Value, u32)>, choices: Option<Choices>, record: Option<&mut Record>) -> Function {
    ROOM.with_borrow_mut(|room| tidy(room, f, forward, tracked, homes, choices, record))
}

fn settle_homes(homes: &mut [crate::homes::Home], bound: &[u32], mut at: u32, before: u32, now: (Block, u32)) -> u32 {
    while at != NOWHERE && homes[at as usize].since.1 <= before {
        homes[at as usize].since = now;
        at = bound[at as usize];
    }
    at
}

fn tidy(room: &mut Room, mut f: Function, forward: &FxHashMap<Value, Value>, tracked: &mut [Block], homes: &mut Vec<(Value, u32)>, choices: Option<Choices>, mut record: Option<&mut Record>) -> Function {
    skip_empty(&mut f, tracked);
    room.follow(forward, f.values.len());
    room.find_blocks(&f);
    if let Some(c) = choices {
        if c.make(room, &mut f) {
            room.map_all(f.values.len());
            room.find_blocks(&f);
        }
        AGAIN.with_borrow_mut(|again| again.leave_out(room, &mut f));
    }
    room.find_live(&f);
    room.join_blocks(&f);

    let mut out = Function { sig: std::mem::take(&mut f.sig), attrs: f.attrs, slots: std::mem::take(&mut f.slots), consts: std::mem::take(&mut f.consts), alias: std::mem::take(&mut f.alias), ..Function::default() };
    let heads = room.spots.iter().filter(|s| s.reached && !s.absorbed).count();
    out.blocks = IndexVec::with_capacity(heads);
    out.insts = IndexVec::with_capacity(f.insts.len());
    out.spans = IndexVec::with_capacity(f.insts.len());
    out.values = IndexVec::with_capacity(f.values.len());
    out.vals.raw.reserve(f.vals.raw.len());
    for i in 0..f.blocks.len() as u32 {
        let b = Block(i);
        if !room.spots[i as usize].reached || room.spots[i as usize].absorbed {
            continue;
        }
        let nb = out.add_block();
        let mut c = b;
        let mut most = 0;
        while c.is_some() {
            room.spots[c.0 as usize].becomes = nb;
            most += f.blocks[c].insts.len();
            c = room.spots[c.0 as usize].next;
        }
        out.blocks[nb].insts.reserve_exact(most);
        out.blocks[nb].cold = f.blocks[b].cold;
        let fixed = b == Function::ENTRY || room.only_edge(b).is_some_and(|e| matches!(f.blocks[e.from].term, Term::Invoke { .. }));
        for p in &f.blocks[b].params {
            if fixed || room.fates[p.0 as usize].live {
                room.fates[p.0 as usize].name = out.add_param(nb, f.ty(*p));
            }
        }
    }

    let mut ends = vec![0; if record.is_some() { f.blocks.len() } else { 0 }];
    if let Some(r) = &record {
        r.made.terms.iter().for_each(|(b, at)| ends[b.0 as usize] = *at);
    }
    room.bound.clear();
    if let Some(r) = &mut record {
        room.bound.resize(r.homes.len(), NOWHERE);
        for (k, h) in r.homes.iter_mut().enumerate().rev() {
            match room.spots.get_mut(h.since.0.0 as usize) {
                Some(s) if s.reached => room.bound[k] = std::mem::replace(&mut s.homes, k as u32),
                _ => h.since = (Block::NONE, 0),
            }
        }
    }
    room.late.clear();
    room.moved.clear();
    let mut nb = Block(0);
    for i in 0..f.blocks.len() as u32 {
        if !room.spots[i as usize].reached || room.spots[i as usize].absorbed {
            continue;
        }
        let mut c = Block(i);
        loop {
            let mut home = room.spots[c.0 as usize].homes;
            for (k, i) in f.blocks[c].insts.iter().enumerate() {
                if home != NOWHERE
                    && let Some(r) = &mut record
                {
                    home = settle_homes(&mut r.homes, &room.bound, home, k as u32, (nb, out.blocks[nb].insts.len() as u32));
                }
                let node = &f.insts[*i];
                let keep = node.op.has_effect() || node.results().any(|v| room.fates[v.0 as usize].live);
                if !keep || node.op == Inst::Nop {
                    continue;
                }
                let id = out.insts.next_id();
                let first = if node.count == 0 { Value::NONE } else { out.values.next_id() };
                for (n, v) in node.results().enumerate() {
                    room.fates[v.0 as usize].name = out.values.push(ValueData { ty: f.ty(v), def: Def::Inst(id, n as u32) });
                }
                out.insts.push(InstNode { op: node.op, first, count: node.count });
                if !rename(room, &f, &mut out.vals, &mut out.insts[id].op) {
                    room.late.push((id, *i));
                }
                out.spans.push(f.spans[*i]);
                out.blocks[nb].insts.push(id);
                if let Some(r) = &mut record {
                    r.insts.push(r.made.insts[i.0 as usize]);
                }
            }
            if let Some(r) = &mut record {
                settle_homes(&mut r.homes, &room.bound, home, u32::MAX, (nb, out.blocks[nb].insts.len() as u32));
            }
            let next = room.spots[c.0 as usize].next;
            if next.is_none() {
                break;
            }
            let Term::Jump(t) = f.blocks[c].term else { unreachable!("only a jump leads into the block it is joined with") };
            for (p, a) in f.blocks[next].params.iter().zip(&f.vals[t.args]) {
                let a = room.real(*a);
                if a.is_none() {
                    continue;
                }
                let of = room.fates[a.0 as usize];
                room.fates[p.0 as usize].name = of.name;
                if of.live && of.name.is_none() {
                    room.moved.push((*p, a));
                }
            }
            c = next;
        }
        out.blocks[nb].term = f.blocks[c].term;
        out.blocks[nb].term_span = f.blocks[c].term_span;
        if let Some(r) = &mut record {
            r.terms.push(ends[c.0 as usize]);
        }
        nb.0 += 1;
    }
    settle_moved(room);
    for k in 0..room.late.len() {
        let (id, old) = room.late[k];
        let mut op = f.insts[old].op;
        if let Some(l) = visit_direct(&mut op, |v| *v = room.name(*v)) {
            let new = out.vals.extend(f.vals[l].iter().map(|v| room.name(*v)));
            set_list(&mut op, new);
        }
        out.insts[id].op = op;
    }
    for nb in out.blocks.ids() {
        let term = out.blocks[nb].term;
        let vals = &mut out.vals;
        let list = |vals: &mut dream_base::Pool<Value>, l: List<Value>| vals.extend(f.vals[l].iter().map(|v| room.name(*v)));
        let callee = |c: Callee| match c {
            Callee::Indirect(v, s) => Callee::Indirect(room.name(v), s),
            c => c,
        };
        let new = match term {
            Term::Jump(t) => Term::Jump(room.target(&f, vals, t)),
            Term::Br { cond, then, els, hint } => Term::Br { cond: room.name(cond), then: room.target(&f, vals, then), els: room.target(&f, vals, els), hint },
            Term::Switch { val, cases, default } => {
                let mut targets = std::mem::take(&mut room.targets);
                targets.clear();
                targets.extend(f.cases[cases].iter().map(|(k, t)| (*k, room.target(&f, vals, *t))));
                let cases = out.cases.extend(targets.iter().copied());
                let default = room.target(&f, vals, default);
                room.targets = targets;
                Term::Switch { val: room.name(val), cases, default }
            }
            Term::Ret(l) => Term::Ret(list(vals, l)),
            Term::Fail(l) => Term::Fail(list(vals, l)),
            Term::TailCall(c, l) => Term::TailCall(callee(c), list(vals, l)),
            Term::Invoke { callee: c, args, ok, err } => Term::Invoke { callee: callee(c), args: list(vals, args), ok: room.target(&f, vals, ok), err: room.target(&f, vals, err) },
            t => t,
        };
        out.blocks[nb].term = new;
    }
    for h in homes.iter_mut() {
        h.0 = room.name(h.0);
    }
    homes.retain(|h| h.0.is_some());
    for t in tracked {
        *t = room.spots[t.0 as usize].becomes;
    }
    let slots = drop_slots(&mut out);
    if let (Some(r), Some(map)) = (record, slots) {
        r.homes.retain_mut(|h| {
            h.slot = map[h.slot.0 as usize];
            h.alive = h.alive.map(|a| map[a.0 as usize]);
            h.slot.is_some() || h.alive.is_some()
        });
    }
    crate::ssa::use_again(f);
    out
}

#[inline(always)]
fn rename(room: &Room, f: &Function, vals: &mut dream_base::Pool<Value>, op: &mut Inst) -> bool {
    let mut known = true;
    let list = visit_direct(op, |v| {
        *v = room.name(*v);
        known &= v.is_some();
    });
    if let Some(l) = list {
        let start = vals.raw.len();
        let new = vals.extend(f.vals[l].iter().map(|v| room.name(*v)));
        known &= vals.raw[start..].iter().all(|v| v.is_some());
        set_list(op, new);
    }
    known
}
fn set_list(op: &mut Inst, new: List<Value>) {
    match op {
        Inst::Call(_, l) | Inst::Syscall(l) => *l = new,
        _ => unreachable!(),
    }
}

fn settle_moved(room: &mut Room) {
    if room.moved.is_empty() {
        return;
    }
    let mut leads: Vec<Value> = (0..room.fates.len() as u32).map(Value).collect();
    for (p, a) in &room.moved {
        leads[p.0 as usize] = *a;
    }
    for (p, _) in &room.moved {
        last(&mut leads, *p);
        room.fates[p.0 as usize].name = room.fates[leads[p.0 as usize].0 as usize].name;
    }
}
pub fn last(leads: &mut [Value], v: Value) {
    let mut end = v;
    while leads[end.0 as usize] != end {
        end = leads[end.0 as usize];
    }
    let mut v = v;
    while v != end {
        v = std::mem::replace(&mut leads[v.0 as usize], end);
    }
}

pub fn drop_slots(f: &mut Function) -> Option<Vec<Slot>> {
    if f.slots.is_empty() {
        return None;
    }
    let mut used = vec![false; f.slots.len()];
    for i in f.insts.iter() {
        if let Inst::SlotAddr(s, _) = i.op {
            used[s.0 as usize] = true;
        }
    }
    if used.iter().all(|u| *u) {
        return None;
    }
    let mut map = vec![Slot::NONE; used.len()];
    let old = std::mem::take(&mut f.slots);
    for (i, s) in old.iter().enumerate() {
        if used[i] {
            map[i] = f.slots.push(*s);
        }
    }
    for i in f.insts.iter_mut() {
        if let Inst::SlotAddr(s, _) = &mut i.op {
            *s = map[s.0 as usize];
        }
    }
    Some(map)
}

fn skip_empty(f: &mut Function, fixed: &[Block]) {
    let mut kept = vec![false; f.blocks.len()];
    fixed.iter().filter(|b| b.is_some()).for_each(|b| kept[b.0 as usize] = true);
    let through = |f: &Function, mut t: Target| {
        for _ in 0..8 {
            let b = &f.blocks[t.block];
            match b.term {
                Term::Jump(n) if b.insts.is_empty() && b.params.is_empty() && n.block != t.block && !kept[t.block.0 as usize] => t = n,
                _ => break,
            }
        }
        t
    };
    for i in 0..f.blocks.len() as u32 {
        let b = Block(i);
        let new = match f.blocks[b].term {
            Term::Jump(t) => Term::Jump(through(f, t)),
            Term::Br { cond, then, els, hint } => Term::Br { cond, then: through(f, then), els: through(f, els), hint },
            Term::Switch { val, cases, default } => {
                for k in cases.range() {
                    let t = f.cases.raw[k].1;
                    f.cases.raw[k].1 = through(f, t);
                }
                Term::Switch { val, cases, default: through(f, default) }
            }
            t => t,
        };
        f.blocks[b].term = new;
    }
}
