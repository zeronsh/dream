use dream_base::{FxHashMap, List, Span};
use dream_interp::sem;
use dream_ir::*;
use std::cell::RefCell;

#[derive(Clone, Copy)]
pub struct Vals {
    n: u8,
    v: [Value; 8],
}
impl Vals {
    pub const EMPTY: Vals = Vals { n: 0, v: [Value::NONE; 8] };
    pub fn of(s: &[Value]) -> Vals {
        let mut r = Vals::EMPTY;
        r.v[..s.len()].copy_from_slice(s);
        r.n = s.len() as u8;
        r
    }
    pub fn dead(n: usize) -> Vals {
        Vals { n: n as u8, ..Vals::EMPTY }
    }
    pub fn push(&mut self, v: Value) {
        self.v[self.n as usize] = v;
        self.n += 1;
    }
}
impl std::ops::Deref for Vals {
    type Target = [Value];
    fn deref(&self) -> &[Value] {
        &self.v[..self.n as usize]
    }
}
impl std::ops::DerefMut for Vals {
    fn deref_mut(&mut self) -> &mut [Value] {
        &mut self.v[..self.n as usize]
    }
}
impl FromIterator<Value> for Vals {
    fn from_iter<I: IntoIterator<Item = Value>>(it: I) -> Vals {
        let mut r = Vals::EMPTY;
        it.into_iter().for_each(|v| r.push(v));
        r
    }
}
impl std::fmt::Debug for Vals {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (**self).fmt(f)
    }
}

pub type Var = u32;
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct JoinId(pub u32);

const JUMP: u32 = 0;
const MOST_COMPARED: usize = 4;
struct Edge {
    block: Block,
    succ: u32,
    args: Vals,
    delta: Vec<Changed>,
}
struct Changed {
    var: Var,
    value: Value,
    level: u32,
}
struct Join {
    mark: u32,
    highest: u32,
    vars: u32,
    loops: u32,
    nargs: u32,
    open: bool,
    cold: bool,
    edges: Vec<Edge>,
}
struct Phi {
    var: Var,
    param: Value,
    entry: Value,
    entry_level: u32,
}
struct Loop {
    header: Block,
    entry: Block,
    mark: u32,
    vars: u32,
    phis: Vec<Phi>,
    exits: Vec<(JoinId, u32)>,
}
struct Undo {
    var: Var,
    value: Value,
    level: u32,
    latest: u32,
}

#[derive(Default)]
pub struct Sites {
    pub insts: Vec<u32>,
    pub terms: Vec<(Block, u32)>,
}

#[derive(Default)]
struct Room {
    f: Function,
    insts: Vec<Vec<InstId>>,
    homes: Vec<Option<(Slot, i32)>>,
    state: Vec<Value>,
    types: Vec<Type>,
    level: Vec<u32>,
    journal: Vec<Undo>,
    latest: Vec<u32>,
    held: Vec<(u32, u32)>,
    joins: Vec<Join>,
    loops: Vec<Loop>,
    stamp: Vec<(u32, u32)>,
    spare: Vec<Vec<Changed>>,
    spare_edges: Vec<Vec<Edge>>,
}
thread_local!(static ROOM: RefCell<Room> = RefCell::default());
const MOST_LISTS: usize = 256;
const LONGEST_LIST: usize = 256;

pub fn use_again(mut f: Function) {
    ROOM.with_borrow_mut(|room| {
        for b in f.blocks.raw.drain(..) {
            let mut list = b.insts;
            if room.insts.len() < MOST_LISTS && (1..=LONGEST_LIST).contains(&list.capacity()) {
                list.clear();
                room.insts.push(list);
            }
        }
        f.insts.raw.clear();
        f.spans.raw.clear();
        f.values.raw.clear();
        f.vals.raw.clear();
        f.cases.raw.clear();
        room.f = Function { blocks: f.blocks, insts: f.insts, spans: f.spans, values: f.values, vals: f.vals, cases: f.cases, ..Function::default() };
    });
}

pub struct Ssa {
    pub f: Function,
    insts: Vec<Vec<InstId>>,
    pub cur: Block,
    pub span: Span,
    pub site: u32,
    pub sites: Option<Sites>,
    pub keeps_ways: bool,
    widens_words: bool,
    homes: Vec<Option<(Slot, i32)>>,
    state: Vec<Value>,
    types: Vec<Type>,
    level: Vec<u32>,
    journal: Vec<Undo>,
    latest: Vec<u32>,
    held: Vec<(u32, u32)>,
    joins: Vec<Join>,
    loops: Vec<Loop>,
    forward: FxHashMap<Value, Value>,
    stamp: Vec<(u32, u32)>,
    epoch: u32,
    consts: [(Type, i64, Block, Value); 16],
    slot_addrs: [(Slot, i32, Block, Value); 8],
    spare: Vec<Vec<Changed>>,
    spare_edges: Vec<Vec<Edge>>,
}

pub struct Mark(u32);
#[derive(Debug)]
pub struct BaseMark {
    mark: u32,
    vars: u32,
    loops: u32,
}

impl Ssa {
    pub fn new(sig: Sig, attrs: FuncAttrs) -> Ssa {
        let attrs = FuncAttrs { narrow: dream_base::word::bits() == 32, ..attrs };
        let room = ROOM.take();
        let f = Function { sig, attrs, ..room.f };
        let mut ssa = Ssa {
            f,
            insts: room.insts,
            cur: Block::NONE,
            span: Span::NONE,
            site: 0,
            sites: None,
            keeps_ways: false,
            widens_words: false,
            homes: room.homes,
            state: room.state,
            types: room.types,
            level: room.level,
            journal: room.journal,
            latest: room.latest,
            held: room.held,
            joins: room.joins,
            loops: room.loops,
            forward: FxHashMap::default(),
            stamp: room.stamp,
            epoch: 0,
            consts: [(Type::B1, 0, Block::NONE, Value::NONE); 16],
            slot_addrs: [(Slot::NONE, 0, Block::NONE, Value::NONE); 8],
            spare: room.spare,
            spare_edges: room.spare_edges,
        };
        let entry = ssa.fresh_block();
        for i in 0..ssa.f.sig.params.len() {
            let ty = ssa.f.sig.params[i].ty;
            ssa.f.add_param(entry, ty);
        }
        ssa
    }
    fn add_block(&mut self) -> Block {
        let b = self.f.add_block();
        if let Some(list) = self.insts.pop() {
            self.f.blocks[b].insts = list;
        }
        b
    }
    pub fn word_at(&self, n: i32) -> i32 {
        n * self.word().bytes() as i32
    }
    pub fn dead(&self) -> bool {
        self.cur.is_none()
    }
    pub fn param(&self, i: usize) -> Value {
        self.f.blocks[Function::ENTRY].params[i]
    }
    pub fn fresh_block(&mut self) -> Block {
        self.cur = self.add_block();
        self.cur
    }
    pub fn take(mut self) -> (Function, FxHashMap<Value, Value>) {
        self.homes.clear();
        self.state.clear();
        self.types.clear();
        self.level.clear();
        self.journal.clear();
        self.latest.clear();
        self.held.clear();
        self.joins.clear();
        self.loops.clear();
        self.stamp.clear();
        ROOM.set(Room {
            f: Function::default(),
            insts: self.insts,
            homes: self.homes,
            state: self.state,
            types: self.types,
            level: self.level,
            journal: self.journal,
            latest: self.latest,
            held: self.held,
            joins: self.joins,
            loops: self.loops,
            stamp: self.stamp,
            spare: self.spare,
            spare_edges: self.spare_edges,
        });
        (self.f, self.forward)
    }

    pub fn new_var(&mut self, ty: Type, v: Value) -> Var {
        let id = self.state.len() as Var;
        self.state.push(v);
        self.types.push(ty);
        self.level.push(self.loops.len() as u32);
        self.latest.push(u32::MAX);
        self.stamp.push((0, 0));
        id
    }
    pub fn var_type(&self, v: Var) -> Type {
        self.types[v as usize]
    }
    pub fn var_count(&self) -> u32 {
        self.state.len() as u32
    }
    pub fn get(&mut self, v: Var) -> Value {
        if self.dead() {
            return Value::NONE;
        }
        self.read(v)
    }
    fn read(&mut self, v: Var) -> Value {
        let at = self.loops.len() as u32;
        if self.level[v as usize] < at {
            for l in self.level[v as usize]..at {
                let entry = self.state[v as usize];
                let header = self.loops[l as usize].header;
                let param = self.f.add_param(header, self.types[v as usize]);
                self.loops[l as usize].phis.push(Phi { var: v, param, entry, entry_level: l });
                self.state[v as usize] = param;
            }
            self.level[v as usize] = at;
        }
        self.state[v as usize]
    }
    pub fn set(&mut self, v: Var, value: Value) {
        self.change(v, value);
        self.store_home(v, value);
    }
    pub fn home(&self, v: Var) -> Option<(Slot, i32)> {
        self.homes.get(v as usize).copied().flatten()
    }
    pub fn set_home(&mut self, v: Var, slot: Slot, off: i32) {
        if self.homes.len() <= v as usize {
            self.homes.resize(v as usize + 1, None);
        }
        self.homes[v as usize] = Some((slot, off));
        if !self.dead() {
            let value = self.read(v);
            self.store_home(v, value);
        }
    }
    fn store_home(&mut self, v: Var, value: Value) {
        if let Some((slot, off)) = self.home(v)
            && !self.dead()
            && value.is_some()
        {
            let at = self.slot_addr(slot, off);
            self.store(value, at, 0, Mem::natural(self.ty(value)));
        }
    }
    fn change(&mut self, v: Var, value: Value) {
        if self.dead() {
            return;
        }
        let i = v as usize;
        let latest = self.latest[i];
        if latest == u32::MAX || latest < self.last_mark() {
            self.latest[i] = self.journal.len() as u32;
            self.journal.push(Undo { var: v, value: self.state[i], level: self.level[i], latest });
        }
        self.state[i] = value;
        self.level[i] = self.loops.len() as u32;
    }
    fn last_mark(&self) -> u32 {
        let of_joins = self.joins.last().map_or(0, |j| j.highest);
        let of_loops = self.loops.last().map_or(0, |l| l.mark);
        of_joins.max(of_loops).max(self.highest_held())
    }
    fn hold(&mut self) -> u32 {
        let mark = self.journal.len() as u32;
        self.held.push((mark, mark.max(self.highest_held())));
        mark
    }
    fn highest_held(&self) -> u32 {
        self.held.last().map_or(0, |h| h.1)
    }
    fn release(&mut self, mark: u32) {
        let at = self.held.iter().rposition(|h| h.0 == mark).expect("a mark is released once");
        let after = self.held.split_off(at + 1);
        self.held.pop();
        for (mark, _) in after {
            self.held.push((mark, mark.max(self.highest_held())));
        }
    }
    pub fn mark(&mut self) -> Mark {
        Mark(self.hold())
    }
    pub fn rollback(&mut self, m: Mark) {
        self.undo_to(m.0);
        self.release(m.0);
    }
    pub fn rewind_to(&mut self, j: JoinId) {
        self.undo_to(self.joins[j.0 as usize].mark);
    }
    fn undo_to(&mut self, mark: u32) {
        while self.journal.len() > mark as usize {
            let u = self.journal.pop().unwrap();
            self.state[u.var as usize] = u.value;
            self.level[u.var as usize] = u.level;
            self.latest[u.var as usize] = u.latest;
        }
    }
    fn next_epoch(&mut self) -> u32 {
        self.epoch += 1;
        self.epoch
    }
    pub fn resolve(&self, mut v: Value) -> Value {
        if self.forward.is_empty() {
            return v;
        }
        while let Some(n) = self.forward.get(&v) {
            v = *n;
        }
        v
    }

    pub fn join(&mut self, nargs: usize) -> JoinId {
        let base = BaseMark { mark: self.journal.len() as u32, vars: self.state.len() as u32, loops: self.loops.len() as u32 };
        self.join_at(nargs, &base)
    }
    pub fn base(&mut self) -> BaseMark {
        BaseMark { mark: self.hold(), vars: self.state.len() as u32, loops: self.loops.len() as u32 }
    }
    pub fn done_with(&mut self, base: BaseMark) {
        self.release(base.mark);
    }
    pub fn join_at(&mut self, nargs: usize, base: &BaseMark) -> JoinId {
        let id = JoinId(self.joins.len() as u32);
        let edges = self.spare_edges.pop().unwrap_or_default();
        let highest = self.joins.last().map_or(0, |j| j.highest).max(base.mark);
        self.joins.push(Join { mark: base.mark, highest, vars: base.vars, loops: base.loops, nargs: nargs as u32, open: true, cold: false, edges });
        id
    }
    pub fn set_cold(&mut self, j: JoinId) {
        self.joins[j.0 as usize].cold = true;
    }
    pub fn reached(&self, j: JoinId) -> bool {
        !self.joins[j.0 as usize].edges.is_empty()
    }
    pub fn make_room(&mut self, insts: usize) {
        self.f.insts.raw.reserve(insts);
        self.f.spans.raw.reserve(insts);
        self.f.values.raw.reserve(insts);
    }
    fn record(&mut self, j: JoinId, block: Block, succ: u32, args: &[Value]) {
        let e = self.next_epoch();
        let (mark, vars, depth) = {
            let jn = &self.joins[j.0 as usize];
            debug_assert!(jn.open && jn.nargs as usize == args.len(), "edge to a closed join or with {} instead of {} arguments", args.len(), jn.nargs);
            (jn.mark, jn.vars, jn.loops)
        };
        let mut delta = self.spare.pop().unwrap_or_default();
        if vars > 0 {
            for u in &self.journal[mark as usize..] {
                let i = u.var as usize;
                if u.var < vars && self.stamp[i].0 != e {
                    self.stamp[i].0 = e;
                    delta.push(Changed { var: u.var, value: self.state[i], level: self.level[i] });
                }
            }
            let n = self.joins[j.0 as usize].edges.len() as u32;
            for l in &mut self.loops[depth as usize..] {
                l.exits.push((j, n));
            }
        }
        self.joins[j.0 as usize].edges.push(Edge { block, succ, args: Vals::of(args), delta });
    }
    pub fn goto(&mut self, j: JoinId, args: &[Value]) {
        if self.dead() {
            return;
        }
        self.record(j, self.cur, JUMP, args);
        self.cur = Block::NONE;
    }
    pub fn branch(&mut self, cond: Value, then: JoinId, els: JoinId, hint: Hint) {
        self.branch_with(cond, then, &[], els, &[], hint)
    }
    pub fn branch_with(&mut self, cond: Value, then: JoinId, targs: &[Value], els: JoinId, eargs: &[Value], hint: Hint) {
        if self.dead() {
            return;
        }
        if let Some(c) = self.as_const(cond).filter(|_| !self.keeps_ways) {
            return if c != 0 { self.goto(then, targs) } else { self.goto(els, eargs) };
        }
        let none = Target { block: Block::NONE, args: List::EMPTY };
        let b = self.cur;
        self.record(then, b, 1, targs);
        self.record(els, b, 2, eargs);
        self.term(Term::Br { cond, then: none, els: none, hint });
    }
    pub fn switch(&mut self, val: Value, cases: &[(i64, JoinId)], default: Option<JoinId>) {
        if self.dead() {
            return;
        }
        if let Some(c) = self.as_const(val).filter(|_| !self.keeps_ways) {
            match cases.iter().find(|x| x.0 == c).map(|x| x.1).or(default) {
                Some(j) => self.goto(j, &[]),
                None => self.unreachable(),
            }
            return;
        }
        let certain = default.is_none() && cases.len() > MOST_COMPARED;
        let (cases, default) = match default {
            Some(d) => (cases, d),
            None if certain => (cases, cases[cases.len() - 1].1),
            None => (&cases[..cases.len() - 1], cases[cases.len() - 1].1),
        };
        if cases.is_empty() {
            return self.goto(default, &[]);
        }
        if let [(k, j)] = *cases {
            let k = self.iconst(self.f.ty(val), k);
            let c = self.cmp(Cc::Eq, val, k);
            return self.branch(c, j, default, Hint::None);
        }
        let val = if self.f.ty(val).is_ptr() { self.number_of(val) } else { val };
        let b = self.cur;
        let none = Target { block: Block::NONE, args: List::EMPTY };
        for (i, (_, j)) in cases.iter().enumerate() {
            self.record(*j, b, 1 + i as u32, &[]);
        }
        let default = if certain {
            let impossible = self.add_block();
            self.f.blocks[impossible].term = Term::Unreachable;
            Target { block: impossible, args: List::EMPTY }
        } else {
            self.record(default, b, 0, &[]);
            none
        };
        let list = self.f.cases.extend(cases.iter().map(|(k, _)| (*k, none)));
        self.term(Term::Switch { val, cases: list, default });
    }

    pub fn seal(&mut self, j: JoinId) -> Vals {
        let jn = &mut self.joins[j.0 as usize];
        debug_assert!(jn.open, "join sealed twice");
        jn.open = false;
        debug_assert!(jn.loops as usize == self.loops.len(), "join sealed at another loop depth");
        let (mark, nargs, cold) = (jn.mark, jn.nargs as usize, jn.cold);
        let mut edges = std::mem::take(&mut jn.edges);
        while self.joins.last().is_some_and(|j| !j.open) {
            self.joins.pop();
        }
        self.undo_to(mark);
        if edges.is_empty() {
            self.cur = Block::NONE;
            self.spare_edges.push(edges);
            return Vals::dead(nargs);
        }
        if edges.len() == 1 {
            let mut e = edges.pop().unwrap();
            let jump = e.succ == JUMP && self.f.blocks[e.block].term == Term::None;
            self.cur = if jump { e.block } else { self.add_block() };
            if !jump {
                self.patch(e.block, e.succ, self.cur, &[]);
                self.f.blocks[self.cur].cold = cold;
            }
            for c in e.delta.drain(..) {
                self.change(c.var, c.value);
            }
            self.spare.push(e.delta);
            self.spare_edges.push(edges);
            return e.args;
        }
        self.narrow(&mut edges, cold);
        let b = self.add_block();
        self.f.blocks[b].cold = cold;
        self.cur = b;
        let mut out = Vals::EMPTY;
        let mut outgoing: Vec<Vec<Value>> = vec![vec![]; edges.len()];
        for k in 0..nargs {
            let first = self.resolve(edges[0].args[k]);
            if edges.iter().all(|e| self.resolve(e.args[k]) == first) {
                out.push(first);
                continue;
            }
            let ty = self.f.ty(first);
            out.push(self.f.add_param(b, ty));
            for (e, o) in edges.iter().zip(&mut outgoing) {
                o.push(e.args[k]);
            }
        }
        let ep = self.next_epoch();
        let mut columns: Vec<Var> = vec![];
        for e in &edges {
            for c in &e.delta {
                let s = &mut self.stamp[c.var as usize];
                if s.0 != ep {
                    *s = (ep, columns.len() as u32);
                    columns.push(c.var);
                }
            }
        }
        if !columns.is_empty() {
            let n = columns.len();
            let mut grid = vec![Value::NONE; n * edges.len()];
            for (r, e) in edges.iter().enumerate() {
                for c in &e.delta {
                    grid[r * n + self.stamp[c.var as usize].1 as usize] = c.value;
                }
            }
            for (c, v) in columns.iter().enumerate() {
                let mut same = true;
                let mut first = Value::NONE;
                for r in 0..edges.len() {
                    let mut x = grid[r * n + c];
                    if x.is_none() {
                        x = self.read(*v);
                        grid[r * n + c] = x;
                    }
                    let x = self.resolve(x);
                    if r == 0 {
                        first = x;
                    }
                    same &= x == first;
                }
                if same {
                    self.change(*v, first);
                    continue;
                }
                let p = self.f.add_param(b, self.types[*v as usize]);
                for (r, o) in outgoing.iter_mut().enumerate() {
                    o.push(grid[r * n + c]);
                }
                self.change(*v, p);
            }
        }
        for (mut e, o) in edges.drain(..).zip(outgoing) {
            self.patch(e.block, e.succ, b, &o);
            e.delta.clear();
            self.spare.push(e.delta);
        }
        self.spare_edges.push(edges);
        out
    }
    fn narrow(&mut self, edges: &mut Vec<Edge>, cold: bool) {
        const WIDE: usize = 4096;
        const GROUP: usize = 8;
        while edges.len() > GROUP {
            let ep = self.next_epoch();
            let (mut columns, mut changes) = (0, 0);
            for c in edges.iter().flat_map(|e| &e.delta) {
                let s = &mut self.stamp[c.var as usize];
                columns += (s.0 != ep) as usize;
                s.0 = ep;
                changes += 1;
            }
            if edges.len() * columns < WIDE || changes * GROUP * 2 > edges.len() * columns {
                return;
            }
            let all = std::mem::take(edges);
            let mut all = all.into_iter().peekable();
            while all.peek().is_some() {
                let group: Vec<Edge> = all.by_ref().take(GROUP).collect();
                edges.push(if group.len() == 1 { group.into_iter().next().unwrap() } else { self.gather(group, cold) });
            }
        }
    }
    fn gather(&mut self, mut group: Vec<Edge>, cold: bool) -> Edge {
        let b = self.add_block();
        self.f.blocks[b].cold = cold;
        let level = self.loops.len() as u32;
        let args: Vals = (0..group[0].args.len())
            .map(|k| {
                let ty = self.f.ty(group[0].args[k]);
                self.f.add_param(b, ty)
            })
            .collect();
        let ep = self.next_epoch();
        let mut delta = self.spare.pop().unwrap_or_default();
        for c in group.iter().flat_map(|e| &e.delta) {
            let s = &mut self.stamp[c.var as usize];
            if s.0 != ep {
                *s = (ep, delta.len() as u32);
                let value = self.f.add_param(b, self.types[c.var as usize]);
                delta.push(Changed { var: c.var, value, level });
            }
        }
        let base: Vec<Value> = delta.iter().map(|c| self.read(c.var)).collect();
        for mut e in group.drain(..) {
            let mut out = e.args.to_vec();
            out.extend_from_slice(&base);
            for c in &e.delta {
                let s = self.stamp[c.var as usize];
                debug_assert_eq!(s.0, ep);
                out[args.len() + s.1 as usize] = c.value;
            }
            self.patch(e.block, e.succ, b, &out);
            e.delta.clear();
            self.spare.push(e.delta);
        }
        Edge { block: b, succ: JUMP, args, delta }
    }
    fn patch(&mut self, from: Block, succ: u32, to: Block, args: &[Value]) {
        let args = self.f.vals.extend(args.iter().copied());
        let t = Target { block: to, args };
        let f = &mut self.f;
        match (&mut f.blocks[from].term, succ) {
            (x @ Term::None, JUMP) => *x = Term::Jump(t),
            (Term::Br { then, .. }, 1) => *then = t,
            (Term::Br { els, .. }, 2) => *els = t,
            (Term::Switch { default, .. }, 0) => *default = t,
            (Term::Switch { cases, .. }, n) => f.cases[*cases][n as usize - 1].1 = t,
            (t, s) => panic!("no successor {s} in {t:?}"),
        }
    }

    pub fn loops_around(&self) -> u32 {
        self.loops.len() as u32
    }
    pub fn loop_begin(&mut self) {
        debug_assert!(!self.dead());
        let entry = self.cur;
        let header = self.add_block();
        self.loops.push(Loop { header, entry, mark: self.journal.len() as u32, vars: self.state.len() as u32, phis: vec![], exits: vec![] });
        self.cur = header;
    }
    pub fn loop_end(&mut self) {
        let latch = self.cur;
        let depth = self.loops.len();
        let (mark, vars, header) = {
            let l = &self.loops[depth - 1];
            (l.mark, l.vars, l.header)
        };
        let ep = self.next_epoch();
        let mut back: Vec<(Var, Value)> = vec![];
        if latch.is_some() {
            for u in &self.journal[mark as usize..] {
                let i = u.var as usize;
                if u.var < vars && self.stamp[i].0 != ep {
                    self.stamp[i].0 = ep;
                    back.push((u.var, self.state[i]));
                }
            }
        }
        self.undo_to(mark);
        let mut l = self.loops.pop().unwrap();
        for p in &l.phis {
            self.state[p.var as usize] = p.entry;
            self.level[p.var as usize] = p.entry_level;
        }
        let ep = self.next_epoch();
        for (k, p) in l.phis.iter().enumerate() {
            self.stamp[p.var as usize] = (ep, k as u32);
        }
        let mut backs: Vec<Value> = l.phis.iter().map(|p| p.param).collect();
        for (v, x) in back {
            let s = self.stamp[v as usize];
            if s.0 == ep {
                backs[s.1 as usize] = x;
            } else {
                let param = self.f.add_param(header, self.types[v as usize]);
                l.phis.push(Phi { var: v, param, entry: Value::NONE, entry_level: 0 });
                backs.push(x);
            }
        }
        for p in &mut l.phis {
            if p.entry.is_none() || p.entry_level < self.loops.len() as u32 {
                p.entry = self.read(p.var);
            }
        }
        let mut real: Vec<bool> = vec![latch.is_some(); l.phis.len()];
        loop {
            let mut changed = false;
            for (k, p) in l.phis.iter().enumerate() {
                if !self.forward.contains_key(&p.param) && {
                    let b = self.resolve(backs[k]);
                    !real[k] || b == p.param || b == self.resolve(p.entry)
                } {
                    self.forward.insert(p.param, p.entry);
                    real[k] = false;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let (mut kept, mut eargs, mut bargs) = (vec![], vec![], vec![]);
        for (k, p) in l.phis.iter().enumerate() {
            if real[k] {
                self.f.values[p.param].def = Def::Param(header, kept.len() as u32);
                kept.push(p.param);
                eargs.push(p.entry);
                bargs.push(backs[k]);
            }
        }
        self.f.blocks[header].params = kept;
        self.patch(l.entry, JUMP, header, &eargs);
        if latch.is_some() {
            self.patch(latch, JUMP, header, &bargs);
        }
        for (j, n) in l.exits {
            let ep = self.next_epoch();
            let jn = &mut self.joins[j.0 as usize];
            let vars = jn.vars;
            let e = &mut jn.edges[n as usize];
            for (i, c) in e.delta.iter().enumerate() {
                self.stamp[c.var as usize] = (ep, i as u32);
            }
            let inside = self.loops.len() as u32 + 1;
            for (k, p) in l.phis.iter().enumerate() {
                if !real[k] || p.var >= vars {
                    continue;
                }
                let now = Changed { var: p.var, value: p.param, level: inside };
                match self.stamp[p.var as usize] {
                    (x, i) if x == ep => {
                        if e.delta[i as usize].level < inside {
                            e.delta[i as usize] = now;
                        }
                    }
                    _ => e.delta.push(now),
                }
            }
        }
        self.cur = Block::NONE;
    }

    pub fn term(&mut self, t: Term) {
        if self.dead() {
            return;
        }
        let b = &mut self.f.blocks[self.cur];
        debug_assert_eq!(b.term, Term::None);
        b.term = t;
        b.term_span = self.span;
        if let Some(s) = &mut self.sites {
            s.terms.push((self.cur, self.site));
        }
        self.cur = Block::NONE;
    }
    pub fn unreachable(&mut self) {
        self.term(Term::Unreachable);
    }
    pub fn trap(&mut self, c: TrapCode) {
        self.term(Term::Trap(c));
    }
    pub fn ret(&mut self, v: &[Value]) {
        let l = self.f.vals.extend(v.iter().copied());
        self.term(Term::Ret(l));
    }
    pub fn fail(&mut self, v: &[Value]) {
        let l = self.f.vals.extend(v.iter().copied());
        self.term(Term::Fail(l));
    }
    pub fn tail_call(&mut self, callee: Callee, args: &[Value]) {
        let l = self.f.vals.extend(args.iter().copied());
        self.term(Term::TailCall(callee, l));
    }
    pub fn invoke(&mut self, callee: Callee, args: &[Value], rets: &[Type], errs: &[Type]) -> Option<(Vals, Block, Vals)> {
        if self.dead() {
            return None;
        }
        let (ok, err) = (self.add_block(), self.add_block());
        let r: Vals = rets.iter().map(|t| self.f.add_param(ok, *t)).collect();
        let e: Vals = errs.iter().map(|t| self.f.add_param(err, *t)).collect();
        let args = self.f.vals.extend(args.iter().copied());
        self.term(Term::Invoke { callee, args, ok: Target { block: ok, args: List::EMPTY }, err: Target { block: err, args: List::EMPTY } });
        self.cur = ok;
        Some((r, err, e))
    }
    pub fn call(&mut self, callee: Callee, args: &[Value], rets: &[Type]) -> Vals {
        if self.dead() {
            return Vals::dead(rets.len());
        }
        let l = self.f.vals.extend(args.iter().copied());
        let i = self.f.make_inst(Inst::Call(callee, l), rets, self.span);
        self.note_site(i);
        self.f.blocks[self.cur].insts.push(i);
        self.f.insts[i].results().collect()
    }

    fn note_site(&mut self, i: InstId) {
        if let Some(s) = &mut self.sites {
            s.insts.resize(i.0 as usize + 1, self.site);
        }
    }

    pub fn emit(&mut self, op: Inst) {
        if !self.dead() {
            self.add(op);
        }
    }
    fn add(&mut self, op: Inst) -> InstId {
        debug_assert!(!self.dead());
        let tys = self.f.result_types(&op).expect("calls have their own function");
        let i = self.f.make_inst(op, tys.as_slice(), self.span);
        self.note_site(i);
        self.f.blocks[self.cur].insts.push(i);
        i
    }
    pub fn ins(&mut self, op: Inst) -> Value {
        if self.dead() {
            return Value::NONE;
        }
        let i = self.add(op);
        self.f.insts[i].first
    }
    pub fn ins2(&mut self, op: Inst) -> (Value, Value) {
        if self.dead() {
            return (Value::NONE, Value::NONE);
        }
        let i = self.add(op);
        let v = self.f.insts[i].first;
        (v, Value(v.0 + 1))
    }
    pub fn vconst(&mut self, ty: Type, bytes: &[u8]) -> Value {
        let c = self.f.consts.push(bytes.into());
        self.ins(Inst::Vconst(ty, c))
    }
    pub fn iconst(&mut self, ty: Type, v: i64) -> Value {
        if self.dead() {
            return Value::NONE;
        }
        let v = if ty == Type::B1 { v & 1 } else { sem::sx(v as u64, ty.scalar_bits()) };
        let k = (v as usize ^ (v as usize >> 7) ^ (ty.0 as usize) << 1) & 15;
        let c = self.consts[k];
        if c.0 == ty && c.1 == v && c.2 == self.cur {
            return c.3;
        }
        let r = self.ins(Inst::Iconst(ty, v));
        self.consts[k] = (ty, v, self.cur, r);
        r
    }
    pub fn i64(&mut self, v: i64) -> Value {
        self.iconst(Type::I64, v)
    }
    pub fn pointer(&self) -> Type {
        self.f.pointer()
    }
    pub fn word(&self) -> Type {
        if self.f.attrs.narrow { Type::I32 } else { Type::I64 }
    }
    pub fn size(&mut self, v: i64) -> Value {
        self.iconst(self.word(), v)
    }
    pub fn wide(&mut self, v: Value) -> Value {
        self.resize(v, Type::I64, false)
    }
    pub fn times(&mut self, n: Value, size: u64) -> Value {
        let (n, size) = (self.wide(n), self.i64(size as i64));
        self.bin(BinOp::Mul, n, size)
    }
    pub fn number_of(&mut self, p: Value) -> Value {
        let n = self.cast(CastOp::PtrToInt, Type::I64, p);
        self.resize(n, self.word(), false)
    }
    pub fn pointer_at(&mut self, n: Value) -> Value {
        let n = self.wide(n);
        self.cast(CastOp::IntToPtr, self.pointer(), n)
    }
    pub fn fconst(&mut self, ty: Type, bits: u64) -> Value {
        self.ins(Inst::Fconst(ty, bits))
    }
    pub fn slot(&mut self, size: u64, align: u32) -> Slot {
        self.f.slots.push(SlotData { size: size as u32, align_log2: align.trailing_zeros() as u8, lent: false })
    }
    pub fn slot_addr(&mut self, s: Slot, off: i32) -> Value {
        let k = (s.0 as usize + (off as usize >> 3)) & 7;
        let c = self.slot_addrs[k];
        if c.0 == s && c.1 == off && c.2 == self.cur && !self.dead() {
            return c.3;
        }
        let r = self.ins(Inst::SlotAddr(s, off));
        self.slot_addrs[k] = (s, off, self.cur, r);
        r
    }
    pub fn as_const(&self, v: Value) -> Option<i64> {
        if v.is_none() { None } else { self.f.as_iconst(self.resolve(v)) }
    }
    pub fn as_fconst(&self, v: Value) -> Option<u64> {
        match self.f.def_inst(self.resolve(v)) {
            Some(Inst::Fconst(_, b)) => Some(b),
            _ => None,
        }
    }
    pub fn ty(&self, v: Value) -> Type {
        self.f.ty(v)
    }
    fn raw(&self, ty: Type, v: i64) -> u64 {
        v as u64 & sem::mask(ty.scalar_bits())
    }

    pub fn bin(&mut self, op: BinOp, a: Value, b: Value) -> Value {
        if self.dead() {
            return Value::NONE;
        }
        let ty = self.f.ty(a);
        if ty.is_vector() {
            return self.ins(Inst::Bin(op, a, b));
        }
        if op.is_float() {
            if let (Some(x), Some(y)) = (self.as_fconst(a), self.as_fconst(b))
                && let Some(r) = sem::bin(op, ty, x, y)
                && !sem::is_nan(ty, r)
            {
                return self.fconst(ty, r);
            }
            return self.ins(Inst::Bin(op, a, b));
        }
        let (ca, cb) = (self.as_const(a), self.as_const(b));
        if let (Some(x), Some(y)) = (ca, cb)
            && let Some(r) = sem::bin(op, ty, self.raw(ty, x), self.raw(ty, y))
        {
            return self.iconst(ty, sem::sx(r, ty.scalar_bits().max(8)));
        }
        let (a, b, cb) = if ca.is_some() && op.commutative() { (b, a, ca) } else { (a, b, cb) };
        use BinOp::*;
        let ones = if ty == Type::B1 { 1 } else { -1 };
        match (op, cb) {
            (Add | Sub | Or | Xor | Shl | LShr | AShr | Rotl | Rotr, Some(0)) => a,
            (Mul | UDiv | SDiv, Some(1)) if ty != Type::B1 => a,
            (Mul | And, Some(0)) => b,
            (And, Some(m)) if m == ones => a,
            (Or, Some(m)) if m == ones => b,
            _ if a == b && matches!(op, And | Or) => a,
            _ => self.ins(Inst::Bin(op, a, b)),
        }
    }
    pub fn un(&mut self, op: UnOp, a: Value) -> Value {
        if self.dead() {
            return Value::NONE;
        }
        let ty = self.f.ty(a);
        if let Some(x) = self.as_const(a)
            && !ty.is_vector()
        {
            let r = sem::un(op, ty, self.raw(ty, x));
            return self.iconst(ty, sem::sx(r, ty.scalar_bits().max(8)));
        }
        if ty == Type::F64
            && op == UnOp::FNeg
            && let Some(x) = self.as_fconst(a)
        {
            return self.fconst(ty, x ^ 1 << 63);
        }
        self.ins(Inst::Un(op, a))
    }
    pub fn not(&mut self, a: Value) -> Value {
        if self.dead() {
            return Value::NONE;
        }
        if self.f.ty(a) == Type::B1
            && let Some(Inst::Cmp(cc, x, y)) = self.f.def_inst(a)
            && !self.f.ty(x).is_vector()
        {
            return self.cmp(cc.negate(), x, y);
        }
        let one = self.iconst(Type::B1, 1);
        self.bin(BinOp::Xor, a, one)
    }
    pub fn cmp(&mut self, cc: Cc, a: Value, b: Value) -> Value {
        if self.dead() {
            return Value::NONE;
        }
        let ty = self.f.ty(a);
        if ty.is_vector() {
            return self.ins(Inst::Cmp(cc, a, b));
        }
        let (ca, cb) = (self.as_const(a), self.as_const(b));
        if let (Some(x), Some(y)) = (ca, cb) {
            let n = ty.scalar_bits();
            let r = sem::cmp(cc, n, self.raw(ty, x), self.raw(ty, y));
            return self.iconst(Type::B1, r as i64);
        }
        if a == b {
            return self.iconst(Type::B1, sem::cmp(cc, 64, 0, 0) as i64);
        }
        if ty == Type::B1 && matches!(cc, Cc::Eq | Cc::Ne) {
            if let Some(y) = cb {
                return if (y != 0) == (cc == Cc::Eq) { a } else { self.not(a) };
            }
            let x = self.bin(BinOp::Xor, a, b);
            return if cc == Cc::Ne { x } else { self.not(x) };
        }
        if ca.is_some() { self.ins(Inst::Cmp(cc.swap(), b, a)) } else { self.ins(Inst::Cmp(cc, a, b)) }
    }
    pub fn cast(&mut self, op: CastOp, to: Type, a: Value) -> Value {
        if self.dead() {
            return Value::NONE;
        }
        let from = self.f.ty(a);
        if from.is_vector() {
            return self.ins(Inst::Cast(op, to, a));
        }
        if let Some(x) = self.as_const(a) {
            let r = sem::cast(op, from, to, self.raw(from, x));
            return if to.is_float() { self.fconst(to, r) } else { self.iconst(to, sem::sx(r, to.scalar_bits().max(8))) };
        }
        if let Some(x) = self.as_fconst(a) {
            let r = sem::cast(op, from, to, x);
            if !to.is_float() {
                return self.iconst(to, sem::sx(r, to.scalar_bits()));
            }
            if !sem::is_nan(to, r) {
                return self.fconst(to, r);
            }
        }
        self.ins(Inst::Cast(op, to, a))
    }
    pub fn resize(&mut self, a: Value, to: Type, signed: bool) -> Value {
        if self.dead() {
            return Value::NONE;
        }
        let from = self.f.ty(a);
        match from.scalar_bits().cmp(&to.scalar_bits()) {
            std::cmp::Ordering::Equal => a,
            std::cmp::Ordering::Less => self.cast(if signed { CastOp::Sext } else { CastOp::Zext }, to, a),
            std::cmp::Ordering::Greater => self.cast(CastOp::Trunc, to, a),
        }
    }
    pub fn select(&mut self, c: Value, a: Value, b: Value) -> Value {
        if self.dead() {
            return Value::NONE;
        }
        match self.as_const(c) {
            Some(0) => b,
            Some(_) => a,
            None if a == b => a,
            None => self.ins(Inst::Select(c, a, b)),
        }
    }
    pub fn check(&mut self, c: Value, code: TrapCode) {
        if self.dead() {
            return;
        }
        match self.as_const(c) {
            Some(0) => self.trap(code),
            Some(_) => {}
            None => {
                self.emit(Inst::Check(c, code));
            }
        }
    }
    pub fn widening_words(self, widens_words: bool) -> Ssa {
        Ssa { widens_words, ..self }
    }
    pub fn word_arithmetic(&mut self, op: CkOp, a: Value, b: Value, code: Option<TrapCode>) -> Value {
        if !self.widens_words {
            return match code {
                Some(code) => self.checked(op, a, b, code),
                None => self.bin(op.wrapping(), a, b),
            };
        }
        let (a, b) = (self.wide(a), self.wide(b));
        let exact = self.bin(op.wrapping(), a, b);
        if let Some(code) = code {
            let beyond = self.i64(1 << 32);
            let fits = self.cmp(Cc::Ult, exact, beyond);
            self.check(fits, code);
        }
        self.cast(CastOp::Exact, Type::I32, exact)
    }
    pub fn checked(&mut self, op: CkOp, a: Value, b: Value, code: TrapCode) -> Value {
        if self.dead() {
            return Value::NONE;
        }
        let ty = self.f.ty(a);
        if let (Some(x), Some(y)) = (self.as_const(a), self.as_const(b)) {
            let n = ty.scalar_bits();
            let signed = matches!(op, CkOp::SAdd | CkOp::SSub | CkOp::SMul);
            let w = |v: i64| if signed { v as i128 } else { self.raw(ty, v) as i128 };
            let r = match op.wrapping() {
                BinOp::Add => w(x) + w(y),
                BinOp::Sub => w(x) - w(y),
                _ => w(x).saturating_mul(w(y)),
            };
            let fits = if signed { r >= -(1 << (n - 1)) && r < 1 << (n - 1) } else { r >= 0 && r < 1 << n };
            if fits {
                return self.iconst(ty, sem::sx(r as u64, n));
            }
            self.trap(code);
            return Value::NONE;
        }
        let zero = |v: Option<i64>| v == Some(0);
        match op.wrapping() {
            BinOp::Add if zero(self.as_const(a)) => return b,
            BinOp::Add | BinOp::Sub if zero(self.as_const(b)) => return a,
            BinOp::Mul if self.as_const(b) == Some(1) => return a,
            BinOp::Mul if self.as_const(a) == Some(1) => return b,
            _ => {}
        }
        if code == TrapCode::Overflow {
            return self.ins(Inst::Ck(op, a, b));
        }
        let (r, over) = self.ins2(Inst::Ovf(op, a, b));
        let fits = self.not(over);
        self.check(fits, code);
        r
    }
    pub fn load(&mut self, ty: Type, p: Value, off: i32, mem: Mem) -> Value {
        self.ins(Inst::Load(ty, p, off, mem))
    }
    pub fn store(&mut self, v: Value, p: Value, off: i32, mem: Mem) {
        if !self.dead() {
            self.emit(Inst::Store(v, p, off, mem));
        }
    }
    pub fn addr(&mut self, base: Value, index: Value, scale: u32, disp: i32) -> Value {
        if self.dead() {
            return Value::NONE;
        }
        let index = if index.is_some() { self.wide(index) } else { index };
        if index.is_some()
            && let Some(i) = self.as_const(index)
            && let Ok(d) = i32::try_from(i as i128 * scale as i128 + disp as i128)
        {
            return self.addr(base, Value::NONE, 1, d);
        }
        if index.is_none() && disp == 0 {
            return base;
        }
        self.ins(Inst::Addr { base, index, scale, disp })
    }
}
