use crate::finish::{NOWHERE, Room, successors};
use dream_ir::*;

const FARTHEST: usize = 32;
const STEPS_FOR_A_BLOCK: usize = 32;
const DONE: u32 = 1 << 31;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Int,
    Global,
    Slot,
    Ck,
    Bin,
    Cast,
    Addr,
    Load,
    Compared,
    True,
}
#[derive(Clone, Copy, PartialEq)]
struct Key {
    kind: Kind,
    what: u64,
    of: u64,
}
#[derive(Clone, Copy)]
struct Entry {
    key: Key,
    value: u32,
    place: u32,
    stamp: u32,
}
const EMPTY: Entry = Entry { key: Key { kind: Kind::Int, what: 0, of: 0 }, value: 0, place: 0, stamp: 0 };

#[derive(Default)]
pub struct Again {
    table: Vec<Entry>,
    mask: usize,
    stamp: u32,
    names: Vec<u32>,
    work: Vec<u32>,
    places: Vec<u32>,
    order: Vec<Block>,
    above: Vec<u32>,
    memory: Vec<u32>,
    here: u32,
    writes: u32,
    latest: u32,
}

impl Again {
    fn dominates(&self, over: u32) -> bool {
        let mut at = self.here;
        for _ in 0..FARTHEST {
            if at <= over {
                return at == over;
            }
            at = self.above[at as usize];
        }
        false
    }
    fn slot(&self, key: Key) -> usize {
        let h = (key.what ^ key.of.rotate_left(29) ^ (key.kind as u64) << 56).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mut at = (h >> 32) as usize & self.mask;
        loop {
            let e = &self.table[at];
            if e.stamp != self.stamp || e.key == key {
                return at;
            }
            at = at + 1 & self.mask;
        }
    }
    fn first(&mut self, key: Key, value: u32) -> Option<u32> {
        let at = self.slot(key);
        let e = &self.table[at];
        if e.stamp == self.stamp && (e.place == self.here || key.kind != Kind::Addr && self.dominates(e.place)) {
            return Some(e.value);
        }
        self.table[at] = Entry { key, value, place: self.here, stamp: self.stamp };
        None
    }
    fn number(&mut self, key: Key, v: Value) {
        let at = self.slot(key);
        let e = &mut self.table[at];
        if e.stamp != self.stamp {
            *e = Entry { key, value: v.0, place: 0, stamp: self.stamp };
        }
        self.names[v.0 as usize] = e.value;
    }
    fn name(&self, v: Value) -> u32 {
        if v.is_none() { v.0 } else { self.names[self.names[v.0 as usize] as usize] }
    }
    fn pair(&self, a: Value, b: Value) -> u64 {
        (self.name(a) as u64) << 32 | self.name(b) as u64
    }

    fn question(&self, f: &Function, c: Value) -> (Key, bool) {
        let name = self.name(c);
        let Some(Inst::Cmp(cc, a, b)) = f.def_inst(Value(name)) else { return (Key { kind: Kind::True, what: 0, of: name as u64 }, true) };
        let (a, b) = (self.name(a), self.name(b));
        let (cc, a, b) = if a > b { (cc.swap(), b, a) } else { (cc, a, b) };
        let holds = matches!(cc, Cc::Eq | Cc::Slt | Cc::Sle | Cc::Ult | Cc::Ule);
        let cc = if holds { cc } else { cc.negate() };
        (Key { kind: Kind::Compared, what: cc as u64, of: (a as u64) << 32 | b as u64 }, holds)
    }
    fn learn(&mut self, f: &Function, c: Value, truth: bool) -> bool {
        let (key, holds) = self.question(f, c);
        let truth = (truth == holds) as u32;
        self.first(key, truth) == Some(truth)
    }

    fn begin(&mut self, room: &Room, f: &Function) -> bool {
        self.places.clear();
        self.places.resize(f.blocks.len(), u32::MAX);
        self.order.clear();
        self.work.clear();
        self.work.push(0);
        self.places[0] = 0;
        while let Some(top) = self.work.pop() {
            if top & DONE != 0 {
                self.order.push(Block(top & !DONE));
                continue;
            }
            if self.places[top as usize] == 1 {
                continue;
            }
            self.places[top as usize] = 1;
            self.work.push(top | DONE);
            let (places, work) = (&mut self.places, &mut self.work);
            successors(f, &f.blocks[Block(top)].term, |t| {
                if places[t.block.0 as usize] != 1 {
                    work.push(t.block.0);
                }
            });
        }
        self.order.reverse();
        for (at, b) in self.order.iter().enumerate() {
            self.places[b.0 as usize] = at as u32;
        }
        self.above.clear();
        self.above.push(0);
        let mut steps = self.order.len() * STEPS_FOR_A_BLOCK;
        for at in 1..self.order.len() {
            let mut over = u32::MAX;
            let mut edge = room.spots[self.order[at].0 as usize].edges;
            while edge != NOWHERE {
                let e = room.edges[edge as usize];
                let mut from = self.places[e.from.0 as usize];
                edge = e.next;
                if from as usize >= at {
                    continue;
                }
                if over == u32::MAX {
                    over = from;
                }
                while over != from {
                    if steps == 0 {
                        over = 0;
                        break;
                    }
                    steps -= 1;
                    if over > from { over = self.above[over as usize] } else { from = self.above[from as usize] }
                }
            }
            self.above.push(over);
        }
        self.is_reducible(room)
    }
    fn is_reducible(&self, room: &Room) -> bool {
        let mut steps = self.order.len() * STEPS_FOR_A_BLOCK;
        self.order.iter().enumerate().all(|(at, b)| {
            let mut edge = room.spots[b.0 as usize].edges;
            while edge != NOWHERE {
                let e = room.edges[edge as usize];
                let mut from = self.places[e.from.0 as usize];
                edge = e.next;
                while from as usize > at {
                    if steps == 0 {
                        return false;
                    }
                    steps -= 1;
                    from = self.above[from as usize];
                }
                if from as usize != at && self.places[e.from.0 as usize] as usize >= at {
                    return false;
                }
            }
            true
        })
    }

    pub fn leave_out(&mut self, room: &mut Room, f: &mut Function) {
        if !self.begin(room, f) {
            return;
        }
        let size = (f.insts.len() + f.insts.len() / 2 + f.blocks.len() + 16).next_power_of_two();
        if self.table.len() < size {
            self.table.resize(size, EMPTY);
        }
        self.mask = size - 1;
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.table.fill(EMPTY);
            self.stamp = 1;
        }
        room.map_all(f.values.len());
        self.names.clear();
        self.names.extend(room.real.iter().map(|v| v.0));
        self.memory.clear();
        (self.writes, self.latest) = (0, 0);
        let mut left_out = false;
        for at in 0..self.order.len() {
            self.here = at as u32;
            self.enter(room, f, self.order[at]);
            left_out |= self.block(room, f, self.order[at]);
            self.memory.push(self.writes);
        }
        if left_out {
            for v in 0..room.real.len() {
                let to = room.real[v];
                if to.is_some() {
                    room.real[v] = room.real[to.0 as usize];
                }
            }
        }
    }
    fn write(&mut self) {
        self.latest += 1;
        self.writes = self.latest;
    }
    fn enter(&mut self, room: &Room, f: &Function, b: Block) {
        let Some(e) = room.only_edge(b) else { return self.write() };
        if self.here == 0 {
            return;
        }
        let params = &f.blocks[b].params;
        let args = &f.vals[e.args];
        if params.len() == args.len() {
            for (p, a) in params.iter().zip(args) {
                self.names[p.0 as usize] = self.name(*a);
            }
        }
        match f.blocks[e.from].term {
            Term::Br { cond, then, els, .. } if then.block != els.block => _ = self.learn(f, cond, then.block == b),
            Term::Invoke { .. } => return self.write(),
            _ => {}
        }
        self.writes = self.memory[self.places[e.from.0 as usize] as usize];
    }
    fn block(&mut self, room: &mut Room, f: &mut Function, b: Block) -> bool {
        let mut left_out = false;
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            let InstNode { op, first: v, .. } = f.insts[i];
            let two = |a: u32, b: u32| (a as u64) << 32 | b as u64;
            let key = match op {
                Inst::Iconst(ty, c) => {
                    self.number(Key { kind: Kind::Int, what: ty.0 as u64, of: c as u64 }, v);
                    continue;
                }
                Inst::GlobalAddr(g, o) => {
                    self.number(Key { kind: Kind::Global, what: 0, of: two(g.0, o as u32) }, v);
                    continue;
                }
                Inst::SlotAddr(s, o) => {
                    self.number(Key { kind: Kind::Slot, what: 0, of: two(s.0, o as u32) }, v);
                    continue;
                }
                Inst::Check(c, _) => {
                    if self.learn(f, c, true) {
                        f.insts[i].op = Inst::Nop;
                    }
                    continue;
                }
                Inst::Ck(op, a, b) => Key { kind: Kind::Ck, what: op as u64, of: self.pair(a, b) },
                Inst::Bin(op, a, b) if f.ty(a) != Type::B1 => Key { kind: Kind::Bin, what: op as u64, of: self.pair(a, b) },
                Inst::Cast(op, to, a) => Key { kind: Kind::Cast, what: two(op as u32, to.0 as u32), of: self.name(a) as u64 },
                Inst::Addr { base, index, scale, disp } => Key { kind: Kind::Addr, what: two(scale, disp as u32), of: self.pair(base, index) },
                Inst::Load(ty, p, off, m) if !m.has(Mem::VOLATILE | Mem::ONCE) => Key { kind: Kind::Load, what: two(ty.0 as u32, off as u32), of: two(self.name(p), self.writes) },
                op => {
                    if op.has_effect() && !matches!(op, Inst::Assume(_) | Inst::Valid(..)) {
                        self.write();
                    }
                    continue;
                }
            };
            if let Some(old) = self.first(key, v.0) {
                room.real[v.0 as usize] = room.real[old as usize];
                self.names[v.0 as usize] = self.names[old as usize];
                f.insts[i].op = Inst::Nop;
                left_out = true;
            }
        }
        left_out
    }
}
