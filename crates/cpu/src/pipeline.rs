use crate::{Cost, Cpu};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::ops::Range;

#[derive(Clone, Debug)]
pub struct Op {
    pub execute: Option<Cost>,
    pub load: Option<(Cost, u32)>,
    pub store: Option<Cost>,
    pub slots: u32,
    pub cell: u32,
    pub forward: u32,
    pub vector: bool,
    address: Range<u32>,
    reads: Range<u32>,
    writes: Range<u32>,
}

pub const NO_CELL: u32 = u32::MAX;

#[derive(Clone, Debug, Default)]
pub struct Body {
    pub ops: Vec<Op>,
    pub carried: Vec<(u32, u32)>,
    pub names: u32,
    pub cells: u32,
    lists: Vec<u32>,
}
impl Body {
    pub fn new(names: u32) -> Body {
        Body { names, ..Body::default() }
    }
    pub fn push(&mut self, execute: Option<Cost>, load: Option<(Cost, u32)>, store: Option<Cost>, slots: u32, address: &[u32], reads: &[u32], writes: &[u32]) {
        let mut list = |l: &[u32]| {
            let start = self.lists.len() as u32;
            self.lists.extend_from_slice(l);
            start..self.lists.len() as u32
        };
        let (address, reads, writes) = (list(address), list(reads), list(writes));
        self.ops.push(Op { execute, load, store, slots, cell: NO_CELL, forward: 0, vector: false, address, reads, writes });
    }
    pub fn reordered(&self, order: &[u32]) -> Body {
        Body { ops: order.iter().map(|i| self.ops[*i as usize].clone()).collect(), ..self.clone() }
    }
    pub fn append(&mut self, of: &Body, op: u32) {
        self.ops.push(of.ops[op as usize].clone());
    }
    fn list(&self, r: &Range<u32>) -> &[u32] {
        &self.lists[r.start as usize..r.end as usize]
    }
}

const HORIZON: usize = 4096;

struct Machine<'a> {
    cpu: &'a Cpu,
    busy: Vec<u32>,
    load: [u64; 32],
    slot_cycle: u64,
    slots_used: u32,
    retired: Vec<(u64, u32)>,
    first: usize,
    in_window: u32,
    retire_cycle: u64,
    retire_used: u32,
    waiting: [BinaryHeap<Reverse<u64>>; 2],
}

impl Machine<'_> {
    fn issue(&mut self, c: &Cost, ready: u64) -> u64 {
        let mut started = ready;
        for u in c.uses() {
            for _ in 0..u.times {
                let mut at = ready;
                loop {
                    let free = u.ports & !self.busy[at as usize % HORIZON];
                    if free != 0 {
                        let least = (0..32).filter(|p| free >> p & 1 != 0).min_by_key(|p| self.load[*p as usize]).unwrap();
                        let long = u.busy.max(1) as u64;
                        if (0..long).all(|k| self.busy[(at + k) as usize % HORIZON] >> least & 1 == 0) {
                            (0..long).for_each(|k| self.busy[(at + k) as usize % HORIZON] |= 1 << least);
                            self.load[least as usize] += long;
                            break;
                        }
                    }
                    at += 1;
                }
                started = started.max(at);
            }
        }
        started
    }

    fn advance_to(&mut self, cycle: u64) {
        if cycle > self.slot_cycle {
            for c in self.slot_cycle..cycle {
                self.busy[c as usize % HORIZON] = 0;
            }
            self.slot_cycle = cycle;
            self.slots_used = 0;
        }
    }

    fn enter(&mut self, slots: u32, queue: usize) -> u64 {
        while self.in_window + slots > self.cpu.window && self.first < self.retired.len() {
            let (at, n) = self.retired[self.first];
            self.first += 1;
            self.in_window -= n;
            self.advance_to(at);
        }
        while self.waiting[queue].len() as u32 >= self.cpu.scheduler[queue] {
            let Reverse(at) = self.waiting[queue].pop().unwrap();
            self.advance_to(at);
        }
        if self.slots_used > 0 && self.slots_used + slots > self.cpu.dispatch {
            self.advance_to(self.slot_cycle + 1);
        }
        self.slots_used += slots;
        self.slot_cycle
    }

    fn retire(&mut self, done: u64, slots: u32) {
        if done > self.retire_cycle {
            self.retire_cycle = done;
            self.retire_used = 0;
        }
        self.retire_used += slots;
        while self.retire_used > self.cpu.retire {
            self.retire_cycle += 1;
            self.retire_used -= self.cpu.retire;
        }
        self.retired.push((self.retire_cycle, slots));
        self.in_window += slots;
    }
}

fn run(cpu: &Cpu, body: &Body, iterations: u32) -> Vec<u64> {
    let mut m = Machine {
        cpu,
        busy: vec![0; HORIZON],
        load: [0; 32],
        slot_cycle: 0,
        slots_used: 0,
        retired: vec![],
        first: 0,
        in_window: 0,
        retire_cycle: 0,
        retire_used: 0,
        waiting: Default::default(),
    };
    let mut ready = vec![0u64; body.names as usize];
    let mut cells = vec![None; body.cells as usize];
    let mut ends = Vec::with_capacity(iterations as usize);
    let mut next = vec![];
    for _ in 0..iterations {
        for op in &body.ops {
            let queue = (op.vector && cpu.scheduler[1] > 0) as usize;
            let entered = m.enter(op.slots, queue) + 1;
            let latest = |l: &Range<u32>| body.list(l).iter().map(|r| ready[*r as usize]).max().unwrap_or(0);
            let (address, inputs) = (latest(&op.address).max(entered), latest(&op.reads).max(entered));
            let mut start = inputs;
            let mut left = entered;
            if let Some((c, latency)) = &op.load {
                let at = m.issue(c, address);
                left = left.max(at);
                let stored = if op.cell == NO_CELL { None } else { cells[op.cell as usize] };
                start = start.max(stored.unwrap_or(at + *latency as u64));
            }
            let mut done = start;
            if let Some(c) = &op.execute {
                let at = m.issue(c, start);
                left = left.max(at);
                done = at + c.latency as u64;
            }
            if let Some(c) = &op.store {
                let at = m.issue(c, address.max(entered));
                left = left.max(at);
                if op.cell != NO_CELL {
                    cells[op.cell as usize] = Some(done + op.forward as u64);
                }
                done = done.max(at + 1);
            }
            if op.execute.is_some_and(|c| !c.uses().is_empty()) || op.load.is_some() || op.store.is_some() {
                m.waiting[queue].push(Reverse(left));
            }
            for w in body.list(&op.writes) {
                ready[*w as usize] = done;
            }
            m.retire(done, op.slots);
        }
        next.clear();
        next.extend(body.carried.iter().map(|c| ready[c.1 as usize]));
        body.carried.iter().zip(&next).for_each(|(c, t)| ready[c.0 as usize] = *t);
        ends.push(m.retire_cycle);
    }
    ends
}

pub fn cycles_per_iteration(cpu: &Cpu, body: &Body) -> f64 {
    if body.ops.is_empty() {
        return 0.0;
    }
    let settle = (2 * cpu.window / body.ops.len() as u32 + 4).min(128);
    let measure = (512 / body.ops.len() as u32).clamp(8, 64);
    let ends = run(cpu, body, settle + measure);
    (ends[(settle + measure - 1) as usize] - ends[settle as usize - 1]) as f64 / measure as f64
}

pub fn cycles_once(cpu: &Cpu, body: &Body) -> u64 {
    run(cpu, body, 1)[0]
}
