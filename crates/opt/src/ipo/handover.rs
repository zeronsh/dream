use dream_asm::Template;
use dream_base::{BitSet, FxHashMap, List, par};
use dream_cpu::Arch;
use dream_ir::cfg::Cfg;
use dream_ir::*;

const NOWHERE: u8 = FuncDecl::BY_ORDER;
const NONE: u32 = u32::MAX;
const ONCE: u32 = 16;
const TURNS: u32 = 8;
const DEEPEST: u32 = 3;
const ROUNDS: usize = 4;
const OFTENEST: u64 = 1 << 24;
const MOST_CASTS: usize = 4;
const LARGEST_PARAM: u32 = 16;
const MOST_KEPT: usize = 8;
const PER_TASK: usize = 64;

pub struct Registers {
    kept: Vec<u8>,
    scratch: Vec<u8>,
    chained: Vec<u8>,
    results: Vec<u8>,
    spare: Vec<u8>,
    long: u8,
}
impl Registers {
    pub fn of(arch: Arch) -> Option<Registers> {
        Some(match arch {
            Arch::X64 => {
                use dream_x64::abi::{CHAIN_INT_ARGS, INT_ARGS, INT_RETS};
                use dream_x64::Reg;
                let all = |of: &[Reg]| of.iter().map(|r| r.0).collect();
                Registers { kept: all(&[Reg::RBX, Reg::RBP, Reg::R14, Reg::R12, Reg::R13]), scratch: all(&INT_ARGS), chained: all(&CHAIN_INT_ARGS), results: all(&INT_RETS), spare: all(&[Reg::RAX]), long: Reg::R8.0 }
            }
            Arch::A64 => {
                use dream_a64::abi::{CHAIN_INT_ARGS, INT_ARGS, Reg};
                let all = |of: &[Reg]| of.iter().map(|r| r.0).collect();
                Registers { kept: (Reg::X19.0..=Reg::X26.0).collect(), scratch: all(&INT_ARGS), chained: all(&CHAIN_INT_ARGS), results: all(&INT_ARGS), spare: vec![], long: NOWHERE }
            }
            Arch::Rv64 | Arch::Wasm32 => return None,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Comes {
    Value(u32),
    Result(u8),
    Loose,
}

#[derive(Clone, PartialEq)]
struct Site {
    callee: u32,
    often: u32,
    at: u32,
    crowd: u16,
    is_tail: bool,
    args: u32,
}

#[derive(Clone, Copy, PartialEq)]
struct Life {
    from: u32,
    to: u32,
    crosses: bool,
}

#[derive(Clone, PartialEq, Default)]
pub struct Scan {
    lives: Vec<Life>,
    sites: Vec<Site>,
    args: Vec<Comes>,
    returned: Vec<(u32, u8)>,
    crowd: u16,
}
impl Scan {
    fn args(&self, site: &Site, n: usize) -> &[Comes] {
        &self.args[site.args as usize..site.args as usize + n]
    }
}

struct Regions {
    around: Vec<u32>,
    outer: Vec<u32>,
    last: Vec<u32>,
    depth: Vec<u32>,
}
impl Regions {
    fn of(cfg: &Cfg) -> Regions {
        let n = cfg.rpo.len();
        let mut r = Regions { around: vec![NONE; n], outer: vec![NONE; n], last: vec![NONE; n], depth: vec![0; n] };
        for (i, b) in cfg.rpo.iter().enumerate() {
            for p in cfg.preds[*b].iter().map(|p| cfg.order[*p]).filter(|p| *p >= i as u32 && *p != NONE) {
                r.last[i] = if r.last[i] == NONE { p } else { r.last[i].max(p) };
            }
        }
        let mut open: Vec<u32> = vec![];
        for i in 0..n {
            while open.last().is_some_and(|h| r.last[*h as usize] < i as u32) {
                open.pop();
            }
            if r.last[i] != NONE {
                r.outer[i] = open.last().copied().unwrap_or(NONE);
                open.push(i as u32);
            }
            r.around[i] = open.last().copied().unwrap_or(NONE);
            r.depth[i] = open.len() as u32;
        }
        r
    }
}

fn origin(f: &Function, mut v: Value) -> Value {
    for _ in 0..MOST_CASTS {
        match f.def_inst(v) {
            Some(Inst::Cast(CastOp::IntToPtr | CastOp::PtrToInt, ty, x)) if ty.bytes() == 8 && f.ty(x).bytes() == 8 => v = x,
            _ => break,
        }
    }
    v
}

pub fn scan(m: &Module, f: &Function, small: bool) -> Scan {
    let calls_someone = |t: &Term| matches!(t, Term::Invoke { .. } | Term::TailCall(..));
    if !f.blocks.iter().any(|b| calls_someone(&b.term) || b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(..)))) {
        return Scan::default();
    }
    let cfg = Cfg::compute(f);
    let regions = Regions::of(&cfg);
    let mut start = Vec::with_capacity(cfg.rpo.len() + 1);
    let mut at = 0;
    for b in &cfg.rpo {
        start.push(at);
        at += f.blocks[*b].insts.len() as u32 + 3;
    }
    start.push(at);
    let mut born = vec![(0u32, 0u32); f.values.len()];
    let mut dies = vec![0u32; f.values.len()];
    let mut calls: Vec<u32> = vec![];
    let mut sites: Vec<(FuncId, List<Value>, u32, u32, bool)> = vec![];
    let is_real = |c: Callee| !matches!(c, Callee::Func(g) if Template::is_name(&m.decls[g].name));
    for (i, &b) in cfg.rpo.iter().enumerate() {
        let bd = &f.blocks[b];
        let mut read = |v: Value, at: u32, born: &[(u32, u32)]| {
            let from = born[v.0 as usize].1;
            let mut end = at;
            let mut h = regions.around[i];
            while h != NONE && h > from {
                end = end.max(start[regions.last[h as usize] as usize + 1]);
                h = regions.outer[h as usize];
            }
            let d = &mut dies[v.0 as usize];
            *d = end.max(*d);
        };
        let often = if small || bd.cold { 1 } else { ONCE * TURNS.pow(regions.depth[i].min(DEEPEST)) };
        bd.params.iter().for_each(|p| born[p.0 as usize] = (start[i], i as u32));
        for (k, id) in bd.insts.iter().enumerate() {
            let at = start[i] + 1 + k as u32;
            let node = &f.insts[*id];
            f.operands(&node.op, |v| read(v, at, &born));
            node.results().for_each(|v| born[v.0 as usize] = (at, i as u32));
            if let Inst::Call(c, args) = node.op
                && is_real(c)
            {
                calls.push(at);
                if let Callee::Func(g) = c {
                    sites.push((g, args, at, often, false));
                }
            }
        }
        let at = start[i] + 1 + bd.insts.len() as u32;
        match bd.term {
            Term::Invoke { callee, args, ok, err } => {
                f.vals[args].iter().for_each(|v| read(*v, at, &born));
                f.vals[ok.args].iter().chain(&f.vals[err.args]).for_each(|v| read(*v, at + 1, &born));
                if let Callee::Indirect(v, _) = callee {
                    read(v, at, &born);
                }
                if is_real(callee) {
                    calls.push(at);
                    if let Callee::Func(g) = callee {
                        sites.push((g, args, at, often, false));
                    }
                }
            }
            ref t => {
                f.term_operands(t, |v| read(v, at, &born));
                if let Term::TailCall(Callee::Func(g), args) = *t {
                    sites.push((g, args, at, often, true));
                }
            }
        }
    }
    let mut before = vec![0u32; at as usize + 1];
    calls.iter().for_each(|c| before[*c as usize + 1] += 1);
    (1..before.len()).for_each(|i| before[i] += before[i - 1]);
    let across = |v: Value| {
        let (from, to) = (born[v.0 as usize].0, dies[v.0 as usize]);
        if to > from { before[from as usize + 1]..before[to as usize] } else { 0..0 }
    };
    let is_made_again = |v: Value| matches!(f.def_inst(v), Some(Inst::Iconst(..) | Inst::GlobalAddr(..) | Inst::FuncAddr(_) | Inst::SlotAddr(..)));
    let mut crowds = vec![0i32; calls.len() + 1];
    for v in (0..f.values.len() as u32).map(Value) {
        let over = across(v);
        if over.start < over.end && f.ty(v).is_gpr() && !is_made_again(v) {
            crowds[over.start as usize] += 1;
            crowds[over.end as usize] -= 1;
        }
    }
    (1..crowds.len()).for_each(|i| crowds[i] += crowds[i - 1]);
    let mut result_of: FxHashMap<Value, u8> = FxHashMap::default();
    for b in &cfg.rpo {
        if let Term::Invoke { ok, err, .. } = f.blocks[*b].term {
            for to in [ok, err] {
                let ints = f.blocks[to.block].params.iter().filter(|p| f.ty(**p).is_gpr());
                ints.enumerate().for_each(|(k, p)| _ = result_of.insert(*p, k as u8));
            }
        }
    }
    let result = |v: Value| match f.values[v].def {
        Def::Inst(i, _) => {
            let node = &f.insts[i];
            let is_call = matches!(node.op, Inst::Call(c, _) if is_real(c));
            is_call.then(|| node.results().filter(|r| f.ty(*r).is_gpr()).position(|r| r == v)).flatten().map(|k| k as u8)
        }
        _ => result_of.get(&v).copied(),
    };
    let life = |v: Value| {
        let over = across(v);
        Life { from: born[v.0 as usize].0, to: dies[v.0 as usize], crosses: over.start < over.end }
    };
    let mut out = Scan { lives: f.blocks[Function::ENTRY].params.iter().map(|p| life(*p)).collect(), crowd: crowds.iter().copied().max().unwrap_or(0) as u16, ..Scan::default() };
    let mut known: FxHashMap<Value, u32> = f.blocks[Function::ENTRY].params.iter().enumerate().map(|(k, p)| (*p, k as u32)).collect();
    for b in &cfg.rpo {
        if let Term::Ret(l) = f.blocks[*b].term {
            for (k, v) in f.vals[l].iter().filter(|v| f.ty(**v).is_gpr()).enumerate() {
                if let Some(p) = known.get(&origin(f, *v)) {
                    out.returned.push((*p, k as u8));
                }
            }
        }
    }
    for (callee, args, at, often, is_tail) in sites {
        let crowd = if is_tail { 0 } else { crowds[before[at as usize] as usize] as u16 };
        out.sites.push(Site { callee: callee.0, often, at, crowd, is_tail, args: out.args.len() as u32 });
        for &v in &f.vals[args] {
            let from = origin(f, v);
            let from = if known.contains_key(&from) || life(from).crosses { from } else { v };
            out.args.push(match known.get(&from) {
                Some(k) => Comes::Value(*k),
                None if life(from).crosses && !is_made_again(from) => {
                    known.insert(from, out.lives.len() as u32);
                    out.lives.push(life(from));
                    Comes::Value(out.lives.len() as u32 - 1)
                }
                None => result(from).map_or(Comes::Loose, Comes::Result),
            });
        }
    }
    out
}

#[derive(Clone, Copy)]
struct Use {
    caller: u32,
    comes: Comes,
    at: u32,
    crowd: u16,
    often: u64,
    is_tail: bool,
}

#[derive(Clone, Copy)]
struct Claim {
    value: u32,
    from: u32,
    to: u32,
}

#[derive(Clone, Default)]
struct Slot {
    first: Vec<u32>,
    lasting: Vec<Claim>,
    visits: Vec<u32>,
}
impl Slot {
    fn keep(&mut self, c: Claim) {
        if c.from == 0 && c.to != 1 {
            self.first.push(c.value);
        }
        if c.from < c.to {
            let at = self.lasting.partition_point(|x| x.from < c.from);
            self.lasting.insert(at, c);
        }
    }
    fn visit(&mut self, at: u32) {
        if let Err(place) = self.visits.binary_search(&at) {
            self.visits.insert(place, at);
        }
    }
    fn is_held(&self, at: u32) -> bool {
        self.keeps_another(NONE, at, at + 1)
    }
    fn is_visited(&self, from: u32, to: u32) -> bool {
        self.visits.get(self.visits.partition_point(|v| *v < from)).is_some_and(|v| *v < to)
    }
    fn keeps_another(&self, value: u32, from: u32, to: u32) -> bool {
        let before = self.lasting.partition_point(|x| x.from < to);
        self.lasting[..before].iter().rev().take_while(|x| x.to > from).any(|x| x.value != value)
    }
    fn keeps(&self, value: u32, from: u32) -> bool {
        let at = self.lasting.partition_point(|x| x.from < from);
        self.lasting.get(at).is_some_and(|x| x.value == value)
    }
    fn clear(&mut self) {
        self.first.clear();
        self.lasting.clear();
        self.visits.clear();
    }
}

struct Prices {
    copy: i64,
    save: i64,
    evict: i64,
    crowded: i64,
}
const IN_BYTES: Prices = Prices { copy: 4, save: 3, evict: 14, crowded: 10 };
const IN_TIME: Prices = Prices { copy: 4, save: 10, evict: 30, crowded: 20 };

#[derive(Default)]
struct Pulls {
    of: Vec<(u8, u64)>,
    goes: Vec<(u8, u64)>,
    to: Vec<(usize, u64)>,
}

#[derive(Clone, Copy, Default)]
struct State {
    foreign: u16,
    free: u16,
}

#[derive(Clone, Default)]
struct Held {
    homes: Vec<u8>,
    slots: Vec<Slot>,
}
impl Held {
    fn home(&self, value: u32) -> Option<u8> {
        self.homes.get(value as usize).copied().filter(|h| *h != NOWHERE)
    }
    fn slot(&self, slot: u8) -> Option<&Slot> {
        self.slots.get(slot as usize)
    }
    fn slot_mut(&mut self, slot: u8) -> &mut Slot {
        if self.slots.len() <= slot as usize {
            self.slots.resize(slot as usize + 1, Slot::default());
        }
        &mut self.slots[slot as usize]
    }
    fn keep(&mut self, slot: u8, c: Claim) {
        if self.homes.len() <= c.value as usize {
            self.homes.resize(c.value as usize + 1, NOWHERE);
        }
        self.homes[c.value as usize] = slot;
        self.slot_mut(slot).keep(c);
    }
}

#[derive(Default)]
struct Asked {
    f: u32,
    is_foreign: bool,
    slot: Slot,
}

#[derive(Default)]
struct Trial {
    of: Vec<u32>,
    all: Vec<Asked>,
    len: usize,
}
impl Trial {
    fn begin(&mut self, functions: usize) {
        self.of.resize(functions, NONE);
        self.all[..self.len].iter().for_each(|a| self.of[a.f as usize] = NONE);
        self.len = 0;
    }
    fn slot(&self, f: u32) -> Option<&Slot> {
        self.all.get(self.of[f as usize] as usize).map(|a| &a.slot)
    }
    fn asked(&mut self, f: u32) -> &mut Asked {
        if self.of[f as usize] == NONE {
            self.of[f as usize] = self.len as u32;
            if self.len == self.all.len() {
                self.all.push(Asked::default());
            }
            let a = &mut self.all[self.len];
            (a.f, a.is_foreign) = (f, false);
            a.slot.clear();
            self.len += 1;
        }
        &mut self.all[self.of[f as usize] as usize]
    }
    fn asked_of_others(&self) -> impl Iterator<Item = u32> {
        self.all[..self.len].iter().filter(|a| a.is_foreign).map(|a| a.f)
    }
}

struct Planner<'a> {
    m: &'a Module,
    scans: Vec<Option<&'a Scan>>,
    registers: &'a Registers,
    prices: Prices,
    start: Vec<u32>,
    owner: Vec<u32>,
    place: Vec<u8>,
    by_order: Vec<u8>,
    free: BitSet,
    loose: BitSet,
    parent: Vec<u32>,
    bond: Vec<u32>,
    lists: Vec<Vec<u32>>,
    first_use: Vec<u32>,
    uses: Vec<Use>,
    entered: Vec<u64>,
    states: Vec<State>,
    held: Vec<Held>,
}

fn find(p: &mut [u32], mut x: u32) -> u32 {
    while p[x as usize] != x {
        p[x as usize] = p[p[x as usize] as usize];
        x = p[x as usize];
    }
    x
}

pub fn plan<'a>(m: &'a Module, arch: Arch, functions: &[u32], open: &[bool], small: bool, scan: impl Fn(usize) -> Option<&'a Scan>) -> Vec<(u32, Vec<u8>)> {
    let Some(registers) = Registers::of(arch) else { return vec![] };
    let n = m.decls.len();
    let mut p = Planner {
        m,
        scans: (0..n).map(scan).collect(),
        registers: &registers,
        prices: if small { IN_BYTES } else { IN_TIME },
        start: Vec::with_capacity(n + 1),
        owner: vec![],
        place: vec![],
        by_order: vec![],
        free: BitSet::new(0),
        loose: BitSet::new(0),
        parent: vec![],
        bond: vec![],
        lists: vec![],
        first_use: vec![],
        uses: vec![],
        entered: vec![ONCE as u64; n],
        states: vec![State::default(); n],
        held: vec![Held::default(); n],
    };
    p.lay_out(open);
    p.count_entries(functions, small);
    p.collect_uses(functions);
    p.join(functions);
    p.settle(functions);
    p.arrange(functions);
    p.answer(functions)
}

impl Planner<'_> {
    fn sig(&self, f: u32) -> &Sig {
        &self.m.decls[FuncId(f)].sig
    }
    fn node(&self, f: u32, k: usize) -> u32 {
        self.start[f as usize] + k as u32
    }
    fn is_kept(&self, r: u8) -> bool {
        self.registers.kept.contains(&r)
    }
    fn slot(&self, r: u8) -> Option<u8> {
        self.registers.kept.iter().position(|k| *k == r).map(|k| k as u8)
    }
    fn life(&self, f: u32, value: u32) -> Life {
        self.scans[f as usize].and_then(|s| s.lives.get(value as usize)).copied().unwrap_or(Life { from: 0, to: 0, crosses: false })
    }

    fn lay_out(&mut self, open: &[bool]) {
        let mut free = vec![];
        for (f, d) in self.m.decls.iter_enumerated() {
            self.start.push(self.place.len() as u32);
            let pool = match d.sig.conv {
                Conv::Dream => &self.registers.scratch,
                Conv::Chain => &self.registers.chained,
                _ => &vec![],
            };
            let counted = |p: &Param| p.ty.is_gpr() && !p.has(Param::CTX);
            let may_change = open[f.0 as usize] && self.scans[f.0 as usize].is_some() && !d.attrs.scalar && d.sig.params.len() <= 64 && d.sig.params.iter().all(|p| p.ty.bytes() <= LARGEST_PARAM) && d.sig.params.iter().filter(|p| counted(p)).count() <= pool.len();
            let mut next = pool.iter().copied();
            for p in &d.sig.params {
                let place = if counted(p) { next.next() } else { None };
                free.push(may_change && place.is_some());
                self.place.push(place.unwrap_or(NOWHERE));
                self.owner.push(f.0);
            }
        }
        self.start.push(self.place.len() as u32);
        self.by_order = self.place.clone();
        let nodes = self.place.len();
        self.free = BitSet::new(nodes);
        free.iter().enumerate().filter(|x| *x.1).for_each(|x| _ = self.free.insert(x.0));
        self.loose = self.free.clone();
        self.parent = (0..nodes as u32).collect();
        self.bond = self.parent.clone();
        self.lists = vec![vec![]; nodes];
    }

    fn count_entries(&mut self, functions: &[u32], small: bool) {
        if small {
            self.entered.fill(1);
            return;
        }
        for _ in 0..ROUNDS {
            let mut next = vec![0u64; self.entered.len()];
            for &f in functions {
                for s in self.scans[f as usize].iter().flat_map(|s| &s.sites) {
                    next[s.callee as usize] += self.entered[f as usize] * s.often as u64 / ONCE as u64;
                }
            }
            self.entered.iter_mut().zip(next).for_each(|(e, n)| *e = n.clamp(1, OFTENEST));
        }
    }

    fn sites(&self, f: u32) -> impl Iterator<Item = (&Site, u64, &[Comes])> {
        let entered = self.entered[f as usize];
        self.scans[f as usize].into_iter().flat_map(move |s| {
            let scale = move |often: u32| if often < ONCE && entered == 1 { 1 } else { (entered * often as u64 / ONCE as u64).max(1) };
            s.sites.iter().map(move |x| (x, scale(x.often), s.args(x, self.sig(x.callee).params.len())))
        })
    }

    fn collect_uses(&mut self, functions: &[u32]) {
        let parts: Vec<&[u32]> = functions.chunks(PER_TASK).collect();
        let of_part = |i: usize| {
            let mut found: Vec<(u32, Use)> = vec![];
            for &f in parts[i] {
                for (s, often, args) in self.sites(f) {
                    for (k, &comes) in args.iter().enumerate() {
                        let node = self.node(s.callee, k);
                        if self.free.contains(node as usize) {
                            found.push((node, Use { caller: f, comes, at: s.at, crowd: s.crowd, often, is_tail: s.is_tail }));
                        }
                    }
                }
            }
            found
        };
        let found = par::par_map(parts.len(), 1, of_part);
        let mut first = vec![0u32; self.place.len() + 1];
        found.iter().flatten().for_each(|x| first[x.0 as usize + 1] += 1);
        for i in 1..first.len() {
            first[i] += first[i - 1];
        }
        let nothing = Use { caller: NONE, comes: Comes::Loose, at: 0, crowd: 0, often: 0, is_tail: false };
        let mut next = first.clone();
        self.uses = vec![nothing; first[first.len() - 1] as usize];
        for (node, u) in found.into_iter().flatten() {
            let at = &mut next[node as usize];
            self.uses[*at as usize] = u;
            *at += 1;
        }
        self.first_use = first;
    }
    fn uses(&self, node: u32) -> &[Use] {
        &self.uses[self.first_use[node as usize] as usize..self.first_use[node as usize + 1] as usize]
    }
    fn own_node(&self, u: &Use) -> Option<u32> {
        let n = self.start[u.caller as usize + 1] - self.start[u.caller as usize];
        matches!(u.comes, Comes::Value(k) if k < n).then(|| self.node(u.caller, if let Comes::Value(k) = u.comes { k as usize } else { 0 }))
    }
    fn members(&self, root: u32) -> &[u32] {
        match &self.lists[root as usize][..] {
            [] => &self.parent[root as usize..root as usize + 1],
            list => list,
        }
    }

    fn join(&mut self, functions: &[u32]) {
        let mut edges: Vec<(bool, u64, u32, u32)> = vec![];
        for &f in functions {
            for node in self.start[f as usize]..self.start[f as usize + 1] {
                for u in self.uses(node) {
                    let from = self.own_node(u).unwrap_or(NONE);
                    if u.is_tail || from != NONE && from != node {
                        edges.push((u.is_tail, u.often, from, node));
                    }
                }
            }
        }
        loop {
            let bound = |p: &Self, x: u32| x == NONE || !p.free.contains(x as usize);
            let stuck: Vec<u32> = edges.iter().filter(|e| e.0 && bound(self, e.2) && self.free.contains(e.3 as usize)).map(|e| e.3).collect();
            if stuck.is_empty() {
                break;
            }
            stuck.into_iter().for_each(|x| _ = self.free.remove(x as usize));
        }
        edges.retain(|e| e.2 != NONE && self.free.contains(e.2 as usize) && self.free.contains(e.3 as usize));
        edges.sort_by_key(|e| std::cmp::Reverse((e.0, e.1)));
        let mut failed = vec![];
        for (is_tail, _, a, b) in edges {
            let joined = self.unite(a, b);
            if is_tail {
                let (p, q) = (find(&mut self.bond, a), find(&mut self.bond, b));
                self.bond[p.max(q) as usize] = p.min(q);
                failed.extend([a, b].into_iter().filter(|_| !joined));
            }
        }
        for x in failed {
            let root = find(&mut self.parent, x);
            for node in self.members(root).to_vec() {
                self.free.remove(node as usize);
            }
        }
    }
    fn unite(&mut self, a: u32, b: u32) -> bool {
        let (a, b) = (find(&mut self.parent, a), find(&mut self.parent, b));
        if a == b {
            return true;
        }
        let (big, few) = if self.members(a).len() >= self.members(b).len() { (a, b) } else { (b, a) };
        for i in 0..self.members(few).len() {
            let f = self.owner[self.members(few)[i] as usize] as usize;
            if (self.start[f]..self.start[f + 1]).any(|x| find(&mut self.parent, x) == big) {
                return false;
            }
        }
        let small = self.members(few).to_vec();
        let mut all = std::mem::take(&mut self.lists[big as usize]);
        if all.is_empty() {
            all.push(big);
        }
        all.extend(small);
        self.lists[few as usize] = vec![];
        self.lists[big as usize] = all;
        self.parent[few as usize] = big;
        true
    }

    fn settle(&mut self, functions: &[u32]) {
        for x in 0..self.parent.len() as u32 {
            self.parent[x as usize] = find(&mut self.parent, x);
            self.bond[x as usize] = find(&mut self.bond, x);
        }
        for &f in functions {
            for k in 0..self.start[f as usize + 1] - self.start[f as usize] {
                if let Some(slot) = self.slot(self.place[self.node(f, k as usize) as usize]) {
                    let life = self.life(f, k);
                    self.held[f as usize].keep(slot, Claim { value: k, from: 0, to: life.to });
                }
            }
        }
        self.cut(functions);
        for root in self.settle_classes(functions) {
            let mut members = std::mem::take(&mut self.lists[root as usize]);
            members.sort_by_key(|x| self.bond[*x as usize]);
            let parts: Vec<&[u32]> = members.chunk_by(|a, b| self.bond[*a as usize] == self.bond[*b as usize]).collect();
            parts.into_iter().for_each(|part| self.gather(part));
        }
        self.settle_classes(functions);
    }
    fn gather(&mut self, part: &[u32]) {
        part.iter().for_each(|x| self.parent[*x as usize] = part[0]);
        self.lists[part[0] as usize] = if part.len() > 1 { part.to_vec() } else { vec![] };
    }
    fn roots(&self, functions: &[u32]) -> Vec<u32> {
        let of = |f: &u32| self.start[*f as usize]..self.start[*f as usize + 1];
        functions.iter().flat_map(of).filter(|x| self.parent[*x as usize] == *x && self.free.contains(*x as usize) && !self.is_kept(self.place[*x as usize])).collect()
    }
    fn settle_classes(&mut self, functions: &[u32]) -> Vec<u32> {
        let mut classes: Vec<(i64, u32)> = vec![];
        for x in self.roots(functions) {
            let hope: i64 = self.members(x).iter().map(|x| self.hope(*x)).sum();
            if hope > 0 {
                classes.push((hope, x));
            }
        }
        classes.sort_by_key(|c| std::cmp::Reverse(c.0));
        let mut left = vec![];
        let mut trial = Trial::default();
        for (_, root) in classes {
            let best = (0..self.registers.kept.len()).filter_map(|slot| Some((self.weigh(root, slot as u8, &mut trial)?, slot))).min();
            if let Some((_, slot)) = best.filter(|b| b.0 < 0) {
                self.weigh(root, slot as u8, &mut trial);
                self.take(root, slot as u8, &trial);
            } else if self.members(root).len() > 1 {
                left.push(root);
            }
        }
        left
    }

    fn cut(&mut self, functions: &[u32]) {
        for root in self.roots(functions) {
            if self.members(root).len() == 1 {
                continue;
            }
            let members = self.members(root).to_vec();
            let index: FxHashMap<u32, usize> = members.iter().enumerate().map(|(i, x)| (*x, i)).collect();
            let pulls: Vec<Pulls> = members.iter().map(|x| self.pulls(*x, &index)).collect();
            let mut all = [0u64; MOST_KEPT];
            pulls.iter().flat_map(|p| p.of.iter()).for_each(|(slot, w)| all[*slot as usize] += w);
            if all.iter().filter(|w| **w > 0).count() < 2 {
                continue;
            }
            let strongest = (0..MOST_KEPT).rev().max_by_key(|s| all[*s]).unwrap_or(0) as u8;
            let mut label = vec![strongest; members.len()];
            let mut bonds: FxHashMap<u32, u32> = FxHashMap::default();
            members.iter().for_each(|x| *bonds.entry(self.bond[*x as usize]).or_default() += 1);
            let bound: Vec<bool> = members.iter().map(|x| bonds[&self.bond[*x as usize]] > 1).collect();
            let mut into: Vec<Vec<(usize, u64)>> = vec![vec![]; members.len()];
            pulls.iter().enumerate().for_each(|(i, p)| p.to.iter().for_each(|(j, w)| into[*j].push((i, *w))));
            for _ in 0..ROUNDS {
                let before = label.clone();
                for i in (0..members.len()).filter(|i| !bound[*i]) {
                    let mut from = [0u64; MOST_KEPT];
                    let mut to = [0u64; MOST_KEPT];
                    pulls[i].of.iter().chain(&pulls[i].goes).for_each(|(slot, w)| from[*slot as usize] += w);
                    into[i].iter().filter(|x| x.0 != i).for_each(|(j, w)| from[label[*j] as usize] += w);
                    pulls[i].to.iter().filter(|x| x.0 != i).for_each(|(j, w)| to[label[*j] as usize] += w);
                    let (came, goes) = (from.iter().sum::<u64>(), to.iter().sum::<u64>());
                    let once = 2 * self.entered[self.owner[members[i] as usize] as usize];
                    let cost = |s: usize| (came - from[s] + (goes - to[s]).min(once), s != label[i] as usize, s);
                    label[i] = (0..self.registers.kept.len()).map(cost).min().map_or(label[i], |c| c.2 as u8);
                }
                if label == before {
                    break;
                }
            }
            let mut parts: Vec<Vec<u32>> = vec![vec![]; MOST_KEPT];
            members.iter().zip(&label).for_each(|(x, l)| parts[*l as usize].push(*x));
            self.lists[root as usize] = vec![];
            parts.iter().filter(|p| !p.is_empty()).for_each(|p| self.gather(p));
        }
    }
    fn pulls(&self, node: u32, index: &FxHashMap<u32, usize>) -> Pulls {
        let f = self.owner[node as usize];
        let k = node - self.start[f as usize];
        let mut p = Pulls::default();
        for u in self.uses(node) {
            if let Comes::Value(v) = u.comes
                && let Some(slot) = self.held[u.caller as usize].home(v)
            {
                p.of.push((slot, u.often));
            }
        }
        for (s, often, args) in self.sites(f) {
            for (j, _) in args.iter().enumerate().filter(|(_, c)| **c == Comes::Value(k)) {
                let to = self.node(s.callee, j);
                if let Some(i) = index.get(&to) {
                    p.to.push((*i, often));
                } else if let Some(slot) = self.slot(self.place[to as usize]) {
                    p.goes.push((slot, often));
                }
            }
        }
        p
    }
    fn hope(&self, node: u32) -> i64 {
        let f = self.owner[node as usize];
        let arrives = if self.life(f, node - self.start[f as usize]).crosses { (self.prices.copy + self.prices.save) * self.entered[f as usize] as i64 } else { 0 };
        let lives_on = |u: &Use| matches!(u.comes, Comes::Value(v) if self.life(u.caller, v).crosses);
        arrives + self.uses(node).iter().filter(|u| lives_on(u)).map(|u| u.often as i64 * self.prices.copy).sum::<i64>()
    }

    fn home(&self, f: u32, value: u32, slot: u8, t: &Trial) -> Option<u8> {
        let is_new = || t.slot(f).is_some_and(|s| s.keeps(value, self.life(f, value).from));
        self.held[f as usize].home(value).or_else(|| is_new().then_some(slot))
    }
    fn is_free(&self, f: u32, slot: u8, t: &Trial, is_free: impl Fn(&Slot) -> bool) -> bool {
        self.held[f as usize].slot(slot).is_none_or(&is_free) && t.slot(f).is_none_or(&is_free)
    }
    fn to_scratch(&self, u: &Use, r: u8, slot: u8, t: &Trial) -> i64 {
        let costs = match u.comes {
            Comes::Loose => false,
            Comes::Result(k) => self.registers.results.get(k as usize) != Some(&r),
            Comes::Value(v) if self.life(u.caller, v).crosses || self.home(u.caller, v, slot, t).is_some() => true,
            Comes::Value(_) => self.own_node(u).is_some_and(|x| self.place[x as usize] != r),
        };
        costs as i64 * self.prices.copy
    }
    fn to_kept(&self, u: &Use, slot: u8, t: &mut Trial) -> i64 {
        let mut copies = !matches!(u.comes, Comes::Loose);
        if let Comes::Value(value) = u.comes {
            match self.home(u.caller, value, slot, t) {
                Some(h) if h == slot => return 0,
                Some(_) => {}
                None => {
                    let life = self.life(u.caller, value);
                    let to = life.to.max(life.from + 2);
                    if life.crosses && self.is_free(u.caller, slot, t, |s| !s.keeps_another(value, life.from, to) && !s.is_visited(life.from, to)) {
                        let asked = t.asked(u.caller);
                        asked.is_foreign = true;
                        asked.slot.keep(Claim { value, from: life.from, to });
                        return 0;
                    }
                    copies = life.crosses || self.own_node(u).is_some();
                }
            }
        }
        let evicts = if !self.is_free(u.caller, slot, t, |s| !s.is_held(u.at)) {
            self.prices.evict
        } else {
            if u.crowd as usize >= self.registers.kept.len() { self.prices.crowded } else { 0 }
        };
        let asked = t.asked(u.caller);
        asked.is_foreign = true;
        asked.slot.visit(u.at);
        copies as i64 * self.prices.copy + evicts
    }
    fn saves(&self, f: u32, state: State) -> i64 {
        if self.sig(f).conv == Conv::Chain {
            return 0;
        }
        let crowd = self.scans[f as usize].map_or(0, |s| s.crowd as u32);
        let n = crowd.saturating_sub(state.free.count_ones()).max(state.foreign.count_ones()).min(self.registers.kept.len() as u32);
        n as i64 * self.prices.save * self.entered[f as usize] as i64
    }

    fn weigh(&self, root: u32, slot: u8, t: &mut Trial) -> Option<i64> {
        t.begin(self.states.len());
        let mut sum = 0i64;
        let r = self.registers.kept[slot as usize];
        for i in 0..self.members(root).len() {
            let node = self.members(root)[i];
            let f = self.owner[node as usize];
            let k = node - self.start[f as usize];
            let life = self.life(f, k);
            let to = life.to.max(2);
            let held = &self.held[f as usize];
            if held.slot(slot).is_some_and(|s| s.first.iter().any(|v| *v != k) || s.keeps_another(k, 0, to) || s.is_visited(0, to)) {
                return None;
            }
            let before = held.home(k);
            if before.is_some_and(|h| h != slot) {
                return None;
            }
            if life.crosses {
                sum -= self.prices.copy * self.entered[f as usize] as i64;
            } else {
                for x in 0..self.scans[f as usize].map_or(0, |s| s.sites.len()) {
                    sum += self.handed_on(f, x, k, r, root);
                }
            }
            if before.is_none() {
                t.asked(f).slot.keep(Claim { value: k, from: 0, to });
            }
            let state = self.states[f as usize];
            let after = State { free: state.free | (life.crosses as u16) << slot, foreign: state.foreign & !(before.is_some() as u16 * (1 << slot)) };
            sum += self.saves(f, after) - self.saves(f, state);
        }
        for i in 0..self.members(root).len() {
            let node = self.members(root)[i];
            for i in self.first_use[node as usize]..self.first_use[node as usize + 1] {
                let u = self.uses[i as usize];
                let own = self.own_node(&u);
                if own.is_some_and(|x| self.parent[x as usize] == root) {
                    sum -= if self.life(u.caller, own.unwrap() - self.start[u.caller as usize]).crosses { self.prices.copy * u.often as i64 } else { 0 };
                    continue;
                }
                let before = self.to_scratch(&u, self.place[node as usize], slot, t);
                sum += (self.to_kept(&u, slot, t) - before) * u.often as i64;
            }
        }
        for f in t.asked_of_others() {
            let state = self.states[f as usize];
            sum += self.saves(f, State { foreign: state.foreign | 1 << slot, ..state }) - self.saves(f, state);
        }
        Some(sum)
    }
    fn handed_on(&self, f: u32, site: usize, k: u32, r: u8, root: u32) -> i64 {
        let scan = self.scans[f as usize].expect("a function with a site was scanned");
        let s = &scan.sites[site];
        let args = scan.args(s, self.sig(s.callee).params.len());
        let old = self.place[self.node(f, k as usize) as usize];
        let mut sum = 0;
        for (j, _) in args.iter().enumerate().filter(|(_, c)| **c == Comes::Value(k)) {
            let to = self.node(s.callee, j) as usize;
            if self.parent[to] != root {
                sum += ((self.place[to] != r) as i64 - (self.place[to] != old) as i64) * self.prices.copy * s.often as i64;
            }
        }
        sum * self.entered[f as usize] as i64 / if self.entered[f as usize] == 1 { 1 } else { ONCE as i64 }
    }

    fn take(&mut self, root: u32, slot: u8, t: &Trial) {
        let r = self.registers.kept[slot as usize];
        for x in self.members(root).to_vec() {
            self.place[x as usize] = r;
            let f = self.owner[x as usize];
            let crosses = self.life(f, x - self.start[f as usize]).crosses;
            let state = &mut self.states[f as usize];
            if crosses {
                state.free |= 1 << slot;
            }
            state.foreign &= !(1 << slot);
        }
        for f in t.asked_of_others() {
            self.states[f as usize].foreign |= 1 << slot;
        }
        for a in &t.all[..t.len] {
            let held = &mut self.held[a.f as usize];
            a.slot.lasting.iter().for_each(|c| held.keep(slot, *c));
            a.slot.visits.iter().for_each(|at| held.slot_mut(slot).visit(*at));
        }
    }

    fn arrange(&mut self, functions: &[u32]) {
        let mut waits = BitSet::new(self.states.len());
        functions.iter().for_each(|f| _ = waits.insert(*f as usize));
        for _ in 0..ROUNDS {
            let mut changed = false;
            for &f in functions {
                if !waits.contains(f as usize) {
                    continue;
                }
                waits.remove(f as usize);
                if !self.arrange_one(f) {
                    continue;
                }
                changed = true;
                let nodes = self.start[f as usize]..self.start[f as usize + 1];
                nodes.flat_map(|x| self.uses(x)).for_each(|u| _ = waits.insert(u.caller as usize));
                self.scans[f as usize].iter().flat_map(|s| &s.sites).for_each(|s| _ = waits.insert(s.callee as usize));
            }
            if !changed {
                break;
            }
        }
    }
    fn arrange_one(&mut self, f: u32) -> bool {
        let nodes: Vec<u32> = (self.start[f as usize]..self.start[f as usize + 1]).filter(|x| self.loose.contains(*x as usize) && !self.is_kept(self.place[*x as usize])).collect();
        if nodes.is_empty() {
            return false;
        }
        let r = self.registers;
        let (own, spare) = if self.sig(f).conv == Conv::Chain { (&r.chained, &[][..]) } else { (&r.scratch, &r.spare[..]) };
        let taken = |x: &u8| (self.start[f as usize]..self.start[f as usize + 1]).any(|n| self.place[n as usize] == *x && !nodes.contains(&n));
        let pool: Vec<u8> = own.iter().chain(spare).copied().filter(|x| !self.is_kept(*x) && !taken(x)).collect();
        let gains: Vec<Vec<i64>> = nodes.iter().map(|n| self.wanted(f, *n, &pool)).collect();
        let at = |x: u8| pool.iter().position(|p| *p == x).expect("a register of the pool");
        let mut chosen: Vec<usize> = nodes.iter().map(|n| at(self.place[*n as usize])).collect();
        let mut changed = false;
        loop {
            let mut best = (0, 0, 0);
            for i in 0..nodes.len() {
                for to in (0..pool.len()).filter(|to| *to != chosen[i]) {
                    let mut gain = gains[i][to] - gains[i][chosen[i]];
                    if let Some(j) = chosen.iter().position(|c| *c == to) {
                        gain += gains[j][chosen[i]] - gains[j][to];
                    }
                    if gain > best.0 {
                        best = (gain, i, to);
                    }
                }
            }
            let (gain, i, to) = best;
            if gain == 0 {
                break;
            }
            if let Some(j) = chosen.iter().position(|c| *c == to) {
                chosen[j] = chosen[i];
            }
            chosen[i] = to;
            changed = true;
        }
        nodes.iter().zip(&chosen).for_each(|(n, c)| self.place[*n as usize] = pool[*c]);
        changed
    }
    fn wanted(&self, f: u32, node: u32, pool: &[u8]) -> Vec<i64> {
        let mut gains: Vec<i64> = pool.iter().map(|r| if *r >= self.registers.long { -1 } else { 0 }).collect();
        let mut want = |r: u8, w: i64| {
            if let Some(i) = pool.iter().position(|p| *p == r) {
                gains[i] += w * self.prices.copy;
            }
        };
        for u in self.uses(node) {
            match u.comes {
                Comes::Result(k) => {
                    if let Some(r) = self.registers.results.get(k as usize) {
                        want(*r, u.often as i64);
                    }
                }
                Comes::Value(v) if !self.life(u.caller, v).crosses => {
                    if let Some(own) = self.own_node(u).filter(|x| *x != node) {
                        want(self.place[own as usize], u.often as i64);
                    }
                }
                _ => {}
            }
        }
        let k = node - self.start[f as usize];
        if !self.life(f, k).crosses {
            for (s, often, args) in self.sites(f) {
                for (j, _) in args.iter().enumerate().filter(|(_, c)| **c == Comes::Value(k)) {
                    let to = self.node(s.callee, j);
                    if to != node {
                        want(self.place[to as usize], often as i64);
                    }
                }
            }
            let ends = self.scans[f as usize].iter().flat_map(|s| &s.returned).filter(|r| r.0 == k);
            ends.for_each(|r| self.registers.results.get(r.1 as usize).into_iter().for_each(|to| want(*to, self.entered[f as usize] as i64)));
        }
        gains
    }

    fn answer(&self, functions: &[u32]) -> Vec<(u32, Vec<u8>)> {
        let given = |f: &u32| {
            let own = &self.place[self.start[*f as usize] as usize..self.start[*f as usize + 1] as usize];
            let changed = own != &self.by_order[self.start[*f as usize] as usize..self.start[*f as usize + 1] as usize];
            changed.then(|| (*f, own.to_vec()))
        };
        functions.iter().filter_map(given).collect()
    }
}
