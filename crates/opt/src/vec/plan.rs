use super::{cost, cuts};
use crate::fold;
use crate::loops::alias::*;
use crate::loops::checks::*;
use crate::loops::poly::*;
use crate::loops::scev::*;
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::LoopId;
use dream_ir::*;

pub const TRIP_CLAMP: u64 = 1 << 31;
pub const WIDE_BITS: u32 = 32;
const EXTENT_CLAMP: u64 = 1 << 40;
const MAX_STRIDE: u64 = 1 << 20;
const MAX_LIMITS: usize = 16;
const NEAR: i64 = 1 << 20;
const MOST_LANES: i64 = 256;
const STORE_WINDOW: u32 = 16;
pub const WIDEST: i64 = 64;
const MOST_PAIRS: usize = 40;

pub fn chosen(f: &Function, v: Value, a: Value) -> Option<(Value, bool, Value)> {
    match f.def_inst(a) {
        Some(Inst::Select(c, x, y)) if (x == v) != (y == v) => Some((c, y == v, if y == v { x } else { y })),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum CountSrc {
    Cond(Value, bool),
    Edge(Block, u32),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Bits {
    pub place: Place,
    pub down: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Place {
    At(Value),
    Times(Value),
    Below,
    Above,
}
impl Bits {
    pub fn shifts(self) -> bool {
        matches!(self.place, Place::Below | Place::Above)
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Overflow {
    Impossible,
    Bounded,
    Magnitude,
    AbsSum,
}

#[derive(Clone, Debug)]
pub struct Red {
    pub param: Value,
    pub index: usize,
    pub next: Value,
    pub start: Value,
    pub op: RedOp,
    pub signed: bool,
    pub count: Option<CountSrc>,
    pub bits: Option<Bits>,
    pub overflow: Overflow,
    pub chain: Vec<Value>,
    pub terms: Vec<(Value, bool)>,
    pub late: bool,
}

impl Red {
    pub fn adds_in_every_turn(&self) -> bool {
        self.chain.len() == self.terms.len() + 1
    }
}

#[derive(Clone, Debug)]
pub struct Scan {
    pub param: Value,
    pub op: RedOp,
    pub steps: Vec<Step>,
}

#[derive(Clone, Copy)]
enum Link {
    Step(Value, RedOp, Value, bool),
    Gated(Value, Value, Gate),
}

#[derive(Clone, Copy, Debug)]
pub enum Gate {
    Cond(Value, bool),
    Edge(Block, u32, Value),
}

#[derive(Clone, Copy, Debug)]
pub struct Step {
    pub term: Value,
    pub neg: bool,
    pub gate: Option<Gate>,
}

#[derive(Clone, Debug)]
pub struct Sum {
    pub param: Value,
    pub index: usize,
    pub next: Value,
    pub start: Value,
    pub op: BinOp,
    pub steps: Vec<Step>,
    pub chain: Vec<Value>,
}

#[derive(Clone, Copy, Debug)]
pub enum Header {
    Iv(Poly),
    Red(usize),
    Sum(usize),
    Rec(Value),
    Doubled,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Shape {
    Uniform,
    Consecutive,
    Reverse,
    Strided { factor: u32, member: u32, group: u32 },
    Table,
    Gather,
}

#[derive(Clone, Copy, Debug)]
pub struct MemOp {
    pub inst: InstId,
    pub block: Block,
    pub ptr: Value,
    pub off: i32,
    pub mem: Mem,
    pub ty: Type,
    pub store: Option<Value>,
    pub shape: Shape,
    pub base: Poly,
    pub stride: i64,
    pub loc: Loc,
    pub order: u32,
    pub masked: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Near {
    pub first: InstId,
    pub member: u32,
    pub count: u32,
}
impl Near {
    pub fn fits(&self, size: u32, lanes: u32) -> bool {
        lanes >= self.count && lanes * size >= 16
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Span32 {
    pub base: Poly,
    pub lo: i64,
    pub hi: i64,
    pub stride: i64,
}

#[derive(Clone, Copy, Debug)]
pub struct Conflict {
    pub spans: (Span32, Span32),
    pub may_be_the_same: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Bail {
    pub block: Block,
    pub cond: Value,
    pub when: bool,
    pub bound: Option<Bound>,
}

#[derive(Clone, Copy, Debug)]
pub struct Bound {
    pub index: Value,
    pub cc: Cc,
    pub limit: Value,
}

pub struct Plan {
    pub l: LoopId,
    pub shape: LoopShape,
    pub blocks: Vec<Block>,
    pub trip: Trip,
    pub latch_exit: Option<Block>,
    pub vf: u32,
    pub vector: u32,
    pub in_steps: bool,
    pub converts: bool,
    pub grouped: bool,
    pub in_pairs: bool,
    pub headers: Vec<Header>,
    pub reds: Vec<Red>,
    pub scans: FxHashMap<Value, Scan>,
    pub stay_small: FxHashSet<Value>,
    pub sums: Vec<Sum>,
    pub mem: FxHashMap<InstId, MemOp>,
    pub stores: Vec<InstId>,
    pub limits: Vec<Trip>,
    pub clamp: Option<u64>,
    pub start_checks: Vec<(Value, bool)>,
    pub conflicts: Vec<Conflict>,
    pub told_apart: FxHashMap<InstId, Vec<(u32, u32)>>,
    pub bails: Vec<Bail>,
    pub leaves_to: Option<Target>,
    pub flagged: Vec<InstId>,
    pub deferred: bool,
    pub ahead: bool,
    pub leave_one: bool,
    pub gap: bool,
    pub ends_sharp: FxHashMap<u32, u32>,
    pub repeatable: bool,
    pub masks: bool,
    pub loads_some: bool,
    pub halves_are_free: bool,
    pub masked: Option<u64>,
    pub steps: FxHashMap<Value, i64>,
    pub minmax: FxHashMap<Value, (BinOp, Value, Value)>,
    pub same_mask: FxHashMap<Block, Block>,
    pub need: FxHashSet<Value>,
    pub polys: FxHashMap<Value, (Poly, Poly)>,
    pub live_out: Vec<(usize, LiveOut)>,
    pub resumed: Option<(usize, Cc, Value)>,
    pub cycles: f64,
    pub slim: FxHashMap<Value, super::slim::Slim>,
    pub of_i32: FxHashMap<Value, bool>,
    pub products: FxHashMap<Value, super::slim::Product>,
    pub let_in: FxHashMap<Value, Value>,
    pub dividends: FxHashMap<Value, u64>,
    pub single: FxHashSet<Value>,
    pub walks: FxHashMap<Value, (Poly, Poly)>,
    pub counted: FxHashSet<Value>,
    pub late: FxHashSet<InstId>,
    pub mirrored: bool,
    pub cuts: FxHashMap<Value, super::cuts::Cut>,
    pub tables: FxHashMap<InstId, super::cuts::Table>,
    pub halves: FxHashSet<Value>,
    pub small: FxHashMap<Value, bool>,
    pub kept: FxHashMap<InstId, Value>,
    pub shifted: FxHashMap<InstId, InstId>,
    pub held: FxHashMap<Value, u32>,
    pub near: FxHashMap<InstId, Near>,
}

impl Plan {
    pub fn left_of(&self, turns: u64) -> u64 {
        let one = self.leave_one as u64;
        turns.saturating_sub(one) % self.vf as u64 + one
    }
    pub fn disappears_at(&self, vf: u32) -> bool {
        self.trip.known == Some(vf as u64)
            && !(self.leave_one || self.gap)
            && (self.bails.is_empty() && self.conflicts.is_empty() && self.start_checks.is_empty() && self.flagged.is_empty())
    }
    pub fn covers_whole_trips(&self) -> bool {
        let steady = |h: &Header| matches!(h, Header::Iv(s) if s.as_const().is_some());
        self.repeatable
            && !(self.leave_one || self.gap || self.deferred)
            && (self.bails.is_empty() && self.conflicts.is_empty() && self.start_checks.is_empty() && self.flagged.is_empty())
            && (self.limits.is_empty() && self.reds.is_empty() && self.live_out.is_empty() && self.clamp.is_none())
            && self.latch_exit.is_some()
            && self.walks.is_empty()
            && self.headers.iter().all(steady)
    }
    fn runs_down(&self) -> bool {
        self.mem.values().any(|m| m.shape == Shape::Reverse)
            && self.mem.values().all(|m| m.shape == Shape::Reverse || m.shape == Shape::Uniform && m.store.is_none() || m.shape == Shape::Table)
            && !self.headers.iter().any(|h| matches!(h, Header::Rec(_) | Header::Sum(_)))
            && !self.live_out.iter().any(|x| matches!(x.1, LiveOut::Last(_)))
            && self.single.is_empty()
    }
    fn only_loads_by_lanes(&self) -> bool {
        let by_lanes = |m: &MemOp| match m.shape {
            Shape::Consecutive | Shape::Reverse | Shape::Strided { .. } => m.ty.bytes() >= 4,
            Shape::Uniform | Shape::Table => true,
            Shape::Gather => false,
        };
        self.loads_some && self.stores.is_empty() && self.mem.values().all(by_lanes)
    }
    pub fn may_be_masked(&self) -> bool {
        (self.masks || self.only_loads_by_lanes())
            && !(self.leave_one || self.gap)
            && !self.reds.iter().any(|r| r.bits.is_some_and(|b| !matches!(b.place, Place::At(_))))
            && !self.headers.iter().any(|h| matches!(h, Header::Doubled))
            && (self.bails.is_empty() && self.conflicts.is_empty() && self.start_checks.is_empty() && self.flagged.is_empty())
            && (self.limits.is_empty() && self.latch_exit.is_some())
            && !self.live_out.iter().any(|x| matches!(x.1, LiveOut::Last(_)))
            && !self.mem.values().any(|m| m.shape == Shape::Gather)
    }
    pub fn held_for(&self, f: &Function, m: &MemOp) -> Option<u32> {
        match f.def_inst(m.ptr) {
            Some(Inst::Addr { index, .. }) if m.shape == Shape::Gather && !m.masked => self.held.get(&index).copied(),
            _ => None,
        }
    }
    pub fn loaded_in_pairs(&self, m: &MemOp) -> bool {
        self.in_pairs && m.ty == Type::I32 && m.shape == Shape::Consecutive
    }
    pub fn converts_directly(&self) -> bool {
        self.converts
    }
    fn members_used(&self, group: u32) -> u32 {
        let member = |m: &MemOp| match m.shape {
            Shape::Strided { group: g, member, .. } if g == group && m.store.is_none() => Some(member),
            _ => None,
        };
        self.mem.values().filter_map(member).collect::<FxHashSet<u32>>().len() as u32
    }
    pub fn whole_group(&self, group: u32, factor: u32) -> bool {
        group != u32::MAX && self.members_used(group) == factor
    }
    pub fn woven(&self, group: u32, factor: u32) -> bool {
        group != u32::MAX && self.weaves(factor) && (factor % 2 == 1 || self.members_used(group) * 2 > factor)
    }
    pub fn reads_whole_records(&self, factor: u32, group: u32, size: u32, vf: u32) -> bool {
        self.grouped && self.narrows(factor, size, vf) && self.ends_sharp.get(&group).is_none_or(|n| *n == 0)
    }
    pub fn narrows(&self, factor: u32, size: u32, vf: u32) -> bool {
        self.grouped && matches!(factor, 2 | 4) && factor * size <= 8 && vf * factor * size <= super::cost::MOST_GROUPED
    }
    pub fn weaves(&self, factor: u32) -> bool {
        factor % 2 == 0 || !self.in_steps
    }
}

#[derive(Clone, Copy, Debug)]
pub enum LiveOut {
    Invariant(Value),
    Reduced(usize),
    Summed(usize),
    Affine(Poly, i64, Type),
    Last(Value),
}

pub struct Planner<'a, 'b> {
    pub s: &'b mut Scev<'a>,
    pub alias: &'b Alias<'a>,
    pub l: LoopId,
    pub users: FxHashMap<Value, Vec<User>>,
    pub max_vf: u32,
    pub most_left: Option<u64>,
    pub cpu: &'b dream_cpu::Cpu,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum User {
    Inst(InstId),
    Cond(Block),
    Arg(Block, Block, u32),
}

macro_rules! no {
    ($($t:tt)*) => {{
        if super::tells() { eprintln!("not vectorized: {}", format!($($t)*)); }
        return None;
    }};
}

impl<'a> Planner<'a, '_> {
    fn f(&self) -> &'a Function {
        self.s.f
    }
    pub(super) fn inside(&self, v: Value) -> bool {
        self.s.n.defined_in(self.l, v)
    }
    fn collect_users(&mut self, blocks: &[Block]) {
        let f = self.f();
        for &b in blocks {
            for &i in &f.blocks[b].insts {
                f.operands(&f.insts[i].op, |v| {
                    if self.s.n.defined_in(self.l, v) {
                        let u = self.users.entry(v).or_default();
                        if u.last() != Some(&User::Inst(i)) {
                            u.push(User::Inst(i));
                        }
                    }
                });
            }
            if let Term::Br { cond, .. } = f.blocks[b].term {
                self.users.entry(cond).or_default().push(User::Cond(b));
            }
            f.successors(b, |t| {
                for (k, v) in f.vals[t.args].iter().enumerate() {
                    if self.s.n.defined_in(self.l, *v) {
                        self.users.entry(*v).or_default().push(User::Arg(b, t.block, k as u32));
                    }
                }
            });
        }
    }

    pub fn plan(&mut self) -> Option<Plan> {
        let f = self.f();
        let shape = self.s.n.shape[self.l].clone()?;
        let blocks = self.s.n.loops.loops[self.l].blocks.clone();
        if !shape.innermost || blocks.len() > 32 {
            return None;
        }
        if self.s.n.is_larger(f, self.l, 400) {
            no!("too large");
        }
        for &b in &blocks {
            if !matches!(f.blocks[b].term, Term::Jump(_) | Term::Br { .. }) {
                no!("control flow in {b}");
            }
            if let Term::Br { then, els, .. } = f.blocks[b].term
                && then.block == els.block
            {
                no!("degenerate branch in {b}");
            }
        }
        self.collect_users(&blocks);
        let mut counted: Option<(Block, Trip)> = None;
        for &(b, _) in &shape.exits {
            if let Some(t) = self.s.exit_trip(self.l, b)
                && counted.as_ref().is_none_or(|c| c.0 != shape.latch)
            {
                counted = Some((b, t));
            }
        }
        let Some((counted, trip)) = counted else { no!("uncountable loop at {}", shape.header) };
        if trip.known.is_some_and(|k| k < 4) {
            no!("trip count {:?}", trip.known);
        }
        let latch_exit = (counted == shape.latch).then(|| shape.exits.iter().find(|x| x.0 == counted).unwrap().1);
        let mut p = Plan {
            l: self.l,
            shape: shape.clone(),
            blocks: blocks.clone(),
            trip,
            latch_exit,
            vf: 0,
            vector: self.cpu.vector_width().bytes(),
            in_steps: self.cpu.arch == dream_cpu::Arch::A64,
            converts: cost::converts_long(self.cpu),
            grouped: cost::groups_registers(self.cpu),
            in_pairs: self.cpu.arch == dream_cpu::Arch::X64,
            headers: vec![],
            reds: vec![],
            scans: FxHashMap::default(),
            stay_small: FxHashSet::default(),
            sums: vec![],
            mem: FxHashMap::default(),
            stores: vec![],
            limits: vec![],
            clamp: None,
            start_checks: vec![],
            conflicts: vec![],
            told_apart: FxHashMap::default(),
            repeatable: true,
            masks: cost::has_masks(self.cpu),
            loads_some: cost::loads_some_lanes(self.cpu),
            halves_are_free: cost::halves_are_free(self.cpu),
            masked: None,
            bails: vec![],
            leaves_to: None,
            flagged: vec![],
            deferred: false,
            ahead: false,
            leave_one: latch_exit.is_none(),
            gap: false,
            ends_sharp: FxHashMap::default(),
            steps: FxHashMap::default(),
            minmax: FxHashMap::default(),
            same_mask: FxHashMap::default(),
            need: FxHashSet::default(),
            polys: FxHashMap::default(),
            live_out: vec![],
            resumed: None,
            cycles: 0.0,
            slim: FxHashMap::default(),
            of_i32: FxHashMap::default(),
            products: FxHashMap::default(),
            let_in: FxHashMap::default(),
            dividends: FxHashMap::default(),
            single: FxHashSet::default(),
            walks: FxHashMap::default(),
            counted: FxHashSet::default(),
            late: FxHashSet::default(),
            mirrored: false,
            cuts: FxHashMap::default(),
            tables: FxHashMap::default(),
            halves: FxHashSet::default(),
            small: FxHashMap::default(),
            kept: FxHashMap::default(),
            shifted: FxHashMap::default(),
            held: FxHashMap::default(),
            near: FxHashMap::default(),
        };
        for &(b, e) in &shape.exits {
            if b == counted {
                continue;
            }
            let Term::Br { cond, then, .. } = f.blocks[b].term else { no!("exit without a branch") };
            p.bails.push(self.bail(b, cond, then.block == e));
        }
        self.control(&mut p);
        self.find_minmax(&mut p);
        self.headers(&mut p)?;
        self.memory(&mut p)?;
        self.traps(&mut p)?;
        self.live_outs(&mut p);
        self.demand(&mut p)?;
        self.recurrences(&p)?;
        let max_vf = self.dependences(&mut p)?;
        self.one_place_behind(&mut p);
        self.side_by_side(&mut p);
        p.ahead = !p.bails.is_empty() || !p.flagged.is_empty() || p.reds.iter().any(|r| matches!(r.overflow, Overflow::Magnitude | Overflow::AbsSum));
        if p.ahead {
            let loads: Vec<MemOp> = p.mem.values().filter(|m| m.store.is_none()).copied().collect();
            let guarded: Vec<MemOp> = loads.into_iter().filter(|m| !(m.shape == Shape::Uniform && self.starts_with(&p, m)) && !self.speculable(&p, m)).collect();
            self.behind_bails(&mut p, &guarded)?;
        }
        super::slim::find(self, &mut p);
        super::slim::products(self, &mut p);
        super::divide::dividends(self, &mut p);
        p.mirrored = p.runs_down();
        p.resumed = self.s.resumption(self.l);
        p.leaves_to = self.leaves_to(&p, counted);
        p.masked = self.most_left.filter(|_| p.may_be_masked());
        (p.cycles, p.vf, p.vector) = cost::choose(self, &p, max_vf.min(self.max_vf))?;
        Some(p)
    }

    fn leaves_to(&self, p: &Plan, counted: Block) -> Option<Target> {
        let f = self.f();
        if p.bails.len() + 1 != p.shape.exits.len() || !(p.stores.is_empty() && p.reds.is_empty() && p.flagged.is_empty()) {
            return None;
        }
        let mut to: Option<Target> = None;
        for &(b, e) in p.shape.exits.iter().filter(|x| x.0 != counted) {
            let mut here = None;
            f.successors(b, |t| if t.block == e { here = Some(t) });
            let here = here?;
            let args = &f.vals[here.args];
            if args.iter().any(|v| self.inside(*v)) || to.is_some_and(|t| t.block != e || f.vals[t.args] != *args) {
                return None;
            }
            to = Some(here);
        }
        to
    }

    fn bail(&self, block: Block, cond: Value, when: bool) -> Bail {
        Bail { block, cond, when, bound: self.bound(cond, when) }
    }

    fn bound(&self, cond: Value, when: bool) -> Option<Bound> {
        let f = self.f();
        let Some(Inst::Cmp(cc, a, b)) = f.def_inst(cond) else { return None };
        let cc = if when { cc } else { cc.negate() };
        let (cc, a, limit) = if self.inside(a) { (cc, a, b) } else { (cc.swap(), b, a) };
        let Some(Inst::Cast(CastOp::Zext, _, index)) = f.def_inst(a) else { return None };
        (matches!(cc, Cc::Uge | Cc::Ugt) && self.inside(a) && !self.inside(limit) && f.ty(index) != Type::B1).then_some(Bound { index, cc, limit })
    }

    fn behind_bails(&self, p: &mut Plan, guarded: &[MemOp]) -> Option<()> {
        let f = self.f();
        let Some(first) = guarded.first() else { return Some(()) };
        let first = f.insts[first.inst].first;
        if p.deferred || p.reds.iter().any(|r| !matches!(r.overflow, Overflow::Impossible | Overflow::Bounded)) || !guarded.iter().all(|m| self.unconditional(p, m.block)) {
            no!("load {first} may not be speculated past an early exit");
        }
        for m in p.mem.values().filter(|m| m.store.is_none()) {
            if let Shape::Strided { factor, member, group } = m.shape {
                let unused = p.ends_sharp.entry(group).or_insert(factor);
                *unused = (*unused).min(factor - 1 - member);
            }
        }
        let mut after: FxHashSet<Value> = guarded.iter().map(|m| f.insts[m.inst].first).collect();
        let mut known = 0;
        while known != after.len() {
            known = after.len();
            for &b in &p.blocks {
                for &i in &f.blocks[b].insts {
                    let mut needs = false;
                    f.operands(&f.insts[i].op, |x| needs |= after.contains(&x));
                    if needs {
                        after.extend(f.insts[i].results());
                    }
                }
                if b == p.shape.header {
                    continue;
                }
                for (k, x) in f.blocks[b].params.iter().enumerate() {
                    if self.s.n.cfg.preds[b].iter().any(|q| after.contains(&edge_args(f, *q, b)[k])) {
                        after.insert(*x);
                    }
                }
            }
        }
        let branches = p.blocks.iter().any(|b| matches!(f.blocks[*b].term, Term::Br { cond, .. } if after.contains(&cond))) || p.bails.iter().any(|b| after.contains(&b.cond));
        for r in &mut p.reds {
            r.late = after.contains(&r.next);
        }
        let carried = edge_args(f, p.shape.latch, p.shape.header).iter().zip(&p.headers).any(|(x, h)| after.contains(x) && !matches!(h, Header::Red(_)));
        let fails = p.flagged.iter().any(|i| f.insts[*i].results().any(|x| after.contains(&x)));
        let left = p.live_out.iter().any(|x| matches!(x.1, LiveOut::Last(v) if after.contains(&v)));
        let decides = p.bails.iter().any(|b| after.contains(&b.cond));
        if branches || decides || carried || fails || left {
            no!("load {first} is needed before an early exit is decided");
        }
        p.late = p.stores.iter().copied().filter(|i| after.contains(&p.mem[i].store.unwrap())).collect();
        Some(())
    }

    fn control(&mut self, p: &mut Plan) {
        let f = self.f();
        for &b in &p.blocks {
            if b == p.shape.header {
                continue;
            }
            let d = self.s.n.cfg.idom[b];
            let mut seen: Vec<Block> = vec![b];
            let mut work = vec![d];
            let mut joins = true;
            while let Some(x) = work.pop() {
                if x == p.shape.latch {
                    joins = false;
                    break;
                }
                f.successors(x, |t| {
                    if self.s.n.loops.contains(self.l, t.block) && t.block != p.shape.header && !seen.contains(&t.block) {
                        seen.push(t.block);
                        work.push(t.block);
                    }
                });
            }
            if joins {
                p.same_mask.insert(b, d);
            }
        }
    }
    fn mask_conds(&self, p: &Plan, b: Block, out: &mut Vec<Value>) {
        let mut seen: Vec<Block> = vec![];
        let mut work = vec![b];
        while let Some(b) = work.pop() {
            if b == p.shape.header || seen.contains(&b) {
                continue;
            }
            seen.push(b);
            match p.same_mask.get(&b) {
                Some(d) => work.push(*d),
                None => {
                    for &q in &self.s.n.cfg.preds[b] {
                        work.push(q);
                        self.edge_cond(q, out);
                    }
                }
            }
        }
    }
    fn edge_cond(&self, q: Block, out: &mut Vec<Value>) {
        if let Term::Br { cond, then, els, .. } = self.f().blocks[q].term
            && self.s.n.loops.contains(self.l, then.block)
            && self.s.n.loops.contains(self.l, els.block)
        {
            out.push(cond);
        }
    }

    fn find_minmax(&mut self, p: &mut Plan) {
        let f = self.f();
        for &b in &p.blocks {
            for &i in &f.blocks[b].insts {
                if let Inst::Select(c, x, y) = f.insts[i].op
                    && let Some(op) = minmax_of(f, c, x, y)
                {
                    p.minmax.insert(f.insts[i].first, (op, x, y));
                }
            }
            let preds = &self.s.n.cfg.preds[b];
            if b == p.shape.header || preds.len() != 2 || preds[0] == preds[1] {
                continue;
            }
            let d = self.s.n.cfg.idom[b];
            let Term::Br { cond, then, els, .. } = f.blocks[d].term else { continue };
            let side = |q: Block| if q == d { if then.block == b { Some(true) } else { Some(false) } } else if self.s.n.cfg.preds[q] == [d] { Some(then.block == q) } else { None };
            let (Some(s0), Some(s1)) = (side(preds[0]), side(preds[1])) else { continue };
            if s0 == s1 || then.block == els.block {
                continue;
            }
            for k in 0..f.blocks[b].params.len() {
                let (a0, a1) = (edge_args(f, preds[0], b)[k], edge_args(f, preds[1], b)[k]);
                let (x, y) = if s0 { (a0, a1) } else { (a1, a0) };
                if let Some(op) = minmax_of(f, cond, x, y) {
                    p.minmax.insert(f.blocks[b].params[k], (op, x, y));
                }
            }
        }
    }

    fn headers(&mut self, p: &mut Plan) -> Option<()> {
        let f = self.f();
        let h = p.shape.header;
        for k in 0..f.blocks[h].params.len() {
            let v = f.blocks[h].params[k];
            let start = edge_args(f, p.shape.pre, h)[k];
            let next = edge_args(f, p.shape.latch, h)[k];
            let ty = f.ty(v);
            if ty.is_vector() || ty == Type::B1 {
                no!("header parameter {v} of type {ty}");
            }
            let poly = self.s.poly(v);
            if !ty.is_float()
                && let Some((rest, step)) = poly.split_iter(self.l)
                && self.s.n.invariant(self.l, &rest)
                && poly != Poly::atom(FacKind::Val(v))
            {
                p.headers.push(Header::Iv(step));
                continue;
            }
            if let Some(r) = self.pushed_bits(v, next, start, k).or_else(|| self.reduction(p, v, next, start, k)) {
                p.headers.push(Header::Red(p.reds.len()));
                p.reds.push(r);
                continue;
            }
            if let Some(s) = self.in_order(p, v, next, start, k) {
                p.headers.push(Header::Sum(p.sums.len()));
                p.sums.push(s);
                continue;
            }
            if !self.inside(next) || next == v {
                no!("header parameter {v}");
            }
            if ty.is_int() && self.is_doubled(v, next) {
                p.headers.push(Header::Doubled);
                continue;
            }
            if let Some((s, met)) = self.scan(p, v, next) {
                self.scan_overflow(p, &s, start, &met);
                p.scans.insert(next, s);
            }
            p.headers.push(Header::Rec(next));
        }
        for k in 0..p.reds.len() {
            if let Some(Bits { place: Place::At(at), .. }) = p.reds[k].bits
                && !self.replicable(p, at)
            {
                (p.reds[k].bits, p.reds[k].count) = (None, None);
            }
        }
        Some(())
    }

    fn scan(&self, p: &Plan, v: Value, next: Value) -> Option<(Scan, Vec<Value>)> {
        let f = self.f();
        if !f.ty(v).is_int() {
            return None;
        }
        let mut links: FxHashMap<Value, Link> = FxHashMap::default();
        let before = |links: &FxHashMap<Value, Link>, x: Value| match links.get(&x) {
            Some(Link::Step(b, ..) | Link::Gated(_, b, _)) => Some(*b),
            None => None,
        };
        let comes_from = |links: &FxHashMap<Value, Link>, mut x: Value, first: Value| {
            while x != first {
                let Some(b) = before(links, x) else { return false };
                x = b;
            }
            true
        };
        for &b in &p.blocks {
            if b != p.shape.header {
                for (k, &q) in f.blocks[b].params.iter().enumerate() {
                    let args: Vec<Value> = self.s.n.cfg.preds[b].iter().map(|x| edge_args(f, *x, b)[k]).collect();
                    let Some(&first) = args.iter().find(|x| args.iter().all(|y| comes_from(&links, *y, **x))) else { continue };
                    let Some(&last) = args.iter().find(|x| **x != first) else { continue };
                    if (first == v || links.contains_key(&first)) && args.iter().all(|x| *x == first || *x == last) && chosen(f, first, last).is_none() {
                        links.insert(q, Link::Gated(last, first, Gate::Edge(b, k as u32, first)));
                    }
                }
            }
            for x in f.blocks[b].insts.iter().map(|i| f.insts[*i].first).filter(|x| x.is_some()) {
                let follows = |x: Value| x == v || links.contains_key(&x);
                let (o, a, t) = match (p.minmax.get(&x), f.def_inst(x)) {
                    (Some(m), _) => *m,
                    (None, Some(Inst::Bin(o, a, t))) => (o, a, t),
                    (None, Some(Inst::Ck(o, a, t))) => (o.wrapping(), a, t),
                    (None, Some(Inst::Select(c, a, t))) if a != t && self.inside(c) && follows(a) && follows(t) => {
                        if comes_from(&links, a, t) {
                            links.insert(x, Link::Gated(a, t, Gate::Cond(c, true)));
                        } else if comes_from(&links, t, a) {
                            links.insert(x, Link::Gated(t, a, Gate::Cond(c, false)));
                        }
                        continue;
                    }
                    _ => continue,
                };
                let (o, neg) = if o == BinOp::Sub { (BinOp::Add, true) } else { (o, false) };
                let link = match (follows(a), follows(t), red_of(o)) {
                    (true, false, Some(o)) => Link::Step(a, o, t, neg),
                    (false, true, Some(o)) if !neg => Link::Step(t, o, a, false),
                    _ => continue,
                };
                links.insert(x, link);
            }
        }
        let mut op = None;
        let (mut steps, mut met) = (vec![], vec![]);
        let mut at = next;
        while at != v {
            let (mut x, to, gate) = match *links.get(&at)? {
                Link::Step(b, ..) => (at, b, None),
                Link::Gated(last, first, gate) => (last, first, Some(gate)),
            };
            while x != to {
                let &Link::Step(b, o, term, neg) = links.get(&x)? else { return None };
                if *op.get_or_insert(o) != o {
                    return None;
                }
                steps.push(Step { term, neg, gate });
                met.push(x);
                x = b;
            }
            at = to;
        }
        Some((Scan { param: v, op: op?, steps }, met))
    }

    fn scan_overflow(&mut self, p: &mut Plan, scan: &Scan, start: Value, met: &[Value]) {
        let f = self.f();
        let mut checked = met.iter().filter_map(|x| if let Some(Inst::Ck(c, ..)) = f.def_inst(*x) { Some(signed_ck(c)) } else { None });
        let Some(signed) = checked.next() else { return };
        if scan.op != RedOp::Add || checked.any(|x| x != signed) || !signed && scan.steps.iter().any(|t| t.neg) {
            return;
        }
        let mut most = 0i128;
        for t in &scan.steps {
            let x = self.s.range(t.term, signed);
            most += x.0.abs().max(x.1.abs());
        }
        if self.stays_small(p, start, f.ty(scan.param), signed, most) {
            p.stay_small.extend(met);
        }
    }

    fn stays_small(&mut self, p: &mut Plan, start: Value, ty: Type, signed: bool, most: i128) -> bool {
        let quarter = 1i128 << (ty.scalar_bits() - signed as u32 - 1);
        if most << 20 > quarter {
            return false;
        }
        let known = self.s.range(start, signed);
        let cap = (quarter / most.max(1)).min(TRIP_CLAMP as i128) as u64;
        p.clamp = Some(p.clamp.unwrap_or(u64::MAX).min(cap));
        if known.0 < -quarter || known.1 >= quarter {
            p.start_checks.push((start, signed));
        }
        true
    }

    fn is_doubled(&self, v: Value, next: Value) -> bool {
        matches!(self.f().def_inst(next), Some(Inst::Bin(BinOp::Shl, x, k)) if x == v && self.f().as_iconst(k) == Some(1))
    }

    fn pushed_bits(&self, v: Value, next: Value, start: Value, index: usize) -> Option<Red> {
        let f = self.f();
        let ty = f.ty(v);
        if !ty.is_int() || ty.scalar_bits() < 8 {
            return None;
        }
let left = |u: &User| matches!(u, User::Arg(_, t, _) if !self.s.n.loops.contains(self.l, *t));
        let only = |x: Value, by: &[Value]| self.users.get(&x).into_iter().flatten().all(|u| left(u) || matches!(u, User::Inst(i) if by.contains(&f.insts[*i].first)));
        let shifted = |x: Value| match f.def_inst(x)? {
            Inst::Bin(o @ (BinOp::Shl | BinOp::LShr), y, k) if y == v && f.as_iconst(k) == Some(1) => Some(if o == BinOp::Shl { Place::Below } else { Place::Above }),
            _ => None,
        };
        let new_bit = |place: Place| if place == Place::Below { 1 } else { fold::sext(1 << (ty.scalar_bits() - 1), ty.scalar_bits()) };
        let set = |x: Value, place: Place| f.as_iconst(x) == Some(new_bit(place));
        let clear = |x: Value| f.as_iconst(x) == Some(0);
        let with = |x: Value, y: Value| match f.def_inst(x) {
            Some(Inst::Bin(BinOp::Or | BinOp::Add | BinOp::Xor, a, b)) if a == y => Some(b),
            Some(Inst::Bin(BinOp::Or | BinOp::Add | BinOp::Xor, a, b)) if b == y => Some(a),
            _ => None,
        };
        let flag = |x: Value, place: Place| match f.def_inst(x)? {
            Inst::Cast(CastOp::Zext, _, c) if place == Place::Below && f.ty(c) == Type::B1 => Some((c, true)),
            Inst::Bin(BinOp::Shl, y, k) if place == Place::Above && f.as_iconst(k) == Some(ty.scalar_bits() as i64 - 1) => match f.def_inst(y)? {
                Inst::Cast(CastOp::Zext, _, c) if f.ty(c) == Type::B1 => Some((c, true)),
                _ => None,
            },
            Inst::Select(c, a, b) if set(a, place) && clear(b) => Some((c, true)),
            Inst::Select(c, a, b) if clear(a) && set(b, place) => Some((c, false)),
            _ => None,
        };
        let (chain, place, (cond, when)) = match f.def_inst(next)? {
            Inst::Bin(_, a, b) => {
                let (moved, place, term) = shifted(a).map(|k| (a, k, b)).or_else(|| Some((b, shifted(b)?, a)))?;
                let term = with(next, moved).filter(|t| *t == term)?;
                (vec![v, moved, next], place, flag(term, place)?)
            }
            Inst::Select(c, a, b) => {
                let (moved, more, when) = if shifted(b).is_some() { (b, a, true) } else { (a, b, false) };
                let place = shifted(moved)?;
                with(more, moved).filter(|t| set(*t, place))?;
                (vec![v, moved, more, next], place, (c, when))
            }
            _ => return None,
        };
        let header = self.s.n.shape[self.l].as_ref().unwrap().header;
        let latch = |u: &User| left(u) || matches!(u, User::Arg(_, t, k) if *t == header && *k as usize == index);
        let alone = (0..chain.len() - 1).all(|k| only(chain[k], &chain[k + 1..])) && self.users.get(&next).into_iter().flatten().all(latch);
        if !alone || !self.inside(cond) {
            return None;
        }
        let bits = Some(Bits { place, down: place == Place::Below });
        Some(Red { param: v, index, next, start, op: RedOp::Or, signed: false, count: Some(CountSrc::Cond(cond, when)), bits, overflow: Overflow::Impossible, chain, terms: vec![], late: false })
    }

    fn reduction(&mut self, p: &mut Plan, v: Value, next: Value, start: Value, index: usize) -> Option<Red> {
        let f = self.f();
        let ty = f.ty(v);
        if !ty.is_int() || next == v {
            return None;
        }
        let mut set: FxHashSet<Value> = FxHashSet::default();
        set.insert(v);
        let mut chain = vec![v];
        let mut terms: Vec<(Value, (Value, bool))> = vec![];
        let mut kind: Option<RedOp> = None;
        let mut ck: Option<CkOp> = None;
        let mut tainted: Vec<Value> = vec![];
        let agree = |k: RedOp, kind: &mut Option<RedOp>| {
            if kind.is_none() {
                *kind = Some(k);
            }
            *kind == Some(k)
        };
        for &b in &p.blocks {
            if b != p.shape.header {
                for (k, &q) in f.blocks[b].params.iter().enumerate() {
                    let args: Vec<Value> = self.s.n.cfg.preds[b].iter().map(|x| edge_args(f, *x, b)[k]).collect();
                    let hits = args.iter().filter(|a| set.contains(a)).count();
                    if hits == 0 {
                        continue;
                    }
                    if hits != args.len() {
                        let &(op, x, y) = p.minmax.get(&q)?;
                        if set.contains(&x) && set.contains(&y) || !agree(red_of(op)?, &mut kind) {
                            return None;
                        }
                        terms.push((q, (if set.contains(&x) { y } else { x }, false)));
                    } else if p.minmax.contains_key(&q) {
                        return None;
                    }
                    set.insert(q);
                    chain.push(q);
                }
            }
            for &i in &f.blocks[b].insts {
                let op = f.insts[i].op;
                let r = f.insts[i].first;
                let mut hit = 0;
                f.operands(&op, |x| hit += set.contains(&x) as u32);
                if hit == 0 {
                    continue;
                }
                match op {
                    Inst::Bin(BinOp::Sub, a, x) if set.contains(&a) && !set.contains(&x) => {
                        if !agree(RedOp::Add, &mut kind) || ck.is_some() {
                            return None;
                        }
                        terms.push((r, (x, true)));
                    }
                    Inst::Bin(o, a, x) if hit == 1 => {
                        if !agree(red_of(o)?, &mut kind) || ck.is_some() {
                            return None;
                        }
                        terms.push((r, (if set.contains(&a) { x } else { a }, false)));
                    }
                    Inst::Ck(o, a, x) if hit == 1 && (o.wrapping() == BinOp::Add || o.wrapping() == BinOp::Sub && set.contains(&a)) => {
                        if !agree(RedOp::Add, &mut kind) || ck.is_some_and(|c| signed_ck(c) != signed_ck(o)) || ck.is_none() && !terms.is_empty() {
                            return None;
                        }
                        ck = Some(o);
                        terms.push((r, (if set.contains(&a) { x } else { a }, o.wrapping() == BinOp::Sub)));
                    }
                    Inst::Select(c, ..) if !set.contains(&c) => {
                        if hit == 1 {
                            let &(o, x, y) = p.minmax.get(&r)?;
                            if !agree(red_of(o)?, &mut kind) {
                                return None;
                            }
                            terms.push((r, (if set.contains(&x) { y } else { x }, false)));
                        } else if tainted.contains(&c) {
                            return None;
                        }
                    }
                    Inst::Cmp(..) => {
                        let ok = self.users.get(&r).is_some_and(|us| {
                            us.iter().all(|u| match u {
                                User::Inst(j) => p.minmax.contains_key(&f.insts[*j].first),
                                User::Cond(d) => {
                                    let mut fine = true;
                                    f.successors(*d, |t| {
                                        let m = if self.s.n.cfg.preds[t.block].len() == 2 { Some(t.block) } else if let Term::Jump(j) = f.blocks[t.block].term { Some(j.block) } else { None };
                                        fine &= m.is_some_and(|m| m != p.shape.header && self.s.n.cfg.idom[m] == *d && f.blocks[m].params.iter().all(|q| p.minmax.contains_key(q)));
                                        fine &= t.block == m.unwrap_or(t.block) || f.blocks[t.block].insts.is_empty();
                                    });
                                    fine
                                }
                                _ => false,
                            })
                        });
                        if !ok {
                            return None;
                        }
                        tainted.push(r);
                        continue;
                    }
                    _ => return None,
                }
                set.insert(r);
                chain.push(r);
            }
        }
        if !set.contains(&next) {
            return None;
        }
        let leads = self.leading_to(next, &chain);
        if ck.is_some() && leads.len() != chain.len() {
            return None;
        }
        let terms: Vec<(Value, bool)> = terms.into_iter().filter(|t| leads.contains(&t.0)).map(|t| t.1).collect();
        for x in &chain {
            for u in self.users.get(x).into_iter().flatten() {
                if let User::Arg(b, t, k) = u {
                    let to_header = *t == p.shape.header && (*b, *k as usize) != (p.shape.latch, index);
                    if to_header {
                        return None;
                    }
                }
            }
        }
        let op = kind?;
        let gathered = if ck.is_none() { self.gathered_bits(op, v, next, &terms, &chain) } else { None };
        let bits = gathered.map(|g| g.1);
        let count = gathered.map(|g| g.0).or_else(|| self.count_source(p, v, next, &chain));
        let mut r = Red { param: v, index, next, start, op, signed: ck.is_some_and(signed_ck), count, bits, overflow: Overflow::Impossible, chain, terms, late: false };
        if let Some(c) = ck {
            r.overflow = self.reduction_overflow(p, &r, c)?;
        }
        if r.count.is_some() && r.bits.is_none() {
            p.clamp = Some(p.clamp.unwrap_or(TRIP_CLAMP).min(TRIP_CLAMP));
            if ty.scalar_bits() < 32 {
                r.count = None;
            }
        }
        Some(r)
    }

    fn leading_to(&self, next: Value, chain: &[Value]) -> FxHashSet<Value> {
        let f = self.f();
        let mut leads: FxHashSet<Value> = [next].into_iter().collect();
        for &x in chain.iter().rev().filter(|x| **x != chain[0]) {
            if !leads.contains(&x) {
                continue;
            }
            match f.values[x].def {
                Def::Inst(i, _) => f.operands(&f.insts[i].op, |y| _ = chain.contains(&y) && leads.insert(y)),
                Def::Param(b, k) => leads.extend(self.s.n.cfg.preds[b].iter().map(|a| edge_args(f, *a, b)[k as usize]).filter(|y| chain.contains(y))),
            }
        }
        leads
    }

    fn in_order(&self, p: &Plan, v: Value, next: Value, start: Value, index: usize) -> Option<Sum> {
        let f = self.f();
        if !f.ty(v).is_float() || next == v {
            return None;
        }
        let mut after: FxHashMap<Value, usize> = FxHashMap::default();
        after.insert(v, 0);
        let mut over: FxHashSet<Value> = FxHashSet::default();
        let mut kind: Option<BinOp> = None;
        let mut steps: Vec<Step> = vec![];
        let mut chain = vec![v];
        let gated = |steps: &mut Vec<Step>, from: usize, gate: Gate| {
            let fresh = steps[from..].iter().all(|s| s.gate.is_none());
            steps[from..].iter_mut().for_each(|s| s.gate = Some(gate));
            fresh
        };
        for &b in &p.blocks {
            if b != p.shape.header {
                for (k, &q) in f.blocks[b].params.iter().enumerate() {
                    let args: Vec<Value> = self.s.n.cfg.preds[b].iter().map(|x| edge_args(f, *x, b)[k]).collect();
                    if !args.iter().any(|a| after.contains_key(a)) {
                        continue;
                    }
                    if args.iter().any(|a| over.contains(a)) {
                        return None;
                    }
                    let counts: Vec<usize> = args.iter().map(|a| after.get(a).copied()).collect::<Option<_>>()?;
                    let (least, most) = (*counts.iter().min()?, *counts.iter().max()?);
                    if least < most {
                        let before = args[counts.iter().position(|c| *c == least)?];
                        let two = args.iter().zip(&counts).all(|(a, c)| *a == before || *c == most);
                        if most != steps.len() || !two || !gated(&mut steps, least, Gate::Edge(b, k as u32, before)) {
                            return None;
                        }
                        over.extend(after.iter().filter(|x| *x.1 > least).map(|x| *x.0));
                    }
                    after.insert(q, most);
                    chain.push(q);
                }
            }
            for &i in &f.blocks[b].insts {
                let op = f.insts[i].op;
                let mut hit = 0;
                let mut is_over = false;
                f.operands(&op, |x| {
                    hit += after.contains_key(&x) as u32;
                    is_over |= over.contains(&x);
                });
                if hit == 0 {
                    continue;
                }
                if is_over {
                    return None;
                }
                let r = f.insts[i].first;
                match op {
                    Inst::Bin(o @ (BinOp::FAdd | BinOp::FSub | BinOp::FMul), a, x) if hit == 1 => {
                        let (acc, term) = if after.contains_key(&a) { (a, x) } else { (x, a) };
                        let whole = if o == BinOp::FSub { BinOp::FAdd } else { o };
                        if o == BinOp::FSub && acc != a || after[&acc] != steps.len() || *kind.get_or_insert(whole) != whole {
                            return None;
                        }
                        steps.push(Step { term, neg: o == BinOp::FSub, gate: None });
                        after.insert(r, steps.len());
                    }
                    Inst::Select(c, x, y) if hit == 2 => {
                        let (x, y) = (after.get(&x).copied()?, after.get(&y).copied()?);
                        if x == y || x.max(y) != steps.len() || !self.inside(c) || !gated(&mut steps, x.min(y), Gate::Cond(c, x > y)) {
                            return None;
                        }
                        over.extend(after.iter().filter(|a| *a.1 > x.min(y)).map(|a| *a.0));
                        after.insert(r, steps.len());
                    }
                    _ => return None,
                }
                chain.push(r);
            }
        }
        if after.get(&next) != Some(&steps.len()) || steps.is_empty() || over.contains(&next) {
            return None;
        }
        let leaks = |u: &User| matches!(u, User::Arg(b, t, k) if *t == p.shape.header && (*b, *k as usize) != (p.shape.latch, index));
        if chain.iter().any(|x| self.users.get(x).into_iter().flatten().any(leaks)) {
            return None;
        }
        Some(Sum { param: v, index, next, start, op: kind?, steps, chain })
    }

    fn reduction_overflow(&mut self, p: &mut Plan, r: &Red, c: CkOp) -> Option<Overflow> {
        let f = self.f();
        let ty = f.ty(r.param);
        let signed = signed_ck(c);
        let bits = ty.scalar_bits() - signed as u32;
        let mut most = 0i128;
        if r.count.is_some() {
            most = 1;
        } else {
            for &(t, neg) in &r.terms {
                let x = self.s.range(t, signed);
                if neg && !signed {
                    return None;
                }
                most += x.0.abs().max(x.1.abs());
            }
        }
        let known = self.s.range(r.start, signed);
        let quarter = 1i128 << (bits - 1);
        let small_start = known.0 >= -quarter && known.1 < quarter;
        if self.stays_small(p, r.start, ty, signed, most) {
            return Some(Overflow::Bounded);
        }
        if r.terms.len() > 4 {
            return None;
        }
        if ty == Type::I64 {
            p.clamp = Some(p.clamp.unwrap_or(u64::MAX).min((1 << (62 - WIDE_BITS)) / r.terms.len() as u64));
            if !small_start {
                p.start_checks.push((r.start, signed));
            }
            return Some(Overflow::Magnitude);
        }
        if ty == Type::I32 {
            p.clamp = Some(p.clamp.unwrap_or(u64::MAX).min(1 << 28));
            return Some(Overflow::AbsSum);
        }
        None
    }

    fn gathered_bits(&mut self, op: RedOp, v: Value, next: Value, terms: &[(Value, bool)], chain: &[Value]) -> Option<(CountSrc, Bits)> {
        let f = self.f();
        let &[(term, false)] = terms else { return None };
        if !matches!(op, RedOp::Or | RedOp::Add | RedOp::Xor) || !matches!(f.values[next].def, Def::Inst(..)) {
            return None;
        }
        let one = |x: Value| f.as_iconst(x) == Some(1);
        let none = |x: Value| f.as_iconst(x) == Some(0);
        let (cond, when, set) = match f.def_inst(next)? {
            Inst::Bin(..) if chain.len() == 2 => match f.def_inst(term)? {
                Inst::Bin(BinOp::Shl, ..) => (None, true, term),
                Inst::Select(c, a, b) if none(b) => (Some(c), true, a),
                Inst::Select(c, a, b) if none(a) => (Some(c), false, b),
                _ => return None,
            },
            Inst::Select(c, a, b) if chain.len() == 3 && (a == v || b == v) => (Some(c), b == v, term),
            _ => return None,
        };
        if let (Some(c), Def::Param(b, k)) = (cond, f.values[set].def) {
            let shape = self.s.n.shape[self.l].as_ref().unwrap();
            let single = |x: Value| f.as_iconst(x).is_some_and(|x| (x as u64 & fold::mask(f.ty(v).scalar_bits())).is_power_of_two());
            let doubled = b == shape.header && self.is_doubled(set, edge_args(f, shape.latch, b)[k as usize]) && single(edge_args(f, shape.pre, b)[k as usize]);
            return (doubled && self.inside(c)).then_some((CountSrc::Cond(c, when), Bits { place: Place::Times(set), down: false }));
        }
        let Inst::Bin(BinOp::Shl, bit, at) = f.def_inst(set)? else { return None };
        let cond = match (cond, f.def_inst(bit)) {
            (Some(c), _) if one(bit) => c,
            (None, Some(Inst::Cast(CastOp::Zext, _, c))) if f.ty(c) == Type::B1 => c,
            _ => return None,
        };
        let mut from = at;
        while let Some(Inst::Cast(CastOp::Zext | CastOp::Trunc, _, x)) = f.def_inst(from) {
            from = x;
        }
        let last = self.s.range(from, false).1;
        if !self.inside(cond) || last >= f.ty(v).scalar_bits() as i128 {
            return None;
        }
        let poly = self.s.poly(from);
        let (rest, step) = poly.split_iter(self.l)?;
        let step = step.as_const().filter(|s| matches!(s, 1 | -1) && self.s.n.invariant(self.l, &rest))?;
        Some((CountSrc::Cond(cond, when), Bits { place: Place::At(at), down: step < 0 }))
    }

    fn count_source(&self, p: &Plan, v: Value, next: Value, chain: &[Value]) -> Option<CountSrc> {
        let f = self.f();
        let one = |x: Value| match f.def_inst(x) {
            Some(Inst::Bin(BinOp::Add, a, b) | Inst::Ck(CkOp::UAdd | CkOp::SAdd, a, b)) => a == v && f.as_iconst(b) == Some(1) || b == v && f.as_iconst(a) == Some(1),
            _ => false,
        };
        let flag = |x: Value| match f.def_inst(x) {
            Some(Inst::Cast(CastOp::Zext, _, c)) if f.ty(c) == Type::B1 && self.inside(c) => Some(c),
            _ => None,
        };
        match f.values[next].def {
            Def::Inst(i, _) => match f.insts[i].op {
                Inst::Bin(BinOp::Add, a, b) | Inst::Ck(CkOp::UAdd | CkOp::SAdd, a, b) if chain.len() == 2 => {
                    let x = if a == v { b } else { a };
                    flag(x).map(|c| CountSrc::Cond(c, true))
                }
                Inst::Select(c, a, b) if chain.len() == 3 && self.inside(c) => {
                    if one(a) && b == v {
                        Some(CountSrc::Cond(c, true))
                    } else if one(b) && a == v {
                        Some(CountSrc::Cond(c, false))
                    } else {
                        None
                    }
                }
                _ => None,
            },
            Def::Param(b, k) if b != p.shape.header => {
                let mut met = vec![v, next];
                let mut meet = |x: Value| if !met.contains(&x) { met.push(x) };
                for q in &self.s.n.cfg.preds[b] {
                    let a = edge_args(f, *q, b)[k as usize];
                    meet(a);
                    if a != v && !one(a) {
                        let (_, _, more) = chosen(f, v, a).filter(|x| self.inside(x.0))?;
                        one(more).then(|| meet(more))?;
                    }
                }
                (met.len() == chain.len()).then_some(CountSrc::Edge(b, k))
            }
            _ => None,
        }
    }

    fn memory(&mut self, p: &mut Plan) -> Option<()> {
        let f = self.f();
        let mut order = 0;
        for &b in &p.blocks {
            for &i in &f.blocks[b].insts {
                order += 1;
                let op = f.insts[i].op;
                let (ty, ptr, off, mem, store) = match op {
                    Inst::Load(ty, ptr, off, mem) => (ty, ptr, off, mem, None),
                    Inst::Store(v, ptr, off, mem) => (f.ty(v), ptr, off, mem, Some(v)),
                    Inst::Assume(_) | Inst::Valid(..) | Inst::Nop => continue,
                    _ => match effect_of(f, &op) {
                        Effect::None if !op.has_effect() || op.may_trap() => continue,
                        _ => no!("{op:?}"),
                    },
                };
                if mem.has(Mem::VOLATILE | Mem::NONTEMPORAL) || ty.is_vector() {
                    no!("access {i}");
                }
                let a = Access { ptr, off, size: Some(ty.bytes() as u64), alias: mem.alias, apart: mem.has(Mem::APART), kind: 0, invariant: mem.has(Mem::INVARIANT), write: store.is_some() };
                let loc = self.alias.loc(self.s, &a);
                let size = ty.bytes() as i64;
                let affine = loc.addr.split_iter(self.l).filter(|(r, _)| self.s.n.invariant(self.l, r)).and_then(|(r, s)| Some((r, s.as_const()?)));
                let (shape, base, stride) = match affine {
                    Some((r, 0)) => (Shape::Uniform, r, 0),
                    Some((r, s)) if s == size => (Shape::Consecutive, r, s),
                    Some((r, s)) if s == -size => (Shape::Reverse, r, s),
                    Some((r, s)) if s > 0 && s % size == 0 && (s / size <= 4 || matches!(s / size, 5 | 7) && size <= 4 && !p.in_steps) => (Shape::Strided { factor: (s / size) as u32, member: 0, group: u32::MAX }, r, s),
                    _ if store.is_none() && self.table(&mut p.tables, i, ptr, off, ty) => (Shape::Table, loc.addr, 0),
                    Some((r, s)) => (Shape::Gather, r, s),
                    None => (Shape::Gather, loc.addr, 0),
                };
                if stride.unsigned_abs() > MAX_STRIDE {
                    no!("stride {stride}");
                }
                if !matches!(shape, Shape::Gather | Shape::Table) && !self.replicable(p, ptr) {
                    no!("address {ptr} follows control flow");
                }
                if store.is_some() {
                    if matches!(shape, Shape::Uniform | Shape::Gather) {
                        no!("store with irregular address {:?}", loc.addr);
                    }
                    p.stores.push(i);
                }
                p.mem.insert(i, MemOp { inst: i, block: b, ptr, off, mem, ty, store, shape, base, stride, loc, order, masked: false });
            }
        }
        self.conditional(p)?;
        self.group_strided(p)
    }

    fn table(&mut self, tables: &mut FxHashMap<InstId, cuts::Table>, i: InstId, ptr: Value, off: i32, ty: Type) -> bool {
        let f = self.f();
        let Some(Inst::Addr { base, index, scale: 1, disp }) = f.def_inst(ptr) else { return false };
        let Some(Inst::GlobalAddr(g, from)) = f.def_inst(base) else { return false };
        if !matches!(ty, Type::I8 | Type::B1) || index.is_none() || !self.inside(index) || self.max_vf < cuts::FEWEST_LANES {
            return false;
        }
        let g = &self.alias.m.globals[g];
        let start = from as i64 + disp as i64 + off as i64;
        let size = g.data.len() as i64 + g.zeroed as i64;
        if g.writable || !g.relocs.is_empty() || !(0..size).contains(&start) {
            return false;
        }
        let highest = self.s.range(index, false).1;
        let addresses = 1i128 << (f.pointer().bytes() * 8);
        let count = highest.saturating_add(1).min((size - start) as i128) as usize;
        if count > cuts::LARGEST_TABLE || highest + start as i128 >= addresses {
            return false;
        }
        let bytes = (start as usize..start as usize + count).map(|k| g.data.get(k).copied().unwrap_or(0)).collect();
        tables.insert(i, cuts::Table { index, bytes, is_whole: self.cpu.arch == dream_cpu::Arch::A64 });
        true
    }
    fn replicable(&self, p: &Plan, v: Value) -> bool {
        let f = self.f();
        if !self.inside(v) {
            return true;
        }
        match f.values[v].def {
            Def::Param(b, k) => b == p.shape.header && matches!(p.headers[k as usize], Header::Iv(_)),
            Def::Inst(i, 0) => {
                let op = &f.insts[i].op;
                let mut fine = matches!(op, Inst::Bin(..) | Inst::Ck(..) | Inst::Cast(..) | Inst::Addr { .. } | Inst::Iconst(..));
                f.operands(op, |x| fine &= self.replicable(p, x));
                fine
            }
            _ => false,
        }
    }

    fn conditional(&mut self, p: &mut Plan) -> Option<()> {
        let f = self.f();
        let all: Vec<MemOp> = p.mem.values().copied().collect();
        for m in &all {
            if self.unconditional(p, m.block) {
                continue;
            }
            let same = |o: &&MemOp| o.base == m.base && o.stride == m.stride && o.ty.bytes() >= m.ty.bytes() && o.shape != Shape::Gather && self.unconditional(p, o.block);
            let turn = |o: &&MemOp| o.stride == m.stride && o.shape != Shape::Gather && self.unconditional(p, o.block);
            let apart = |a: &Poly, b: &Poly| b.sub(a).and_then(|d| d.as_const()).is_some_and(|d| (0..NEAR).contains(&d));
            let end = |o: &MemOp| o.base.plus(o.ty.bytes() as i64);
            let between = || all.iter().filter(turn).any(|o| apart(&o.base, &m.base)) && all.iter().filter(turn).any(|o| apart(&end(m), &end(o)));
            let read = all.iter().any(|o| same(&o)) || m.shape != Shape::Gather && between();
            if m.store.is_none() {
                if p.masks && !read && matches!(m.shape, Shape::Consecutive | Shape::Reverse) && !self.speculable(p, m) {
                    p.mem.get_mut(&m.inst).unwrap().masked = true;
                } else if !read && !self.speculable(p, m) {
                    no!("conditional load {}", f.insts[m.inst].first);
                }
            } else if p.masks && m.shape == Shape::Consecutive {
                p.mem.get_mut(&m.inst).unwrap().masked = true;
            } else {
                let member = p.stores.iter().map(|i| &p.mem[i]).filter(|o| o.base == m.base && o.stride == m.stride && o.ty.bytes() == m.ty.bytes()).map(|o| o.block).collect();
                let always_written = self.all_pass(p, &member);
                if matches!(m.shape, Shape::Strided { .. }) {
                    let owned = |o: &&MemOp| o.base == m.base && o.stride == m.stride && self.owns(p, o);
                    if !always_written && !(self.held(p, m).is_some() && all.iter().filter(owned).any(|o| o.store.is_none() && !o.mem.has(Mem::AHEAD) && self.unconditional(p, o.block))) {
                        no!("conditional store {} to a record", m.inst);
                    }
                    continue;
                }
                let witness = always_written || all.iter().filter(same).any(|o| !o.mem.has(Mem::AHEAD) && self.owns(p, o));
                let kept = |s: &Self, r: Root| s.alias.exclusive(f, r) || matches!(r, Root::Slot(_)) && !s.alias.is_captured(r);
                if !(witness || self.covers(p, m).is_some_and(|r| r == m.loc.root && kept(self, r))) || m.shape != Shape::Consecutive {
                    no!("conditional store {}", m.inst);
                }
            }
        }
        Some(())
    }

    fn all_pass(&self, p: &Plan, through: &Vec<Block>) -> bool {
        let f = self.f();
        let mut seen = vec![p.shape.header];
        let mut work = vec![p.shape.header];
        while let Some(b) = work.pop() {
            if through.contains(&b) {
                continue;
            }
            if b == p.shape.latch {
                return false;
            }
            f.successors(b, |t| {
                if self.s.n.loops.contains(self.l, t.block) && !seen.contains(&t.block) {
                    seen.push(t.block);
                    work.push(t.block);
                }
            });
        }
        true
    }
    fn held(&self, p: &Plan, m: &MemOp) -> Option<Value> {
        let first = p.stores.iter().map(|i| &p.mem[i]).filter(|o| o.base == m.base && o.stride == m.stride).map(|o| o.order).min().unwrap_or(m.order);
        let same = |o: &&MemOp| o.store.is_none() && o.base == m.base && o.stride == m.stride && o.ty == m.ty && o.order < first && self.unconditional(p, o.block);
        p.mem.values().filter(same).min_by_key(|o| o.order).map(|o| self.f().insts[o.inst].first)
    }

    fn group_strided(&mut self, p: &mut Plan) -> Option<()> {
        let bits = self.f().pointer().scalar_bits();
        let mut ids: Vec<InstId> = p.mem.values().filter(|m| matches!(m.shape, Shape::Strided { .. })).map(|m| m.inst).collect();
        ids.sort_by_key(|i| p.mem[i].order);
        let mut groups: Vec<(InstId, Vec<(i64, InstId)>)> = vec![];
        for i in ids {
            let m = p.mem[&i];
            let hit = groups.iter_mut().find(|(g, list)| {
                let o = &p.mem[g];
                let same = o.stride == m.stride && o.ty.bytes() == m.ty.bytes() && o.store.is_some() == m.store.is_some() && (o.block == m.block || o.store.is_some());
                same && m.base.distance_from(&o.base, bits).is_some_and(|d| {
                    let lo = list.iter().map(|x| x.0).min().unwrap().min(d);
                    let hi = list.iter().map(|x| x.0).max().unwrap().max(d);
                    d % m.ty.bytes() as i64 == 0 && hi - lo < m.stride
                })
            });
            match hit {
                Some((g, list)) => {
                    let d = m.base.distance_from(&p.mem[g].base, bits).unwrap();
                    list.push((d, i));
                }
                None => groups.push((i, vec![(0, i)])),
            }
        }
        for (g, (_, list)) in groups.iter().enumerate() {
            let lo = list.iter().map(|x| x.0).min().unwrap();
            let hi = list.iter().map(|x| x.0).max().unwrap();
            let m = p.mem[&list[0].1];
            let size = m.ty.bytes() as i64;
            let factor = (m.stride / size) as u32;
            let members: FxHashSet<i64> = list.iter().map(|x| x.0).collect();
            if m.store.is_some() && members.len() as u32 != factor {
                no!("incomplete interleaved store");
            }
            if m.store.is_none() && hi - lo + size < m.stride {
                p.leave_one = true;
                p.gap = true;
            }
            for &(d, i) in list {
                let m = p.mem[&i];
                if m.store.is_some() {
                    let blocks = p.stores.iter().map(|i| &p.mem[i]).filter(|o| o.base == m.base && o.stride == m.stride).map(|o| o.block).collect();
                    if !self.all_pass(p, &blocks) {
                        p.kept.insert(i, self.held(p, &m)?);
                    }
                }
                p.mem.get_mut(&i).unwrap().shape = Shape::Strided { factor, member: ((d - lo) / size) as u32, group: g as u32 };
            }
        }
        Some(())
    }

    fn traps(&mut self, p: &mut Plan) -> Option<()> {
        let f = self.f();
        let trip = p.trip;
        for &b in &p.blocks {
            for &i in &f.blocks[b].insts {
                match f.insts[i].op {
                    Inst::Check(c, _) => {
                        let safe = check_holds(self.s, self.l, c, true, Some(&trip));
                        match safe.limit() {
                            Some(t) => p.limits.push(t),
                            None if matches!(safe, Safe::Always) => {}
                            None => p.bails.push(self.bail(b, c, false)),
                        }
                    }
                    Inst::Ck(op, x, y) => {
                        let r = f.insts[i].first;
                        if p.stay_small.contains(&r) || p.reds.iter().any(|k| k.chain.contains(&r)) {
                            continue;
                        }
                        let safe = stays_exact(self.s, self.l, x, y, op, Some(&trip));
                        match safe.limit() {
                            Some(t) => p.limits.push(t),
                            None if matches!(safe, Safe::Always) => {}
                            None => {
                                p.flagged.push(i);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        self.count_far(p);
        let mut seen: Vec<Trip> = vec![];
        p.limits.retain(|t| {
            let fresh = !seen.contains(t);
            seen.push(*t);
            fresh
        });
        if p.limits.len() > MAX_LIMITS {
            no!("too many bounds");
        }
        let short = p.clamp.is_some() || trip.known.is_some_and(|k| k <= TRIP_CLAMP) || p.mem.values().any(|m| m.shape != Shape::Uniform);
        p.deferred = p.stores.is_empty() && p.bails.is_empty() && short;
        if !p.deferred && p.reds.iter().any(|r| matches!(r.overflow, Overflow::Magnitude | Overflow::AbsSum)) {
            no!("checked reduction next to stores or early exits");
        }
        Some(())
    }

    fn count_far(&mut self, p: &mut Plan) {
        let f = self.f();
        let products = p.flagged.iter().any(|i| matches!(f.insts[*i].op, Inst::Ck(_, a, _) if f.ty(a) == Type::I64));
        let far = |s: &mut Scev, x: Value| s.range(x, true).1.max(s.range(x, false).1) >= 1 << 52;
        let converted = |i: &InstId| match f.insts[*i].op {
            Inst::Cast(CastOp::UiToFp | CastOp::SiToFp, _, x) if f.ty(x) == Type::I64 && self.inside(x) => Some(x),
            _ => None,
        };
        let floats: Vec<Value> = p.blocks.iter().flat_map(|b| &f.blocks[*b].insts).filter_map(converted).collect();
        let wide = floats.into_iter().find(|x| far(self.s, *x));
        if !products && wide.is_none() {
            return;
        }
        self.s.assume_turns(self.l, Some(TRIP_CLAMP));
        let trip = p.trip;
        let mut helps = wide.is_some_and(|x| !far(self.s, x));
        let (s, l, limits) = (&mut *self.s, self.l, &mut p.limits);
        p.flagged.retain(|i| {
            let Inst::Ck(op, x, y) = f.insts[*i].op else { unreachable!() };
            let safe = stays_exact(s, l, x, y, op, Some(&trip));
            let limit = safe.limit();
            let settled = limit.is_some() || matches!(safe, Safe::Always);
            limits.extend(limit);
            helps |= settled;
            !settled
        });
        if helps {
            p.clamp = Some(p.clamp.unwrap_or(TRIP_CLAMP).min(TRIP_CLAMP));
        } else {
            self.s.assume_turns(self.l, None);
        }
    }

    fn live_outs(&mut self, p: &mut Plan) {
        let f = self.f();
        let Some(e) = p.latch_exit else { return };
        let args = edge_args(f, p.shape.latch, e).to_vec();
        for (k, v) in args.into_iter().enumerate() {
            if !self.inside(v) {
                p.live_out.push((k, LiveOut::Invariant(v)));
                continue;
            }
            if let Some(r) = p.reds.iter().position(|r| r.next == v) {
                p.live_out.push((k, LiveOut::Reduced(r)));
                continue;
            }
            if let Some(r) = p.sums.iter().position(|r| r.next == v) {
                p.live_out.push((k, LiveOut::Summed(r)));
                continue;
            }
            let poly = self.s.poly(v);
            if let Some((rest, step)) = poly.split_iter(self.l)
                && self.s.n.invariant(self.l, &rest)
                && let Some(d) = step.as_const()
                && f.ty(v).scalar_bits() == 64
            {
                p.live_out.push((k, LiveOut::Affine(rest, d, f.ty(v))));
                continue;
            }
            if p.reds.iter().any(|r| r.chain.contains(&v)) || p.sums.iter().any(|r| r.chain.contains(&v)) || f.ty(v) == Type::B1 || matches!(f.values[v].def, Def::Param(b, _) if b == p.shape.header) {
                p.leave_one = true;
                p.live_out.clear();
                return;
            }
            p.live_out.push((k, LiveOut::Last(v)));
        }
    }

    fn demand(&mut self, p: &mut Plan) -> Option<()> {
        let f = self.f();
        let mut work: Vec<Value> = vec![];
        for &i in &p.stores {
            work.push(p.mem[&i].store.unwrap());
        }
        work.extend(p.kept.values());
        for b in &p.bails {
            work.push(b.bound.map_or(b.cond, |x| x.index));
        }
        for &i in &p.flagged {
            work.push(f.insts[i].first);
        }
        for r in &p.reds {
            match r.count {
                Some(CountSrc::Cond(c, _)) => work.push(c),
                Some(CountSrc::Edge(..)) => {}
                None => {
                    work.push(r.next);
                    work.extend(r.terms.iter().map(|t| t.0));
                }
            }
        }
        for x in p.sums.iter().flat_map(|s| &s.steps) {
            self.asked_by(p, x, &mut work);
        }
        for h in &p.headers {
            if let Header::Rec(n) = h {
                work.push(*n);
            }
        }
        if !p.leave_one {
            for (_, o) in &p.live_out {
                if let LiveOut::Last(v) = o {
                    work.push(*v);
                }
            }
        }
        for &i in &p.stores {
            self.mask_conds(p, p.mem[&i].block, &mut work);
        }
        for b in p.bails.clone() {
            self.mask_conds(p, b.block, &mut work);
        }
        for &i in &p.flagged {
            let b = self.s.n.home[f.insts[i].first];
            self.mask_conds(p, b, &mut work);
        }
        for r in &p.reds {
            if let Some(CountSrc::Edge(b, k)) = r.count {
                for &q in &self.s.n.cfg.preds[b] {
                    work.extend(chosen(f, r.param, edge_args(f, q, b)[k as usize]).map(|x| x.0));
                    self.edge_cond(q, &mut work);
                    self.mask_conds(p, q, &mut work);
                }
            }
        }
        while let Some(v) = work.pop() {
            if !self.inside(v) || !p.need.insert(v) {
                continue;
            }
            if let Some(s) = p.scans.get(&v) {
                s.steps.iter().for_each(|x| self.asked_by(p, x, &mut work));
                let checked = |i: &InstId| f.insts[*i].first == v;
                if let Some(Inst::Ck(_, a, _)) = f.def_inst(v).filter(|_| p.flagged.iter().any(checked)) {
                    work.push(a);
                }
                continue;
            }
            let ty = f.ty(v);
            if ty.is_vector() {
                no!("already a vector: {v}");
            }
            if ty.is_ptr() {
                no!("pointer {v} used as data");
            }
            if let Some(&(_, x, y)) = p.minmax.get(&v) {
                work.push(x);
                work.push(y);
                continue;
            }
            if ty.is_int() && ty != Type::B1 {
                let poly = self.s.poly(v);
                if let Some((rest, step)) = poly.split_iter(self.l)
                    && self.s.n.invariant(self.l, &rest)
                    && (step.as_const().is_some() || ty == Type::I64 && self.s.n.invariant(self.l, &step))
                {
                    if matches!(f.values[v].def, Def::Param(b, _) if b == p.shape.header) {
                        p.polys.insert(v, (rest, step));
                        continue;
                    }
                }
            }
            match f.values[v].def {
                Def::Param(b, k) => {
                    if b == p.shape.header {
                        if let Header::Iv(step) = p.headers[k as usize]
                            && step.as_const().is_none()
                        {
                            no!("induction variable {v} with a symbolic step used as data");
                        }
                        if let Header::Doubled = p.headers[k as usize] {
                            no!("{v} is doubled in each turn and used as data");
                        }
                        continue;
                    }
                    for x in &self.s.n.cfg.preds[b] {
                        work.push(edge_args(f, *x, b)[k as usize]);
                        self.edge_cond(*x, &mut work);
                        self.mask_conds(p, *x, &mut work);
                    }
                }
                Def::Inst(i, 0) => {
                    let op = f.insts[i].op;
                    if let Inst::Load(..) = op {
                        let m = p.mem[&i];
                        match m.shape {
                            Shape::Gather => self.gather_operands(p, &m, m.ptr, &mut work)?,
                            Shape::Table => self.low_byte(p, p.tables[&i].index, &mut work),
                            _ => {}
                        }
                        continue;
                    }
                    self.narrow_operands(p, v, &op);
                    if !p.of_i32.contains_key(&v) && !cost::supported(f, &op) || matches!(op, Inst::Fma(..)) && !cost::fuses_sums(self.cpu) {
                        no!("{op:?} has no vector form");
                    }
                    match op {
                        Inst::Cast(CastOp::Trunc, Type::I8, x) => self.low_byte(p, x, &mut work),
                        _ => f.operands(&op, |x| work.push(x)),
                    }
                }
                _ => no!("{v}"),
            }
        }
        Some(())
    }
    fn asked_by(&self, p: &Plan, x: &Step, work: &mut Vec<Value>) {
        work.push(x.term);
        match x.gate {
            Some(Gate::Cond(c, _)) => work.push(c),
            Some(Gate::Edge(b, ..)) => {
                for &q in &self.s.n.cfg.preds[b] {
                    self.edge_cond(q, work);
                    self.mask_conds(p, q, work);
                }
            }
            None => {}
        }
    }
    fn narrow_operands(&mut self, p: &mut Plan, v: Value, op: &Inst) {
        let f = self.f();
        match *op {
            Inst::Bin(BinOp::Mul, x, y) | Inst::Ck(CkOp::UMul | CkOp::SMul, x, y) if f.ty(v) == Type::I64 => {
                let flagged = p.flagged.iter().any(|i| f.insts[*i].first == v);
                let known = f.as_iconst(x).is_some() || f.as_iconst(y).is_some();
                let told = flagged && matches!(op, Inst::Ck(CkOp::UMul, ..)) && !known;
                if told || !flagged && [x, y].iter().all(|o| self.s.range(*o, false).1 < 1 << 32) {
                    p.halves.insert(v);
                }
            }
            Inst::Cast(o @ (CastOp::UiToFp | CastOp::SiToFp), _, x) if f.ty(x) == Type::I64 => {
                let signed = o == CastOp::SiToFp;
                let r = self.s.range(x, signed);
                if r.0 >= if signed { -(1 << 31) } else { 0 } && r.1 < 1 << 31 {
                    p.of_i32.insert(v, true);
                } else if r.0 >= 0 && r.1 < 1 << 32 {
                    p.of_i32.insert(v, false);
                }
                if r.0 >= 0 && r.1 < 1 << 52 {
                    p.small.insert(v, false);
                } else if signed && r.0 >= -(1 << 51) && r.1 < 1 << 51 {
                    p.small.insert(v, true);
                }
            }
            _ => {}
        }
    }
    fn low_byte(&self, p: &mut Plan, v: Value, work: &mut Vec<Value>) {
        match cuts::low_byte(self.f(), &|x| self.inside(x), v) {
            Some(c) => {
                c.leaves(work);
                p.cuts.insert(v, c);
            }
            None => work.push(v),
        }
    }
    fn gather_operands(&mut self, p: &mut Plan, m: &MemOp, ptr: Value, work: &mut Vec<Value>) -> Option<()> {
        let f = self.f();
        if !self.inside(ptr) {
            return Some(());
        }
        match f.def_inst(ptr) {
            Some(Inst::Addr { base, index, .. }) => {
                self.gather_operands(p, m, base, work)?;
                if index.is_some() && self.inside(index) {
                    let affine = self.s.poly(index).split_iter(self.l).filter(|(r, _)| self.s.n.invariant(self.l, r)).and_then(|(_, d)| d.as_const());
                    match affine {
                        Some(d) if self.replicable(p, index) => {
                            p.steps.insert(index, d);
                        }
                        _ if ptr == m.ptr && !m.masked && !self.inside(base) && self.replicable(p, index) && let Some(k) = self.held_for(index, false) => {
                            p.held.insert(index, k);
                        }
                        _ if let Some((chain, from, walk)) = self.counted_singly(p, index) => {
                            p.single.extend(chain);
                            p.walks.insert(from, walk);
                            p.counted.insert(index);
                        }
                        _ => match self.loaded_singly(p, index) {
                            Some(chain) => p.single.extend(chain),
                            None => work.push(index),
                        },
                    }
                }
                Some(())
            }
            _ => no!("irregular pointer {ptr}"),
        }
    }

    fn held_for(&mut self, v: Value, signed: bool) -> Option<u32> {
        let f = self.f();
        let ty = f.ty(v);
        let all = full(ty, signed);
        match f.def_inst(v)? {
            Inst::Bin(BinOp::LShr, x, by) => {
                let k = f.as_iconst(by).filter(|k| (1..=6).contains(k))? as u32;
                let starts = |p: Poly, each: i64| p.split_iter(self.l).is_some_and(|(from, step)| step.as_const() == Some(1) && from.as_const().is_some_and(|c| c >= 0 && c % each == 0));
                (starts(self.s.poly(x), MOST_LANES) || starts(self.s.ext(x, false), 1 << k)).then_some(k)
            }
            Inst::Cast(CastOp::Zext, _, x) => self.held_for(x, false),
            Inst::Cast(CastOp::Sext, _, x) => self.held_for(x, true),
            Inst::Cast(CastOp::Trunc, _, x) => {
                let r = self.s.range(x, signed);
                (r.0 >= all.0 && r.1 <= all.1).then(|| self.held_for(x, signed))?
            }
            Inst::Bin(BinOp::Add, x, y) => {
                let (x, y) = if self.inside(y) { (y, x) } else { (x, y) };
                let (r, t) = (self.s.range(x, signed), self.s.range(y, signed));
                let whole = ty == Type::I64 || r.0 + t.0 >= all.0 && r.1 + t.1 <= all.1;
                (whole && !self.inside(y)).then(|| self.held_for(x, signed))?
            }
            _ => None,
        }
    }

    fn counted_singly(&mut self, p: &Plan, index: Value) -> Option<(Vec<Value>, Value, (Poly, Poly))> {
        let f = self.f();
        let (mut chain, mut v, mut changed) = (vec![], index, false);
        loop {
            let ty = f.ty(v);
            if !self.inside(v) || !ty.is_int() || ty == Type::B1 {
                return None;
            }
            let walk = self.s.poly(v).split_iter(self.l).filter(|(r, d)| self.s.n.invariant(self.l, r) && (d.as_const().is_some() || ty == Type::I64 && self.s.n.invariant(self.l, d)));
            if let Some(walk) = walk
                && self.replicable(p, v)
            {
                return Some((chain, v, walk));
            }
            chain.push(v);
            v = match f.def_inst(v)? {
                Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc, _, a) => a,
                Inst::Bin(BinOp::And | BinOp::Add | BinOp::Shl | BinOp::LShr | BinOp::AShr, a, b) if f.as_iconst(b).is_some() && !std::mem::replace(&mut changed, true) => a,
                _ => return None,
            };
        }
    }

    fn loaded_singly(&self, p: &Plan, index: Value) -> Option<Vec<Value>> {
        let f = self.f();
        let mut chain = vec![index];
        let mut changed = 0;
        loop {
            let v = *chain.last().unwrap();
            match f.values[v].def {
                Def::Inst(i, 0) if self.inside(v) => match f.insts[i].op {
                    Inst::Load(..) => {
                        let m = p.mem[&i];
                        let alone = !m.mem.has(Mem::ONCE) || chain.iter().all(|v| self.users.get(v).is_some_and(|u| u.len() == 1));
                        return (alone && m.stride != 0 && !m.masked && self.unconditional(p, m.block) && m.ty != Type::B1).then_some(chain);
                    }
                    Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc, _, a) if f.ty(a) != Type::B1 => chain.push(a),
                    Inst::Bin(BinOp::And | BinOp::Add | BinOp::Shl | BinOp::LShr, a, b) if f.as_iconst(b).is_some() && changed == 0 => {
                        changed += 1;
                        chain.push(a);
                    }
                    _ => return None,
                },
                _ => return None,
            }
        }
    }

    fn recurrences(&mut self, p: &Plan) -> Option<()> {
        let f = self.f();
        for (k, h) in p.headers.iter().enumerate() {
            let Header::Rec(next) = h else { continue };
            let v = f.blocks[p.shape.header].params[k];
            let mut seen: FxHashSet<Value> = FxHashSet::default();
            let mut work = vec![*next];
            while let Some(x) = work.pop() {
                if x == v {
                    no!("recurrence through {v}");
                }
                if !self.inside(x) || !seen.insert(x) {
                    continue;
                }
                if let Some(s) = p.scans.get(&x) {
                    s.steps.iter().for_each(|x| self.asked_by(p, x, &mut work));
                    continue;
                }
                match f.values[x].def {
                    Def::Param(b, k) if b == p.shape.header => {
                        if let Header::Rec(n) = p.headers[k as usize] {
                            work.push(n);
                        }
                    }
                    Def::Param(b, k) => {
                        for q in &self.s.n.cfg.preds[b] {
                            work.push(edge_args(f, *q, b)[k as usize]);
                        }
                        for q in &p.blocks {
                            if let Term::Br { cond, .. } = f.blocks[*q].term {
                                work.push(cond);
                            }
                        }
                    }
                    Def::Inst(i, _) => f.operands(&f.insts[i].op, |o| work.push(o)),
                }
            }
        }
        Some(())
    }

    fn dependences(&mut self, p: &mut Plan) -> Option<u32> {
        let f = self.f();
        let bits = f.pointer().scalar_bits();
        let mut max = MOST_LANES as u32;
        let mut reused: Vec<(u32, u32)> = vec![];
        let mut ops: Vec<MemOp> = p.mem.values().copied().collect();
        ops.sort_by_key(|m| m.order);
        let mut spans: Vec<Span32> = vec![];
        let mut pairs: Vec<(usize, usize)> = vec![];
        let mut parted: Vec<(usize, usize)> = vec![];
        let mut members: Vec<(InstId, usize)> = vec![];
        let span = |m: &MemOp, spans: &mut Vec<Span32>| -> usize {
            let size = m.ty.bytes() as i64;
            for (k, s) in spans.iter_mut().enumerate() {
                if s.stride == m.stride
                    && let Some(d) = m.base.distance_from(&s.base, bits)
                    && d.unsigned_abs() < 1 << 20
                {
                    s.lo = s.lo.min(d);
                    s.hi = s.hi.max(d + size);
                    return k;
                }
            }
            spans.push(Span32 { base: m.base, lo: 0, hi: size, stride: m.stride });
            spans.len() - 1
        };
        for (x, a) in ops.iter().enumerate() {
            for b in &ops[x + 1..] {
                if a.store.is_none() && b.store.is_none() || self.alias.never_overlap(f, &a.loc, &b.loc) || a.loc.frozen || b.loc.frozen {
                    continue;
                }
                p.repeatable &= a.store.is_some() && b.store.is_some();
                let grouped = |m: &MemOp| matches!(m.shape, Shape::Strided { .. });
                if let (Shape::Strided { group: g, .. }, Shape::Strided { group: h, .. }) = (a.shape, b.shape)
                    && g == h
                {
                    continue;
                }
                let regular = |m: &MemOp| m.shape != Shape::Gather || m.stride != 0;
                if !regular(a) || !regular(b) {
                    no!("irregular access may overlap a store");
                }
                let d = a.base.distance_from(&b.base, bits);
                let moves = |m: &MemOp| p.trip.known?.checked_mul(m.stride.unsigned_abs());
                if d.is_none() && moves(a).zip(moves(b)).and_then(|(x, y)| x.checked_add(y)).is_some_and(|far| self.s.never_meet((&a.base, a.ty.bytes() as u64), (&b.base, b.ty.bytes() as u64), far)) {
                    continue;
                }
                if let (Some(d), true) = (d, a.stride == b.stride) {
                    let (sa, sb) = (a.ty.bytes() as i64, b.ty.bytes() as i64);
                    if a.stride == 0 {
                        if d > -sa && d < sb {
                            no!("overlapping accesses to one location");
                        }
                        continue;
                    }
                    let hits = |delta: i64| {
                        let x = d.wrapping_add(a.stride.wrapping_mul(delta));
                        x > -sa && x < sb
                    };
                    let (load_first, both) = (a.store.is_none(), a.store.is_some() && b.store.is_some());
                    if load_first || both && !grouped(a) && !grouped(b) {
                        let first = (1..MOST_LANES).find(|k| hits(*k));
                        if let Some(k) = first {
                            max = max.min(k as u32);
                            if load_first && a.stride == sb && sa == sb {
                                reused.push((k as u32, self.cpu.vector_bytes() / sa as u32));
                            }
                        }
                    } else if !both {
                        let first = (0..MOST_LANES).find(|k| hits(-*k));
                        if let Some(k) = first {
                            max = max.min(k as u32);
                        }
                    } else if (1 - MOST_LANES..MOST_LANES).any(hits) {
                        let near = (0..MOST_LANES).find(|k| hits(*k) || hits(-*k)).unwrap();
                        max = max.min(near as u32);
                    }
                    continue;
                }
                let (i, j) = (span(a, &mut spans), span(b, &mut spans));
                members.extend([(a.inst, i), (b.inst, j)]);
                if i == j {
                    no!("inseparable accesses");
                }
                if !pairs.contains(&(i, j)) && !pairs.contains(&(j, i)) {
                    pairs.push((i, j));
                }
                let in_turn = |m: &MemOp| matches!(m.shape, Shape::Consecutive | Shape::Reverse);
                let keeps_its_order = in_turn(a) && in_turn(b) && a.stride == b.stride && a.ty.bytes() == b.ty.bytes() && !(a.store.is_some() && b.store.is_none());
                if !keeps_its_order || a.loc.root != b.loc.root || a.loc.root == Root::Foreign {
                    parted.extend([(i, j), (j, i)]);
                }
            }
        }
        max = if max.is_power_of_two() { max } else { max.next_power_of_two() / 2 };
        let forwarded = |vf: u32| reused.iter().all(|(k, lanes)| k % vf.min(*lanes) == 0 || *k >= STORE_WINDOW * vf);
        while max > 1 && !forwarded(max) {
            max /= 2;
        }
        if max < 2 {
            no!("dependence distance {max}");
        }
        if pairs.len() > MOST_PAIRS {
            no!("too many alias checks");
        }
        if !pairs.is_empty() {
            p.clamp = Some(p.clamp.unwrap_or(EXTENT_CLAMP).min(EXTENT_CLAMP));
        }
        members.sort_unstable_by_key(|m| m.0.0);
        members.dedup();
        let one_place = |s: &Span32| s.lo == 0 && s.hi == s.stride.abs();
        let same = |q: &(usize, usize)| pairs.len() == 1 && !parted.contains(q) && one_place(&spans[q.0]) && one_place(&spans[q.1]);
        for (inst, at) in members {
            let sides = pairs.iter().enumerate().filter(|(_, q)| (q.0 == at || q.1 == at) && !same(q)).map(|(k, q)| (k as u32, (q.1 == at) as u32));
            p.told_apart.insert(inst, sides.collect());
        }
        p.conflicts = pairs.iter().map(|q| Conflict { spans: (spans[q.0], spans[q.1]), may_be_the_same: same(q) }).collect();
        Some(max)
    }

    fn one_place_behind(&self, p: &mut Plan) {
        let (f, bits) = (self.f(), self.f().pointer().scalar_bits());
        if !(p.masks && p.bails.is_empty() && p.flagged.is_empty()) || p.conflicts.iter().any(|c| c.may_be_the_same) {
            return;
        }
        let once = |m: &MemOp| m.shape == Shape::Consecutive && m.ty.bytes() >= 4 && !m.masked && !m.mem.has(Mem::VOLATILE) && !m.mem.has(Mem::ONCE) && self.unconditional(p, m.block);
        let apart = |m: &MemOp, o: &MemOp| m.loc.frozen || self.alias.never_overlap(f, &m.loc, &o.loc) || o.base.distance_from(&m.base, bits).is_none() && p.told_apart.contains_key(&o.inst) && p.told_apart.contains_key(&m.inst);
        let loads: Vec<MemOp> = p.mem.values().filter(|m| m.store.is_none() && once(m)).copied().collect();
        let mut found = vec![];
        for m in &loads {
            let starts_a_line = m.base.terms().len() <= 2 && m.base.c % WIDEST == 0;
            let next = loads.iter().filter(|o| o.ty == m.ty && o.stride == m.stride && o.base.distance_from(&m.base, bits) == Some(m.stride)).min_by_key(|o| o.order);
            if let Some(next) = next
                && !starts_a_line
                && p.mem.values().filter(|o| o.store.is_some()).all(|o| apart(m, o) && apart(next, o))
            {
                found.push((m.inst, next.inst));
            }
        }
        p.shifted.extend(found);
    }
    fn side_by_side(&self, p: &mut Plan) {
        let (f, bits) = (self.f(), self.f().pointer().scalar_bits());
        if p.grouped || !p.bails.is_empty() || !p.flagged.is_empty() {
            return;
        }
        let plain = |m: &MemOp| m.shape == Shape::Gather && m.store.is_none() && !m.masked && m.ty != Type::B1 && !m.mem.has(Mem::VOLATILE | Mem::ONCE | Mem::AHEAD);
        let used = |m: &MemOp| p.need.contains(&f.insts[m.inst].first) && p.held_for(f, m).is_none();
        let apart = |m: &MemOp| m.loc.frozen || p.mem.values().filter(|o| o.store.is_some()).all(|o| self.alias.never_overlap(f, &m.loc, &o.loc));
        let mut left: Vec<MemOp> = p.mem.values().filter(|m| plain(m) && used(m) && apart(m)).copied().collect();
        left.sort_unstable_by_key(|m| m.order);
        while let Some(first) = left.first().copied() {
            let place = |m: &MemOp| {
                let alike = (m.block, m.ty, m.stride, m.mem.alias, m.mem.flags) == (first.block, first.ty, first.stride, first.mem.alias, first.mem.flags);
                m.base.distance_from(&first.base, bits).filter(|_| alike)
            };
            let mut family: Vec<(i64, MemOp)> = left.iter().filter_map(|m| Some((place(m)?, *m))).collect();
            left.retain(|m| !family.iter().any(|x| x.1.inst == m.inst));
            family.sort_by_key(|x| x.0);
            let size = first.ty.bytes();
            let mut rest = &family[..];
            while !rest.is_empty() {
                let whole = |n: &usize| *n * size as usize <= 16 && rest.len() >= *n && (0..*n).all(|k| rest[k].0 == rest[0].0 + k as i64 * size as i64);
                let n = [16, 8, 4, 2].into_iter().find(whole).unwrap_or(1);
                if n > 1 {
                    p.near.extend((0..n).map(|k| (rest[k].1.inst, Near { first: rest[0].1.inst, member: k as u32, count: n as u32 })));
                }
                rest = &rest[n..];
            }
        }
    }
    fn speculable(&mut self, p: &Plan, m: &MemOp) -> bool {
        m.shape == Shape::Table || m.mem.has(Mem::DEREF) && m.shape == Shape::Uniform || self.covers(p, m).is_some()
    }
    fn covers(&mut self, p: &Plan, m: &MemOp) -> Option<Root> {
        if m.shape == Shape::Gather && m.stride == 0 {
            return None;
        }
        covers(&mut self.s, &self.alias, self.l, &Loc { addr: m.base, ..m.loc }, m.stride, &p.trip, m.ty.bytes())
    }
    fn owns(&self, p: &Plan, m: &MemOp) -> bool {
        let f = self.f();
        let depth = self.s.n.loops.loops[self.l].depth;
        self.alias.owned(f, &m.loc, m.mem, depth)
            || p.mem.values().any(|o| o.store.is_some() && o.base == m.base && o.stride == m.stride && self.unconditional(p, o.block))
    }
    fn starts_with(&self, p: &Plan, m: &MemOp) -> bool {
        let f = self.f();
        m.block == p.shape.header && !f.blocks[m.block].insts.iter().take_while(|i| **i != m.inst).any(|i| f.insts[*i].op.may_trap())
    }
    pub fn unconditional(&self, p: &Plan, b: Block) -> bool {
        self.s.n.cfg.dominates(b, p.shape.latch)
    }
    pub fn searches(&self, p: &Plan) -> bool {
        let f = self.f();
        p.bails.iter().any(|b| {
            let Term::Br { then, els, .. } = f.blocks[b.block].term else { return false };
            !self.s.n.cold.contains(if b.when { then.block } else { els.block }.0 as usize)
        })
    }
    pub fn most_turns(&mut self, t: &Trip) -> u64 {
        const SHORT: [u64; 8] = [7, 8, 15, 16, 31, 32, 63, super::cost::FEW_TURNS];
        let l = self.l;
        let mut within = |k: &u64| {
            let Some(most) = k.checked_mul(t.den).map(|most| Poly::konst(most as i64)) else { return true };
            self.s.prove(l, Cc::Ule, &t.num, &most) || self.s.prove(l, Cc::Ult, &t.num, &most.plus(1))
        };
        t.known.or_else(|| SHORT.into_iter().find(|k| within(k))).unwrap_or(u64::MAX)
    }
    pub fn function(&self) -> &'a Function {
        self.s.f
    }
}

pub fn signed_ck(c: CkOp) -> bool {
    matches!(c, CkOp::SAdd | CkOp::SSub | CkOp::SMul)
}

fn minmax_of(f: &Function, c: Value, x: Value, y: Value) -> Option<BinOp> {
    let Some(Inst::Cmp(cc, a, b)) = f.def_inst(c) else { return None };
    if !f.ty(x).is_int() || f.ty(x).is_vector() || f.ty(x) == Type::B1 {
        return None;
    }
    let cc = if (a, b) == (x, y) {
        cc
    } else if (a, b) == (y, x) {
        cc.swap()
    } else {
        return None;
    };
    Some(match cc {
        Cc::Slt | Cc::Sle => BinOp::SMin,
        Cc::Sgt | Cc::Sge => BinOp::SMax,
        Cc::Ult | Cc::Ule => BinOp::UMin,
        Cc::Ugt | Cc::Uge => BinOp::UMax,
        _ => return None,
    })
}

pub fn red_of(op: BinOp) -> Option<RedOp> {
    Some(match op {
        BinOp::Add => RedOp::Add,
        BinOp::Mul => RedOp::Mul,
        BinOp::And => RedOp::And,
        BinOp::Or => RedOp::Or,
        BinOp::Xor => RedOp::Xor,
        BinOp::SMin => RedOp::SMin,
        BinOp::SMax => RedOp::SMax,
        BinOp::UMin => RedOp::UMin,
        BinOp::UMax => RedOp::UMax,
        _ => return None,
    })
}
pub fn bin_of(op: RedOp) -> BinOp {
    match op {
        RedOp::Add => BinOp::Add,
        RedOp::Mul => BinOp::Mul,
        RedOp::And => BinOp::And,
        RedOp::Or => BinOp::Or,
        RedOp::Xor => BinOp::Xor,
        RedOp::SMin => BinOp::SMin,
        RedOp::SMax => BinOp::SMax,
        RedOp::UMin => BinOp::UMin,
        RedOp::UMax => BinOp::UMax,
        RedOp::FAdd => BinOp::FAdd,
        RedOp::FMin => BinOp::FMin,
        RedOp::FMax => BinOp::FMax,
    }
}
