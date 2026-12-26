use crate::meet::{self, Ends, MEET, MEET_FAR, SKIPS};
use crate::shader::Input;
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::Cfg;
use dream_ir::{BinOp, Block, Callee, CkOp, Def, Function, Inst, InstId, Module, Target, Term, Type, Value};
use dream_opt::control::evaluate;
use dream_opt::fold;

const MOST_STEPS: usize = 1 << 20;
const MOST_LANES: u32 = 1024;
const MOST_DEEP: u32 = 24;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Seen {
    Not,
    Unknown,
    Known(u64),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Told {
    Always(bool),
    Differs,
}

struct Phase {
    inside: Vec<bool>,
    written: Vec<(InstId, u32, u32)>,
    told: FxHashMap<(Block, Option<InstId>), Told>,
    passed_by: FxHashSet<Block>,
    unknown: FxHashSet<InstId>,
    is_whole: bool,
}

pub struct Walks {
    phases: Vec<Phase>,
    outside: Vec<bool>,
}

struct Walker<'a> {
    m: &'a Module,
    f: &'a Function,
    ends: Ends,
    lost: Vec<bool>,
    puts: &'a str,
    lane: Value,
    values: Vec<Seen>,
    asked: Vec<Value>,
    left: usize,
}

fn name<'a>(m: &'a Module, op: &Inst) -> Option<&'a str> {
    let Inst::Call(Callee::Func(g), _) = op else { return None };
    Some(&m.decls[*g].name)
}

fn is_meeting(m: &Module, op: &Inst) -> bool {
    matches!(name(m, op), Some(MEET | MEET_FAR))
}

fn body_of(m: &Module, f: &Function, b: Block) -> Option<Target> {
    let Term::Br { cond, els, .. } = f.blocks[b].term else { return None };
    f.def_inst(cond).is_some_and(|op| name(m, &op) == Some(SKIPS)).then_some(els)
}

fn reached(m: &Module, f: &Function, from: Vec<Block>, passes: impl Fn(Block, Block) -> bool) -> Vec<bool> {
    let mut seen = vec![false; f.blocks.len()];
    let mut open = from;
    while let Some(b) = open.pop() {
        if std::mem::replace(&mut seen[b.0 as usize], true) || f.blocks[b].insts.iter().any(|i| is_meeting(m, &f.insts[*i].op)) {
            continue;
        }
        f.successors(b, |t| if passes(b, t.block) { open.push(t.block) });
    }
    seen
}

impl Walker<'_> {
    fn value(&mut self, v: Value, depth: u32) -> Option<u64> {
        match self.values[v.0 as usize] {
            Seen::Known(k) => return Some(k),
            Seen::Unknown => return None,
            Seen::Not => {}
        }
        let found = match self.f.values[v].def {
            Def::Inst(i, 0) if depth < MOST_DEEP => self.made(&self.f.insts[i].op.clone(), depth + 1),
            _ => None,
        };
        self.values[v.0 as usize] = found.map_or(Seen::Unknown, Seen::Known);
        self.asked.push(v);
        found
    }
    fn made(&mut self, op: &Inst, depth: u32) -> Option<u64> {
        if let Inst::Iconst(ty, k) = *op {
            return Some(k as u64 & fold::mask(ty.scalar_bits()));
        }
        if let Inst::Ck(op, a, b) = *op {
            let ty = self.f.ty(a);
            let (x, y) = (self.value(a, depth)?, self.value(b, depth)?);
            let (plain, signed) = match op {
                CkOp::UAdd => (BinOp::Add, false),
                CkOp::SAdd => (BinOp::Add, true),
                CkOp::USub => (BinOp::Sub, false),
                CkOp::SSub => (BinOp::Sub, true),
                CkOp::UMul => (BinOp::Mul, false),
                CkOp::SMul => (BinOp::Mul, true),
            };
            let bits = ty.scalar_bits();
            let wide = |k: u64| if signed { ((k << (64 - bits)) as i64 >> (64 - bits)) as i128 } else { k as i128 };
            let all = match plain {
                BinOp::Add => wide(x) + wide(y),
                BinOp::Sub => wide(x) - wide(y),
                _ => wide(x).checked_mul(wide(y))?,
            };
            let own = fold::bin(plain, ty, x, y)?;
            return (wide(own) == all).then_some(own);
        }
        if !matches!(op, Inst::Bin(..) | Inst::Un(..) | Inst::Cast(..) | Inst::Cmp(..) | Inst::Select(..)) {
            return None;
        }
        let mut all = vec![];
        self.f.operands(op, |v| all.push(v));
        let known: Vec<(Value, Option<u64>)> = all.into_iter().map(|v| (v, if self.f.ty(v).is_int() || self.f.ty(v) == Type::B1 { self.value(v, depth) } else { None })).collect();
        evaluate(self.f, op, |v| known.iter().find(|x| x.0 == v)?.1)
    }
    fn set(&mut self, v: Value, k: Option<u64>) {
        self.values[v.0 as usize] = k.map_or(Seen::Unknown, Seen::Known);
        self.asked.push(v);
    }
    fn go(&mut self, t: Target) -> Block {
        let args: Vec<Option<u64>> = self.f.vals[t.args].to_vec().into_iter().map(|v| self.value(v, 0)).collect();
        for (p, k) in self.f.blocks[t.block].params.iter().zip(args) {
            self.set(*p, k);
        }
        t.block
    }
    fn around(&mut self, b: Block, phase: &mut Phase) -> Option<Block> {
        let end = self.ends.nearest(b, |_| true)?;
        let mut open = vec![];
        self.f.successors(b, |t| open.push(t.block));
        let mut seen: FxHashSet<Block> = FxHashSet::default();
        while let Some(x) = open.pop() {
            if x == end || self.lost[x.0 as usize] || !seen.insert(x) {
                continue;
            }
            let insts = &self.f.blocks[x].insts;
            if x == b || insts.iter().any(|i| is_meeting(self.m, &self.f.insts[*i].op)) {
                return None;
            }
            phase.unknown.extend(insts.iter().filter(|i| name(self.m, &self.f.insts[**i].op) == Some(self.puts)));
            self.f.successors(x, |t| open.push(t.block));
        }
        phase.passed_by.extend(seen);
        for p in &self.f.blocks[end].params {
            self.set(*p, None);
        }
        Some(end)
    }
    fn walk(&mut self, start: Target, lane: u32, phase: &mut Phase) -> Option<()> {
        for v in std::mem::take(&mut self.asked) {
            self.values[v.0 as usize] = Seen::Not;
        }
        self.set(self.lane, Some(lane as u64));
        let mut b = self.go(start);
        loop {
            for i in &self.f.blocks[b].insts {
                self.left = self.left.checked_sub(1)?;
                let node = &self.f.insts[*i];
                if is_meeting(self.m, &node.op) {
                    return Some(());
                }
                match node.op {
                    Inst::Call(_, args) if name(self.m, &node.op) == Some(self.puts) => {
                        if let Some(place) = self.value(self.f.vals[args][1], 0) {
                            phase.written.push((*i, lane, place as u32));
                        } else {
                            phase.unknown.insert(*i);
                        }
                    }
                    Inst::Check(c, _) => {
                        let k = self.value(c, 0);
                        phase.note((b, Some(*i)), k);
                    }
                    _ => {}
                }
                if node.count == 1 {
                    let k = self.made(&node.op, 0);
                    self.set(node.first, k);
                } else {
                    node.results().for_each(|v| self.set(v, None));
                }
            }
            self.left = self.left.checked_sub(1)?;
            b = match self.f.blocks[b].term {
                Term::Jump(t) => self.go(t),
                Term::Br { cond, then, els, .. } => {
                    let k = self.value(cond, 0);
                    phase.note((b, None), k);
                    let lost = |t: Target| self.lost[t.block.0 as usize];
                    match k {
                        Some(k) => {
                            let to = if k & 1 != 0 { then } else { els };
                            self.go(to)
                        }
                        None if lost(then) && !lost(els) => self.go(els),
                        None if lost(els) && !lost(then) => self.go(then),
                        None => self.around(b, phase)?,
                    }
                }
                Term::Switch { val, cases, default } => match self.value(val, 0) {
                    Some(k) => {
                        let bits = fold::mask(self.f.ty(val).scalar_bits());
                        let to = self.f.cases[cases].iter().find(|c| c.0 as u64 & bits == k).map_or(default, |c| c.1);
                        self.go(to)
                    }
                    None => self.around(b, phase)?,
                },
                _ => return Some(()),
            };
            if self.lost[b.0 as usize] {
                return Some(());
            }
        }
    }
}

impl Phase {
    fn tells(&self, f: &Function, lost: &[bool]) -> bool {
        let guards = |b: Block| {
            let mut any = false;
            f.successors(b, |t| any |= lost[t.block.0 as usize]);
            any
        };
        !self.written.is_empty() || self.told.iter().any(|((b, i), t)| matches!(t, Told::Always(_)) && (i.is_some() || guards(*b)))
    }
    fn note(&mut self, at: (Block, Option<InstId>), k: Option<u64>) {
        let now = k.map_or(Told::Differs, |k| Told::Always(k & 1 != 0));
        self.told.entry(at).and_modify(|t| if *t != now { *t = Told::Differs }).or_insert(now);
    }
}

pub fn walks(m: &Module, f: &Function, inputs: &[Input], lanes: u32, puts: &str) -> Option<Walks> {
    let lane = f.blocks[Function::ENTRY].params.iter().zip(inputs).find(|x| *x.1 == Input::Lane).map(|x| *x.0)?;
    if lanes == 0 || lanes > MOST_LANES {
        return None;
    }
    let cfg = Cfg::compute(f);
    let starts: Vec<(Block, Target)> = cfg.rpo.iter().filter_map(|b| Some((*b, body_of(m, f, *b)?))).collect();
    if starts.is_empty() {
        return None;
    }
    let lost = meet::doomed(f, &cfg);
    let ends = Ends::of(f, &cfg.rpo, &|b| lost[b.0 as usize]);
    let mut after = vec![Function::ENTRY];
    for &b in cfg.rpo.iter().filter(|b| f.blocks[**b].insts.iter().any(|i| is_meeting(m, &f.insts[*i].op))) {
        f.successors(b, |t| after.push(t.block));
    }
    let outside = reached(m, f, after, |from, to| body_of(m, f, from).is_none_or(|t| t.block != to));
    let mut w = Walker { m, f, ends, lost, puts, lane, values: vec![Seen::Not; f.values.len()], asked: vec![], left: 0 };
    let mut phases = vec![];
    let mut left = MOST_STEPS * 2;
    for (_, start) in starts {
        let inside = reached(m, f, vec![start.block], |_, _| true);
        let mut phase = Phase { inside, written: vec![], told: FxHashMap::default(), passed_by: FxHashSet::default(), unknown: FxHashSet::default(), is_whole: true };
        w.left = left.min(MOST_STEPS);
        let before = w.left;
        phase.is_whole = w.walk(start, 0, &mut phase).is_some() && phase.tells(f, &w.lost) && (1..lanes).all(|k| w.walk(start, k, &mut phase).is_some());
        left -= before - w.left;
        phases.push(phase);
    }
    Some(Walks { phases, outside })
}

impl Walks {
    fn is_covered(&self, b: Block) -> bool {
        let at = b.0 as usize;
        !self.outside[at] && self.phases.iter().any(|p| p.inside[at]) && self.phases.iter().all(|p| p.is_whole || !p.inside[at])
    }
    fn knows(&self, sites: &[(Block, InstId)]) -> bool {
        sites.iter().all(|s| self.is_covered(s.0) && !self.phases.iter().any(|p| p.unknown.contains(&s.1)))
    }
    pub fn tell_lanes_apart(&self, sites: &[(Block, InstId)]) -> bool {
        self.knows(sites) && self.phases.iter().all(|p| {
            let mut held: FxHashMap<u32, u32> = FxHashMap::default();
            p.written.iter().filter(|w| sites.iter().any(|s| s.1 == w.0)).all(|(_, lane, place)| *held.entry(*place).or_insert(*lane) == *lane)
        })
    }
    pub fn fill(&self, sites: &[(Block, InstId)], count: u32) -> bool {
        if sites.is_empty() || !self.knows(sites) {
            return false;
        }
        let own: Vec<&Phase> = self.phases.iter().filter(|p| sites.iter().any(|s| p.inside[s.0.0 as usize])).collect();
        let [p] = own[..] else { return false };
        let mut held = vec![false; count as usize];
        let written = p.written.iter().filter(|w| sites.iter().any(|s| s.1 == w.0));
        written.for_each(|(_, _, place)| if let Some(x) = held.get_mut(*place as usize) { *x = true });
        held.iter().all(|x| *x)
    }
    pub fn drop_checks(&self, f: &mut Function) {
        let lost = meet::doomed(f, &Cfg::compute(f));
        let mut always: FxHashMap<(Block, Option<InstId>), Told> = FxHashMap::default();
        for (at, told) in self.phases.iter().flat_map(|p| &p.told) {
            always.entry(*at).and_modify(|t| if t != told { *t = Told::Differs }).or_insert(*told);
        }
        let mut gone: FxHashSet<InstId> = FxHashSet::default();
        for ((b, i), told) in always {
            let Told::Always(holds) = told else { continue };
            if !self.is_covered(b) || self.phases.iter().any(|p| p.passed_by.contains(&b)) {
                continue;
            }
            match (i, f.blocks[b].term) {
                (Some(i), _) if holds => _ = gone.insert(i),
                (None, Term::Br { then, els, .. }) => {
                    let (to, other) = if holds { (then, els) } else { (els, then) };
                    if lost[other.block.0 as usize] {
                        f.blocks[b].term = Term::Jump(to);
                    }
                }
                _ => {}
            }
        }
        f.blocks.iter_mut().for_each(|b| b.insts.retain(|i| !gone.contains(i)));
    }
}
