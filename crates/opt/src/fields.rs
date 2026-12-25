use crate::bytes::{Place, place};
use crate::loops::licm::speculative;
use crate::pm::{Body, Change, Pass};
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub const JOIN_FIELDS: Pass = Pass { name: "join-fields", run };

const MOST_BYTES: usize = 128;
const MOST_TESTS: usize = 32;
const MOST_ABOVE: usize = 8;
const MOST_EMPTY: usize = 4;
const VECTOR_BYTES: u32 = 16;

#[derive(Clone, Copy)]
struct Test {
    sides: [Place; 2],
    size: u32,
    lane: Option<Type>,
    at: Block,
    same: Target,
    other: Target,
    chosen: Option<Chosen>,
}

#[derive(Clone, Copy)]
struct Chosen {
    ty: Type,
    mem: Mem,
    asked: Value,
    when: bool,
    hint: Hint,
}

#[derive(Clone, Copy)]
struct Known {
    from: Place,
    len: u64,
    step: usize,
}

struct Run {
    first: Test,
    len: usize,
    members: Vec<usize>,
    head: usize,
}

fn turned(hint: Hint) -> Hint {
    match hint {
        Hint::None => Hint::None,
        Hint::Likely => Hint::Unlikely,
        Hint::Unlikely => Hint::Likely,
    }
}

fn is_quiet(op: &Inst) -> bool {
    matches!(op, Inst::Check(..) | Inst::Ck(..) | Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_)) || !op.writes_mem() && !op.has_effect()
}

fn is_plain_load(op: &Inst) -> bool {
    matches!(op, Inst::Load(ty, .., m) if (ty.is_int() || ty.is_ptr() || ty.is_float()) && !ty.is_vector() && !m.has(Mem::VOLATILE | Mem::NONTEMPORAL | Mem::AHEAD))
}

fn known_len(f: &Function, n: Value) -> Option<u32> {
    f.as_iconst(n).filter(|n| (1..=MOST_BYTES as i64).contains(n)).map(|n| n as u32)
}

struct Compared {
    by: [InstId; 2],
    sides: [Place; 2],
    size: u32,
    lane: Option<Type>,
    same: Target,
    other: Target,
}

fn compares(f: &Function, b: Block) -> Option<Compared> {
    let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
    let Def::Inst(by, _) = f.values[cond].def else { return None };
    match f.insts[by].op {
        op @ (Inst::Cmp(Cc::Eq | Cc::Ne, x, y) | Inst::Fcmp(Fcc::Eq | Fcc::Ne, x, y)) => {
            let load = |v: Value| match f.values[v].def {
                Def::Inst(i, _) if is_plain_load(&f.insts[i].op) => match f.insts[i].op {
                    Inst::Load(ty, p, off, _) => Some((i, place(f, p, off), ty.bytes())),
                    _ => None,
                },
                _ => None,
            };
            let ((i, p, size), (j, q, _)) = (load(x)?, load(y)?);
            let (same, other) = if matches!(op, Inst::Cmp(Cc::Eq, ..) | Inst::Fcmp(Fcc::Eq, ..)) { (then, els) } else { (els, then) };
            Some(Compared { by: [i, j], sides: [p, q], size, lane: Some(f.ty(x)).filter(|t| t.is_float()), same, other })
        }
        Inst::MemEq(p, q, n) => Some(Compared { by: [by; 2], sides: [place(f, p, 0), place(f, q, 0)], size: known_len(f, n)?, lane: None, same: then, other: els }),
        _ => None,
    }
}

struct Chain<'a> {
    f: &'a Function,
    cfg: &'a Cfg,
    seen: Vec<InstId>,
    known: Vec<Known>,
}

impl Chain<'_> {
    fn note(&mut self, b: Block, step: usize) {
        for i in &self.f.blocks[b].insts {
            match self.f.insts[*i].op {
                Inst::Valid(p, n, size) if let Some(n) = self.f.as_iconst(n).filter(|n| (1..1 << 20).contains(n)) => self.known.push(Known { from: place(self.f, p, 0), len: n as u64 * size as u64, step }),
                Inst::Load(ty, p, off, _) if is_plain_load(&self.f.insts[*i].op) => {
                    self.known.push(Known { from: place(self.f, p, off), len: ty.bytes() as u64, step });
                    self.seen.push(*i);
                }
                Inst::MemEq(p, q, n) if let Some(n) = known_len(self.f, n) => {
                    self.known.extend([p, q].map(|p| Known { from: place(self.f, p, 0), len: n as u64, step }));
                    self.seen.push(*i);
                }
                op if !is_quiet(&op) => {
                    self.seen.clear();
                    self.known.clear();
                }
                _ => {}
            }
        }
    }
    fn test(&self, b: Block) -> Option<Test> {
        let c = compares(self.f, b)?;
        c.by.iter().all(|i| self.seen.contains(i)).then_some(Test { sides: c.sides, size: c.size, lane: c.lane, at: b, same: c.same, other: c.other, chosen: None })
    }
    fn choice(&self, b: Block) -> Option<Test> {
        let f = self.f;
        let Term::Br { cond, then, els, hint: Hint::None } = f.blocks[b].term else { return None };
        let has_asked = |t: Target| t.args.is_empty() && self.cfg.preds[t.block][..] == [b] && compares(f, t.block).is_some();
        let (arm, past) = if has_asked(then) { (then, els) } else { (els, then) };
        if !has_asked(arm) || !past.args.is_empty() || !self.is_calm(arm.block) || !self.is_calm(past.block) {
            return None;
        }
        let c = compares(f, arm.block)?;
        let here = |i: &InstId| self.seen.contains(i) || f.blocks[arm.block].insts.contains(i);
        let mut from = self.cfg.preds[past.block].to_vec();
        from.sort_unstable();
        let mut both = [b, arm.block];
        both.sort_unstable();
        if c.by[0] == c.by[1] || !c.by.iter().all(here) || c.same != past || from[..] != both {
            return None;
        }
        let (Inst::Load(ty, _, _, mem), Inst::Load(_, _, _, too)) = (f.insts[c.by[0]].op, f.insts[c.by[1]].op) else { return None };
        let Term::Br { then: yes, hint, .. } = f.blocks[arm.block].term else { return None };
        let hint = if yes == c.same { hint } else { turned(hint) };
        let mem = Mem { align_log2: mem.align_log2.min(too.align_log2), ..mem };
        let chosen = Chosen { ty, mem, asked: cond, when: arm.block == then.block, hint };
        Some(Test { sides: c.sides, size: c.size, lane: c.lane, at: b, same: past, other: c.other, chosen: Some(chosen) })
    }
    fn is_calm(&self, b: Block) -> bool {
        let bd = &self.f.blocks[b];
        bd.params.is_empty() && bd.insts.iter().all(|i| is_quiet(&self.f.insts[*i].op) && !matches!(self.f.insts[*i].op, Inst::Check(..) | Inst::Ck(..)))
    }
    fn follows(&self, last: &Test, b: Block) -> bool {
        b != last.other.block && self.cfg.preds[b].len() == 1 + last.chosen.is_some() as usize && self.is_calm(b)
    }
    fn ends(&self, mut t: Target) -> Target {
        for _ in 0..MOST_EMPTY {
            let b = &self.f.blocks[t.block];
            match b.term {
                Term::Jump(next) if b.params.is_empty() && b.insts.is_empty() => t = next,
                _ => break,
            }
        }
        t
    }
    fn goes_alike(&self, a: Target, b: Target) -> bool {
        let (a, b) = (self.ends(a), self.ends(b));
        a.block == b.block && self.f.vals[a.args] == self.f.vals[b.args]
    }

    fn may_read(&self, from: Place, len: usize, step: usize) -> bool {
        let given = match self.f.values[from.base()].def {
            Def::Param(b, k) if b == Block(0) && from.index().is_none() => self.f.sig.params.get(k as usize).map_or(0, |p| p.deref as i64),
            _ => 0,
        };
        let mut at = 0;
        while at < len {
            let here = from.beyond(at as i64);
            if here.at() >= 0 && here.at() < given {
                at += (given - here.at()) as usize;
                continue;
            }
            let left = |k: &Known| here.beyond(k.from.at() - here.at()) == k.from && (k.from.at()..k.from.at().saturating_add(k.len as i64)).contains(&here.at());
            let Some(k) = self.known.iter().find(|k| k.step <= step && left(k)) else { return false };
            at += (k.from.at() + k.len as i64 - here.at()) as usize;
        }
        true
    }
}

fn tests(f: &Function, cfg: &Cfg, b: Block, has_vectors: bool) -> Option<(Vec<Test>, Vec<Run>)> {
    let mut chain = Chain { f, cfg, seen: vec![], known: vec![] };
    let mut above = vec![];
    let mut at = b;
    while above.len() < MOST_ABOVE
        && let [p] = cfg.preds[at][..]
        && p != b
        && !above.contains(&p)
        && !matches!(f.blocks[p].term, Term::Invoke { .. })
    {
        at = p;
        above.push(at);
    }
    for a in above.into_iter().rev() {
        chain.note(a, 0);
    }
    chain.note(b, 0);
    let mut found = vec![chain.test(b)?];
    while found.len() < MOST_TESTS {
        let last = found[found.len() - 1];
        let next = last.same.block;
        if found.iter().any(|t| t.at == next) || !chain.follows(&last, next) {
            break;
        }
        chain.note(next, found.len());
        match chain.test(next).or_else(|| chain.choice(next)) {
            Some(t) if chain.goes_alike(t.other, last.other) && !found.iter().any(|x| x.at == t.same.block) => found.push(t),
            _ => break,
        }
    }
    let first = found[0].sides;
    let near = |p: Place, q: Place| q.beyond(p.at() - q.at()) == p;
    for t in &mut found {
        if !near(t.sides[0], first[0]) && near(t.sides[1], first[0]) {
            t.sides.swap(0, 1);
        }
    }
    let gap = |t: &Test| t.sides[1].at().wrapping_sub(t.sides[0].at());
    let mut left: Vec<usize> = (0..found.len()).filter(|k| near(found[*k].sides[0], first[0]) && near(found[*k].sides[1], first[1]) && gap(&found[*k]) == gap(&found[0])).collect();
    let may_ask = |k: &usize| found[*k].chosen.is_some() && found[*k].sides.iter().all(|p| p.address().is_some() && chain.may_read(*p, found[*k].size as usize, *k));
    let choices: Vec<usize> = left.iter().copied().filter(may_ask).collect();
    left.retain(|k| found[*k].chosen.is_none() && (found[*k].lane.is_none() || has_vectors));
    left.sort_by_key(|k| (found[*k].lane.map_or(0, |t| t.bytes()), found[*k].sides[0].at()));
    let mut runs: Vec<Run> = vec![];
    for k in left {
        let t = found[k];
        match runs.last_mut() {
            Some(r) if r.first.lane == t.lane && r.first.sides[0].at() + r.len as i64 == t.sides[0].at() && r.len + t.size as usize <= MOST_BYTES => {
                r.len += t.size as usize;
                r.head = r.head.min(k);
                r.members.push(k);
            }
            _ => runs.push(Run { first: t, len: t.size as usize, members: vec![k], head: k }),
        }
    }
    let pieces = |n: usize| if n.is_power_of_two() && n <= 8 { 1 } else { 1 + n.div_ceil(32) };
    let apart = |r: &Run| r.members.iter().map(|k| pieces(found[*k].size as usize)).sum::<usize>();
    let is_worth_it = |r: &Run| match r.first.lane {
        Some(_) => r.members.len() > 1 && r.len >= VECTOR_BYTES as usize,
        None => r.members.len() > 1 && pieces(r.len) < apart(r),
    };
    runs.retain(|r| is_worth_it(r) && r.first.sides.iter().all(|p| p.address().is_some() && chain.may_read(*p, r.len, r.head)));
    for (k, t) in found.iter_mut().enumerate() {
        t.chosen = t.chosen.filter(|_| choices.contains(&k));
    }
    (!runs.is_empty() || !choices.is_empty()).then_some((found, runs))
}

fn run(body: &mut Body) -> Change {
    if body.f.blocks.iter_enumerated().filter(|(b, _)| compares(&body.f, *b).is_some()).nth(1).is_none() {
        return Change::None;
    }
    let cfg = body.cfg();
    let has_vectors = body.cpu().has_vectors();
    let f = &mut body.f;
    let mut done = vec![false; f.blocks.len()];
    let mut changed = false;
    for &b in &cfg.rpo {
        if done[b.0 as usize] || compares(f, b).is_none() {
            continue;
        }
        let Some((found, runs)) = tests(f, &cfg, b, has_vectors) else { continue };
        for t in &found {
            done[t.at.0 as usize] = true;
        }
        for r in runs {
            let head = found[r.head];
            let Term::Br { cond, hint, .. } = f.blocks[head.at].term else { unreachable!() };
            let Def::Inst(from, _) = f.values[cond].def else { unreachable!() };
            let span = f.spans[from];
            let pointer = f.ty(r.first.sides[0].base());
            let mut add = |op: Inst, ty: Type| {
                let i = f.make_inst(op, &[ty], span);
                f.blocks[head.at].insts.push(i);
                f.insts[i].first
            };
            let [p, q] = r.first.sides.map(|p| add(p.address().unwrap(), pointer));
            let same = match r.first.lane {
                None => {
                    let n = add(Inst::Iconst(Type::I64, r.len as i64), Type::I64);
                    add(Inst::MemEq(p, q, n), Type::B1)
                }
                Some(ty) => {
                    let lanes = VECTOR_BYTES / ty.bytes();
                    let wide = ty.vec(lanes);
                    let mut all = Value::NONE;
                    for at in (0..r.len as u32).step_by(VECTOR_BYTES as usize) {
                        let at = at.min(r.len as u32 - VECTOR_BYTES) as i32;
                        let [x, y] = [p, q].map(|p| add(Inst::Load(wide, p, at, Mem::align(1)), wide));
                        let equal = add(Inst::Fcmp(Fcc::Eq, x, y), wide.mask());
                        all = if all.is_none() { equal } else { add(Inst::Bin(BinOp::And, all, equal), wide.mask()) };
                    }
                    let bits = add(Inst::Un(UnOp::MoveMask, all), Type::I32);
                    let full = add(Inst::Iconst(Type::I32, (1 << lanes) - 1), Type::I32);
                    add(Inst::Cmp(Cc::Eq, bits, full), Type::B1)
                }
            };
            for k in r.members {
                let t = found[k];
                f.blocks[t.at].term = Term::Jump(t.same);
            }
            let hint = if matches!(f.def_inst(cond), Some(Inst::Cmp(Cc::Ne, ..) | Inst::Fcmp(Fcc::Ne, ..))) { turned(hint) } else { hint };
            f.blocks[head.at].term = Term::Br { cond: same, then: head.same, els: head.other, hint };
        }
        for t in &found {
            let Some(c) = t.chosen else { continue };
            let span = f.blocks[t.at].term_span;
            let pointer = f.ty(t.sides[0].base());
            let mut add = |op: Inst, ty: Type| {
                let i = f.make_inst(op, &[ty], span);
                f.blocks[t.at].insts.push(i);
                f.insts[i].first
            };
            let [x, y] = t.sides.map(|p| {
                let p = add(p.address().unwrap(), pointer);
                add(Inst::Load(c.ty, p, 0, speculative(c.mem)), c.ty)
            });
            let equal = add(if c.ty.is_float() { Inst::Fcmp(Fcc::Eq, x, y) } else { Inst::Cmp(Cc::Eq, x, y) }, Type::B1);
            let passes = if c.when { add(Inst::Un(UnOp::Not, c.asked), Type::B1) } else { c.asked };
            let cond = add(Inst::Bin(BinOp::Or, passes, equal), Type::B1);
            f.blocks[t.at].term = Term::Br { cond, then: t.same, els: t.other, hint: c.hint };
        }
        changed = true;
    }
    Change::cfg(changed)
}
