use crate::clone::Cloner;
use crate::edit::Emitter;
use crate::facts::{Fact, transfer};
use crate::fold;
use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, FxHashSet, List};
use dream_ir::cfg::Cfg;
use dream_ir::claims::Claims;
use dream_ir::*;

const FARTHEST: usize = 48;
const REPLAYED_FOR_EACH: usize = 5;
const DEPTH_OF_RANGES: u32 = 4;

pub const JOIN_GUARDS: Pass = Pass { name: "join-guards", run };

#[derive(Clone, Copy, PartialEq, Debug)]
struct Arc {
    from: u64,
    len: u128,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Limit {
    Within(Arc),
    Below(Value),
    UpTo(Value),
}

#[derive(Clone, Copy, Debug)]
struct Guard {
    at: usize,
    root: Value,
    offset: u64,
    limit: Limit,
}

#[derive(Clone, Copy, Debug)]
struct Joined {
    offset: u64,
    limit: Limit,
}

type Most = FxHashMap<Value, Vec<(Block, u64)>>;
type Passed = FxHashMap<Value, Vec<(Block, Arc)>>;

fn meet(a: Arc, b: Arc, bits: u32) -> Option<Arc> {
    let whole = 1u128 << bits;
    if a.len == whole {
        return Some(b);
    }
    let start = (b.from.wrapping_sub(a.from) & fold::mask(bits)) as u128;
    let first = (start < a.len).then(|| (start, a.len.min(start + b.len)));
    let second = (start + b.len > whole).then(|| (0, a.len.min(start + b.len - whole)));
    let (from, to) = match (first, second) {
        (Some(x), None) | (None, Some(x)) => x,
        (Some(x), Some(y)) if y.1 >= x.0 => (y.0, x.1.max(y.1)),
        _ => return None,
    };
    Some(Arc { from: a.from.wrapping_add(from as u64) & fold::mask(bits), len: to - from })
}

fn origin(f: &Function, mut v: Value) -> (Value, u64) {
    let mut offset = 0u64;
    for _ in 0..16 {
        let (x, k, up) = match f.def_inst(v) {
            Some(Inst::Bin(BinOp::Add, x, k) | Inst::Ck(CkOp::UAdd | CkOp::SAdd, x, k)) => (x, k, true),
            Some(Inst::Bin(BinOp::Sub, x, k) | Inst::Ck(CkOp::USub | CkOp::SSub, x, k)) => (x, k, false),
            _ => break,
        };
        let Some(k) = f.as_iconst(k) else { break };
        offset = if up { offset.wrapping_add(k as u64) } else { offset.wrapping_sub(k as u64) };
        v = x;
    }
    (v, offset & fold::mask(f.ty(v).scalar_bits()))
}

fn allowed_by_step(op: CkOp, k: u64, bits: u32) -> Option<Arc> {
    let (whole, least) = (1u128 << bits, 1u64 << (bits - 1));
    let negative = k >> (bits - 1) & 1 == 1;
    let back = k.wrapping_neg() & fold::mask(bits);
    Some(match (op, negative) {
        (CkOp::UAdd, _) => Arc { from: 0, len: whole - k as u128 },
        (CkOp::USub, _) => Arc { from: k, len: whole - k as u128 },
        (CkOp::SAdd, false) => Arc { from: least, len: whole - k as u128 },
        (CkOp::SAdd, true) => Arc { from: least.wrapping_add(back) & fold::mask(bits), len: whole - back as u128 },
        (CkOp::SSub, false) => Arc { from: least.wrapping_add(k) & fold::mask(bits), len: whole - k as u128 },
        (CkOp::SSub, true) => Arc { from: least, len: whole - back as u128 },
        _ => return None,
    })
}

fn allowed_by_test(cc: Cc, k: u64, bits: u32) -> Option<Arc> {
    let (whole, least) = (1u128 << bits, 1u64 << (bits - 1));
    let above = |k: u64| (k.wrapping_sub(least) & fold::mask(bits)) as u128;
    Some(match cc {
        Cc::Ult => Arc { from: 0, len: k as u128 },
        Cc::Ule => Arc { from: 0, len: k as u128 + 1 },
        Cc::Uge => Arc { from: k, len: whole - k as u128 },
        Cc::Ugt => Arc { from: k.wrapping_add(1) & fold::mask(bits), len: whole - k as u128 - 1 },
        Cc::Slt => Arc { from: least, len: above(k) },
        Cc::Sle => Arc { from: least, len: above(k) + 1 },
        Cc::Sge => Arc { from: k, len: whole - above(k) },
        Cc::Sgt => Arc { from: k.wrapping_add(1) & fold::mask(bits), len: whole - above(k) - 1 },
        Cc::Ne => Arc { from: k.wrapping_add(1) & fold::mask(bits), len: whole - 1 },
        Cc::Eq => Arc { from: k, len: 1 },
    })
}

fn guard(f: &Function, i: InstId, at: usize) -> Option<Guard> {
    let scalar = |v: Value| f.ty(v).is_int() && !f.ty(v).is_vector() && f.ty(v) != Type::B1;
    let (v, limit) = match f.insts[i].op {
        Inst::Ck(op, x, k) if scalar(x) => {
            let bits = f.ty(x).scalar_bits();
            (x, Limit::Within(allowed_by_step(op, f.as_iconst(k)? as u64 & fold::mask(bits), bits)?))
        }
        Inst::Check(c, _) => match f.def_inst(c)? {
            Inst::Cmp(cc, x, y) if scalar(x) => {
                let bits = f.ty(x).scalar_bits();
                match (f.as_iconst(y), f.as_iconst(x)) {
                    (Some(k), _) => (x, Limit::Within(allowed_by_test(cc, k as u64 & fold::mask(bits), bits)?)),
                    (_, Some(k)) => (y, Limit::Within(allowed_by_test(cc.swap(), k as u64 & fold::mask(bits), bits)?)),
                    _ if cc == Cc::Ult => (x, Limit::Below(y)),
                    _ if cc == Cc::Ugt => (y, Limit::Below(x)),
                    _ if cc == Cc::Ule => (x, Limit::UpTo(y)),
                    _ if cc == Cc::Uge => (y, Limit::UpTo(x)),
                    _ => return None,
                }
            }
            _ => return None,
        },
        _ => return None,
    };
    let (root, offset) = origin(f, v);
    if f.as_iconst(root).is_some() {
        return None;
    }
    let limit = match limit {
        Limit::Within(a) => Limit::Within(Arc { from: a.from.wrapping_sub(offset) & fold::mask(f.ty(v).scalar_bits()), len: a.len }),
        l => l,
    };
    Some(Guard { at, root, offset, limit })
}

fn most(f: &Function, cfg: &Cfg, known: &Most, b: Block, n: Value) -> u64 {
    let bits = f.ty(n).scalar_bits();
    let by_kind = match f.def_inst(n) {
        Some(Inst::Cast(CastOp::Zext, _, x)) => fold::mask(f.ty(x).scalar_bits()),
        _ => fold::mask(bits),
    };
    let told = known.get(&n).into_iter().flatten().filter(|k| cfg.dominates(k.0, b)).map(|k| k.1);
    told.fold(by_kind, u64::min)
}

fn range_of(f: &Function, v: Value, depth: u32) -> Fact {
    let ty = f.ty(v);
    if !Fact::tracks(ty) || depth == 0 {
        return Fact::top(ty);
    }
    if let Some(k) = f.as_iconst(v) {
        return Fact::constant(ty, k as u64 & fold::mask(ty.scalar_bits()));
    }
    match f.def_inst(v) {
        Some(op) => transfer(f, &op, ty, |x| range_of(f, x, depth - 1)),
        None => Fact::top(ty),
    }
}

fn signed(offset: u64, bits: u32) -> i128 {
    let up = 64 - bits;
    ((offset << up) as i64 >> up) as i128
}

fn stays_whole(a: Arc, offset: u64, bits: u32) -> bool {
    let whole = 1i128 << bits;
    let (first, end) = (a.from as i128, a.from as i128 + a.len as i128);
    let by = signed(offset, bits);
    end <= whole && first + by >= 0 && end + by <= whole
}

fn refuses(a: Arc, offset: u64, most: u64, bits: u32) -> bool {
    let left_out = (1u128 << bits) - a.len;
    let first = a.from.wrapping_add(a.len as u64).wrapping_add(offset) & fold::mask(bits);
    left_out == 0 || first >= most && first as u128 + left_out <= 1u128 << bits
}

fn note_facts(f: &Function, op: Inst, b: Block, known: &mut Most) {
    let Inst::Assume(c) = op else { return };
    let Some(Inst::Cmp(cc, x, y)) = f.def_inst(c) else { return };
    let (n, k, cc) = match (f.as_iconst(x), f.as_iconst(y)) {
        (None, Some(k)) => (x, k, cc),
        (Some(k), None) => (y, k, cc.swap()),
        _ => return,
    };
    if f.ty(n).is_vector() || !f.ty(n).is_int() {
        return;
    }
    let k = k as u64 & fold::mask(f.ty(n).scalar_bits());
    match cc {
        Cc::Ule => known.entry(n).or_default().push((b, k)),
        Cc::Ult if k > 0 => known.entry(n).or_default().push((b, k - 1)),
        _ => {}
    }
}

struct Join<'a> {
    f: &'a mut Function,
    claims: Claims,
    cfg: &'a Cfg,
    known: Most,
    passed: Passed,
    changed: bool,
}

struct Group {
    guards: Vec<Guard>,
    joined: Joined,
}

fn may_lie_between(op: &Inst) -> bool {
    match op {
        Inst::Store(_, _, _, m) => !m.has(Mem::VOLATILE),
        Inst::Check(..) | Inst::Ck(..) | Inst::Assume(_) | Inst::Valid(..) => true,
        op => !op.has_effect(),
    }
}

impl Join<'_> {
    fn block(&mut self, home: Block) {
        let (mut b, mut at) = (home, 0);
        while let Some(i) = self.f.blocks[b].insts.get(at).copied() {
            if let Some(g) = guard(self.f, i, at) {
                if let Some(rest) = self.group(home, b, g).and_then(|group| self.join(b, &group)) {
                    self.note_passed(home, &rest.1);
                    (b, at) = (rest.0, 0);
                    continue;
                }
                self.note_passed(home, &[g]);
            }
            note_facts(self.f, self.f.insts[i].op, home, &mut self.known);
            at += 1;
        }
    }

    fn note_passed(&mut self, home: Block, guards: &[Guard]) {
        for g in guards {
            let bits = self.f.ty(g.root).scalar_bits();
            let arc = match g.limit {
                Limit::Within(a) => a,
                Limit::Below(n) | Limit::UpTo(n) => {
                    let most = most(self.f, self.cfg, &self.known, home, n);
                    let len = most as u128 + matches!(g.limit, Limit::UpTo(_)) as u128;
                    if len == 0 || len >= 1u128 << bits {
                        continue;
                    }
                    Arc { from: g.offset.wrapping_neg() & fold::mask(bits), len }
                }
            };
            self.passed.entry(g.root).or_default().push((home, arc));
        }
    }

    fn reach(&self, home: Block, root: Value) -> Arc {
        let bits = self.f.ty(root).scalar_bits();
        let r = range_of(self.f, root, DEPTH_OF_RANGES);
        let start = if r.is_empty() { Arc { from: 0, len: 1u128 << bits } } else { Arc { from: r.umin, len: (r.umax - r.umin) as u128 + 1 } };
        let passed = self.passed.get(&root).into_iter().flatten().filter(|p| self.cfg.dominates(p.0, home));
        passed.fold(start, |a, p| meet(a, p.1, bits).filter(|m| m.len > 0).unwrap_or(a))
    }

    fn group(&self, home: Block, b: Block, first: Guard) -> Option<Group> {
        let mut same = vec![first];
        for (at, i) in self.f.blocks[b].insts.iter().enumerate().skip(first.at + 1).filter(|(_, i)| !self.claims.has(**i)).take(FARTHEST) {
            if !may_lie_between(&self.f.insts[*i].op) {
                break;
            }
            same.extend(guard(self.f, *i, at).filter(|g| g.root == first.root));
        }
        if same.len() < 2 {
            return None;
        }
        let bits = self.f.ty(first.root).scalar_bits();
        let reach = self.reach(home, first.root);
        let all = self.grow(home, &same, reach, bits);
        let tests: Vec<Guard> = same.iter().copied().filter(|g| !matches!(g.limit, Limit::Within(_))).collect();
        let only_tests = if tests.len() < same.len() && matches!(first.limit, Limit::Below(_) | Limit::UpTo(_)) { self.grow(home, &tests, reach, bits) } else { None };
        match (all, only_tests) {
            (Some(a), Some(b)) => Some(if b.guards.len() > a.guards.len() { b } else { a }),
            (a, b) => a.or(b),
        }
    }

    fn grow(&self, home: Block, same: &[Guard], reach: Arc, bits: u32) -> Option<Group> {
        let whole = 1u128 << bits;
        let mut all = Arc { from: 0, len: whole };
        let mut taken: Vec<Guard> = vec![];
        let mut farthest: Option<(Value, Guard)> = None;
        let mut best = None;
        let end = |g: &Guard| signed(g.offset, bits) + matches!(g.limit, Limit::Below(_)) as i128;
        for g in same {
            match g.limit {
                Limit::Within(a) => match meet(all, a, bits) {
                    Some(m) if m.len > 0 => all = m,
                    _ => break,
                },
                Limit::Below(n) | Limit::UpTo(n) => match farthest {
                    Some((limit, _)) if limit != n => continue,
                    Some((_, f)) if end(&f) >= end(g) => {}
                    _ => farthest = Some((n, *g)),
                },
            }
            taken.push(*g);
            if taken.len() < 2 {
                continue;
            }
            let joined = match farthest {
                Some((n, t)) => {
                    let most = most(self.f, self.cfg, &self.known, home, n);
                    let past = most as u128 + matches!(t.limit, Limit::UpTo(_)) as u128;
                    let left = meet(reach, all, bits);
                    let told = left == Some(reach) || past < whole && refuses(all, t.offset, past as u64, bits);
                    let tests = || taken.iter().filter(|g| !matches!(g.limit, Limit::Within(_)));
                    let one_test = tests().count() == 1;
                    let exact = left.is_some_and(|left| tests().all(|g| stays_whole(left, g.offset, bits)));
                    if !told || !one_test && !exact {
                        continue;
                    }
                    Joined { offset: t.offset, limit: t.limit }
                }
                None if all.len < whole => Joined { offset: all.from.wrapping_neg() & fold::mask(bits), limit: Limit::Within(all) },
                None => continue,
            };
            best = Some(Group { guards: taken.clone(), joined });
        }
        best
    }

    fn replayed(&self, b: Block, first: usize, last: usize, guards: usize) -> Option<Vec<InstId>> {
        let f = &*self.f;
        let mut wanted: FxHashSet<Value> = FxHashSet::default();
        let mut found = vec![];
        for i in f.blocks[b].insts[first..=last].iter().rev() {
            let op = f.insts[*i].op;
            let acts = matches!(op, Inst::Store(..) | Inst::Check(..) | Inst::Ck(..));
            if !acts && !f.insts[*i].results().any(|r| wanted.contains(&r)) {
                continue;
            }
            f.operands(&op, |v| {
                wanted.insert(v);
            });
            found.push(*i);
        }
        found.reverse();
        (found.len() <= guards * REPLAYED_FOR_EACH).then_some(found)
    }

    fn join(&mut self, b: Block, group: &Group) -> Option<(Block, Vec<Guard>)> {
        let Group { guards, joined } = group;
        let (first, last) = (guards[0].at, guards[guards.len() - 1].at);
        if let Limit::Below(n) | Limit::UpTo(n) = joined.limit {
            let later = &self.f.blocks[b].insts[first..=last];
            if later.iter().any(|i| self.f.insts[*i].results().any(|r| r == n)) {
                return None;
            }
        }
        let again = self.replayed(b, first, last, guards.len())?;
        let ty = self.f.ty(guards[0].root);
        let span = self.f.spans[self.f.blocks[b].insts[first]];
        let rest = self.f.add_block();
        let cold = self.f.add_block();
        let mut later = self.f.blocks[b].insts.split_off(first);
        let mut e = Emitter::new(self.f);
        e.span = span;
        let moved = if joined.offset == 0 {
            guards[0].root
        } else {
            let k = e.constant(ty, joined.offset);
            e.bin(BinOp::Add, guards[0].root, k)
        };
        let (cc, end) = match joined.limit {
            Limit::Below(n) => (Cc::Ult, n),
            Limit::UpTo(n) => (Cc::Ule, n),
            Limit::Within(a) => (Cc::Ult, e.constant(ty, a.len as u64)),
        };
        let cond = e.emit(Inst::Cmp(cc, moved, end));
        let out = std::mem::take(&mut e.out);
        let leaves = std::mem::take(&mut e.leaves);
        self.f.blocks[b].insts.extend(out);
        let mut cloner = Cloner::default();
        let copies: Vec<InstId> = again.iter().map(|i| cloner.inst(self.f, *i)).collect();
        for g in guards.iter().rev() {
            let k = g.at - first;
            match self.f.insts[later[k]].op {
                Inst::Ck(op, x, y) => self.f.insts[later[k]].op = Inst::Bin(op.wrapping(), x, y),
                _ => {
                    later.remove(k);
                }
            }
        }
        let (term, term_span) = (self.f.blocks[b].term, self.f.blocks[b].term_span);
        let to = |block| Target { block, args: List::EMPTY };
        self.f.blocks[b].term = Term::Br { cond, then: to(rest), els: to(cold), hint: Hint::Likely };
        self.f.blocks[b].term_span = span;
        let was_cold = self.f.blocks[b].cold;
        self.f.blocks[rest] = BlockData { params: vec![], insts: later, term, term_span, cold: was_cold };
        self.f.blocks[cold] = BlockData { params: vec![], insts: copies, term: Term::Unreachable, term_span: span, cold: true };
        self.f.blocks[Function::ENTRY].insts.splice(0..0, leaves);
        self.changed = true;
        Some((rest, guards.clone()))
    }
}

fn run(body: &mut Body) -> Change {
    let guards = |b: &BlockData| b.insts.iter().filter(|i| matches!(body.f.insts[**i].op, Inst::Check(..) | Inst::Ck(..))).count() > 1;
    if !body.f.blocks.iter().any(guards) {
        return Change::None;
    }
    let cfg = body.cfg();
    let mut j = Join { claims: Claims::of(&body.f), f: &mut body.f, cfg: &cfg, known: Most::default(), passed: Passed::default(), changed: false };
    for &b in &cfg.rpo {
        if !j.f.blocks[b].cold {
            j.block(b);
        }
    }
    Change::cfg(j.changed)
}
