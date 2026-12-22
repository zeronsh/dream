use crate::clone::Cloner;
use crate::edit::Emitter;
use crate::fold;
use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, FxHashSet, List};
use dream_ir::cfg::Cfg;
use dream_ir::*;
use std::ops::Range;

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

struct Rest {
    rest: Block,
    from: usize,
    last: usize,
}

type Most = FxHashMap<Value, Vec<(Block, u64)>>;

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
    cfg: &'a Cfg,
    known: Most,
    changed: bool,
}

impl Join<'_> {
    fn block(&mut self, home: Block) {
        let (mut b, mut at) = (home, 0);
        let mut group: Vec<Guard> = vec![];
        let mut told_inside: Vec<(usize, Inst)> = vec![];
        loop {
            let i = self.f.blocks[b].insts.get(at).copied();
            let op = i.map(|i| self.f.insts[i].op);
            let next = i.and_then(|i| guard(self.f, i, at));
            let goes_on = match (op, next) {
                (Some(_), Some(g)) => group.last().is_none_or(|l| l.root == g.root),
                (Some(Inst::Assume(_) | Inst::Valid(..)), _) => true,
                (Some(op), None) => !op.has_effect(),
                (None, _) => false,
            };
            if !goes_on && !group.is_empty() {
                let joined = self.close(home, b, &group);
                group.clear();
                let passed = joined.as_ref().map_or(at, |j| j.last);
                told_inside.drain(..).filter(|t| t.0 < passed).for_each(|(_, op)| note_facts(self.f, op, home, &mut self.known));
                if let Some(j) = joined {
                    (b, at) = (j.rest, j.from);
                    continue;
                }
            }
            let Some(op) = op else { return };
            if group.is_empty() {
                note_facts(self.f, op, home, &mut self.known);
            } else if matches!(op, Inst::Assume(_)) {
                told_inside.push((at, op));
            }
            group.extend(next);
            at += 1;
        }
    }

    fn close(&mut self, home: Block, b: Block, group: &[Guard]) -> Option<Rest> {
        let bits = self.f.ty(group[0].root).scalar_bits();
        for first in 0..group.len().saturating_sub(1) {
            let mut all = Arc { from: 0, len: 1u128 << bits };
            let mut best = None;
            for (k, g) in group.iter().enumerate().skip(first) {
                match g.limit {
                    Limit::Within(a) => match meet(all, a, bits) {
                        Some(m) if m.len > 0 => all = m,
                        _ => break,
                    },
                    Limit::Below(n) => {
                        if k > first && refuses(all, g.offset, most(self.f, self.cfg, &self.known, home, n), bits) {
                            best = Some((k, Joined { offset: g.offset, limit: g.limit }));
                        }
                        break;
                    }
                }
                if k > first && all.len < 1u128 << bits {
                    best = Some((k, Joined { offset: all.from.wrapping_neg() & fold::mask(bits), limit: Limit::Within(all) }));
                }
            }
            if let Some((last, joined)) = best {
                if let Some(rest) = self.join(b, &group[first..=last], joined) {
                    return Some(rest);
                }
            }
        }
        None
    }

    fn needed(&self, b: Block, span: Range<usize>, guards: &[Guard]) -> Option<Vec<InstId>> {
        let f = &*self.f;
        let mut wanted: FxHashSet<Value> = FxHashSet::default();
        let mut found = vec![];
        for at in span.rev() {
            let i = f.blocks[b].insts[at];
            let guards_here = guards.iter().any(|g| g.at == at);
            if !guards_here && !f.insts[i].results().any(|r| wanted.contains(&r)) {
                continue;
            }
            let op = f.insts[i].op;
            if !guards_here && (op.has_effect() || op.may_ub() || op.reads_mem()) {
                return None;
            }
            f.operands(&op, |v| {
                wanted.insert(v);
            });
            found.push(i);
        }
        found.reverse();
        Some(found)
    }

    fn join(&mut self, b: Block, guards: &[Guard], joined: Joined) -> Option<Rest> {
        let (first, last) = (guards[0].at, guards[guards.len() - 1].at);
        let again = self.needed(b, first..last + 1, guards)?;
        if let Limit::Below(n) = joined.limit {
            let later = &self.f.blocks[b].insts[first..=last];
            if later.iter().any(|i| self.f.insts[*i].results().any(|r| r == n)) {
                return None;
            }
        }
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
        let end = match joined.limit {
            Limit::Below(n) => n,
            Limit::Within(a) => e.constant(ty, a.len as u64),
        };
        let cond = e.emit(Inst::Cmp(Cc::Ult, moved, end));
        let out = std::mem::take(&mut e.out);
        let leaves = std::mem::take(&mut e.leaves);
        self.f.blocks[b].insts.extend(out);
        let mut cloner = Cloner::default();
        let copies: Vec<InstId> = again.iter().map(|i| cloner.inst(self.f, *i)).collect();
        let mut gone = 0;
        for g in guards.iter().rev() {
            let k = g.at - first;
            match self.f.insts[later[k]].op {
                Inst::Ck(op, x, y) => self.f.insts[later[k]].op = Inst::Bin(op.wrapping(), x, y),
                _ => {
                    later.remove(k);
                    gone += 1;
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
        Some(Rest { rest, from: last + 1 - first - gone, last })
    }
}

fn run(body: &mut Body) -> Change {
    let guards = |b: &BlockData| b.insts.iter().filter(|i| matches!(body.f.insts[**i].op, Inst::Check(..) | Inst::Ck(..))).count() > 1;
    if !body.f.blocks.iter().any(guards) {
        return Change::None;
    }
    let cfg = body.cfg();
    let mut j = Join { f: &mut body.f, cfg: &cfg, known: Most::default(), changed: false };
    for &b in &cfg.rpo {
        j.block(b);
    }
    Change::cfg(j.changed)
}
