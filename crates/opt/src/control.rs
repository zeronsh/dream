use crate::clone::Cloner;
use crate::edit::rename;
use crate::fan::Fans;
use crate::fold;
use crate::loops::licm::speculative;
use crate::pm::{Body, Change, ModCx, Pass};
use crate::simplify::is_leaf;
use crate::ssa;
use dream_base::{BitSet, FxHashMap, FxHashSet, List};
use dream_ir::cfg::Cfg;
use dream_ir::claims::{Asked, Claims};
use dream_ir::*;
use std::rc::Rc;

pub const CLEAN_CFG: Pass = Pass { name: "clean-cfg", run: clean };
pub const THREAD: Pass = Pass { name: "thread-jumps", run: |b| thread(b, false) };
pub const THREAD_DECIDED: Pass = Pass { name: "thread-decided", run: |b| thread(b, true) };
pub const IF_CONVERT: Pass = Pass { name: "if-convert", run: |b| if_convert(b, false) };
pub const IF_CONVERT_LATE: Pass = Pass { name: "if-convert-late", run: |b| if_convert(b, true) };
pub const FORM_SWITCHES: Pass = Pass { name: "form-switches", run: form_switches };
pub const MERGE_TAILS: Pass = Pass { name: "merge-tails", run: merge_tails };
pub const PART_WAYS: Pass = Pass { name: "part-ways", run: part_ways };

fn clean(body: &mut Body) -> Change {
    let mut changed = stop_after_noreturn(body) | branches_to_checks(&mut body.f) | cases_that_never_are(&mut body.f);
    if changed {
        body.invalidate(Change::Cfg);
    }
    if branches_to_absolutes(body) {
        body.invalidate(Change::Cfg);
        changed = true;
    }
    let cfg = body.cfg();
    let bypassed = bypass_empty(&mut body.f, body.cx, &cfg);
    if bypassed {
        body.invalidate(Change::Tidy);
    }
    let cfg = body.cfg();
    let marked = mark_cold(&mut body.f, body.cx, &cfg);
    let merged = merge_chains(body, cfg);
    if changed {
        Change::Insts
    } else if bypassed || merged || marked {
        Change::Marks
    } else {
        Change::None
    }
}

fn stop_after_noreturn(body: &mut Body) -> bool {
    let mut changed = false;
    for b in body.f.blocks.ids() {
        let bd = &body.f.blocks[b];
        if bd.term == Term::Unreachable {
            continue;
        }
        let cx = body.cx;
        let stops = |i: &InstId| matches!(body.f.insts[*i].op, Inst::Call(Callee::Func(g), _) if !cx.summary(g).returns);
        if let Some(k) = bd.insts.iter().position(stops) {
            let bd = &mut body.f.blocks[b];
            bd.insts.truncate(k + 1);
            bd.term = Term::Unreachable;
            changed = true;
        }
    }
    changed
}

fn cases_that_never_are(f: &mut Function) -> bool {
    let mut changed = false;
    for b in f.blocks.ids() {
        let Term::Switch { val, cases, default } = f.blocks[b].term else { continue };
        let is = |c: &&(i64, Target)| {
            let to = &f.blocks[c.1.block];
            to.term != Term::Unreachable || !to.insts.is_empty()
        };
        let kept: Vec<(i64, Target)> = f.cases[cases].iter().filter(is).copied().collect();
        if kept.len() == cases.len() {
            continue;
        }
        f.blocks[b].term = if kept.is_empty() { Term::Jump(default) } else { Term::Switch { val, cases: f.cases.extend(kept), default } };
        changed = true;
    }
    changed
}

fn below_zero(f: &Function, c: Value) -> Option<(Value, bool)> {
    let Some(Inst::Cmp(cc, x, k)) = f.def_inst(c) else { return None };
    match (cc, f.as_iconst(k)?) {
        _ if f.ty(x).is_vector() || !f.ty(x).is_int() => None,
        (Cc::Slt | Cc::Sle, 0) => Some((x, true)),
        (Cc::Sgt | Cc::Sge, 0) | (Cc::Sgt, -1) => Some((x, false)),
        _ => None,
    }
}

fn branches_to_absolutes(body: &mut Body) -> bool {
    let f = &body.f;
    let found: Vec<(Block, Value, Block, Block)> = f
        .blocks
        .ids()
        .filter_map(|b| {
            let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
            let (x, first) = below_zero(f, cond)?;
            let (negated, kept) = if first { (then, els) } else { (els, then) };
            let meets = match f.blocks[negated.block].term {
                Term::Jump(j) if f.blocks[negated.block].params.is_empty() && j.block != negated.block => j,
                _ => return None,
            };
            let other = match f.blocks[kept.block].term {
                _ if kept.block == meets.block => kept,
                Term::Jump(j) if j.block == meets.block && f.blocks[kept.block].insts.is_empty() && f.blocks[kept.block].params.is_empty() => j,
                _ => return None,
            };
            let differing: Vec<(Value, Value)> = f.vals[meets.args].iter().copied().zip(f.vals[other.args].iter().copied()).filter(|(p, q)| p != q).collect();
            let [(n, y)] = differing[..] else { return None };
            let negates = match f.def_inst(n)? {
                Inst::Un(UnOp::Neg, z) => z == x,
                Inst::Ck(CkOp::SSub, k, z) | Inst::Bin(BinOp::Sub, k, z) => z == x && f.as_iconst(k) == Some(0),
                _ => false,
            };
            let alone = f.blocks[negated.block].insts.iter().all(|i| is_leaf(&f.insts[*i].op) || f.insts[*i].first == n);
            let made_here = f.blocks[negated.block].insts.iter().any(|i| f.insts[*i].first == n);
            (y == x && negates && alone && made_here).then_some((b, x, negated.block, meets.block))
        })
        .collect();
    if found.is_empty() {
        return false;
    }
    let cfg = body.cfg();
    let f = &mut body.f;
    let mut changed = false;
    for (b, x, arm, meets) in found {
        if cfg.preds[arm] != [b] {
            continue;
        }
        let Term::Jump(j) = f.blocks[arm].term else { continue };
        let k = f.vals[j.args].iter().position(|v| matches!(f.values[*v].def, Def::Inst(i, _) if f.blocks[arm].insts.contains(&i) && !is_leaf(&f.insts[i].op))).unwrap();
        let Def::Inst(i, _) = f.values[f.vals[j.args][k]].def else { unreachable!() };
        let (ty, span) = (f.ty(x), f.spans[i]);
        let checked = matches!(f.insts[i].op, Inst::Ck(..));
        let mut ops: Vec<InstId> = f.blocks[arm].insts.iter().copied().filter(|x| *x != i).collect();
        if checked {
            let least = f.make_inst(Inst::Iconst(ty, i64::MIN >> (64 - ty.scalar_bits())), &[ty], span);
            let fine = f.make_inst(Inst::Cmp(Cc::Ne, x, f.insts[least].first), &[Type::B1], span);
            let check = f.make_inst(Inst::Check(f.insts[fine].first, TrapCode::Overflow), &[], span);
            ops.extend([least, fine, check]);
        }
        let abs = f.make_inst(Inst::Un(UnOp::Abs, x), &[ty], span);
        ops.push(abs);
        let mut args = f.vals[j.args].to_vec();
        args[k] = f.insts[abs].first;
        let args = f.vals.extend(args);
        f.blocks[b].insts.extend(ops);
        f.blocks[b].term = Term::Jump(Target { block: meets, args });
        f.blocks[arm].insts.clear();
        f.blocks[arm].term = Term::Unreachable;
        changed = true;
    }
    changed
}

fn branches_to_checks(f: &mut Function) -> bool {
    let mut changed = false;
    for b in f.blocks.ids() {
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { continue };
        for (dead, live, truth) in [(els, then, true), (then, els, false)] {
            if !f.blocks[dead.block].insts.is_empty() || dead.block == live.block {
                continue;
            }
            let (term, span) = (f.blocks[dead.block].term, f.blocks[dead.block].term_span);
            if !matches!(term, Term::Trap(_) | Term::Unreachable) {
                continue;
            }
            let c = if truth {
                cond
            } else {
                let i = f.make_inst(Inst::Un(UnOp::Not, cond), &[Type::B1], span);
                f.blocks[b].insts.push(i);
                f.insts[i].first
            };
            let op = match term {
                Term::Trap(code) => Inst::Check(c, code),
                _ => Inst::Assume(c),
            };
            let i = f.make_inst(op, &[], span);
            f.blocks[b].insts.push(i);
            f.blocks[b].term = Term::Jump(live);
            changed = true;
            break;
        }
    }
    changed
}

fn bypass_empty(f: &mut Function, cx: &ModCx, cfg: &Cfg) -> bool {
    let candidates: Vec<Block> = cfg.rpo[1..].iter().rev().copied().filter(|b| f.blocks[*b].insts.is_empty() && matches!(f.blocks[*b].term, Term::Jump(t) if t.block != *b)).collect();
    if candidates.is_empty() {
        return false;
    }
    let mut uses = vec![];
    if candidates.iter().any(|b| !f.blocks[*b].params.is_empty()) {
        uses.resize(f.values.len(), 0u32);
        for &b in &cfg.rpo {
            for &i in &f.blocks[b].insts {
                f.operands(&f.insts[i].op, |v| uses[v.0 as usize] += 1);
            }
            f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize] += 1);
        }
    }
    let mut changed = false;
    for b in candidates {
        let Term::Jump(t) = f.blocks[b].term else { continue };
        if t.block == b {
            continue;
        }
        let params = f.blocks[b].params.clone();
        for &p in &params {
            uses[p.0 as usize] -= f.vals[t.args].iter().filter(|a| **a == p).count() as u32;
        }
        let free = params.iter().all(|p| uses[p.0 as usize] == 0);
        for &p in &params {
            uses[p.0 as usize] += f.vals[t.args].iter().filter(|a| **a == p).count() as u32;
        }
        if !free {
            continue;
        }
        let mut last = Block::NONE;
        for &p in &cfg.preds[b] {
            if p == last {
                continue;
            }
            last = p;
            let direct = matches!(f.blocks[p].term, Term::Jump(_));
            if !direct && !t.args.is_empty() || crate::loops::edit::invoke_results(f, cx.m, p, b) > 0 {
                continue;
            }
            if !t.args.is_empty() {
                let mut twice = false;
                f.successors(p, |s| twice |= s.block == t.block);
                if twice {
                    continue;
                }
            }
            let mut vals = std::mem::take(&mut f.vals);
            f.map_targets(p, |e| {
                if e.block != b {
                    return e;
                }
                let args: Vec<Value> = vals[t.args].iter().map(|a| params.iter().position(|q| q == a).map_or(*a, |k| vals[e.args][k])).collect();
                if !uses.is_empty() {
                    vals[e.args].iter().for_each(|a| uses[a.0 as usize] -= 1);
                    args.iter().for_each(|a| uses[a.0 as usize] += 1);
                }
                Target { block: t.block, args: vals.extend(args) }
            });
            f.vals = vals;
            changed = true;
        }
    }
    changed
}

fn merge_chains(body: &mut Body, cfg: Rc<Cfg>) -> bool {
    let f = &mut body.f;
    let mut into: Vec<Block> = f.blocks.ids().collect();
    let mut absorbed = false;
    let mut repl: FxHashMap<Value, Value> = FxHashMap::default();
    let mut changed = false;
    for &b in &cfg.rpo[1..] {
        let [p] = cfg.preds[b] else { continue };
        let home = into[p.0 as usize];
        let Term::Jump(t) = f.blocks[home].term else {
            changed |= bind_params(f, home, b, &mut repl);
            continue;
        };
        if t.block != b || home == b {
            continue;
        }
        for k in 0..t.args.len() {
            repl.insert(f.blocks[b].params[k], f.vals[t.args][k]);
        }
        let bd = std::mem::take(&mut f.blocks[b]);
        f.blocks[b].term = Term::Unreachable;
        let into_block = &mut f.blocks[home];
        into_block.insts.extend(bd.insts);
        into_block.term = bd.term;
        into_block.term_span = bd.term_span;
        into_block.cold &= bd.cold;
        into[b.0 as usize] = home;
        absorbed = true;
    }
    rename(f, &cfg.rpo, &repl);
    drop(cfg);
    if absorbed {
        body.absorb(&into);
    }
    changed || absorbed
}

fn bind_params(f: &mut Function, p: Block, b: Block, repl: &mut FxHashMap<Value, Value>) -> bool {
    if f.blocks[b].params.is_empty() || matches!(f.blocks[p].term, Term::Invoke { .. }) {
        return false;
    }
    let mut args = List::EMPTY;
    f.map_targets(p, |t| {
        if t.block != b {
            return t;
        }
        args = t.args;
        Target { block: b, args: List::EMPTY }
    });
    let params = std::mem::take(&mut f.blocks[b].params);
    repl.extend(params.into_iter().zip(f.vals[args].iter().copied()));
    true
}

const LONGEST_WAY: usize = 256;

fn all_ways_lead_to(f: &Function, cfg: &Cfg, from: Block, to: Block, seen: &mut [Block]) -> bool {
    let (mut way, mut k) = (vec![from], 0);
    seen[from.0 as usize] = to;
    seen[to.0 as usize] = to;
    while k < way.len() {
        if way.len() > LONGEST_WAY || matches!(f.blocks[way[k]].term, Term::Ret(_) | Term::Fail(_) | Term::TailCall(..)) {
            return false;
        }
        let mut stays = true;
        f.successors(way[k], |t| {
            stays &= t.block == to || cfg.dominates(from, t.block);
            if stays && std::mem::replace(&mut seen[t.block.0 as usize], to) != to {
                way.push(t.block);
            }
        });
        if !stays {
            return false;
        }
        k += 1;
    }
    true
}

fn on_every_way(f: &Function, cfg: &Cfg) -> Option<BitSet> {
    let ends = |b: Block| matches!(f.blocks[b].term, Term::Ret(_) | Term::Fail(_) | Term::TailCall(..));
    let mut way = vec![*cfg.rpo.iter().find(|b| ends(**b))?];
    while *way.last().unwrap() != Function::ENTRY {
        way.push(cfg.idom[*way.last().unwrap()]);
    }
    way.reverse();
    let (mut seen, mut every) = (BitSet::new(f.blocks.len()), BitSet::new(f.blocks.len()));
    for (k, first) in way.iter().enumerate() {
        every.insert(first.0 as usize);
        let next = way.get(k + 1);
        let mut work = vec![*first];
        while let Some(b) = work.pop() {
            if Some(&b) == next || !seen.insert(b.0 as usize) {
                continue;
            }
            if next.is_some() && ends(b) {
                return Some(every);
            }
            f.successors(b, |t| work.push(t.block));
        }
    }
    Some(every)
}

const FEW_AT_ONCE: i64 = 64;

fn mark_cold(f: &mut Function, cx: &ModCx, cfg: &Cfg) -> bool {
    let cold_call = |c: Callee| matches!(c, Callee::Func(g) if cx.m.decls[g].attrs.cold);
    let grows_for_many = |f: &Function, c: Callee, args: List<Value>| matches!(c, Callee::Func(g) if cx.m.decls[g].attrs.grows != 0) && f.vals[args].last().is_some_and(|v| !f.as_iconst(*v).is_some_and(|k| (1..=FEW_AT_ONCE).contains(&k)));
    let before: Vec<bool> = cfg.rpo.iter().map(|b| f.blocks[*b].cold).collect();
    let every_way: std::cell::OnceCell<Option<BitSet>> = std::cell::OnceCell::new();
    for &b in cfg.rpo.iter().rev() {
        let bd = &f.blocks[b];
        if bd.cold {
            continue;
        }
        let (mut n, mut all) = (0, true);
        f.successors(b, |t| {
            n += 1;
            all &= f.blocks[t.block].cold;
        });
        let calls = bd.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(c, args) if cold_call(c) && !grows_for_many(f, c, args)));
        let ends = b != Function::ENTRY && matches!(bd.term, Term::Trap(_) | Term::Unreachable | Term::Fail(_)) || matches!(bd.term, Term::Invoke { callee: c, .. } | Term::TailCall(c, _) if cold_call(c));
        f.blocks[b].cold = b != Function::ENTRY && (n > 0 && all || calls && every_way.get_or_init(|| on_every_way(f, cfg)).as_ref().is_some_and(|e| !e.contains(b.0 as usize))) || ends;
    }
    let mut seen = vec![Block::NONE; f.blocks.len()];
    for &b in &cfg.rpo[1..] {
        if f.blocks[b].cold || cfg.preds[b].iter().all(|p| f.blocks[*p].cold) {
            let is_beside = f.blocks[cfg.idom[b]].cold || !all_ways_lead_to(f, cfg, cfg.idom[b], b, &mut seen);
            f.blocks[b].cold = is_beside && !every_way.get_or_init(|| on_every_way(f, cfg)).as_ref().is_some_and(|e| e.contains(b.0 as usize));
        }
    }
    let mut changed = cfg.rpo.iter().zip(before).any(|(b, was)| f.blocks[*b].cold != was);
    seen.fill(Block::NONE);
    for &b in &cfg.rpo {
        if let Term::Br { then, els, hint, .. } = &f.blocks[b].term {
            let mut is_passed = |t: Block| {
                let every = || every_way.get_or_init(|| on_every_way(f, cfg)).as_ref().is_some_and(|e| e.contains(t.0 as usize));
                cfg.preds[t].len() == 1 && (every() || all_ways_lead_to(f, cfg, b, t, &mut seen))
            };
            let want = match (f.blocks[then.block].cold, f.blocks[els.block].cold, *hint) {
                (true, false, _) => Hint::Unlikely,
                (false, true, _) => Hint::Likely,
                (false, false, Hint::Unlikely) if is_passed(then.block) => Hint::None,
                (false, false, Hint::Likely) if is_passed(els.block) => Hint::None,
                _ => *hint,
            };
            if want != *hint {
                if let Term::Br { hint, .. } = &mut f.blocks[b].term {
                    *hint = want;
                }
                changed = true;
            }
        }
    }
    changed
}

#[derive(Clone, Copy, PartialEq)]
enum Known {
    Const(u64),
    Nothing,
}

struct Threader<'a> {
    f: &'a Function,
    claims: &'a Asked,
    cfg: &'a Cfg,
    home: std::cell::OnceCell<Vec<Block>>,
}

const JOINS_BACK: u32 = 2;
const HOPS_BACK: u32 = 6;

impl Threader<'_> {
    fn settles(&self, b: Block, args: List<Value>, p: Block) -> bool {
        let f = self.f;
        let (mut all, mut known) = (0, 0);
        for i in self.claims.about(f).work(f, b) {
            let n = &f.insts[i];
            if is_leaf(&n.op) {
                continue;
            }
            all += 1;
            let v = if let Inst::Check(c, _) = n.op { Some(c) } else { (n.count == 1).then_some(n.first) };
            known += v.is_some_and(|v| self.known(v, b, args, p, 0) != Known::Nothing) as u32;
        }
        known >= 2 && 2 * known >= all
    }

    fn known(&self, v: Value, b: Block, args: List<Value>, p: Block, depth: u32) -> Known {
        if let Some(k) = constant(self.f, v) {
            return Known::Const(k);
        }
        let lead = self.f.blocks[b].params.len();
        let v = match self.f.values[v].def {
            Def::Param(at, k) if at == b => match (k as usize + args.len()).checked_sub(lead).map(|j| self.f.vals[args][j]) {
                Some(a) => a,
                None => return Known::Nothing,
            },
            Def::Inst(i, 0) if depth < 6 && self.f.blocks[b].insts.contains(&i) => {
                let get = |x: Value| match self.known(x, b, args, p, depth + 1) {
                    Known::Const(k) => Some(k),
                    Known::Nothing => None,
                };
                let op = self.f.insts[i].op;
                if let Some(k) = evaluate(self.f, &op, get) {
                    return Known::Const(k);
                }
                if let Inst::Cmp(cc, x, y) = op
                    && let (Some(x), Some(y)) = (self.arrives(x, b, args), self.arrives(y, b, args))
                    && let Some(holds) = ordered_by_parts(self.f, cc, x, y).or_else(|| self.holds((cc, x, y), p, b, JOINS_BACK))
                {
                    return Known::Const(holds as u64);
                }
                v
            }
            _ => v,
        };
        if let Some(k) = constant(self.f, v) {
            return Known::Const(k);
        }
        self.implied(v, p, b).map_or(Known::Nothing, Known::Const)
    }

    fn is_above(&self, v: Value, b: Block) -> bool {
        let home = self.home.get_or_init(|| {
            let mut home = vec![Block::NONE; self.f.values.len()];
            for &b in &self.cfg.rpo {
                let made = self.f.blocks[b].insts.iter().flat_map(|i| self.f.insts[*i].results());
                self.f.blocks[b].params.iter().copied().chain(made).for_each(|v| home[v.0 as usize] = b);
            }
            home
        });
        let from = home[v.0 as usize];
        from.is_some() && from != b && self.cfg.dominates(from, b)
    }

    fn arrives(&self, v: Value, b: Block, args: List<Value>) -> Option<Value> {
        match self.f.values[v].def {
            Def::Param(at, k) if at == b => (self.f.blocks[b].params.len() == args.len()).then(|| self.f.vals[args][k as usize]),
            _ => self.is_above(v, b).then_some(v),
        }
    }

    fn holds(&self, (cc, x, y): (Cc, Value, Value), mut p: Block, mut to: Block, joins: u32) -> Option<bool> {
        for _ in 0..HOPS_BACK {
            match self.f.blocks[p].term {
                Term::Br { cond, then, els, .. } if then.block != els.block => {
                    if let Some(Inst::Cmp(have, a, b)) = self.f.def_inst(cond) {
                        let have = if then.block == to { have } else { have.negate() };
                        let known = if (a, b) == (x, y) { implication(have, cc) } else if (b, a) == (x, y) { implication(have.swap(), cc) } else { None };
                        if known.is_some() {
                            return known;
                        }
                    }
                }
                Term::Invoke { .. } => return None,
                _ => {}
            }
            match self.cfg.preds[p][..] {
                [q] => (to, p) = (p, q),
                [] => return None,
                _ => return if joins > 0 { self.holds_at((cc, x, y), p, joins - 1) } else { None },
            }
        }
        None
    }

    fn holds_at(&self, (cc, x, y): (Cc, Value, Value), b: Block, joins: u32) -> Option<bool> {
        let given = |v: Value| matches!(self.f.values[v].def, Def::Param(at, _) if at == b);
        if !given(x) && !given(y) || b == Function::ENTRY {
            return None;
        }
        let mut all = None;
        for &q in &self.cfg.preds[b] {
            if matches!(self.f.blocks[q].term, Term::Invoke { .. }) {
                return None;
            }
            let mut agree = true;
            self.f.successors(q, |t| {
                if t.block != b || !agree {
                    return;
                }
                let here = match (self.arrives(x, b, t.args), self.arrives(y, b, t.args)) {
                    (Some(x), Some(y)) => match (constant(self.f, x), constant(self.f, y)) {
                        (Some(k), Some(l)) => Some(fold::cmp(cc, self.f.ty(x), k, l)),
                        _ => self.holds((cc, x, y), q, b, joins),
                    },
                    _ => None,
                };
                agree = here.is_some() && all.is_none_or(|a| Some(a) == here);
                all = here;
            });
            if !agree {
                return None;
            }
        }
        all
    }

    fn implied(&self, v: Value, mut p: Block, mut to: Block) -> Option<u64> {
        for _ in 0..6 {
            match self.f.blocks[p].term {
                Term::Br { cond, then, els, .. } if then.block != els.block => {
                    let truth = then.block == to;
                    if cond == v {
                        return Some(truth as u64);
                    }
                    if let Some(Inst::Cmp(cc, a, b)) = self.f.def_inst(cond) {
                        if a == v && (cc == Cc::Eq && truth || cc == Cc::Ne && !truth) {
                            return constant(self.f, b);
                        }
                        if let Some(Inst::Cmp(c2, x, y)) = self.f.def_inst(v) {
                            if (a, b) == (x, y) {
                                if let Some(r) = implication(if truth { cc } else { cc.negate() }, c2) {
                                    return Some(r as u64);
                                }
                            }
                        }
                    }
                }
                Term::Switch { val, cases, default } if val == v && default.block != to => {
                    let mut hits = self.f.cases[cases].iter().filter(|c| c.1.block == to);
                    if let (Some(c), None) = (hits.next(), hits.next()) {
                        return Some(c.0 as u64 & fold::mask(self.f.ty(v).scalar_bits()));
                    }
                }
                _ => {}
            }
            let [q] = self.cfg.preds[p] else { return None };
            to = p;
            p = q;
        }
        None
    }
}

pub fn evaluate(f: &Function, op: &Inst, k: impl Fn(Value) -> Option<u64>) -> Option<u64> {
    let ty = |v: Value| f.ty(v);
    match *op {
        Inst::Bin(o, a, b) if !ty(a).is_vector() => {
            let (x, y) = (k(a), k(b));
            match (o, x, y) {
                (BinOp::And, Some(0), _) | (BinOp::And, _, Some(0)) => Some(0),
                (BinOp::Or, Some(1), _) | (BinOp::Or, _, Some(1)) if ty(a) == Type::B1 => Some(1),
                _ => fold::bin(o, ty(a), x?, y?),
            }
        }
        Inst::Un(o, a) if !ty(a).is_vector() => fold::un(o, ty(a), k(a)?),
        Inst::Cast(o, to, a) if !to.is_vector() && !ty(a).is_vector() => fold::cast(o, ty(a), to, k(a)?),
        Inst::Cmp(cc, a, b) if !ty(a).is_vector() => Some(fold::cmp(cc, ty(a), k(a)?, k(b)?) as u64),
        Inst::Fcmp(cc, a, b) if !ty(a).is_vector() => Some(fold::fcmp(cc, ty(a), k(a)?, k(b)?) as u64),
        Inst::Select(c, a, b) if ty(c) == Type::B1 => {
            if k(c)? & 1 != 0 { k(a) } else { k(b) }
        }
        _ => None,
    }
}

pub fn ordered_by_parts(f: &Function, cc: Cc, x: Value, y: Value) -> Option<bool> {
    if x == y {
        return Some(matches!(cc, Cc::Eq | Cc::Ule | Cc::Uge | Cc::Sle | Cc::Sge));
    }
    let below = |x: Value, y: Value| matches!(f.def_inst(x), Some(Inst::Bin(BinOp::And, p, q)) if p == y || q == y) || matches!(f.def_inst(y), Some(Inst::Bin(BinOp::Or, p, q)) if p == x || q == x);
    match cc {
        Cc::Ule | Cc::Ugt if below(x, y) => Some(cc == Cc::Ule),
        Cc::Uge | Cc::Ult if below(y, x) => Some(cc == Cc::Uge),
        _ => None,
    }
}

pub fn implication(have: Cc, want: Cc) -> Option<bool> {
    if have == want {
        return Some(true);
    }
    if have.negate() == want {
        return Some(false);
    }
    let implies = |a: Cc, b: Cc| match a {
        Cc::Eq => matches!(b, Cc::Sle | Cc::Sge | Cc::Ule | Cc::Uge),
        Cc::Slt => matches!(b, Cc::Sle | Cc::Ne),
        Cc::Sgt => matches!(b, Cc::Sge | Cc::Ne),
        Cc::Ult => matches!(b, Cc::Ule | Cc::Ne),
        Cc::Ugt => matches!(b, Cc::Uge | Cc::Ne),
        _ => false,
    };
    if implies(have, want) {
        Some(true)
    } else if implies(have, want.negate()) {
        Some(false)
    } else {
        None
    }
}

pub fn constant(f: &Function, v: Value) -> Option<u64> {
    match f.def_inst(v)? {
        Inst::Iconst(ty, c) => Some(c as u64 & fold::mask(ty.scalar_bits())),
        Inst::Fconst(_, b) => Some(b),
        _ => None,
    }
}

pub fn fold_constants(f: &mut Function, cfg: &Cfg) {
    for i in cfg.rpo.iter().flat_map(|b| f.blocks[*b].insts.clone()).collect::<Vec<_>>() {
        let n = &f.insts[i];
        if n.count != 1 || constant(f, n.first).is_some() {
            continue;
        }
        let ty = f.ty(n.first);
        if ty == Type::B1 || ty.is_int() && !ty.is_vector() {
            if let Some(k) = evaluate(f, &n.op, |v| constant(f, v)) {
                f.insts[i].op = fold::iconst(ty, k);
            }
        }
    }
}

const MAX_THREADED: usize = 8;

fn thread(body: &mut Body, whole: bool) -> Change {
    let cfg = body.cfg();
    match thread_edges(&mut body.f, &cfg, whole) {
        true => Change::Cfg,
        false => Change::None,
    }
}

pub fn thread_edges(f: &mut Function, cfg: &Cfg, whole: bool) -> bool {
    if cfg.rpo.len() < 4 {
        return false;
    }
    struct Plan {
        block: Block,
        edges: Vec<(Block, u32, Target)>,
    }
    let mut plans: Vec<Plan> = vec![];
    let claims = Asked::default();
    let budget = std::cell::OnceCell::new();
    let mut spent = 0;
    {
        let f = &*f;
        let t = Threader { f, claims: &claims, cfg, home: Default::default() };
        let fans = Fans::of(f, &cfg.rpo);
        for &b in &cfg.rpo[1..] {
            let bd = &f.blocks[b];
            let (val, depends) = match bd.term {
                Term::Br { cond, .. } => (cond, true),
                Term::Switch { val, .. } => (val, true),
                _ => (Value::NONE, false),
            };
            if !depends || cfg.preds[b].len() < 2 {
                continue;
            }
            let most = if spent == 0 { MAX_THREADED } else { MAX_THREADED.min(*budget.get_or_init(|| claims.about(f).live(f) / 3 + 64) - spent) };
            if claims.leave_more_than(most, f, &[b]) {
                continue;
            }
            let copyable = |i: &InstId| !matches!(f.insts[*i].op, Inst::Call(..) | Inst::SwitchStack { .. } | Inst::Syscall(_) | Inst::Privileged(..) | Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MemSet(..));
            if !bd.insts.iter().all(copyable) || cfg.preds[b].iter().any(|p| cfg.dominates(b, *p)) || stores_then_selects(f, &claims, cfg, b) {
                continue;
            }
            let mut edges = vec![];
            let mut last = Block::NONE;
            for (k, &p) in cfg.preds[b].iter().enumerate() {
                if whole && edges.len() < k {
                    break;
                }
                if p == last {
                    continue;
                }
                last = p;
                let mut twice = 0;
                fans.edges(f, p, b, |_| twice += 1);
                if twice > 1 {
                    continue;
                }
                fans.edges(f, p, b, |e| {
                    let Known::Const(k) = t.known(val, b, e.target.args, p, 0) else { return };
                    let to = match bd.term {
                        Term::Br { then, els, .. } => if k & 1 != 0 { then } else { els },
                        Term::Switch { val, cases, default } => {
                            let m = fold::mask(f.ty(val).scalar_bits());
                            f.cases[cases].iter().find(|c| c.0 as u64 & m == k).map_or(default, |c| c.1)
                        }
                        _ => unreachable!(),
                    };
                    if to.block != b {
                        edges.push((p, e.index, to));
                    }
                });
            }
            if !edges.is_empty() && (!whole || edges.len() == cfg.preds[b].len()) {
                spent += claims.about(f).size(f, &[b]);
                plans.push(Plan { block: b, edges });
            }
        }
    }
    if plans.is_empty() {
        return false;
    }
    let mut defs: FxHashMap<Value, Vec<(Block, Value)>> = FxHashMap::default();
    let mut c = Cloner::default();
    for plan in &plans {
        let mut made: Vec<(Target, Block)> = vec![];
        for (p, index, to) in &plan.edges {
            let copy = match made.iter().find(|m| m.0 == *to) {
                Some(m) => m.1,
                None => {
                    c.clear();
                    let term = f.blocks[plan.block].term;
                    f.blocks[plan.block].term = Term::Jump(*to);
                    c.region(f, &[plan.block]);
                    f.blocks[plan.block].term = term;
                    let copy = c.block(plan.block);
                    let bd = &f.blocks[plan.block];
                    let values: Vec<Value> = bd.params.iter().copied().chain(bd.insts.iter().flat_map(|i| f.insts[*i].results())).collect();
                    for v in values {
                        defs.entry(v).or_insert_with(|| vec![(plan.block, v)]).push((copy, c.vals.get(v)));
                    }
                    made.push((*to, copy));
                    copy
                }
            };
            let mut at = 0;
            f.map_targets(*p, |t| {
                at += 1;
                if at - 1 == *index { Target { block: copy, args: t.args } } else { t }
            });
        }
    }
    let cfg = Cfg::compute(f);
    ssa::repair(f, &cfg, &defs);
    true
}

fn split_returns(f: &mut Function, cfg: &Cfg, claims: &Asked) -> bool {
    let shared = |f: &Function, b: Block| matches!(f.blocks[b].term, Term::Ret(_)) && !f.blocks[b].params.is_empty() && (2..=MAX_THREADED).contains(&claims.about(f).size(f, &[b]));
    let mut plans: Vec<(Block, Block, u32)> = vec![];
    for &b in cfg.rpo.iter().filter(|b| cfg.preds[**b].len() > 1 && shared(f, **b)) {
        let t = Threader { f, claims, cfg, home: Default::default() };
        for &p in &cfg.preds[b] {
            let mut index = 0;
            f.successors(p, |to| {
                if to.block == b && t.settles(b, to.args, p) {
                    plans.push((b, p, index));
                }
                index += 1;
            });
        }
    }
    plans.sort_unstable();
    plans.dedup();
    let mut c = Cloner::default();
    for &(b, p, index) in &plans {
        c.clear();
        c.region(f, &[b]);
        let mut at = 0;
        f.map_targets(p, |t| {
            at += 1;
            if at - 1 == index { Target { block: c.block(b), args: t.args } } else { t }
        });
    }
    !plans.is_empty()
}

fn stores_then_selects(f: &Function, claims: &Asked, cfg: &Cfg, b: Block) -> bool {
    let Term::Br { then, els, .. } = f.blocks[b].term else { return false };
    let cheap = |arm: Target, other: Target| {
        let bd = &f.blocks[arm.block];
        let Term::Jump(t) = bd.term else { return false };
        t.block == other.block && bd.params.is_empty() && cfg.preds[arm.block].len() == 1 && t.args.len() == 1 && speculation_cost(f, claims.about(f), arm.block).is_some_and(|c| c <= 1)
    };
    f.blocks[b].insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Store(..))) && (cheap(then, els) || cheap(els, then))
}

fn speculation_cost(f: &Function, claims: &Claims, b: Block) -> Option<u32> {
    claims.work(f, b).try_fold(0, |cost, i| Some(cost + cost_of(f, i)?))
}

fn cost_of(f: &Function, i: InstId) -> Option<u32> {
    let op = &f.insts[i].op;
    if !op.is_pure() || op.may_ub() || f.insts[i].count != 1 {
        return None;
    }
    Some(match op {
        _ if is_leaf(op) => 0,
        Inst::Cast(CastOp::Trunc | CastOp::Zext | CastOp::Bitcast | CastOp::PtrToInt | CastOp::IntToPtr, ..) => 0,
        Inst::Bin(BinOp::Mul, a, k) if f.ty(*a).is_int() && matches!(f.as_iconst(*k), Some(3 | 5 | 9)) => 1,
        Inst::Bin(BinOp::Mul | BinOp::SMulHi | BinOp::UMulHi, ..) => 3,
        Inst::Bin(BinOp::FDiv, ..) | Inst::Un(UnOp::FSqrt, _) => 12,
        Inst::Bin(o, ..) if o.is_float() => 3,
        Inst::Fma(..) | Inst::Un(UnOp::FFloor | UnOp::FCeil | UnOp::FRound | UnOp::FTrunc, _) => 4,
        Inst::MulWide(..) | Inst::Reduce(..) => 4,
        Inst::Carry(..) => 1,
        _ => 1,
    })
}

fn counts_without_branch(f: &mut Function, claims: &Claims, cfg: &Cfg, b: Block) -> Option<Block> {
    let Term::Br { cond, then, els, hint: Hint::None } = f.blocks[b].term else { return None };
    if f.blocks[b].cold {
        return None;
    }
    for (arm, other, truth) in [(then, els, true), (els, then, false)] {
        let bd = &f.blocks[arm.block];
        let Term::Jump(on) = bd.term else { continue };
        let single = matches!(cfg.preds[arm.block], [_]) && bd.params.is_empty() && arm.block != b && on.block == other.block && on.block != b;
        let work: Vec<InstId> = claims.work(f, arm.block).collect();
        let Some((&counted, leaves)) = work.split_last() else { continue };
        let Inst::Ck(op @ (CkOp::SAdd | CkOp::UAdd | CkOp::SSub | CkOp::USub), x, k) = f.insts[counted].op else { continue };
        if !single || f.ty(x).is_vector() || f.as_iconst(k).is_none() || !leaves.iter().all(|i| is_leaf(&f.insts[*i].op)) {
            continue;
        }
        let sum = f.insts[counted].first;
        let pairs = || f.vals[on.args].iter().zip(&f.vals[other.args]);
        if !pairs().any(|p| p == (&sum, &x)) || !pairs().all(|(p, q)| p == q || (*p, *q) == (sum, x)) {
            continue;
        }
        let (ty, span, leaves) = (f.ty(x), f.blocks[b].term_span, leaves.to_vec());
        let zero = f.make_inst(Inst::Iconst(ty, 0), &[ty], span);
        let none = f.insts[zero].first;
        let (p, q) = if truth { (k, none) } else { (none, k) };
        let step = f.make_inst(Inst::Select(cond, p, q), &[ty], span);
        f.insts[counted].op = Inst::Ck(op, x, f.insts[step].first);
        f.blocks[arm.block].insts.clear();
        f.blocks[arm.block].term = Term::Unreachable;
        f.blocks[b].insts.extend(leaves.into_iter().chain([zero, step, counted]));
        f.blocks[b].term = Term::Jump(on);
        return Some(arm.block);
    }
    None
}

fn rest_is_chosen(f: &Function, arms: &[Block], pairs: impl Iterator<Item = (Value, Value)>) -> bool {
    let chosen = |v: Value| arms.iter().any(|a| f.blocks[*a].insts.iter().any(|i| f.insts[*i].first == v && matches!(f.insts[*i].op, Inst::Select(..))));
    let counted = |v: Value, from: Value| matches!(f.def_inst(v), Some(Inst::Bin(BinOp::Add, x, k)) if x == from && f.as_iconst(k).is_some());
    let (mut ways, mut counts) = (0, true);
    for (p, q) in pairs {
        let here = chosen(p) || chosen(q);
        ways += here as usize;
        counts &= here || counted(p, q) || counted(q, p);
    }
    ways >= MAX_SELECTS && counts
}

const MAX_SPECULATED: u32 = 3;
const MAX_SELECTS: usize = 2;

fn hoist_common(f: &mut Function, cfg: &Cfg) -> bool {
    let mut repl: FxHashMap<Value, Value> = FxHashMap::default();
    for &b in &cfg.rpo {
        let Term::Br { then, els, .. } = f.blocks[b].term else { continue };
        let (x, y) = (then.block, els.block);
        if x == y || cfg.preds[x].len() != 1 || cfg.preds[y].len() != 1 || !f.blocks[x].params.is_empty() || !f.blocks[y].params.is_empty() {
            continue;
        }
        let movable = |f: &Function, i: InstId| f.insts[i].op.is_pure() && !f.insts[i].op.may_ub() && f.insts[i].count == 1;
        let mut inside: FxHashSet<Value> = f.blocks[x].insts.iter().flat_map(|i| f.insts[*i].results()).collect();
        let mut moved = vec![];
        let mut twins = vec![];
        let candidates: Vec<InstId> = f.blocks[y].insts.iter().copied().filter(|i| movable(f, *i)).collect();
        if candidates.is_empty() {
            continue;
        }
        for k in 0..f.blocks[x].insts.len() {
            let i = f.blocks[x].insts[k];
            let mut free = movable(f, i);
            f.operands(&f.insts[i].op, |v| free &= !inside.contains(&v));
            if !free {
                continue;
            }
            let twin = candidates.iter().copied().find(|j| {
                let mut op = f.insts[*j].op;
                visit_direct(&mut op, |v| *v = repl.get(v).copied().unwrap_or(*v)).is_none() && op == f.insts[i].op && f.ty(f.insts[*j].first) == f.ty(f.insts[i].first)
            });
            if let Some(j) = twin {
                inside.remove(&f.insts[i].first);
                repl.insert(f.insts[j].first, f.insts[i].first);
                moved.push(i);
                twins.push(j);
            }
        }
        if !moved.is_empty() {
            f.blocks[x].insts.retain(|i| !moved.contains(i));
            f.blocks[y].insts.retain(|i| !twins.contains(i));
            f.blocks[b].insts.extend(moved);
        }
    }
    if repl.is_empty() {
        return false;
    }
    let find = |v: Value| repl.get(&v).copied().unwrap_or(v);
    for &b in &cfg.rpo {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            f.map_operands(i, find);
        }
        f.map_term_operands(b, find);
    }
    true
}

fn common_stores(f: &mut Function, claims: &Claims, x: Block, y: Block, join: Block) -> bool {
    let last_store = |f: &Function, b: Block| {
        let at = f.blocks[b].insts.iter().rposition(|i| !claims.has(*i) && (!f.insts[*i].op.is_pure() || f.insts[*i].op.may_ub()))?;
        matches!(f.insts[f.blocks[b].insts[at]].op, Inst::Store(..)).then_some(at)
    };
    let mut sunk = vec![];
    let mut inside = (f.blocks[x].insts.clone(), f.blocks[y].insts.clone());
    while let (Some(i), Some(j)) = (last_store(f, x), last_store(f, y)) {
        let (a, b) = (f.blocks[x].insts[i], f.blocks[y].insts[j]);
        let (Inst::Store(v, p, at, m), Inst::Store(w, q, to, n)) = (f.insts[a].op, f.insts[b].op) else { break };
        if (p, at, m) != (q, to, n) || f.ty(v) != f.ty(w) || sunk.len() == MAX_SELECTS {
            break;
        }
        f.blocks[x].insts.remove(i);
        f.blocks[y].insts.remove(j);
        sunk.push((a, v, w, p, at, m));
    }
    if sunk.is_empty() || speculation_cost(f, claims, x).is_none() || speculation_cost(f, claims, y).is_none() {
        std::mem::swap(&mut f.blocks[x].insts, &mut inside.0);
        std::mem::swap(&mut f.blocks[y].insts, &mut inside.1);
        return false;
    }
    [x, y].iter().for_each(|b| f.blocks[*b].insts.retain(|i| !claims.has(*i)));
    for (i, v, w, p, at, m) in sunk {
        let stored = if v == w {
            v
        } else {
            for (arm, value) in [(x, v), (y, w)] {
                let Term::Jump(t) = f.blocks[arm].term else { unreachable!() };
                let args: Vec<Value> = f.vals[t.args].iter().copied().chain([value]).collect();
                f.blocks[arm].term = Term::Jump(Target { block: t.block, args: f.vals.extend(args) });
            }
            f.add_param(join, f.ty(v))
        };
        f.insts[i].op = Inst::Store(stored, p, at, m);
        f.blocks[join].insts.insert(0, i);
    }
    true
}

#[derive(Clone, Copy)]
struct Ring {
    from: u64,
    more: u64,
}

fn ring_of(f: &Function, c: Value, truth: bool) -> Option<(Value, Ring)> {
    let Some(Inst::Cmp(cc, x, k)) = f.def_inst(c) else { return None };
    let ty = f.ty(x);
    if ty.is_vector() || !ty.is_int() || ty == Type::B1 {
        return None;
    }
    let all = u64::MAX >> (64 - ty.scalar_bits());
    let k = f.as_iconst(k)? as u64 & all;
    let least = (all >> 1) + 1;
    let cc = if truth { cc } else { cc.negate() };
    let between = |from: u64, to: u64| Ring { from: from & all, more: to.wrapping_sub(from) & all };
    let r = match cc {
        Cc::Eq => between(k, k),
        Cc::Ne => between(k.wrapping_add(1), k.wrapping_sub(1)),
        Cc::Ult if k > 0 => between(0, k - 1),
        Cc::Ule => between(0, k),
        Cc::Ugt if k < all => between(k + 1, all),
        Cc::Uge => between(k, all),
        Cc::Slt if k != least => between(least, k.wrapping_sub(1)),
        Cc::Sle => between(least, k),
        Cc::Sgt if k != least - 1 => between(k.wrapping_add(1), least - 1),
        Cc::Sge => between(k, least - 1),
        _ => return None,
    };
    Some((x, r))
}

fn common_ring(a: Ring, b: Ring, all: u64) -> Option<Ring> {
    let p = b.from.wrapping_sub(a.from) & all;
    let q = p.wrapping_add(b.more) & all;
    let (p, q) = match p <= q {
        true if p <= a.more => (p, q.min(a.more)),
        false if p > a.more => (0, q.min(a.more)),
        _ => return None,
    };
    Some(Ring { from: a.from.wrapping_add(p) & all, more: q - p })
}

fn branches_to_ranges(f: &mut Function, cfg: &Cfg, claims: &Asked) -> bool {
    let mut changed = false;
    for &b in cfg.rpo.iter().rev() {
        let Term::Br { cond, then, els, hint: Hint::None } = f.blocks[b].term else { continue };
        for (into, other, truth) in [(then, els, true), (els, then, false)] {
            let m = into.block;
            let Term::Br { cond: second, then: t, els: e, hint: Hint::None } = f.blocks[m].term else { continue };
            if m == b || cfg.preds[m] != [b] || !f.blocks[m].params.is_empty() {
                continue;
            }
            let same = |x: Target| x.block == other.block && f.vals[x.args] == f.vals[other.args];
            let (goes, on) = if same(e) { (t, true) } else if same(t) { (e, false) } else { continue };
            let made_here = |i: &InstId| is_leaf(&f.insts[*i].op) || f.insts[*i].first == second;
            let (Some((x, r)), Some((y, s))) = (ring_of(f, cond, truth), ring_of(f, second, on)) else { continue };
            if x != y || goes.block == other.block || r.more == 0 && s.more == 0 {
                continue;
            }
            let claims = claims.about(f);
            if !claims.work(f, m).all(|i| made_here(&i)) {
                continue;
            }
            let ty = f.ty(x);
            let all = u64::MAX >> (64 - ty.scalar_bits());
            if r.more >= all - 1 && s.more >= all - 1 {
                continue;
            }
            let Some(r) = common_ring(r, s, all) else { continue };
            let span = f.blocks[b].term_span;
            let moved = std::mem::take(&mut f.blocks[m].insts);
            f.blocks[b].insts.extend(moved.into_iter().filter(|i| !claims.has(*i)));
            let mut put = |op: Inst, ty: Type| {
                let i = f.make_inst(op, &[ty], span);
                f.blocks[b].insts.push(i);
                f.insts[i].first
            };
            let extended = |k: u64| (k << (64 - ty.scalar_bits())) as i64 >> (64 - ty.scalar_bits());
            let mut v = x;
            if r.from != 0 {
                let k = put(Inst::Iconst(ty, extended(r.from.wrapping_neg() & all)), ty);
                v = put(Inst::Bin(BinOp::Add, x, k), ty);
            }
            let k = put(Inst::Iconst(ty, extended(r.more)), ty);
            let c = put(Inst::Cmp(Cc::Ule, v, k), Type::B1);
            f.blocks[b].term = Term::Br { cond: c, then: goes, els: other, hint: Hint::None };
            f.blocks[m].term = Term::Unreachable;
            changed = true;
            break;
        }
    }
    changed
}

#[derive(Clone, Copy)]
enum Answer {
    Same(Value),
    Constant(Type, u64),
    Key(Type, u64),
    Is(u64),
}

fn answer(f: &Function, cases: &[(u64, Value)]) -> Option<Answer> {
    let (k, first) = cases[0];
    let ty = f.ty(first);
    if cases.iter().all(|c| c.1 == first) && f.as_iconst(first).is_none() {
        return Some(Answer::Same(first));
    }
    if !ty.is_int() || ty.is_vector() {
        return None;
    }
    let all = u64::MAX >> (64 - ty.scalar_bits());
    let given: Option<Vec<(u64, u64)>> = cases.iter().map(|c| Some((c.0, f.as_iconst(c.1)? as u64 & all))).collect();
    let given = given?;
    let c = given[0].1;
    if given.iter().all(|g| g.1 == c) {
        return Some(Answer::Constant(ty, c));
    }
    if ty == Type::B1 {
        let [(a, x), (b, _)] = given[..] else { return None };
        return Some(Answer::Is(if x == 1 { a } else { b }));
    }
    let apart = c.wrapping_sub(k) & all;
    given.iter().all(|g| g.0.wrapping_add(apart) & all == g.1).then_some(Answer::Key(ty, apart))
}

fn cases_that_are_the_answer(f: &mut Function, cfg: &Cfg, claims: &Asked) -> bool {
    let mut changed = false;
    for &b in &cfg.rpo {
        let Term::Switch { val, cases, default } = f.blocks[b].term else { continue };
        let key = f.ty(val);
        if !key.is_int() || key == Type::B1 {
            continue;
        }
        let all = u64::MAX >> (64 - key.scalar_bits());
        let mut ways: Vec<(u64, Target)> = f.cases[cases].iter().map(|c| (c.0 as u64 & all, c.1)).collect();
        ways.sort_by_key(|w| w.0);
        if ways.len() < 2 || ways.last().unwrap().0 - ways[0].0 != ways.len() as u64 - 1 {
            continue;
        }
        let claims = claims.about(f);
        let mut made = vec![];
        for w in &mut ways {
            if let Term::Jump(on) = f.blocks[w.1.block].term
                && w.1.args.is_empty()
                && !cfg.dominates(w.1.block, on.block)
                && claims.work(f, w.1.block).all(|i| is_leaf(&f.insts[i].op))
            {
                made.extend(f.blocks[w.1.block].insts.iter().map(|i| f.insts[*i].first));
                w.1 = on;
            }
        }
        let to = ways[0].1.block;
        if to == b || ways.iter().any(|w| w.1.block != to || w.1.args.len() != f.blocks[to].params.len()) {
            continue;
        }
        let told = |k: usize| answer(f, &ways.iter().map(|w| (w.0, f.vals[w.1.args][k])).collect::<Vec<_>>());
        let Some(answers) = (0..ways[0].1.args.len()).map(told).collect::<Option<Vec<Answer>>>() else { continue };
        let far = |a: &Answer| matches!(a, Answer::Same(v) if made.contains(v));
        if answers.iter().any(far) || answers.iter().filter(|a| matches!(a, Answer::Key(..) | Answer::Is(_))).count() > MAX_SELECTS {
            continue;
        }
        let span = f.blocks[b].term_span;
        let mut put = |op: Inst, ty: Type| {
            let i = f.make_inst(op, &[ty], span);
            f.blocks[b].insts.push(i);
            f.insts[i].first
        };
        let mut args = vec![];
        for a in answers {
            args.push(match a {
                Answer::Same(v) => v,
                Answer::Constant(ty, c) => put(fold::iconst(ty, c), ty),
                Answer::Is(k) => {
                    let k = put(fold::iconst(key, k), key);
                    put(Inst::Cmp(Cc::Eq, val, k), Type::B1)
                }
                Answer::Key(ty, apart) => {
                    let v = match ty.scalar_bits().cmp(&key.scalar_bits()) {
                        std::cmp::Ordering::Equal => val,
                        std::cmp::Ordering::Less => put(Inst::Cast(CastOp::Trunc, ty, val), ty),
                        std::cmp::Ordering::Greater => put(Inst::Cast(CastOp::Zext, ty, val), ty),
                    };
                    match apart {
                        0 => v,
                        _ => {
                            let apart = put(fold::iconst(ty, apart), ty);
                            put(Inst::Bin(BinOp::Add, v, apart), ty)
                        }
                    }
                }
            });
        }
        let (first, more) = (ways[0].0, ways.len() as u64 - 1);
        let mut at = val;
        if first != 0 {
            let k = put(fold::iconst(key, first.wrapping_neg()), key);
            at = put(Inst::Bin(BinOp::Add, val, k), key);
        }
        let k = put(fold::iconst(key, more), key);
        let cond = put(Inst::Cmp(Cc::Ule, at, k), Type::B1);
        let args = f.vals.extend(args);
        f.blocks[b].term = Term::Br { cond, then: Target { block: to, args }, els: default, hint: Hint::None };
        changed = true;
    }
    changed
}

fn if_convert(body: &mut Body, last: bool) -> Change {
    let mut claims = Asked::default();
    let cfg = body.cfg();
    let named = last && cases_that_are_the_answer(&mut body.f, &cfg, &claims);
    if named {
        claims = Asked::default();
        body.invalidate(Change::Cfg);
    }
    let cfg = body.cfg();
    let split = last && split_returns(&mut body.f, &cfg, &claims);
    if split {
        claims = Asked::default();
        body.invalidate(Change::Cfg);
    }
    let cfg = body.cfg();
    let joined = branches_to_ranges(&mut body.f, &cfg, &claims) | split | named;
    if joined {
        claims = Asked::default();
        body.invalidate(Change::Cfg);
    }
    let cfg = body.cfg();
    let width = body.cpu().dispatch as u32;
    let f = &mut body.f;
    let hoisted = hoist_common(f, &cfg);
    if hoisted {
        claims = Asked::default();
    }
    let mut changed = hoisted | joined;
    if !cfg.rpo.iter().any(|b| matches!(f.blocks[*b].term, Term::Br { .. }) || last && matches!(f.blocks[*b].term, Term::Switch { .. })) {
        return Change::cfg(changed);
    }
    let steering = steering_params(f, &cfg, &claims);
    let claims = claims.about(f);
    let mut consumed = BitSet::new(f.blocks.len());
    for &b in cfg.rpo.iter().rev() {
        if consumed.contains(b.0 as usize) {
            continue;
        }
        if last && !f.blocks[b].cold && choose_arms(f, claims, &cfg, b, &steering, &mut consumed) {
            changed = true;
            continue;
        }
        if last && let Some(arm) = counts_without_branch(f, claims, &cfg, b) {
            consumed.insert(arm.0 as usize);
            changed = true;
            continue;
        }
        while let Term::Br { cond, then, els, hint } = f.blocks[b].term {
            if last && hint != Hint::None && then.block == els.block {
                break;
            }
            let alone = |f: &Function, t: Target| matches!(cfg.preds[t.block], [_]) && t.args.is_empty() && f.blocks[t.block].params.is_empty() && !consumed.contains(t.block.0 as usize) && t.block != b;
            if last && hint == Hint::None && !f.blocks[b].cold && alone(f, then) && alone(f, els) && trades_places(f, claims, b, cond, then.block, els.block) {
                consumed.insert(then.block.0 as usize);
                consumed.insert(els.block.0 as usize);
                changed = true;
                break;
            }
            let meets = |f: &Function, x: Target, y: Target, j: Target, k: Target| {
                j.block == k.block && x.block != y.block && ![b, x.block, y.block].contains(&j.block) && cfg.preds[j.block].len() == 2 && alone(f, x) && alone(f, y)
            };
            let arm = |f: &Function, t: Target| -> Option<(Target, u32)> {
                match f.blocks[t.block].term {
                    Term::Jump(j) if alone(f, t) => {
                        let loads = || last && hint == Hint::None && !f.blocks[b].cold && has_one_load(f, claims, t.block);
                        Some((j, speculation_cost(f, claims, t.block).or_else(|| if loads() { cost_with_loads(f, &cfg, claims, b, t.block) } else { None })?))
                    }
                    _ => None,
                }
            };
            let (a, c) = (arm(f, then), arm(f, els));
            let (a, c) = match (f.blocks[then.block].term, f.blocks[els.block].term) {
                (Term::Jump(j), Term::Jump(k)) if a.is_none() && c.is_none() && hint == Hint::None && meets(f, then, els, j, k) && common_stores(f, claims, then.block, els.block, j.block) => {
                    changed = true;
                    (arm(f, then), arm(f, els))
                }
                _ => (a, c),
            };
            if last && hint == Hint::None && !f.blocks[b].cold && alone(f, then) && alone(f, els) && child_by_order(f, b, cond, then.block, els.block) {
                consumed.insert(then.block.0 as usize);
                consumed.insert(els.block.0 as usize);
                changed = true;
                break;
            }
            let plan = match (a, c) {
                (Some((j, x)), Some((k, y))) if j.block == k.block => Some((j, k, x + y, vec![then.block, els.block])),
                (Some((j, x)), _) if j.block == els.block => Some((j, els, x, vec![then.block])),
                (_, Some((k, y))) if k.block == then.block => Some((then, k, y, vec![els.block])),
                _ if then.block == els.block => Some((then, els, 0, vec![])),
                _ => None,
            };
            let Some((x, y, cost, arms)) = plan else { break };
            if x.block == b || f.blocks[x.block].params.len() != x.args.len() {
                break;
            }
            let is_condition = |f: &Function, k: usize| {
                let (p, q) = (f.vals[x.args][k], f.vals[y.args][k]);
                f.ty(p) == Type::B1 && f.as_iconst(p) == Some(1) && f.as_iconst(q) == Some(0)
            };
            let (conditions, differing): (Vec<usize>, Vec<usize>) = (0..x.args.len()).filter(|k| f.vals[x.args][*k] != f.vals[y.args][*k]).partition(|k| is_condition(f, *k));
            if differing.iter().any(|k| steers(f, &steering, x.block, *k, 3)) {
                break;
            }
            if differing.len() != 1 && arms.iter().any(|a| has_one_load(f, claims, *a)) {
                break;
            }
            let float = differing.iter().any(|k| !f.ty(f.vals[x.args][*k]).is_gpr());
            let allowed = if f.blocks[b].cold {
                cost <= 1 && differing.len() <= 1
            } else if hint != Hint::None {
                cost == 0 && differing.len() <= 1
            } else {
                cost <= MAX_SPECULATED && differing.len() <= MAX_SELECTS && cost + differing.len() as u32 <= MAX_SPECULATED + 1
            };
            let limits = |f: &Function, k: usize| {
                let number = |v: Value| match f.def_inst(v) {
                    Some(Inst::Fconst(ty, bits)) => Some(floats::of_bits(ty, bits)),
                    _ => None,
                };
                cost <= MAX_SPECULATED && floats::chosen_limit(f, (cond, f.vals[x.args][k], f.vals[y.args][k]), number).is_some()
            };
            let is_limit = float && hint == Hint::None && !f.blocks[b].cold && matches!(differing[..], [k] if limits(f, k));
            let work = cost + differing.len() as u32;
            let fits = last && hint == Hint::None && !f.blocks[b].cold && !float && differing.len() == MAX_SELECTS + 1 && work <= width;
            let allowed = allowed || fits && rest_is_chosen(f, &arms, differing.iter().map(|k| (f.vals[x.args][*k], f.vals[y.args][*k])));
            if !allowed && !(cost == 0 && differing.is_empty() && conditions.is_empty()) || float && !is_limit && differing.len() + cost as usize > 1 {
                break;
            }
            for a in &arms {
                let insts = std::mem::take(&mut f.blocks[*a].insts);
                f.blocks[*a].term = Term::Unreachable;
                for i in insts.into_iter().filter(|i| !claims.has(*i)) {
                    if let Inst::Load(_, _, _, mem) = &mut f.insts[i].op {
                        *mem = speculative(*mem);
                    }
                    f.blocks[b].insts.push(i);
                }
                consumed.insert(a.0 as usize);
            }
            let mut args = f.vals[x.args].to_vec();
            conditions.iter().for_each(|k| args[*k] = cond);
            for k in differing {
                let (p, q) = (f.vals[x.args][k], f.vals[y.args][k]);
                let i = f.make_inst(Inst::Select(cond, p, q), &[f.ty(p)], f.blocks[b].term_span);
                f.blocks[b].insts.push(i);
                args[k] = f.insts[i].first;
            }
            let args = f.vals.extend(args);
            f.blocks[b].term = Term::Jump(Target { block: x.block, args });
            changed = true;
        }
    }
    Change::cfg(changed)
}

const MOST_ARMS_AT_ONCE: usize = 4;
const MOST_FOR_ALL_ARMS: u32 = 6;
const MOST_BLOCKS_BACK: usize = 8;

enum Way {
    Given(Vec<Value>),
    Known(bool),
}

fn from_memory(f: &Function, v: Value) -> bool {
    match f.def_inst(v) {
        Some(Inst::Load(..)) => true,
        Some(Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc | CastOp::PtrToInt, _, x)) => from_memory(f, x),
        _ => false,
    }
}

fn key_test(f: &Function, b: Block) -> Option<(Value, i64, Target, Target)> {
    let Term::Br { cond, then, els, hint: Hint::None } = f.blocks[b].term else { return None };
    let Some(Inst::Cmp(cc @ (Cc::Eq | Cc::Ne), x, k)) = f.def_inst(cond) else { return None };
    let k = f.as_iconst(k).filter(|_| f.ty(x).is_int() && f.ty(x) != Type::B1)?;
    Some(if cc == Cc::Eq { (x, k, then, els) } else { (x, k, els, then) })
}

fn lies_between(f: &Function, cfg: &Cfg, claims: &Claims, mut b: Block, p: Value, at: i64, size: i64) -> bool {
    let (mut low, mut high) = (i64::MAX, i64::MIN);
    let (mut above, mut readable) = (vec![], vec![]);
    let is_told = |above: &[(Value, bool)], readable: &[(Value, Value, i64)]| readable.iter().any(|r| is_among(f, above, (p, at, size), *r));
    for _ in 0..MOST_BLOCKS_BACK {
        for &i in f.blocks[b].insts.iter().rev().filter(|i| !claims.has(**i) || matches!(f.insts[**i].op, Inst::Assume(_) | Inst::Valid(..))) {
            let (q, off, ty) = match f.insts[i].op {
                Inst::Load(ty, q, off, mem) if !mem.has(Mem::VOLATILE) && !mem.has(Mem::AHEAD) && !mem.has(Mem::IN_PAGE) => (q, off, ty),
                Inst::Store(v, q, off, mem) if !mem.has(Mem::VOLATILE) => (q, off, f.ty(v)),
                op if op.is_pure() || matches!(op, Inst::Load(..)) => continue,
                Inst::Valid(q, n, one) => {
                    readable.push((q, n, one as i64));
                    continue;
                }
                Inst::Assume(c) => {
                    above.push((c, true));
                    continue;
                }
                _ => return is_told(&above, &readable),
            };
            if q == p {
                low = low.min(off as i64);
                high = high.max(off as i64 + ty.bytes() as i64);
                if low <= at && at + size <= high {
                    return true;
                }
            }
        }
        let up = match cfg.preds[b][..] {
            [up] if up != b && !matches!(f.blocks[up].term, Term::Invoke { .. }) => Some(up),
            _ => None,
        };
        if let Some(up) = up
            && let Term::Br { cond, then, els, .. } = f.blocks[up].term
            && then.block != els.block
        {
            above.push((cond, then.block == b));
        }
        if is_told(&above, &readable) {
            return true;
        }
        let Some(up) = up else { return false };
        b = up;
    }
    false
}

fn has_one_load(f: &Function, claims: &Claims, b: Block) -> bool {
    claims.work(f, b).filter(|i| matches!(f.insts[*i].op, Inst::Load(..))).count() == 1
}

fn is_among(f: &Function, above: &[(Value, bool)], (p, at, size): (Value, i64, i64), (from, n, one): (Value, Value, i64)) -> bool {
    let plain = |v: Value| match f.def_inst(v) {
        Some(Inst::Cast(CastOp::Zext, _, x)) => x,
        _ => v,
    };
    let known = || {
        above.iter().filter_map(|(c, truth)| match f.def_inst(*c) {
            Some(Inst::Cmp(cc, x, y)) => Some((if *truth { cc } else { cc.negate() }, x, y)),
            _ => None,
        })
    };
    let has_more_than = |k: i64| {
        let told = |cc: Cc, y: Value| {
            let y = f.as_iconst(y).filter(|y| *y >= 0);
            y.is_some_and(|y| match cc {
                Cc::Ugt => y >= k,
                Cc::Uge | Cc::Eq => y > k,
                Cc::Ne => y == 0 && k == 0,
                _ => false,
            })
        };
        f.as_iconst(n).is_some_and(|n| n > k) || known().any(|(cc, x, y)| plain(x) == plain(n) && told(cc, y) || plain(y) == plain(n) && told(cc.swap(), x))
    };
    if one <= 0 || at < 0 {
        return false;
    }
    if p == from {
        return has_more_than((at + size - 1) / one);
    }
    let Some(Inst::Addr { base, index, scale, disp }) = f.def_inst(p) else { return false };
    let at = at + disp as i64;
    if base != from || at < 0 {
        return false;
    }
    if index.is_none() {
        return has_more_than((at + size - 1) / one);
    }
    scale as i64 == one && at + size <= one && known().any(|(cc, x, y)| cc == Cc::Ult && plain(x) == plain(index) && plain(y) == plain(n) || cc == Cc::Ugt && plain(y) == plain(index) && plain(x) == plain(n))
}

fn cost_with_loads(f: &Function, cfg: &Cfg, claims: &Claims, b: Block, arm: Block) -> Option<u32> {
    let is_load = |i: InstId| matches!(f.insts[i].op, Inst::Load(..));
    let mut cost = 0;
    for i in claims.work(f, arm) {
        cost += match f.insts[i].op {
            Inst::Load(ty, p, off, mem) if !mem.has(Mem::VOLATILE) && ty != Type::B1 && lies_between(f, cfg, claims, b, p, off as i64, ty.bytes() as i64) => 1,
            _ if is_load(i) => return None,
            _ => cost_of(f, i)?,
        };
    }
    Some(cost)
}

fn test_alone(f: &Function, claims: &Claims, j: Block) -> Option<(Target, Target)> {
    let [p] = f.blocks[j].params[..] else { return None };
    let Term::Br { cond, then, els, .. } = f.blocks[j].term else { return None };
    let told = |t: Target| f.vals[t.args].contains(&p);
    (cond == p && then.block != els.block && !told(then) && !told(els) && claims.work(f, j).next().is_none()).then_some((then, els))
}

fn choose_arms(f: &mut Function, claims: &Claims, cfg: &Cfg, b: Block, steering: &[Value], consumed: &mut BitSet) -> bool {
    let mut tests = vec![];
    let (x, cases, default) = match f.blocks[b].term {
        Term::Switch { val, cases, default } => (val, f.cases[cases].to_vec(), default),
        _ => {
            let Some((x, k, hit, mut miss)) = key_test(f, b) else { return false };
            let mut cases = vec![(k, hit)];
            while cases.len() < MOST_ARMS_AT_ONCE
                && let Some((y, k, hit, next)) = key_test(f, miss.block)
                && y == x
                && miss.args.is_empty()
                && matches!(cfg.preds[miss.block], [_])
                && f.blocks[miss.block].params.is_empty()
                && claims.work(f, miss.block).all(|i| is_leaf(&f.insts[i].op) || matches!(f.insts[i].op, Inst::Cmp(..)))
            {
                tests.push(miss.block);
                if !cases.iter().any(|c| c.0 == k) {
                    cases.push((k, hit));
                }
                miss = next;
            }
            (x, cases, miss)
        }
    };
    if !(2..MOST_ARMS_AT_ONCE).contains(&cases.len()) || !from_memory(f, x) {
        return false;
    }
    let mut arms: Vec<Block> = vec![];
    let mut cost = 0;
    let mut ways: Vec<Target> = vec![];
    for t in cases.iter().map(|c| c.1).chain([default]) {
        let alone = matches!(cfg.preds[t.block], [_]) && t.args.is_empty() && f.blocks[t.block].params.is_empty() && t.block != b && !consumed.contains(t.block.0 as usize) && !tests.contains(&t.block);
        match f.blocks[t.block].term {
            Term::Jump(j) if alone && !arms.contains(&t.block) => {
                let Some(more) = cost_with_loads(f, cfg, claims, b, t.block) else { return false };
                cost += more;
                arms.push(t.block);
                ways.push(j);
            }
            _ => ways.push(t),
        }
    }
    let tested = ways.iter().find_map(|w| test_alone(f, claims, w.block).map(|t| (w.block, t)));
    let to = tested.map_or(ways[0].block, |t| t.0);
    if cost > MOST_FOR_ALL_ARMS || arms.is_empty() || to == b || arms.contains(&to) || tests.contains(&to) {
        return false;
    }
    let same = |a: Target, b: Target| a.block == b.block && f.vals[a.args] == f.vals[b.args];
    let mut given: Vec<Way> = vec![];
    for w in &ways {
        given.push(match tested {
            _ if w.block == to && w.args.len() == f.blocks[to].params.len() => Way::Given(f.vals[w.args].to_vec()),
            Some((_, (then, _))) if same(*w, then) => Way::Known(true),
            Some((_, (_, els))) if same(*w, els) => Way::Known(false),
            _ => return false,
        });
    }
    let arg = |w: &Way, k: usize| match w {
        Way::Given(args) => Ok(args[k]),
        Way::Known(is) => Err(*is),
    };
    let differing: Vec<usize> = (0..f.blocks[to].params.len()).filter(|k| given.iter().any(|g| arg(g, *k) != arg(&given[0], *k))).collect();
    let [k] = differing[..] else { return false };
    let ty = f.ty(f.blocks[to].params[k]);
    if !ty.is_int() || ty == Type::B1 && tested.is_none() || steers(f, steering, to, k, 3) {
        return false;
    }
    for a in tests.into_iter().chain(arms) {
        let insts = std::mem::take(&mut f.blocks[a].insts);
        f.blocks[a].term = Term::Unreachable;
        for i in insts.into_iter().filter(|i| !claims.has(*i)) {
            if let Inst::Load(_, _, _, mem) = &mut f.insts[i].op {
                *mem = speculative(*mem);
            }
            f.blocks[b].insts.push(i);
        }
        consumed.insert(a.0 as usize);
    }
    let span = f.blocks[b].term_span;
    let add = |f: &mut Function, op: Inst, ty: Type| {
        let i = f.make_inst(op, &[ty], span);
        f.blocks[b].insts.push(i);
        f.insts[i].first
    };
    let mut args = match &given[cases.len()] {
        Way::Given(args) => args.clone(),
        Way::Known(is) => vec![add(f, fold::iconst(ty, *is as u64), ty)],
    };
    for (case, own) in cases.iter().zip(&given).rev() {
        let key = add(f, fold::iconst(f.ty(x), case.0 as u64), f.ty(x));
        args[k] = match own {
            Way::Given(own) => {
                let hit = add(f, Inst::Cmp(Cc::Eq, x, key), Type::B1);
                add(f, Inst::Select(hit, own[k], args[k]), ty)
            }
            Way::Known(true) => {
                let hit = add(f, Inst::Cmp(Cc::Eq, x, key), Type::B1);
                add(f, Inst::Bin(BinOp::Or, hit, args[k]), ty)
            }
            Way::Known(false) => {
                let other = add(f, Inst::Cmp(Cc::Ne, x, key), Type::B1);
                add(f, Inst::Bin(BinOp::And, other, args[k]), ty)
            }
        };
    }
    let args = f.vals.extend(args);
    f.blocks[b].term = Term::Jump(Target { block: to, args });
    true
}

const MOST_TRADED: usize = 8;
const STEPS_OF_A_QUESTION: usize = 32;

fn asks_order_of(f: &Function, cond: Value, held: &[Value]) -> bool {
    let (mut work, mut k, mut orders) = (vec![cond], 0, false);
    while k < work.len().min(STEPS_OF_A_QUESTION) {
        let v = work[k];
        k += 1;
        if held.contains(&v) {
            if orders {
                return true;
            }
            continue;
        }
        let Some(op) = f.def_inst(v).filter(|op| op.is_pure()) else { continue };
        orders |= matches!(op, Inst::Cmp(cc, ..) if !matches!(cc, Cc::Eq | Cc::Ne)) || matches!(op, Inst::Fcmp(..));
        f.operands(&op, |x| if !work.contains(&x) { work.push(x) });
    }
    false
}

fn trades_places(f: &mut Function, claims: &Claims, b: Block, cond: Value, then: Block, els: Block) -> bool {
    let (Term::Jump(j), Term::Jump(k)) = (f.blocks[then].term, f.blocks[els].term) else { return false };
    if j.block != k.block || j.block == b {
        return false;
    }
    let own = |x: Block| f.blocks[x].insts.iter().copied().filter(|i| !claims.has(*i)).collect::<Vec<_>>();
    let (ones, others) = (own(then), own(els));
    if ones.len() != others.len() || ones.len() > MOST_TRADED {
        return false;
    }
    let mut pairs: Vec<(Value, Value)> = vec![];
    for (i, o) in ones.iter().zip(&others) {
        let (Inst::Store(v, p, at, m), Inst::Store(w, q, to, n)) = (f.insts[*i].op, f.insts[*o].op) else { return false };
        if (p, at, m) != (q, to, n) || m.has(Mem::VOLATILE) || f.ty(v) != f.ty(w) {
            return false;
        }
        pairs.push((v, w));
    }
    pairs.extend(f.vals[j.args].iter().copied().zip(f.vals[k.args].iter().copied()));
    let mut traded: Vec<(Value, Value)> = pairs.iter().copied().filter(|(v, w)| v != w).collect();
    traded.sort_unstable();
    traded.dedup();
    let is_held = |v: Value| matches!(f.def_inst(v), None | Some(Inst::Load(..))) && !f.ty(v).is_vector();
    let is_trade = traded.iter().all(|(v, w)| is_held(*v) && is_held(*w) && traded.binary_search(&(*w, *v)).is_ok());
    let held: Vec<Value> = traded.iter().map(|t| t.0).collect();
    if !is_trade || traded.len() <= MAX_SELECTS || traded.len() > MOST_TRADED || !asks_order_of(f, cond, &held) {
        return false;
    }
    let span = f.blocks[b].term_span;
    let add = |f: &mut Function, op: Inst, ty: Type| {
        let i = f.make_inst(op, &[ty], span);
        f.blocks[b].insts.push(i);
        f.insts[i].first
    };
    let mut chosen: Vec<Value> = vec![];
    for &(v, w) in &traded {
        let ty = f.ty(v);
        chosen.push(if ty.is_gpr() {
            add(f, Inst::Select(cond, v, w), ty)
        } else {
            let bits = Type::int_of_bytes(ty.bytes());
            let (x, y) = (add(f, Inst::Cast(CastOp::Bitcast, bits, v), bits), add(f, Inst::Cast(CastOp::Bitcast, bits, w), bits));
            let c = add(f, Inst::Select(cond, x, y), bits);
            add(f, Inst::Cast(CastOp::Bitcast, ty, c), ty)
        });
    }
    let stands_for = |(v, w): (Value, Value)| traded.binary_search(&(v, w)).map_or(v, |k| chosen[k]);
    for (k, i) in ones.iter().enumerate() {
        if let Inst::Store(v, ..) = &mut f.insts[*i].op {
            *v = stands_for(pairs[k]);
        }
        f.blocks[b].insts.push(*i);
    }
    let args: Vec<Value> = pairs[ones.len()..].iter().map(|p| stands_for(*p)).collect();
    let args = f.vals.extend(args);
    f.blocks[b].term = Term::Jump(Target { block: j.block, args });
    for x in [then, els] {
        f.blocks[x].insts.clear();
        f.blocks[x].term = Term::Unreachable;
    }
    true
}

fn child_by_order(f: &mut Function, b: Block, cond: Value, then: Block, els: Block) -> bool {
    let (Term::Jump(j), Term::Jump(k)) = (f.blocks[then].term, f.blocks[els].term) else { return false };
    let ([one], [two]) = (&f.blocks[then].insts[..], &f.blocks[els].insts[..]) else { return false };
    let (one, two) = (f.insts[*one], f.insts[*two]);
    let (Inst::Load(ty, p, x, m), Inst::Load(other, q, y, n)) = (one.op, two.op) else { return false };
    let is_order = |f: &Function, c: Value| match f.def_inst(c) {
        Some(Inst::Cmp(cc, a, b)) => !matches!(cc, Cc::Eq | Cc::Ne) && [a, b].iter().any(|v| matches!(f.def_inst(*v), Some(Inst::Load(_, from, ..)) if from == p)),
        _ => false,
    };
    let same = |v: Value, w: Value| v == w || v == one.first && w == two.first;
    if ty != other || p != q || x == y || m.flags != n.flags || m.has(Mem::VOLATILE) || j.block != k.block || j.block == b || !is_order(f, cond) {
        return false;
    }
    let args = f.vals[j.args].to_vec();
    if !args.iter().zip(&f.vals[k.args]).all(|(v, w)| same(*v, *w)) {
        return false;
    }
    let span = f.blocks[b].term_span;
    let add = |f: &mut Function, op: Inst, ty: Type| {
        let i = f.make_inst(op, &[ty], span);
        f.blocks[b].insts.push(i);
        f.insts[i].first
    };
    let place = f.ty(p);
    let near = add(f, Inst::Addr { base: p, index: Value::NONE, scale: 1, disp: x }, place);
    let far = add(f, Inst::Addr { base: p, index: Value::NONE, scale: 1, disp: y }, place);
    let at = add(f, Inst::Select(cond, near, far), place);
    let mem = Mem { align_log2: { m.align_log2 }.min(n.align_log2), flags: m.flags, alias: if { m.alias } == { n.alias } { m.alias } else { AliasId::NONE } };
    let v = add(f, Inst::Load(ty, at, 0, mem), ty);
    let args = f.vals.extend(args.into_iter().map(|a| if a == one.first { v } else { a }));
    f.blocks[b].term = Term::Jump(Target { block: j.block, args });
    f.blocks[then].term = Term::Unreachable;
    f.blocks[els].term = Term::Unreachable;
    f.blocks[then].insts.clear();
    f.blocks[els].insts.clear();
    true
}

const HANDLERS: usize = 6;
const LONGEST_DECODING: usize = 64;

fn steering_params(f: &Function, cfg: &Cfg, claims: &Asked) -> Vec<Value> {
    let mut found = vec![];
    for &b in &cfg.rpo {
        let next = match f.blocks[b].term {
            Term::Switch { val, cases, .. } if cases.len() >= HANDLERS => val,
            Term::TailCall(Callee::Indirect(to, _), _) => to,
            _ => continue,
        };
        let mut wanted: Vec<(Value, bool)> = vec![(next, false)];
        let (mut b, mut seen) = (b, 0);
        loop {
            seen += claims.about(f).size(f, &[b]);
            if seen > LONGEST_DECODING {
                break;
            }
            for &i in f.blocks[b].insts.iter().rev() {
                let node = f.insts[i];
                let Some(loaded) = wanted.iter().filter(|w| node.results().any(|r| r == w.0)).map(|w| w.1).reduce(|a, b| a | b) else { continue };
                let loaded = loaded || matches!(node.op, Inst::Load(..));
                f.operands(&node.op, |v| wanted.push((v, loaded)));
            }
            found.extend(f.blocks[b].params.iter().copied().filter(|p| wanted.contains(&(*p, true))));
            match cfg.preds[b][..] {
                [before] if f.blocks[b].params.is_empty() && before != b => b = before,
                _ => break,
            }
        }
    }
    found
}

fn steers(f: &Function, steering: &[Value], to: Block, k: usize, hops: u32) -> bool {
    if steering.is_empty() {
        return false;
    }
    let p = f.blocks[to].params[k];
    if steering.contains(&p) {
        return true;
    }
    match f.blocks[to].term {
        Term::Jump(t) if hops > 0 => (0..t.args.len()).any(|n| f.vals[t.args][n] == p && steers(f, steering, t.block, n, hops - 1)),
        _ => false,
    }
}

fn form_switches(body: &mut Body) -> Change {
    let cfg = body.cfg();
    let f = &mut body.f;
    let mut gone = BitSet::new(f.blocks.len());
    let mut changed = false;
    let test = |f: &Function, b: Block| -> Option<(Value, i64, Target, Target)> {
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
        let Some(Inst::Cmp(cc @ (Cc::Eq | Cc::Ne), x, k)) = f.def_inst(cond) else { return None };
        let k = f.as_iconst(k)?;
        if !f.ty(x).is_int() || f.ty(x) == Type::B1 {
            return None;
        }
        Some(if cc == Cc::Eq { (x, k, then, els) } else { (x, k, els, then) })
    };
    for &b in &cfg.rpo {
        if gone.contains(b.0 as usize) {
            continue;
        }
        let Some((x, k, hit, miss)) = test(f, b) else { continue };
        let mut cases = vec![(k, hit)];
        let mut default = miss;
        let mut absorbed = vec![];
        while let Some((y, k, hit, miss)) = test(f, default.block) {
            let bd = &f.blocks[default.block];
            let only_test = bd.insts.iter().all(|i| matches!(f.insts[*i].op, Inst::Cmp(..)) && matches!(bd.term, Term::Br { cond, .. } if cond == f.insts[*i].first));
            if y != x || !only_test || !default.args.is_empty() || cfg.preds[default.block].len() != 1 || !bd.params.is_empty() {
                break;
            }
            absorbed.push(default.block);
            if !cases.iter().any(|c| c.0 == k) {
                cases.push((k, hit));
            }
            default = miss;
        }
        if cases.len() < 3 {
            continue;
        }
        for a in absorbed {
            gone.insert(a.0 as usize);
            let tests = std::mem::take(&mut f.blocks[a].insts);
            f.blocks[b].insts.extend(tests);
            f.blocks[a].term = Term::Unreachable;
        }
        let cases = f.cases.extend(cases);
        f.blocks[b].term = Term::Switch { val: x, cases, default };
        changed = true;
    }
    Change::cfg(changed)
}

fn merge_tails(body: &mut Body) -> Change {
    let cfg = body.cfg();
    let f = &mut body.f;
    if cfg.rpo.len() < 3 {
        return Change::None;
    }
    let mut home: Vec<Block> = vec![Block::NONE; f.values.len()];
    for &b in &cfg.rpo {
        for &p in &f.blocks[b].params {
            home[p.0 as usize] = b;
        }
        for &i in &f.blocks[b].insts {
            f.insts[i].results().for_each(|r| home[r.0 as usize] = b);
        }
    }
    let mut leaks = BitSet::new(f.blocks.len());
    for &b in &cfg.rpo {
        let mut check = |v: Value| {
            let h = home[v.0 as usize];
            if h != b {
                leaks.insert(h.0 as usize);
            }
        };
        for &i in &f.blocks[b].insts {
            f.operands(&f.insts[i].op, &mut check);
        }
        f.term_operands(&f.blocks[b].term, &mut check);
    }
    let mut seen: FxHashMap<u64, Vec<Block>> = FxHashMap::default();
    let mut merged: FxHashMap<Block, Block> = FxHashMap::default();
    for &b in cfg.rpo[1..].iter().rev() {
        if leaks.contains(b.0 as usize) || cfg.preds[b].iter().any(|p| cfg.dominates(b, *p) || matches!(f.blocks[*p].term, Term::Invoke { .. })) {
            continue;
        }
        f.map_targets(b, |t| Target { block: *merged.get(&t.block).unwrap_or(&t.block), args: t.args });
        let h = shape_hash(f, b, &home);
        let bucket = seen.entry(h).or_default();
        match bucket.iter().find(|o| same_block(f, b, **o)) {
            Some(o) => {
                merged.insert(b, *o);
            }
            None => bucket.push(b),
        }
    }
    if merged.is_empty() {
        return Change::None;
    }
    for &b in &cfg.rpo {
        f.map_targets(b, |t| Target { block: *merged.get(&t.block).unwrap_or(&t.block), args: t.args });
    }
    Change::Cfg
}

const LONGEST_REST: usize = 48;
const MOST_IN_REST: usize = 8;

fn part_ways(body: &mut Body) -> Change {
    let calls = |f: &Function, b: Block| matches!(f.blocks[b].term, Term::Invoke { .. }) || f.blocks[b].insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(..)));
    if body.f.sig.conv != Conv::Chain || !body.f.blocks.iter().any(|b| b.cold) {
        return Change::None;
    }
    let cfg = body.cfg();
    let f = &mut body.f;
    if cfg.rpo.iter().any(|b| !f.blocks[*b].cold && calls(f, *b)) {
        return Change::None;
    }
    let mut cloner = Cloner::default();
    let mut changed = false;
    for &b in &cfg.rpo {
        let Term::Jump(Target { block: to, args }) = f.blocks[b].term else { continue };
        if !f.blocks[b].cold || f.blocks[to].cold {
            continue;
        }
        let Some(rest) = rest_from(f, &cfg, to) else { continue };
        cloner.clear();
        cloner.region(f, &rest);
        rest.iter().for_each(|r| f.blocks[cloner.block(*r)].cold = true);
        f.blocks[b].term = Term::Jump(Target { block: cloner.block(to), args });
        changed = true;
    }
    Change::cfg(changed)
}

fn rest_from(f: &Function, cfg: &Cfg, to: Block) -> Option<Vec<Block>> {
    let claims = Claims::of(f);
    let mut rest = vec![to];
    let (mut k, mut size) = (0, 0);
    while k < rest.len() {
        let b = rest[k];
        size += claims.size(f, &[b]);
        if size > LONGEST_REST || rest.len() > MOST_IN_REST {
            return None;
        }
        let mut forward = true;
        f.successors(b, |t| {
            forward &= (t.block.0 as usize) < cfg.order.len() && cfg.place(t.block) > cfg.place(b);
            if !rest.contains(&t.block) {
                rest.push(t.block);
            }
        });
        if !forward {
            return None;
        }
        k += 1;
    }
    Some(rest)
}

fn shape_hash(f: &Function, b: Block, home: &[Block]) -> u64 {
    let mut h = 0u64;
    let mut add = |x: u64| h = (h ^ x).wrapping_mul(0xf135_7aea_2e62_a9c5).rotate_left(23);
    let operand = |v: Value| if home[v.0 as usize] == b { 1 << 40 } else { v.0 as u64 };
    add(f.blocks[b].params.len() as u64);
    for &i in &f.blocks[b].insts {
        let op = f.insts[i].op;
        add(discriminant(&op));
        f.operands(&op, |v| add(operand(v)));
    }
    let t = &f.blocks[b].term;
    add(match t {
        Term::Jump(_) => 1,
        Term::Br { .. } => 2,
        Term::Switch { .. } => 3,
        Term::Ret(_) => 4,
        Term::Fail(_) => 5,
        Term::Invoke { .. } => 6,
        Term::TailCall(..) => 7,
        Term::Trap(_) => 8,
        Term::Unreachable | Term::None => 9,
    });
    f.successors(b, |t| add(t.block.0 as u64));
    f.term_operands(t, |v| add(operand(v)));
    h
}
fn discriminant(op: &Inst) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = dream_base::hash::FxHasher::default();
    std::mem::discriminant(op).hash(&mut h);
    h.finish()
}

fn same_block(f: &Function, a: Block, b: Block) -> bool {
    let (x, y) = (&f.blocks[a], &f.blocks[b]);
    if x.params.len() != y.params.len() || x.insts.len() != y.insts.len() || x.params.iter().zip(&y.params).any(|(p, q)| f.ty(*p) != f.ty(*q)) {
        return false;
    }
    let mut map: FxHashMap<Value, Value> = x.params.iter().copied().zip(y.params.iter().copied()).collect();
    let same = |p: Value, q: Value, map: &FxHashMap<Value, Value>| map.get(&p).copied().unwrap_or(p) == q;
    let lists = |p: List<Value>, q: List<Value>, map: &FxHashMap<Value, Value>| p.len() == q.len() && f.vals[p].iter().zip(&f.vals[q]).all(|(p, q)| same(*p, *q, map));
    for (&i, &j) in x.insts.iter().zip(&y.insts) {
        let (m, n) = (&f.insts[i], &f.insts[j]);
        let (mut p, mut q) = (m.op, n.op);
        if m.op.may_trap() && f.spans[i] != f.spans[j] {
            return false;
        }
        let (l, r) = (visit_direct(&mut p, |v| *v = map.get(v).copied().unwrap_or(*v)), visit_direct(&mut q, |_| {}));
        match (l, r) {
            (Some(l), Some(r)) => {
                if !lists(l, r, &map) {
                    return false;
                }
                if let (Inst::Call(_, a) | Inst::Syscall(a), Inst::Call(_, b) | Inst::Syscall(b)) = (&mut p, &q) {
                    *a = *b;
                }
            }
            (None, None) => {}
            _ => return false,
        }
        if p != q || m.count != n.count || m.results().zip(n.results()).any(|(p, q)| f.ty(p) != f.ty(q)) {
            return false;
        }
        map.extend(m.results().zip(n.results()));
    }
    let target = |p: Target, q: Target| p.block == q.block && lists(p.args, q.args, &map);
    let val = |p: Value, q: Value| same(p, q, &map);
    let callee = |p: Callee, q: Callee| match (p, q) {
        (Callee::Func(p), Callee::Func(q)) => p == q,
        (Callee::Indirect(p, s), Callee::Indirect(q, t)) => s == t && val(p, q),
        _ => false,
    };
    match (x.term, y.term) {
        (Term::Jump(p), Term::Jump(q)) => target(p, q),
        (Term::Br { cond: c, then: p, els: q, hint: h }, Term::Br { cond: d, then: r, els: s, hint: i }) => val(c, d) && target(p, r) && target(q, s) && h == i,
        (Term::Switch { val: v, cases: c, default: p }, Term::Switch { val: w, cases: d, default: q }) => {
            val(v, w) && target(p, q) && c.len() == d.len() && f.cases[c].iter().zip(&f.cases[d]).all(|(p, q)| p.0 == q.0 && target(p.1, q.1))
        }
        (Term::Ret(p), Term::Ret(q)) | (Term::Fail(p), Term::Fail(q)) => lists(p, q, &map),
        (Term::Invoke { callee: c, args: a, ok: p, err: q }, Term::Invoke { callee: d, args: b, ok: r, err: s }) => callee(c, d) && lists(a, b, &map) && target(p, r) && target(q, s),
        (Term::TailCall(c, a), Term::TailCall(d, b)) => callee(c, d) && lists(a, b, &map),
        (Term::Trap(p), Term::Trap(q)) => p == q && x.term_span == y.term_span,
        (Term::Unreachable, Term::Unreachable) => true,
        _ => false,
    }
}
