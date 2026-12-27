use crate::needs::Unfit;
use crate::known::is_a_word;
use crate::sure::{self, Sure};
use dream_base::{FxHashSet, Span as Place};
use dream_ir::cfg::{Cfg, Loop, LoopId};
use dream_ir::floats::{self, Span};
use dream_ir::{BinOp, Block, Callee, CastOp, Def, Fcc, Function, Inst, InstId, Module, Term, Type, UnOp, Value};
use dream_opt::loops::canon;
use dream_opt::loops::edit::Emit;
use dream_opt::loops::known::Known;
use dream_opt::loops::scev::Nest;
use dream_opt::loops::small::in_versions;

const MOST_TURNS: u32 = 64;
const MOST_UNTIL_IT_RESTS: u32 = 4;
const DEEPEST: u32 = 12;
const MOST_ASKED: usize = 4;
const MOST_COPIED: usize = 400;
const MOST_FOR_ONE: usize = 120;
const LEAST_CASTS: u32 = 4;
const STEPS: u32 = 16;
const LEAST_LIMIT: u32 = 12 * STEPS;
const MOST_LIMIT: u32 = 31 * STEPS;

pub type Facts = Vec<(Value, Span)>;

struct Turns {
    all: u32,
    past: Option<(Block, u32)>,
}

pub struct Held {
    pub at_head: Facts,
    pub past: Option<(Block, Facts)>,
}

fn carried<'a>(f: &'a Function, l: &'a Loop, cfg: &'a Cfg, is_back: bool, k: usize) -> impl Iterator<Item = Option<Value>> + 'a {
    let mut all = vec![];
    for p in cfg.preds[l.header].iter().filter(move |p| l.blocks.contains(p) == is_back) {
        f.successors(*p, |t| {
            if t.block == l.header {
                all.push(f.vals[t.args].get(k).copied());
            }
        });
    }
    all.into_iter()
}

fn number(f: &Function, v: Value, now: &[(Value, Option<u32>)], depth: u32) -> Option<u32> {
    if let Some((_, x)) = now.iter().find(|x| x.0 == v) {
        return *x;
    }
    let is_word = |v: Value| matches!(f.ty(v), Type::I32 | Type::B1);
    if depth == 0 || !is_word(v) {
        return None;
    }
    let of = |v: Value| number(f, v, now, depth - 1);
    Some(match f.def_inst(v)? {
        Inst::Iconst(_, k) => k as u32,
        Inst::Cmp(cc, x, y) if is_word(x) => {
            use dream_ir::Cc::{Eq, Ne, Uge, Ugt, Ule, Ult};
            let (x, y) = (of(x)?, of(y)?);
            let holds = if matches!(cc, Eq | Ne | Ult | Ule | Ugt | Uge) { cc.holds(x as i64, y as i64) } else { cc.holds(x as i32 as i64, y as i32 as i64) };
            holds as u32
        }
        Inst::Bin(op, x, y) => {
            let (x, y) = (of(x)?, of(y)?);
            match op {
                BinOp::Add => x.wrapping_add(y),
                BinOp::Sub => x.wrapping_sub(y),
                BinOp::Mul => x.wrapping_mul(y),
                BinOp::And => x & y,
                BinOp::Or => x | y,
                BinOp::Xor => x ^ y,
                BinOp::Shl if y < 32 => x << y,
                BinOp::LShr if y < 32 => x >> y,
                _ => return None,
            }
        }
        _ => return None,
    })
}

fn turns(f: &Function, cfg: &Cfg, l: &Loop) -> Option<Turns> {
    let leaving: Vec<(Block, Value, bool, Block)> = l.blocks.iter().filter_map(|&b| {
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
        let stays = l.blocks.contains(&then.block);
        let is_asked = stays != l.blocks.contains(&els.block) && l.latches.iter().all(|x| cfg.dominates(b, *x));
        is_asked.then_some((b, cond, stays, if stays { then.block } else { els.block }))
    }).collect();
    if leaving.is_empty() {
        return None;
    }
    let params = &f.blocks[l.header].params;
    let one = |mut all: std::vec::IntoIter<Option<u32>>| all.next().flatten().filter(|x| all.all(|y| y == Some(*x)));
    let each = |is_back: bool, now: &[(Value, Option<u32>)]| -> Vec<(Value, Option<u32>)> {
        params.iter().enumerate().map(|(k, p)| {
            let all: Vec<Option<u32>> = if f.ty(*p) == Type::I32 { carried(f, l, cfg, is_back, k).map(|v| number(f, v?, now, DEEPEST)).collect() } else { vec![] };
            (*p, one(all.into_iter()))
        }).collect()
    };
    let mut now = each(false, &[]);
    for t in 0..MOST_TURNS {
        if now.iter().all(|x| x.1.is_none()) {
            return None;
        }
        for (b, cond, stays, into) in &leaving {
            if number(f, *cond, &now, DEEPEST).is_some_and(|is| (is != 0) != *stays) {
                let is_past = *into != l.header && cfg.preds[*into][..] == [*b];
                return Some(Turns { all: t + 1, past: is_past.then_some((*into, t)) });
            }
        }
        now = each(true, &now);
    }
    None
}

fn needed(f: &Function, cfg: &Cfg, l: &Loop, casts: &[InstId]) -> (Vec<usize>, Vec<Value>) {
    let (mut params, mut outside) = (vec![], vec![]);
    let mut open: Vec<Value> = casts.iter().filter_map(|i| if let Inst::Cast(_, _, x) = f.insts[*i].op { Some(x) } else { None }).collect();
    let mut seen: FxHashSet<Value> = FxHashSet::default();
    let own: FxHashSet<InstId> = l.blocks.iter().flat_map(|b| &f.blocks[*b].insts).copied().collect();
    let is_inside = |v: Value| match f.values[v].def {
        Def::Param(b, _) => l.blocks.contains(&b),
        Def::Inst(i, _) => own.contains(&i),
    };
    while let Some(v) = open.pop() {
        if f.ty(v) != Type::F32 || !seen.insert(v) {
            continue;
        }
        if !is_inside(v) {
            if !f.def_inst(v).is_some_and(|op| op.is_const()) {
                outside.push(v);
            }
            continue;
        }
        match f.values[v].def {
            Def::Param(b, k) if b == l.header => {
                params.push(k as usize);
                open.extend(carried(f, l, cfg, true, k as usize).flatten());
                open.extend(carried(f, l, cfg, false, k as usize).flatten());
            }
            Def::Param(b, k) => {
                for p in &cfg.preds[b] {
                    f.successors(*p, |t| {
                        if t.block == b {
                            open.extend(f.vals[t.args].get(k as usize));
                        }
                    });
                }
            }
            _ => f.operands(&f.def_inst(v).unwrap(), |x| open.push(x)),
        }
    }
    outside.sort_unstable();
    params.sort_unstable();
    (params, outside)
}

fn covers(a: Span, b: Span) -> bool {
    a.lo <= b.lo && a.hi >= b.hi && (a.nan || !b.nan)
}

fn held_by(s: &Sure, cfg: &Cfg, l: &Loop, params: &[usize], turns: Option<&Turns>) -> Option<Held> {
    let f = s.f;
    let head = &f.blocks[l.header].params;
    let each = |s: &Sure, is_back: bool| -> Vec<Span> {
        params.iter().map(|k| carried(f, l, cfg, is_back, *k).map(|v| v.map_or(Span::ANY, |v| s.of(v, floats::DEPTH))).reduce(Span::join).unwrap_or(Span::ANY)).collect()
    };
    let named = |all: &[Span]| -> Facts { params.iter().zip(all).map(|(k, s)| (head[*k], *s)).collect() };
    let mut now = each(s, false);
    let (mut all, mut past) = (now.clone(), None);
    let most = turns.map_or(MOST_UNTIL_IT_RESTS, |t| t.all);
    let mut later = s.again();
    let mut rests = false;
    for t in 1..most {
        if now.iter().all(|s| *s == Span::ANY) {
            return None;
        }
        if turns.is_some_and(|x| x.past.is_some_and(|p| p.1 == t)) {
            past = Some(all.clone());
        }
        later.facts.extend(named(&now));
        let next = each(&later, true);
        if now.iter().zip(&next).all(|(a, b)| covers(*a, *b)) {
            rests = true;
            break;
        }
        all.iter_mut().zip(&next).for_each(|(a, b)| *a = a.join(*b));
        now = next;
    }
    if !rests && turns.is_none() {
        return None;
    }
    let past = turns.and_then(|t| t.past).zip(past).map(|((b, _), all)| (b, named(&all)));
    Some(Held { at_head: named(&all), past })
}

fn casts_in(f: &Function, l: &Loop) -> Vec<InstId> {
    let is_cast = |i: &InstId| matches!(f.insts[*i].op, Inst::Cast(CastOp::FpToSi | CastOp::FpToUi, Type::I32, x) if f.ty(x) == Type::F32);
    l.blocks.iter().filter(|b| !f.blocks[**b].cold).flat_map(|b| &f.blocks[*b].insts).copied().filter(is_cast).collect()
}

pub fn held(s: &Sure, cfg: &Cfg, l: &Loop) -> Option<Held> {
    let casts = casts_in(s.f, l);
    if casts.is_empty() {
        return None;
    }
    let (params, _) = needed(s.f, cfg, l, &casts);
    if params.is_empty() {
        return None;
    }
    held_by(s, cfg, l, &params, turns(s.f, cfg, l).as_ref())
}

struct Question {
    l: LoopId,
    values: Vec<Value>,
    is_signed: bool,
    limit: f32,
}

struct Asking<'a> {
    s: &'a Sure<'a>,
    cfg: &'a Cfg,
    l: &'a Loop,
    turns: Option<Turns>,
}

impl Asking<'_> {
    fn within(&self, is_signed: bool, limit: u32) -> Span {
        let most = ((STEPS as u64 + (limit % STEPS) as u64) << (limit / STEPS)) as f64 / STEPS as f64;
        Span { lo: if is_signed { -most } else { 0.0 }, hi: most, nan: false }
    }
    fn proven(&self, casts: &[InstId], is_signed: bool, limit: u32) -> Vec<InstId> {
        let f = self.s.f;
        let (params, outside) = needed(f, self.cfg, self.l, casts);
        let mut s = self.s.again();
        for v in outside {
            let now = s.of(v, floats::DEPTH).cut(self.within(is_signed, limit));
            if now.lo > now.hi {
                return vec![];
            }
            s.facts.insert(v, now);
        }
        let held = held_by(&s, self.cfg, self.l, &params, self.turns.as_ref());
        let past = held.as_ref().and_then(|h| h.past.as_ref()).map(|(b, facts)| {
            let mut later = s.again();
            later.facts.extend(facts.iter().copied());
            (*b, later)
        });
        s.facts.extend(held.iter().flat_map(|h| h.at_head.iter().copied()));
        let mut found = vec![];
        for &b in &self.l.blocks {
            let s = past.as_ref().filter(|p| self.cfg.dominates(p.0, b)).map_or(&s, |p| &p.1);
            for i in f.blocks[b].insts.iter().filter(|i| casts.contains(i)) {
                if let Inst::Cast(o, _, x) = f.insts[*i].op
                    && is_a_word(s.of(x, floats::DEPTH), o == CastOp::FpToSi)
                {
                    found.push(*i);
                }
            }
        }
        found
    }
    fn question(&self, l: LoopId, open: &[InstId]) -> Option<Question> {
        let size: usize = self.l.blocks.iter().map(|b| self.s.f.blocks[*b].insts.len()).sum();
        let turns = self.turns.as_ref().map_or(LEAST_CASTS, |t| t.past.map_or(t.all, |p| p.1));
        [true, false].into_iter().find_map(|is_signed| {
            let casts = self.proven(open, is_signed, LEAST_LIMIT);
            if (casts.len() as u32).saturating_mul(turns) < LEAST_CASTS || size > MOST_FOR_ONE * casts.len() || turns < 2 {
                return None;
            }
            let (mut fits, mut fails) = (LEAST_LIMIT, MOST_LIMIT);
            while fails - fits > 1 {
                let limit = (fits + fails) / 2;
                *(if self.proven(&casts, is_signed, limit).len() == casts.len() { &mut fits } else { &mut fails }) = limit;
            }
            let within = self.within(is_signed, fits);
            let mut values = needed(self.s.f, self.cfg, self.l, &casts).1;
            values.retain(|v| !covers(within, self.s.of(*v, floats::DEPTH)));
            (1..=MOST_ASKED).contains(&values.len()).then_some(Question { l, values, is_signed, limit: within.hi as f32 })
        })
    }
}

fn may_be_copied(m: &Module, f: &Function, l: &Loop) -> bool {
    let may = |i: &InstId| match f.insts[*i].op {
        Inst::Call(Callee::Func(g), _) => {
            let d = &m.decls[g];
            d.attrs.pure_ && !["gpu.dfdx", "gpu.dfdy"].contains(&&d.name[..]) && !d.name.starts_with("gpu.near_")
        }
        Inst::Load(..) | Inst::Store(..) | Inst::Nop => true,
        op => op.is_pure(),
    };
    l.blocks.iter().map(|b| f.blocks[*b].insts.len()).sum::<usize>() <= MOST_COPIED && l.blocks.iter().all(|b| f.blocks[*b].insts.iter().all(may))
}

fn asked_before(m: &Module, f: &Function, n: &Nest) -> Vec<Question> {
    let proven = sure::whole(m, f, Unfit::MayNotRun).words;
    let mut found = vec![];
    let mut size = 0;
    sure::walk(m, f, &n.cfg, Some(&n.loops), &mut |s, b| {
        for (l, shape) in n.shape.iter_enumerated() {
            let Some(shape) = shape.as_ref().filter(|x| x.pre == b && x.innermost) else { continue };
            let own = &n.loops.loops[l];
            let open: Vec<InstId> = casts_in(f, own).into_iter().filter(|i| !proven.contains(i)).collect();
            if open.is_empty() || f.blocks[shape.pre].cold || f.blocks[shape.header].cold || !may_be_copied(m, f, own) {
                continue;
            }
            let copied: usize = own.blocks.iter().map(|b| f.blocks[*b].insts.len()).sum();
            if size + copied > MOST_COPIED {
                continue;
            }
            let asking = Asking { s, cfg: &n.cfg, l: own, turns: turns(f, &n.cfg, own) };
            if let Some(q) = asking.question(l, &open) {
                size += copied;
                found.push(q);
            }
        }
    });
    found
}

pub fn ask_before_loops(m: &Module, f: &mut Function) {
    let mut k = Known::default();
    let is_cast = |i: &InstId| matches!(f.insts[*i].op, Inst::Cast(CastOp::FpToSi | CastOp::FpToUi, ..));
    if !k.cfg(f).1.loops.iter().any(|l| l.blocks.iter().any(|b| f.blocks[*b].insts.iter().any(is_cast))) {
        return;
    }
    let mut own = f.clone();
    canon::run(&mut own, &mut k);
    let n = k.take(&own);
    let found = asked_before(m, &own, &n);
    if found.is_empty() {
        return;
    }
    *f = own;
    for q in found {
        let shape = n.shape[q.l].clone().unwrap();
        let mut e = Emit::new(f, Place::NONE);
        let limit = e.ins(Inst::Fconst(Type::F32, q.limit.to_bits() as u64));
        let zero = (!q.is_signed).then(|| e.ins(Inst::Fconst(Type::F32, 0)));
        let mut all: Option<Value> = None;
        for v in q.values {
            let size = if q.is_signed { e.ins(Inst::Un(UnOp::FAbs, v)) } else { v };
            let mut asks = vec![e.ins(Inst::Fcmp(Fcc::Le, size, limit))];
            asks.extend(zero.map(|z| e.ins(Inst::Fcmp(Fcc::Ge, v, z))));
            for c in asks {
                all = Some(all.map_or(c, |x| e.and(x, c)));
            }
        }
        e.append_to(shape.pre);
        in_versions(f, &n, q.l, &[all.unwrap()]);
        n.loops.loops[q.l].blocks.iter().for_each(|b| f.blocks[*b].cold = true);
    }
}
