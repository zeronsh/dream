use crate::pm::{Body, Change, Pass};
use dream_base::FxHashMap;
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub const CHOOSE_LOADED: Pass = Pass { name: "choose-loaded", run };

const PARTS: usize = 8;
const DEPTH: u32 = 12;
const MOST: usize = 16;

type Multiples = FxHashMap<Value, (Value, u32)>;

#[derive(Clone, Default, PartialEq)]
struct Sum {
    parts: Vec<(Value, i64)>,
    more: i64,
}

impl Sum {
    fn add(&mut self, v: Value, times: i64) {
        match self.parts.binary_search_by_key(&v, |p| p.0) {
            Ok(at) => {
                self.parts[at].1 = self.parts[at].1.wrapping_add(times);
                if self.parts[at].1 == 0 {
                    self.parts.remove(at);
                }
            }
            Err(at) if times != 0 => self.parts.insert(at, (v, times)),
            Err(_) => {}
        }
    }
}

#[derive(Clone)]
struct Known {
    ty: Type,
    at: Sum,
    value: Value,
}

fn run(body: &mut Body) -> Change {
    let f = &body.f;
    let chooses = |op: &Inst| match *op {
        Inst::Cast(CastOp::Zext | CastOp::Sext, _, c) => f.ty(c) == Type::B1,
        Inst::Select(..) => true,
        _ => false,
    };
    let loads = |b: &BlockData| b.insts.iter().filter(|i| matches!(f.insts[**i].op, Inst::Load(..))).count() > 1;
    if !f.blocks.iter().any(|b| loads(b) && b.insts.iter().any(|i| chooses(&f.insts[*i].op))) {
        return Change::None;
    }
    let cfg = body.cfg();
    let f = &mut body.f;
    let multiples = multiples(f, &cfg);
    let mut after: FxHashMap<Block, Vec<Known>> = FxHashMap::default();
    let mut changed = false;
    for &b in &cfg.rpo {
        let known = match cfg.preds[b][..] {
            [p] if !matches!(f.blocks[p].term, Term::Invoke { .. }) => after.get(&p).cloned().unwrap_or_default(),
            _ => vec![],
        };
        let (known, done) = block(f, b, known, &multiples);
        changed |= done;
        if !known.is_empty() {
            after.insert(b, known);
        }
    }
    Change::insts(changed)
}

fn block(f: &mut Function, b: Block, mut known: Vec<Known>, multiples: &Multiples) -> (Vec<Known>, bool) {
    let mut changed = false;
    for i in f.blocks[b].insts.clone() {
        let op = f.insts[i].op;
        if let Inst::MemCopy(to, from, n, align) = op
            && let Some(n) = f.as_iconst(n)
            && let Some((c, yes, no)) = chosen(f, multiples, &known, |ty| ty.bytes() as i64 == n, from, 0)
        {
            let k = f.make_inst(Inst::Select(c, yes, no), &[f.ty(yes)], f.spans[i]);
            f.insts[i].op = Inst::Store(f.insts[k].first, to, 0, Mem::align(1 << align));
            let at = f.blocks[b].insts.iter().position(|x| *x == i).unwrap();
            f.blocks[b].insts.insert(at, k);
            changed = true;
        }
        if op.writes_mem() || op.has_effect() && !matches!(op, Inst::Check(..) | Inst::Ck(..) | Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_)) {
            known.clear();
            continue;
        }
        let Inst::Load(ty, p, off, m) = op else { continue };
        if m.has(Mem::VOLATILE | Mem::NONTEMPORAL | Mem::AHEAD | Mem::ONCE) || ty.is_vector() || ty == Type::B1 {
            continue;
        }
        if let Some((c, yes, no)) = chosen(f, multiples, &known, |t| t == ty, p, off) {
            f.insts[i].op = Inst::Select(c, yes, no);
            changed = true;
        }
        let at = Walk::new(f, multiples, None).place(p, off);
        if at.parts.len() <= PARTS && known.len() < MOST {
            known.push(Known { ty, at, value: f.insts[i].first });
        }
    }
    (known, changed)
}

fn chosen(f: &Function, multiples: &Multiples, known: &[Known], fits: impl Fn(Type) -> bool, p: Value, off: i32) -> Option<(Value, Value, Value)> {
    if known.len() < 2 {
        return None;
    }
    let mut all = Walk::new(f, multiples, None);
    all.place(p, off);
    all.choices.into_iter().rev().find_map(|c| {
        let [yes, no] = [true, false].map(|taken| Walk::new(f, multiples, Some((c, taken))).place(p, off));
        let yes = known.iter().find(|k| fits(k.ty) && k.at == yes)?;
        let no = known.iter().find(|k| k.ty == yes.ty && k.at == no)?;
        Some((c, yes.value, no.value))
    })
}

fn multiples(f: &Function, cfg: &Cfg) -> Multiples {
    let mut found = Multiples::default();
    for &b in cfg.rpo.iter().filter(|b| f.blocks[**b].params.len() > 1 && cfg.preds[**b].len() > 1) {
        let mut ways: Vec<&[Value]> = vec![];
        let mut whole = true;
        for (at, &p) in cfg.preds[b].iter().enumerate() {
            whole &= !matches!(f.blocks[p].term, Term::Invoke { .. });
            if !cfg.preds[b][..at].contains(&p) {
                f.successors(p, |t| if t.block == b { ways.push(&f.vals[t.args]) });
            }
        }
        let params = &f.blocks[b].params;
        if !whole {
            continue;
        }
        for (k, &v) in params.iter().enumerate().filter(|p| f.ty(*p.1) == Type::I64) {
            let shifted = |w: &[Value]| match f.def_inst(w[k]) {
                Some(Inst::Bin(BinOp::Shl, x, n)) => Some((x, f.as_iconst(n).filter(|n| (0..64).contains(n))?)),
                _ => None,
            };
            let Some((x, n, w)) = ways.iter().find_map(|w| shifted(w).map(|(x, n)| (x, n, w))) else { continue };
            let Some(j) = w.iter().position(|y| *y == x).filter(|j| *j != k) else { continue };
            let alike = |w: &&[Value]| shifted(w) == Some((w[j], n)) || f.as_iconst(w[j]).is_some_and(|c| f.as_iconst(w[k]) == Some(c.wrapping_shl(n as u32)));
            if ways.iter().all(alike) {
                found.insert(v, (params[j], n as u32));
            }
        }
    }
    found
}

struct Walk<'a> {
    f: &'a Function,
    multiples: &'a Multiples,
    settled: Option<(Value, bool)>,
    choices: Vec<Value>,
}

impl<'a> Walk<'a> {
    fn new(f: &'a Function, multiples: &'a Multiples, settled: Option<(Value, bool)>) -> Walk<'a> {
        Walk { f, multiples, settled, choices: vec![] }
    }
    fn place(&mut self, p: Value, off: i32) -> Sum {
        let mut sum = Sum { parts: vec![], more: off as i64 };
        self.add(&mut sum, p, 1, DEPTH);
        sum
    }
    fn way(&mut self, c: Value) -> Option<bool> {
        if self.f.ty(c) != Type::B1 {
            return None;
        }
        if !self.choices.contains(&c) {
            self.choices.push(c);
        }
        self.settled.filter(|s| s.0 == c).map(|s| s.1)
    }
    fn masked(&mut self, m: Value) -> Option<bool> {
        match self.f.def_inst(m) {
            Some(Inst::Cast(CastOp::Sext, _, c)) => self.way(c),
            _ => None,
        }
    }
    fn add(&mut self, sum: &mut Sum, v: Value, times: i64, depth: u32) {
        let f = self.f;
        if let Some(c) = f.as_iconst(v) {
            sum.more = sum.more.wrapping_add(c.wrapping_mul(times));
            return;
        }
        if let Some(&(of, n)) = self.multiples.get(&v).filter(|_| depth > 0) {
            return self.add(sum, of, times.wrapping_shl(n), depth - 1);
        }
        let wide = matches!(f.ty(v), Type::I64 | Type::PTR);
        let Some(op) = f.def_inst(v).filter(|_| depth > 0 && wide) else { return sum.add(v, times) };
        match op {
            Inst::Addr { base, index, scale, disp } => {
                sum.more = sum.more.wrapping_add((disp as i64).wrapping_mul(times));
                self.add(sum, base, times, depth - 1);
                if index.is_some() {
                    self.add(sum, index, times.wrapping_mul(scale as i64), depth - 1);
                }
            }
            Inst::Bin(BinOp::Add, x, y) => {
                self.add(sum, x, times, depth - 1);
                self.add(sum, y, times, depth - 1);
            }
            Inst::Bin(BinOp::Sub, x, y) => {
                self.add(sum, x, times, depth - 1);
                self.add(sum, y, times.wrapping_neg(), depth - 1);
            }
            Inst::Bin(BinOp::Shl, x, n) if f.as_iconst(n).is_some_and(|n| (0..64).contains(&n)) => {
                self.add(sum, x, times.wrapping_shl(f.as_iconst(n).unwrap() as u32), depth - 1);
            }
            Inst::Bin(BinOp::Mul, x, n) if f.as_iconst(n).is_some() => {
                self.add(sum, x, times.wrapping_mul(f.as_iconst(n).unwrap()), depth - 1);
            }
            Inst::Bin(BinOp::And, x, y) => match (self.masked(x), self.masked(y)) {
                (Some(taken), _) if taken => self.add(sum, y, times, depth - 1),
                (_, Some(taken)) if taken => self.add(sum, x, times, depth - 1),
                (None, None) => sum.add(v, times),
                _ => {}
            },
            Inst::Cast(o @ (CastOp::Zext | CastOp::Sext), _, c) => match self.way(c) {
                Some(taken) => sum.more = sum.more.wrapping_add(if !taken { 0 } else if o == CastOp::Zext { times } else { times.wrapping_neg() }),
                None => sum.add(v, times),
            },
            Inst::Select(c, x, y) => match self.way(c) {
                Some(taken) => self.add(sum, if taken { x } else { y }, times, depth - 1),
                None => sum.add(v, times),
            },
            _ => sum.add(v, times),
        }
    }
}
