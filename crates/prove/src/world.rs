use crate::smt::Model;
use crate::term::{Arena, Op, Sort, T, int_ty_of, wrap_const};
use dream_base::FxHashMap;

const MOST_VALUES: i128 = 200;
const MOST_STEPS: u32 = 40_000;
const NOT_LIMITED: i128 = i128::MAX;

pub struct World<'a> {
    ar: &'a Arena,
    model: &'a Model,
    parts: FxHashMap<(T, i128), i128>,
    each: Vec<(u64, i128)>,
    steps: u32,
}

impl<'a> World<'a> {
    pub fn new(ar: &'a Arena, model: &'a Model) -> World<'a> {
        let mut w = World { ar, model, parts: FxHashMap::default(), each: vec![], steps: 0 };
        let mut parts = FxHashMap::default();
        for (&t, &v) in model.ints.iter().filter(|x| ar.op(*x.0) == Op::Sel) {
            if let Some(i) = w.number(ar.arg(t, 1)) {
                parts.insert((ar.arg(t, 0), i), v);
            }
        }
        w.parts = parts;
        w
    }
    pub fn allows(&mut self, claim: T, facts: &[T]) -> bool {
        self.steps = 0;
        self.truth(claim) != Some(true) && facts.iter().all(|f| self.truth(*f) != Some(false))
    }
    fn found(&self, t: T) -> Option<i128> {
        if self.ar.node(t).free > 0 {
            return None;
        }
        self.model.ints.get(&t).copied()
    }
    pub fn number(&mut self, t: T) -> Option<i128> {
        self.steps += 1;
        if self.steps > MOST_STEPS {
            return None;
        }
        self.worked_out(t).or_else(|| self.found(t))
    }
    fn worked_out(&mut self, t: T) -> Option<i128> {
        let ar = self.ar;
        let op = ar.op(t);
        match op {
            Op::Lin => {
                let l = ar.lin(t);
                l.v.iter().try_fold(l.k, |sum, (x, c)| sum.checked_add(self.number(*x)?.checked_mul(*c)?))
            }
            Op::Mul => ar.args(t).iter().try_fold(1i128, |p, x| p.checked_mul(self.number(*x)?)),
            Op::Wrap => Some(wrap_const(int_ty_of(ar.payload(t)), self.number(ar.arg(t, 0))?)),
            Op::Div | Op::Rem | Op::BitAnd | Op::BitOr | Op::BitXor | Op::Shl | Op::Shr => {
                let (a, b) = (self.number(ar.arg(t, 0))?, self.number(ar.arg(t, 1))?);
                match op {
                    Op::Div => a.checked_div(b),
                    Op::Rem => a.checked_rem(b),
                    Op::BitAnd => Some(a & b),
                    Op::BitOr => Some(a | b),
                    Op::BitXor => Some(a ^ b),
                    Op::Shl => (0..64).contains(&b).then(|| a.checked_mul(1 << b)).flatten(),
                    _ => (0..100).contains(&b).then(|| a >> b),
                }
            }
            Op::Ite => {
                let side = if self.truth(ar.arg(t, 0))? { 1 } else { 2 };
                self.number(ar.arg(t, side))
            }
            Op::Sel => {
                let i = self.number(ar.arg(t, 1))?;
                self.part(ar.arg(t, 0), i)
            }
            Op::Len => match ar.op(ar.arg(t, 0)) {
                Op::Store => {
                    let whole = ar.arg(ar.arg(t, 0), 0);
                    self.length(whole)
                }
                _ => None,
            },
            Op::BVar => self.each.iter().rev().find(|e| e.0 == ar.payload(t)).map(|e| e.1),
            _ => None,
        }
    }
    fn length(&mut self, s: T) -> Option<i128> {
        let ar = self.ar;
        if ar.op(s) == Op::Store {
            return self.length(ar.arg(s, 0));
        }
        self.model.ints.iter().find(|x| ar.op(*x.0) == Op::Len && ar.arg(*x.0, 0) == s).map(|x| *x.1)
    }
    fn part(&mut self, s: T, i: i128) -> Option<i128> {
        let ar = self.ar;
        match ar.op(s) {
            Op::Store if self.number(ar.arg(s, 1))? == i => {
                let n = self.length(s)?;
                if (0..n).contains(&i) { self.number(ar.arg(s, 2)) } else { None }
            }
            Op::Store => self.part(ar.arg(s, 0), i),
            Op::Ite => {
                let side = if self.truth(ar.arg(s, 0))? { 1 } else { 2 };
                self.part(ar.arg(s, side), i)
            }
            _ => self.parts.get(&(s, i)).copied(),
        }
    }
    pub fn truth(&mut self, t: T) -> Option<bool> {
        let ar = self.ar;
        self.steps += 1;
        if self.steps > MOST_STEPS {
            return None;
        }
        let known = match ar.op(t) {
            Op::True => Some(true),
            Op::False => Some(false),
            Op::Not => self.truth(ar.arg(t, 0)).map(|v| !v),
            Op::And => self.some(t, false).map(|v| !v),
            Op::Or => self.some(t, true),
            Op::Iff => Some(self.truth(ar.arg(t, 0))? == self.truth(ar.arg(t, 1))?),
            Op::Le => self.number(ar.arg(t, 0)).map(|v| v <= 0),
            Op::Eq if ar.arg(t, 0) == ar.arg(t, 1) => Some(true),
            Op::Eq if ar.sort(ar.arg(t, 0)) == Sort::Int => self.number(ar.arg(t, 0)).zip(self.number(ar.arg(t, 1))).map(|(a, b)| a == b),
            Op::Ite => match self.truth(ar.arg(t, 0)) {
                Some(c) => self.truth(ar.arg(t, if c { 1 } else { 2 })),
                None => None,
            },
            Op::Forall => self.for_every(t),
            _ => None,
        };
        known.or_else(|| if ar.node(t).free > 0 { None } else { self.model.bools.get(&t).copied() })
    }
    fn some(&mut self, t: T, wanted: bool) -> Option<bool> {
        let mut unknown = false;
        for x in self.ar.args(t) {
            match self.truth(*x) {
                Some(v) if v == wanted => return Some(true),
                Some(_) => {}
                None => unknown = true,
            }
        }
        (!unknown).then_some(false)
    }
    fn for_every(&mut self, t: T) -> Option<bool> {
        let ar = self.ar;
        let (base, n) = ar.forall_shape(t);
        let body = ar.arg(t, 0);
        if n != 1 {
            return None;
        }
        let (mut least, mut most) = (-NOT_LIMITED, NOT_LIMITED);
        let ways = if ar.op(body) == Op::Or { ar.args(body) } else { &[] };
        for way in ways {
            let (is_le, limit) = match ar.op(*way) {
                Op::Le => (true, ar.arg(*way, 0)),
                Op::Not if ar.op(ar.arg(*way, 0)) == Op::Le => (false, ar.arg(ar.arg(*way, 0), 0)),
                _ => continue,
            };
            let l = ar.lin(limit);
            let is_own = |x: T| ar.op(x) == Op::BVar && ar.payload(x) == base as u64;
            let Some(by) = l.v.iter().find(|x| is_own(x.0)).map(|x| x.1).filter(|by| by.abs() == 1) else { continue };
            let rest = l.v.iter().filter(|x| !is_own(x.0)).try_fold(l.k, |sum, (x, c)| sum.checked_add(self.number(*x)?.checked_mul(*c)?));
            let Some(rest) = rest else { continue };
            match (is_le, by > 0) {
                (true, true) => least = least.max(1 - rest),
                (true, false) => most = most.min(rest - 1),
                (false, true) => most = most.min(-rest),
                (false, false) => least = least.max(rest),
            }
        }
        if least > most {
            return Some(true);
        }
        if least == -NOT_LIMITED || most == NOT_LIMITED || most - least > MOST_VALUES {
            return None;
        }
        let mut unknown = false;
        for v in least..=most {
            self.each.push((base as u64, v));
            let holds = self.truth(body);
            self.each.pop();
            match holds {
                Some(false) => return Some(false),
                Some(true) => {}
                None => unknown = true,
            }
        }
        (!unknown).then_some(true)
    }
}
