use crate::term::{Arena, INF, Lin, NEG_INF, Op, Sort, T};
use dream_base::FxHashMap;

const NONE: u32 = u32::MAX;
const DEPTH: u32 = 5;
const FUEL: u32 = 160;
const MAX_ATOMS: usize = 5;

#[derive(Clone, Copy)]
struct Ineq {
    t: T,
    sign: i8,
    plus: i8,
}
#[derive(Clone, Copy)]
struct Post {
    ineq: u32,
    next: u32,
}
enum Undo {
    Bound(T, i128, i128),
    Head(T, u32),
    True(T),
    Clause,
}

#[derive(Default)]
pub struct Quick {
    bounds: FxHashMap<T, (i128, i128)>,
    heads: FxHashMap<T, u32>,
    truths: FxHashMap<T, bool>,
    posts: Vec<Post>,
    ineqs: Vec<Ineq>,
    clauses: Vec<T>,
    undo: Vec<Undo>,
    fuel: u32,
    pub steps: u64,
}

pub struct Mark {
    undo: usize,
    posts: usize,
    ineqs: usize,
}

fn times(a: i128, c: i128) -> i128 {
    if a == INF || a == NEG_INF {
        if (a == INF) == (c > 0) { INF } else { NEG_INF }
    } else {
        a.checked_mul(c).unwrap_or(if (a > 0) == (c > 0) { INF } else { NEG_INF })
    }
}

impl Quick {
    pub fn clear(&mut self) {
        self.bounds.clear();
        self.heads.clear();
        self.truths.clear();
        self.posts.clear();
        self.ineqs.clear();
        self.clauses.clear();
        self.undo.clear();
    }
    pub fn mark(&self) -> Mark {
        Mark { undo: self.undo.len(), posts: self.posts.len(), ineqs: self.ineqs.len() }
    }
    pub fn pop(&mut self, m: &Mark) {
        while self.undo.len() > m.undo {
            match self.undo.pop().unwrap() {
                Undo::Bound(t, lo, hi) => drop(self.bounds.insert(t, (lo, hi))),
                Undo::Head(t, h) => drop(self.heads.insert(t, h)),
                Undo::True(t) => drop(self.truths.remove(&t)),
                Undo::Clause => drop(self.clauses.pop()),
            }
        }
        self.posts.truncate(m.posts);
        self.ineqs.truncate(m.ineqs);
    }
    pub fn range(&self, ar: &Arena, t: T) -> (i128, i128) {
        self.bounds.get(&t).copied().unwrap_or_else(|| ar.range(t))
    }
    pub fn upper(&self, ar: &Arena, l: &Lin) -> i128 {
        let mut s = l.k;
        for &(t, c) in &l.v {
            let (lo, hi) = self.range(ar, t);
            let x = times(if c > 0 { hi } else { lo }, c);
            if x == INF {
                return INF;
            }
            s = s.saturating_add(x);
        }
        s
    }

    pub fn assume(&mut self, ar: &mut Arena, f: T) -> bool {
        self.assume_as(ar, f, true)
    }
    fn assume_as(&mut self, ar: &mut Arena, f: T, truth: bool) -> bool {
        self.steps += 1;
        match (ar.op(f), truth) {
            (Op::True, t) => return t,
            (Op::False, t) => return !t,
            (Op::Not, _) => return self.assume_as(ar, ar.arg(f, 0), !truth),
            (Op::And, true) | (Op::Or, false) => {
                for i in 0..ar.args(f).len() {
                    if !self.assume_as(ar, ar.arg(f, i), truth) {
                        return false;
                    }
                }
                return true;
            }
            _ => {}
        }
        match self.truths.get(&f) {
            Some(&b) => return b == truth,
            None => {
                self.truths.insert(f, truth);
                self.undo.push(Undo::True(f));
            }
        }
        match (ar.op(f), truth) {
            (Op::Le, _) => self.add(ar, Ineq { t: ar.arg(f, 0), sign: if truth { 1 } else { -1 }, plus: !truth as i8 }),
            (Op::Eq, true) if ar.sort(ar.arg(f, 0)) == Sort::Int => {
                let d = ar.sub(ar.arg(f, 0), ar.arg(f, 1));
                self.add(ar, Ineq { t: d, sign: 1, plus: 0 }) && self.add(ar, Ineq { t: d, sign: -1, plus: 0 })
            }
            (Op::Eq, false) if ar.sort(ar.arg(f, 0)) == Sort::Int => self.separate(ar, ar.arg(f, 0), ar.arg(f, 1)),
            (Op::Or, true) | (Op::And, false) => {
                self.clauses.push(f);
                self.undo.push(Undo::Clause);
                self.unit(ar, f, truth)
            }
            (Op::Ite, _) => {
                let (c, a, b) = (ar.arg(f, 0), ar.arg(f, 1), ar.arg(f, 2));
                match self.truths.get(&c) {
                    Some(true) => self.assume_as(ar, a, truth),
                    Some(false) => self.assume_as(ar, b, truth),
                    None => true,
                }
            }
            _ => true,
        }
    }
    fn unit(&mut self, ar: &mut Arena, f: T, truth: bool) -> bool {
        let mut open = None;
        for i in 0..ar.args(f).len() {
            let a = ar.arg(f, i);
            match self.truth(ar, a) {
                Some(b) if b == truth => return true,
                Some(_) => {}
                None if open.is_some() => return true,
                None => open = Some(a),
            }
        }
        open.is_some_and(|a| self.assume_as(ar, a, truth))
    }
    fn revisit(&mut self, ar: &mut Arena) -> bool {
        let n = self.clauses.len();
        (n.saturating_sub(16)..n).all(|i| {
            let f = self.clauses[i];
            self.unit(ar, f, ar.op(f) == Op::Or)
        })
    }
    fn separate(&mut self, ar: &mut Arena, a: T, b: T) -> bool {
        for (x, y) in [(a, b), (b, a)] {
            if let Some(k) = ar.as_int(y) {
                let (lo, hi) = self.range(ar, x);
                if lo == k {
                    return self.narrow(ar, x, k + 1, hi);
                }
                if hi == k {
                    return self.narrow(ar, x, lo, k - 1);
                }
            }
        }
        true
    }
    fn narrow(&mut self, ar: &Arena, t: T, lo: i128, hi: i128) -> bool {
        let old = self.range(ar, t);
        let new = (old.0.max(lo), old.1.min(hi));
        if new != old {
            self.undo.push(Undo::Bound(t, old.0, old.1));
            self.bounds.insert(t, new);
        }
        new.0 <= new.1
    }
    fn truth(&self, ar: &Arena, f: T) -> Option<bool> {
        match ar.op(f) {
            Op::True => return Some(true),
            Op::False => return Some(false),
            Op::Not => return self.truth(ar, ar.arg(f, 0)).map(|b| !b),
            _ => {}
        }
        if let Some(b) = self.truths.get(&f) {
            return Some(*b);
        }
        if ar.op(f) == Op::Le {
            let l = ar.lin(ar.arg(f, 0));
            if self.upper(ar, &l) <= 0 {
                return Some(true);
            }
            if Lin::konst(1).add_scaled(-1, &l).is_some_and(|n| self.upper(ar, &n) <= 0) {
                return Some(false);
            }
        }
        None
    }
    fn add(&mut self, ar: &Arena, q: Ineq) -> bool {
        let id = self.ineqs.len() as u32;
        self.ineqs.push(q);
        let l = self.lin_of(ar, q);
        for &(t, _) in &l.v {
            let old = self.heads.insert(t, self.posts.len() as u32).unwrap_or(NONE);
            self.posts.push(Post { ineq: id, next: old });
            self.undo.push(Undo::Head(t, old));
        }
        for i in 0..l.v.len() {
            let (t, c) = l.v[i];
            let mut rest = l.k;
            for (j, &(u, d)) in l.v.iter().enumerate() {
                if j != i {
                    let (lo, hi) = self.range(ar, u);
                    let m = times(if d > 0 { lo } else { hi }, d);
                    if m == NEG_INF || m == INF {
                        rest = NEG_INF;
                        break;
                    }
                    rest = rest.saturating_add(m);
                }
            }
            if rest == NEG_INF {
                continue;
            }
            let ok = if c > 0 { self.narrow(ar, t, NEG_INF, (-rest).div_euclid(c)) } else { self.narrow(ar, t, -(-rest).div_euclid(-c), INF) };
            if !ok {
                return false;
            }
        }
        l.v.iter().all(|x| {
            let r = self.range(ar, x.0);
            r.0 <= r.1
        }) && (!l.v.is_empty() || l.k <= 0)
    }
    fn lin_of(&self, ar: &Arena, q: Ineq) -> Lin {
        let mut l = ar.lin(q.t);
        if q.sign < 0 {
            l.k = -l.k;
            l.v.iter_mut().for_each(|x| x.1 = -x.1);
        }
        l.k += q.plus as i128;
        l
    }

    pub fn proves(&mut self, ar: &mut Arena, goal: T) -> bool {
        self.fuel = FUEL;
        let m = self.mark();
        let r = self.goal(ar, goal, true, DEPTH);
        self.pop(&m);
        self.steps += (FUEL - self.fuel) as u64;
        r
    }
    fn goal(&mut self, ar: &mut Arena, g: T, truth: bool, depth: u32) -> bool {
        if let Some(b) = self.truth(ar, g) {
            return b == truth;
        }
        match (ar.op(g), truth) {
            (Op::Not, _) => self.goal(ar, ar.arg(g, 0), !truth, depth),
            (Op::And, true) | (Op::Or, false) => (0..ar.args(g).len()).all(|i| self.goal(ar, ar.arg(g, i), truth, depth)),
            (Op::Or, true) | (Op::And, false) => {
                let m = self.mark();
                let n = ar.args(g).len();
                let mut r = false;
                for i in 0..n {
                    let a = ar.arg(g, i);
                    if self.goal(ar, a, truth, depth) || i + 1 < n && !self.assume_as(ar, a, !truth) {
                        r = true;
                        break;
                    }
                }
                self.pop(&m);
                r
            }
            (Op::Ite, _) => {
                let (c, a, b) = (ar.arg(g, 0), ar.arg(g, 1), ar.arg(g, 2));
                self.split(ar, c, depth, &mut |s, ar, then| s.goal(ar, if then { a } else { b }, truth, depth.saturating_sub(1)))
            }
            (Op::Le, true) => {
                let l = ar.lin(ar.arg(g, 0));
                self.nonpositive(ar, &l, depth)
            }
            (Op::Le, false) => Lin::konst(1).add_scaled(-1, &ar.lin(ar.arg(g, 0))).is_some_and(|l| self.nonpositive(ar, &l, depth)),
            (Op::Eq, true) if ar.sort(ar.arg(g, 0)) == Sort::Int => {
                let (a, b) = (ar.arg(g, 0), ar.arg(g, 1));
                self.below(ar, a, b, 0, depth) && self.below(ar, b, a, 0, depth)
            }
            (Op::Eq, false) if ar.sort(ar.arg(g, 0)) == Sort::Int => {
                let (a, b) = (ar.arg(g, 0), ar.arg(g, 1));
                self.below(ar, a, b, 1, depth) || self.below(ar, b, a, 1, depth)
            }
            _ => false,
        }
    }
    fn split(&mut self, ar: &mut Arena, c: T, depth: u32, f: &mut dyn FnMut(&mut Quick, &mut Arena, bool) -> bool) -> bool {
        if let Some(b) = self.truth(ar, c) {
            return f(self, ar, b);
        }
        if depth == 0 || self.fuel == 0 {
            return false;
        }
        [true, false].into_iter().all(|side| {
            let m = self.mark();
            let r = !self.assume_as(ar, c, side) || !self.revisit(ar) || f(self, ar, side);
            self.pop(&m);
            r
        })
    }
    fn below(&mut self, ar: &mut Arena, a: T, b: T, gap: i128, depth: u32) -> bool {
        let Some(mut l) = ar.lin(a).add_scaled(-1, &ar.lin(b)) else { return false };
        l.k += gap;
        self.nonpositive(ar, &l, depth)
    }
    fn nonpositive(&mut self, ar: &mut Arena, l: &Lin, depth: u32) -> bool {
        if self.upper(ar, l) <= 0 {
            return true;
        }
        if depth == 0 || self.fuel == 0 || l.v.is_empty() {
            return false;
        }
        self.fuel -= 1;
        for &(t, c) in &l.v {
            let mut p = self.heads.get(&t).copied().unwrap_or(NONE);
            let mut tried = 0;
            while p != NONE && tried < 12 {
                let post = self.posts[p as usize];
                p = post.next;
                tried += 1;
                let f = self.lin_of(ar, self.ineqs[post.ineq as usize]);
                if self.eliminate(ar, l, t, c, &f, depth) {
                    return true;
                }
            }
        }
        for i in 0..l.v.len() {
            let (t, c) = l.v[i];
            if self.structural(ar, l, t, c, depth) {
                return true;
            }
        }
        false
    }
    fn eliminate(&mut self, ar: &mut Arena, l: &Lin, t: T, c: i128, f: &Lin, depth: u32) -> bool {
        let d = f.coef(t);
        if d == 0 || (d > 0) != (c > 0) || self.fuel == 0 {
            return false;
        }
        let g = crate::term::gcd(c, d);
        let (scale, by) = ((d / g).abs(), (c / g).abs());
        let Some(r) = Lin::konst(0).add_scaled(scale, l).and_then(|x| x.add_scaled(-by, f)) else { return false };
        if r.v.len() > MAX_ATOMS || r.v.len() > l.v.len() + 1 {
            return false;
        }
        self.nonpositive(ar, &r, depth - 1)
    }
    fn at_least(&mut self, ar: &mut Arena, t: T, k: i128, depth: u32) -> bool {
        let Some(l) = Lin::konst(k).add_scaled(-1, &ar.lin(t)) else { return false };
        self.nonpositive(ar, &l, depth - 1)
    }
    fn structural(&mut self, ar: &mut Arena, l: &Lin, t: T, c: i128, depth: u32) -> bool {
        let one = |t: T, k: i128| Lin { k: 0, v: vec![(t, k)] };
        match ar.op(t) {
            Op::Ite => {
                let (cond, a, b) = (ar.arg(t, 0), ar.arg(t, 1), ar.arg(t, 2));
                let Some(rest) = l.add_scaled(-1, &one(t, c)) else { return false };
                let l = [a, b].map(|x| rest.add_scaled(c, &ar.lin(x)));
                self.split(ar, cond, depth, &mut |s, ar, then| match &l[!then as usize] {
                    Some(l) => s.nonpositive(ar, l, depth - 1),
                    None => false,
                })
            }
            Op::Div => {
                let (x, d) = (ar.arg(t, 0), ar.arg(t, 1));
                let Some(d) = ar.as_int(d).filter(|d| *d > 1) else {
                    return c > 0 && self.at_least(ar, d, 1, depth) && self.at_least(ar, x, 0, depth) && one(t, 1).add_scaled(-1, &ar.lin(x)).is_some_and(|f| self.eliminate(ar, l, t, c, &f, depth));
                };
                if !self.at_least(ar, x, 0, depth) {
                    return false;
                }
                let lx = ar.lin(x);
                if c > 0 {
                    let tight = one(t, d).add_scaled(-1, &lx);
                    if tight.is_some_and(|f| self.eliminate(ar, l, t, c, &f, depth)) {
                        return true;
                    }
                    if self.at_least(ar, x, 1, depth) {
                        let mut f = one(t, 1).add_scaled(-1, &lx);
                        f.iter_mut().for_each(|f| f.k += 1);
                        return f.is_some_and(|f| self.eliminate(ar, l, t, c, &f, depth));
                    }
                    false
                } else {
                    let mut f = lx.add_scaled(-d, &one(t, 1));
                    f.iter_mut().for_each(|f| f.k -= d - 1);
                    f.is_some_and(|f| self.eliminate(ar, l, t, c, &f, depth))
                }
            }
            Op::Rem if c > 0 => {
                let (x, d) = (ar.arg(t, 0), ar.arg(t, 1));
                if !self.at_least(ar, x, 0, depth) || !self.at_least(ar, d, 1, depth) {
                    return false;
                }
                let mut f = one(t, 1).add_scaled(-1, &ar.lin(d));
                f.iter_mut().for_each(|f| f.k += 1);
                f.is_some_and(|f| self.eliminate(ar, l, t, c, &f, depth)) || one(t, 1).add_scaled(-1, &ar.lin(x)).is_some_and(|f| self.eliminate(ar, l, t, c, &f, depth))
            }
            Op::BitAnd if c > 0 => (0..2).any(|i| {
                let x = ar.arg(t, i);
                self.at_least(ar, x, 0, depth) && one(t, 1).add_scaled(-1, &ar.lin(x)).is_some_and(|f| self.eliminate(ar, l, t, c, &f, depth))
            }),
            Op::Shr if c > 0 => {
                let (x, n) = (ar.arg(t, 0), ar.arg(t, 1));
                self.at_least(ar, x, 0, depth) && self.at_least(ar, n, 0, depth) && one(t, 1).add_scaled(-1, &ar.lin(x)).is_some_and(|f| self.eliminate(ar, l, t, c, &f, depth))
            }
            Op::Wrap => {
                let x = ar.arg(t, 0);
                let (lo, hi) = crate::term::int_bounds(crate::term::int_ty_of(ar.payload(t)));
                let up = ar.lin(x).add_scaled(1, &Lin::konst(-hi));
                if !self.at_least(ar, x, lo, depth) || !up.is_some_and(|u| self.nonpositive(ar, &u, depth - 1)) {
                    return false;
                }
                let r = l.add_scaled(-1, &one(t, c)).and_then(|r| r.add_scaled(c, &ar.lin(x)));
                r.is_some_and(|r| self.nonpositive(ar, &r, depth - 1))
            }
            _ => false,
        }
    }
}
