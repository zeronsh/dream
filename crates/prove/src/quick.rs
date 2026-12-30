use crate::term::{Arena, INF, NEG_INF, Op, Sort, T, known, mul_range};
use dream_base::FxHashMap;
use std::hash::Hasher;

const NONE: u32 = u32::MAX;
const DEPTH: u32 = 5;
const NEAR: u32 = 2;
const FUEL: u32 = 160;
const CANDIDATE_FUEL: u32 = 96;
const MEMO: usize = 256;
const MOST_WITH_MORE: usize = 2;
const NEAR_THE_TOP: u32 = 3;
const MAX_ATOMS: usize = 5;

const WIDTH: usize = 8;
const PRESENT: usize = 32;

#[derive(Clone, Copy)]
struct Form {
    k: i128,
    n: u8,
    t: [T; WIDTH],
    c: [i64; WIDTH],
}
impl Form {
    fn konst(k: i128) -> Form {
        Form { k, n: 0, t: [T(0); WIDTH], c: [0; WIDTH] }
    }
    fn one(t: T, c: i64) -> Form {
        let mut f = Form::konst(0);
        f.push(t, c);
        f
    }
    fn len(&self) -> usize {
        self.n as usize
    }
    fn items(&self) -> impl Iterator<Item = (T, i64)> + '_ {
        self.t.iter().copied().zip(self.c).take(self.len())
    }
    #[inline]
    fn push(&mut self, t: T, c: i64) -> bool {
        let i = self.len();
        if i == WIDTH {
            return false;
        }
        self.t[i] = t;
        self.c[i] = c;
        self.n += 1;
        true
    }
    fn of(ar: &Arena, t: T) -> Option<Form> {
        if ar.op(t) != Op::Lin {
            return Some(Form::one(t, 1));
        }
        let mut f = Form::konst(ar.lin_const(t));
        for (a, c) in ar.args(t).iter().zip(ar.lin_coefs(t)) {
            if !f.push(*a, i64::try_from(*c).ok()?) {
                return None;
            }
        }
        Some(f)
    }
    fn coef(&self, t: T) -> i64 {
        (0..self.len()).find(|&i| self.t[i] == t).map_or(0, |i| self.c[i])
    }
    #[inline]
    fn set_to_sum(&mut self, x: &Form, scale: i64, o: &Form, by: i64, most: usize) -> Option<()> {
        let k = weighed(x.k, scale)?.checked_add(weighed(o.k, by)?)?;
        if k.unsigned_abs() > K_LIMIT.unsigned_abs() {
            return None;
        }
        self.k = k;
        let (mut i, mut j, mut at) = (0, 0, 0);
        let (n, m, most) = (x.len().min(WIDTH), o.len().min(WIDTH), most.min(WIDTH));
        while i < n || j < m {
            let a = if i < n { x.t[i].0 } else { NONE };
            let b = if j < m { o.t[j].0 } else { NONE };
            let mut c = 0i64;
            if a <= b {
                c = x.c[i].checked_mul(scale)?;
                i += 1;
            }
            if b <= a {
                c = c.checked_add(o.c[j].checked_mul(by)?)?;
                j += 1;
            }
            if c != 0 {
                if at >= most {
                    return None;
                }
                self.t[at] = T(a.min(b));
                self.c[at] = c;
                at += 1;
            }
        }
        self.n = at as u8;
        Some(())
    }
    fn add(&self, by: i64, o: &Form) -> Option<Form> {
        let mut r = Form::konst(0);
        r.set_to_sum(self, 1, o, by, WIDTH)?;
        Some(r)
    }
    fn more(mut self, k: i128) -> Form {
        self.k += k;
        self
    }
    fn shape(&self) -> u64 {
        self.items().fold(0, |h, (t, c)| h.wrapping_add(mixed(t, c)))
    }
    fn alike(&self, o: &Form) -> bool {
        let n = self.len();
        n == o.len() && self.t[..n] == o.t[..n] && self.c[..n] == o.c[..n]
    }
    fn not(&self) -> Option<Form> {
        Form::konst(1).add(-1, self)
    }
}
const K_LIMIT: i128 = 1 << 120;
const SMALL: i128 = 1 << 100;

#[inline]
fn mixed(t: T, c: i64) -> u64 {
    let x = (t.0 as u64 ^ (c as u64).rotate_left(32)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (x ^ x >> 32).wrapping_mul(0xd6e8_feb8_6659_fd93)
}
#[inline]
fn bit(t: T) -> u64 {
    1 << (t.0 & 63)
}

#[inline]
fn weighed(k: i128, by: i64) -> Option<i128> {
    match i64::try_from(k) {
        Ok(k) => Some(k as i128 * by as i128),
        Err(_) => k.checked_mul(by as i128),
    }
}

struct Best {
    form: Form,
    k: i128,
}


#[derive(Clone, Copy)]
struct Post {
    ineq: u32,
    next: u32,
    c: i64,
    k: i128,
    best: u32,
    others: u32,
    bits: u64,
    against: u64,
}
struct Rest {
    most: Option<i128>,
    others: usize,
    bits: u64,
    shape: u64,
}
enum Undo {
    Bound(T, i128, i128),
    Head(T, u32),
    True(T),
    Best(u32, i128),
    Clause,
    Quantified,
}

#[derive(Clone, Copy)]
struct Info {
    lo: i128,
    hi: i128,
    head: u32,
    truth: Option<bool>,
}

#[derive(Default)]
pub struct Quick {
    info: Vec<Info>,
    shapes: FxHashMap<u64, u32>,
    present: [u64; PRESENT],
    bests: Vec<Best>,
    pub quantified: u32,
    posts: Vec<Post>,
    ineqs: Vec<Form>,
    clauses: Vec<T>,
    undo: Vec<Undo>,
    fuel: u32,
    context: u32,
    failed: Vec<(u64, u32, u32)>,
    pub steps: u64,
}

pub struct Mark {
    undo: usize,
    posts: usize,
    ineqs: usize,
}

#[inline]
fn times(a: i128, c: i128) -> i128 {
    if let (Ok(a), Ok(c)) = (i64::try_from(a), i64::try_from(c)) {
        return a as i128 * c as i128;
    }
    if a == INF || a == NEG_INF {
        if (a == INF) == (c > 0) { INF } else { NEG_INF }
    } else {
        a.checked_mul(c).unwrap_or(if (a > 0) == (c > 0) { INF } else { NEG_INF })
    }
}

#[inline]
fn without(r: &mut Form, l: &Form, c: i64, f: &Form, d: i64) -> Option<()> {
    if d == 0 || (d > 0) != (c > 0) {
        return None;
    }
    let (scale, by) = if c == d {
        (1, 1)
    } else {
        let g = crate::term::gcd(c as i128, d as i128) as i64;
        let size = |x: i64| i64::try_from((x / g).unsigned_abs()).ok();
        (size(d)?, size(c)?)
    };
    r.set_to_sum(l, scale, f, -by, MAX_ATOMS.min(l.len() + 1))?;
    r.k += 1 - scale as i128;
    Some(())
}

impl Quick {
    pub fn clear(&mut self) {
        self.info.clear();
        self.shapes.clear();
        self.present = [0; PRESENT];
        self.bests.clear();
        self.quantified = 0;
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
                Undo::Bound(t, lo, hi) => {
                    let x = &mut self.info[t.0 as usize];
                    (x.lo, x.hi) = (lo, hi);
                }
                Undo::Head(t, h) => self.info[t.0 as usize].head = h,
                Undo::True(t) => self.info[t.0 as usize].truth = None,
                Undo::Best(i, k) => self.bests[i as usize].k = k,
                Undo::Quantified => self.quantified -= 1,
                Undo::Clause => {
                    self.clauses.pop();
                }
            }
        }
        self.posts.truncate(m.posts);
        self.ineqs.truncate(m.ineqs);
    }
    #[inline]
    fn range(&self, ar: &Arena, t: T) -> (i128, i128) {
        self.info.get(t.0 as usize).map_or_else(|| ar.range(t), |x| (x.lo, x.hi))
    }
    #[inline]
    fn known(&self, t: T) -> Option<bool> {
        self.info.get(t.0 as usize)?.truth
    }
    fn info(&mut self, ar: &Arena, t: T) -> &mut Info {
        let i = t.0 as usize;
        while self.info.len() <= i {
            let (lo, hi) = ar.range(T(self.info.len() as u32));
            self.info.push(Info { lo, hi, head: NONE, truth: None });
        }
        &mut self.info[i]
    }
    fn best(&self, l: &Form, shape: u64) -> i128 {
        match self.shapes.get(&shape).map(|i| &self.bests[*i as usize]) {
            Some(b) if b.form.alike(l) => b.k,
            _ => NEG_INF,
        }
    }
    fn most_of(&self, ar: &Arena, l: &Form) -> i128 {
        let mut s = l.k;
        for (t, c) in l.items() {
            let (lo, hi) = self.range(ar, t);
            let x = times(if c > 0 { hi } else { lo }, c as i128).max(NEG_INF + 1);
            s = s.saturating_add(x);
            if x == INF || s == INF {
                return INF;
            }
        }
        s
    }
    fn upper(&self, ar: &Arena, l: &Form, shape: u64) -> i128 {
        if l.n > 1 && self.may_have(shape) {
            let k = self.best(l, shape);
            if k != NEG_INF && l.k <= k {
                return l.k - k;
            }
        }
        self.most_of(ar, l)
    }
    fn within(&self, ar: &Arena, t: T, sign: i128) -> i128 {
        if ar.op(t) != Op::Lin {
            let (lo, hi) = self.range(ar, t);
            return times(if sign > 0 { hi } else { lo }, sign).max(NEG_INF + 1);
        }
        let mut s = ar.lin_const(t) * sign;
        for (a, c) in ar.args(t).iter().zip(ar.lin_coefs(t)) {
            let (lo, hi) = self.range(ar, *a);
            let x = times(if *c * sign > 0 { hi } else { lo }, *c * sign).max(NEG_INF + 1);
            s = s.saturating_add(x);
            if x == INF || s == INF {
                return INF;
            }
        }
        s
    }

    pub fn assume(&mut self, ar: &mut Arena, f: T) -> bool {
        self.assume_as(ar, f, true) && self.revisit(ar)
    }
    pub fn assume_all(&mut self, ar: &mut Arena, facts: &[T]) -> bool {
        facts.iter().all(|f| self.assume_as(ar, *f, true)) && self.revisit(ar)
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
        if let Some(b) = self.known(f) {
            return b == truth;
        }
        self.info(ar, f).truth = Some(truth);
        self.undo.push(Undo::True(f));
        match (ar.op(f), truth) {
            (Op::Le, _) => {
                let l = Form::of(ar, ar.arg(f, 0));
                (if truth { l } else { l.and_then(|l| l.not()) }).is_none_or(|l| self.add(ar, l))
            }
            (Op::Eq, true) if ar.sort(ar.arg(f, 0)) == Sort::Int => {
                let Some((a, b)) = Form::of(ar, ar.arg(f, 0)).zip(Form::of(ar, ar.arg(f, 1))) else { return true };
                a.add(-1, &b).is_none_or(|l| self.add(ar, l)) && b.add(-1, &a).is_none_or(|l| self.add(ar, l))
            }
            (Op::Eq, false) if ar.sort(ar.arg(f, 0)) == Sort::Int => self.separate(ar, ar.arg(f, 0), ar.arg(f, 1)),
            (Op::Or, true) | (Op::And, false) => {
                self.clauses.push(f);
                self.undo.push(Undo::Clause);
                self.unit(ar, f, truth)
            }
            (Op::Ite, _) => {
                let (c, a, b) = (ar.arg(f, 0), ar.arg(f, 1), ar.arg(f, 2));
                match self.known(c) {
                    Some(true) => self.assume_as(ar, a, truth),
                    Some(false) => self.assume_as(ar, b, truth),
                    None => true,
                }
            }
            (Op::Forall, true) => {
                self.quantified += 1;
                self.undo.push(Undo::Quantified);
                true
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
        (n.saturating_sub(48)..n).all(|i| {
            let f = self.clauses[i];
            self.unit(ar, f, ar.op(f) == Op::Or)
        })
    }
    fn separate(&mut self, ar: &mut Arena, a: T, b: T) -> bool {
        for (x, y) in [(a, b), (b, a)] {
            if let Some(k) = ar.as_int(y) {
                let (lo, hi) = self.range(ar, x);
                if lo == k && k != NEG_INF && k != INF {
                    return self.narrow(ar, x, k + 1, hi);
                }
                if hi == k && k != INF {
                    return self.narrow(ar, x, lo, k - 1);
                }
            }
        }
        true
    }
    fn narrow(&mut self, ar: &Arena, t: T, lo: i128, hi: i128) -> bool {
        let old = self.range(ar, t);
        let new = known((old.0.max(lo), old.1.min(hi)));
        if new != old {
            self.undo.push(Undo::Bound(t, old.0, old.1));
            let x = self.info(ar, t);
            (x.lo, x.hi) = new;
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
        if let Some(b) = self.known(f) {
            return Some(b);
        }
        if ar.op(f) == Op::Le {
            if self.within(ar, ar.arg(f, 0), 1) <= 0 {
                return Some(true);
            }
            if self.within(ar, ar.arg(f, 0), -1) < 0 {
                return Some(false);
            }
        }
        None
    }
    fn add(&mut self, ar: &Arena, l: Form) -> bool {
        let id = self.ineqs.len() as u32;
        let mut best = NONE;
        if l.n > 1 {
            let new = self.bests.len() as u32;
            let i = *self.shapes.entry(l.shape()).or_insert(new);
            if i == new {
                let shape = l.shape();
                self.present[(shape >> 52) as usize % PRESENT] |= 1 << (shape >> 46 & 63);
                self.bests.push(Best { form: l, k: NEG_INF });
            }
            let b = &mut self.bests[i as usize];
            if b.form.alike(&l) {
                best = i;
                if l.k > b.k {
                    self.undo.push(Undo::Best(i, b.k));
                    b.k = l.k;
                }
            }
        }
        self.ineqs.push(l);
        for i in 0..l.len() {
            let t = l.t[i];
            let head = self.posts.len() as u32;
            let old = std::mem::replace(&mut self.info(ar, t).head, head);
            let (bits, against) = l.items().filter(|x| x.0 != t).fold((0, 0u64), |(b, a), (u, d)| (b | bit(u), a.wrapping_add(mixed(u, d.wrapping_neg()))));
            self.posts.push(Post { ineq: id, next: old, c: l.c[i], k: l.k, best, others: l.n as u32 - 1, bits, against });
            self.undo.push(Undo::Head(t, old));
        }
        for i in 0..l.len() {
            let (t, c) = (l.t[i], l.c[i]);
            let mut rest = l.k;
            for (j, (u, d)) in l.items().enumerate() {
                if j != i {
                    let (lo, hi) = self.range(ar, u);
                    let m = times(if d > 0 { lo } else { hi }, d as i128);
                    if m == NEG_INF || m == INF {
                        rest = NEG_INF;
                        break;
                    }
                    rest = rest.saturating_add(m);
                    if rest == NEG_INF {
                        break;
                    }
                }
            }
            let c = c as i128;
            if rest == NEG_INF {
                continue;
            }
            let ok = if c > 0 { self.narrow(ar, t, NEG_INF, (-rest).div_euclid(c)) } else { self.narrow(ar, t, -(-rest).div_euclid(-c), INF) };
            if !ok {
                return false;
            }
        }
        l.items().all(|x| {
            let r = self.range(ar, x.0);
            r.0 <= r.1
        }) && (l.n > 0 || l.k <= 0)
    }
    pub fn proves(&mut self, ar: &mut Arena, goal: T) -> bool {
        self.search(ar, goal, DEPTH, FUEL)
    }
    pub fn supports(&mut self, ar: &mut Arena, goal: T) -> bool {
        self.search(ar, goal, NEAR, CANDIDATE_FUEL) || self.search(ar, goal, DEPTH, CANDIDATE_FUEL)
    }
    fn search(&mut self, ar: &mut Arena, goal: T, depth: u32, fuel: u32) -> bool {
        self.fuel = fuel;
        self.context = self.context.wrapping_add(1);
        let m = self.mark();
        let r = self.goal(ar, goal, true, depth);
        self.pop(&m);
        self.steps += (fuel - self.fuel) as u64;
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
                    self.context = self.context.wrapping_add(1);
                    if self.goal(ar, a, truth, depth) || i + 1 < n && !self.assume_as(ar, a, !truth) {
                        r = true;
                        break;
                    }
                }
                self.pop(&m);
                self.context = self.context.wrapping_add(1);
                r
            }
            (Op::Ite, _) => {
                let (c, a, b) = (ar.arg(g, 0), ar.arg(g, 1), ar.arg(g, 2));
                self.split(ar, c, depth, &mut |s, ar, then| s.goal(ar, if then { a } else { b }, truth, depth.saturating_sub(1)))
            }
            (Op::Le, true) => Form::of(ar, ar.arg(g, 0)).is_some_and(|l| self.nonpositive(ar, &l, depth)),
            (Op::Le, false) => Form::of(ar, ar.arg(g, 0)).and_then(|l| l.not()).is_some_and(|l| self.nonpositive(ar, &l, depth)),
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
            self.context = self.context.wrapping_add(1);
            let r = !self.assume_as(ar, c, side) || !self.revisit(ar) || f(self, ar, side);
            self.pop(&m);
            self.context = self.context.wrapping_add(1);
            r
        })
    }
    fn below(&mut self, ar: &mut Arena, a: T, b: T, gap: i128, depth: u32) -> bool {
        let Some((x, y)) = Form::of(ar, a).zip(Form::of(ar, b)) else { return false };
        x.add(-1, &y).is_some_and(|l| self.nonpositive(ar, &l.more(gap), depth))
    }
    fn nonpositive(&mut self, ar: &mut Arena, l: &Form, depth: u32) -> bool {
        let shape = l.shape();
        let mut key = dream_base::hash::FxHasher::default();
        for x in [shape, l.k as u64, (l.k >> 64) as u64] {
            key.write_u64(x);
        }
        let key = key.finish();
        if self.failed.is_empty() {
            self.failed.resize(MEMO, (0, 0, 0));
        }
        let slot = key as usize % MEMO;
        let (old, context, searched) = self.failed[slot];
        if (old, context) == (key, self.context) && searched >= depth {
            return false;
        }
        if self.upper(ar, l, shape) <= 0 {
            return true;
        }
        if depth == 0 || self.fuel == 0 || l.n == 0 {
            return false;
        }
        self.failed[slot] = (key, self.context, depth);
        self.fuel -= 1;
        if let Some(i) = (0..l.len()).find(|&i| ar.op(l.t[i]) == Op::Ite) {
            return self.by_what_is_known(ar, l, Some(i), shape, depth) || self.structural(ar, l, l.t[i], l.c[i], depth);
        }
        self.by_what_is_known(ar, l, None, shape, depth) || (0..l.len()).any(|i| self.structural(ar, l, l.t[i], l.c[i], depth))
    }
    fn by_what_is_known(&mut self, ar: &mut Arena, l: &Form, only: Option<usize>, shape: u64, depth: u32) -> bool {
        let mut r = Form::konst(0);
        for i in only.map_or(0..l.len(), |i| i..i + 1) {
            let (t, c) = (l.t[i], l.c[i]);
            let mut p = self.info.get(t.0 as usize).map_or(NONE, |x| x.head);
            let mut tried = 0;
            if p == NONE {
                continue;
            }
            let rest = self.rest_of(ar, l, i, shape);
            let most = MAX_ATOMS.min(l.len() + 1);
            while p != NONE && tried < 16 {
                let post = self.posts[p as usize];
                p = post.next;
                if post.best != NONE && self.bests[post.best as usize].k > post.k {
                    continue;
                }
                tried += 1;
                if (post.c > 0) != (c > 0) || only.is_some() && post.bits & !rest.bits != 0 && (tried > MOST_WITH_MORE || depth < NEAR_THE_TOP) {
                    continue;
                }
                let is_apart = rest.bits & post.bits == 0;
                if is_apart && rest.others + post.others as usize > most {
                    continue;
                }
                if is_apart
                    && depth == 1
                    && post.c == c
                    && let Some(is_bounded) = self.bounded_apart(ar, &rest, t, &post)
                {
                    if is_bounded && self.fuel > 0 {
                        return true;
                    }
                    continue;
                }
                if self.fuel > 0
                    && without(&mut r, l, c, &self.ineqs[post.ineq as usize], post.c).is_some()
                    && if depth == 1 { self.is_bounded(ar, &r) } else { self.nonpositive(ar, &r, depth - 1) }
                {
                    return true;
                }
            }
        }
        false
    }
    fn rest_of(&self, ar: &Arena, l: &Form, i: usize, shape: u64) -> Rest {
        let small = (l.k.unsigned_abs() < SMALL.unsigned_abs()).then_some(l.k);
        let mut rest = Rest { most: small, others: l.len() - 1, bits: 0, shape: shape.wrapping_sub(mixed(l.t[i], l.c[i])) };
        for (j, (t, c)) in l.items().enumerate() {
            if j != i {
                rest.bits |= bit(t);
                rest.most = rest.most.and_then(|m| Some(m + self.small_most(ar, t, c)?));
            }
        }
        rest
    }
    #[inline]
    fn small_most(&self, ar: &Arena, t: T, c: i64) -> Option<i128> {
        let (lo, hi) = self.range(ar, t);
        let x = if c > 0 { hi } else { lo };
        (x.unsigned_abs() < 1 << 66 && c.unsigned_abs() < 1 << 32).then(|| x * c as i128)
    }
    #[inline]
    fn bounded_apart(&self, ar: &Arena, rest: &Rest, of: T, post: &Post) -> Option<bool> {
        let n = rest.others + post.others as usize;
        if n > 1 && self.may_have(rest.shape.wrapping_add(post.against)) || post.k.unsigned_abs() >= SMALL.unsigned_abs() {
            return None;
        }
        let mut most = rest.most? - post.k;
        for (t, c) in self.ineqs[post.ineq as usize].items() {
            if t != of {
                most += self.small_most(ar, t, c.wrapping_neg())?;
            }
        }
        Some(most <= 0)
    }
    fn is_bounded(&self, ar: &Arena, l: &Form) -> bool {
        let s = self.most_of(ar, l);
        s <= 0 || l.n > 1 && {
            let shape = l.shape();
            self.may_have(shape) && {
                let k = self.best(l, shape);
                k != NEG_INF && l.k <= k
            }
        }
    }
    #[inline]
    fn may_have(&self, shape: u64) -> bool {
        self.present[(shape >> 52) as usize % PRESENT] >> (shape >> 46 & 63) & 1 == 1
    }
    fn eliminate(&mut self, ar: &mut Arena, l: &Form, t: T, c: i64, f: &Form, depth: u32) -> bool {
        let mut r = Form::konst(0);
        self.fuel > 0 && without(&mut r, l, c, f, f.coef(t)).is_some() && self.nonpositive(ar, &r, depth - 1)
    }
    fn at_least(&mut self, ar: &mut Arena, t: T, k: i128, depth: u32) -> bool {
        Form::of(ar, t).and_then(|f| Form::konst(k).add(-1, &f)).is_some_and(|l| self.nonpositive(ar, &l, depth - 1))
    }
    fn beneath(&mut self, ar: &mut Arena, l: &Form, t: T, c: i64, x: T, gap: i128, depth: u32) -> bool {
        Form::of(ar, x).and_then(|x| Form::one(t, 1).add(-1, &x)).is_some_and(|f| self.eliminate(ar, l, t, c, &f.more(gap), depth))
    }
    fn scaled(&mut self, ar: &mut Arena, l: &Form, t: T, c: i64, i: usize, depth: u32) -> bool {
        let x = ar.arg(t, i);
        let others: Vec<T> = (0..ar.args(t).len()).filter(|j| *j != i).map(|j| ar.arg(t, j)).collect();
        let by = others[1..].iter().fold(others[0], |by, y| ar.mul(by, *y));
        if !self.at_least(ar, by, 0, depth) {
            return false;
        }
        let mut p = self.info.get(x.0 as usize).map_or(NONE, |x| x.head);
        for _ in 0..8 {
            if p == NONE || self.fuel == 0 {
                break;
            }
            let post = self.posts[p as usize];
            p = post.next;
            let f = &self.ineqs[post.ineq as usize];
            if post.c != c.signum() || f.n > 3 {
                continue;
            }
            let f = *f;
            let mut sum = ar.scale(f.k, by);
            for (y, d) in f.items() {
                let y = ar.mul(y, by);
                let y = ar.scale(d as i128, y);
                sum = ar.add(sum, y);
            }
            if Form::of(ar, sum).is_some_and(|f| self.eliminate(ar, l, t, c, &f, depth)) {
                return true;
            }
        }
        false
    }
    fn structural(&mut self, ar: &mut Arena, l: &Form, t: T, c: i64, depth: u32) -> bool {
        match ar.op(t) {
            Op::Ite => {
                let (cond, a, b) = (ar.arg(t, 0), ar.arg(t, 1), ar.arg(t, 2));
                let Some(rest) = l.add(-1, &Form::one(t, c)) else { return false };
                let l = [a, b].map(|x| Form::of(ar, x).and_then(|x| rest.add(c, &x)));
                self.split(ar, cond, depth, &mut |s, ar, then| l[!then as usize].is_some_and(|l| s.nonpositive(ar, &l, depth - 1)))
            }
            Op::Div => {
                let (x, d) = (ar.arg(t, 0), ar.arg(t, 1));
                let Some(d) = ar.as_int(d).filter(|d| *d > 1) else {
                    return c > 0 && self.at_least(ar, d, 1, depth) && self.at_least(ar, x, 0, depth) && self.beneath(ar, l, t, c, x, 0, depth);
                };
                let (Ok(d), Some(lx)) = (i64::try_from(d), Form::of(ar, x)) else { return false };
                if !self.at_least(ar, x, 0, depth) {
                    return false;
                }
                if c > 0 {
                    let tight = Form::one(t, d).add(-1, &lx);
                    tight.is_some_and(|f| self.eliminate(ar, l, t, c, &f, depth)) || self.at_least(ar, x, 1, depth) && self.beneath(ar, l, t, c, x, 1, depth)
                } else {
                    let f = lx.add(-1, &Form::one(t, d));
                    f.is_some_and(|f| self.eliminate(ar, l, t, c, &f.more(1 - d as i128), depth))
                }
            }
            Op::Rem if c > 0 => {
                let (x, d) = (ar.arg(t, 0), ar.arg(t, 1));
                self.at_least(ar, x, 0, depth) && self.at_least(ar, d, 1, depth) && (self.beneath(ar, l, t, c, d, 1, depth) || self.beneath(ar, l, t, c, x, 0, depth))
            }
            Op::BitAnd if c > 0 => (0..2).any(|i| {
                let x = ar.arg(t, i);
                self.at_least(ar, x, 0, depth) && self.beneath(ar, l, t, c, x, 0, depth)
            }),
            Op::Shr if c > 0 => {
                let (x, n) = (ar.arg(t, 0), ar.arg(t, 1));
                self.at_least(ar, x, 0, depth) && self.at_least(ar, n, 0, depth) && self.beneath(ar, l, t, c, x, 0, depth)
            }
            Op::Mul => {
                let r = ar.args(t).iter().fold((1, 1), |r, x| mul_range(r, self.range(ar, *x)));
                let (limit, known) = if c > 0 { (r.1, ar.range(t).1) } else { (r.0, ar.range(t).0) };
                if limit.unsigned_abs() < 1 << 100 && limit != known {
                    let rest = limit.checked_mul(c as i128).and_then(|k| l.add(-1, &Form::one(t, c))?.add(1, &Form::konst(k)));
                    if rest.is_some_and(|r| self.nonpositive(ar, &r, depth - 1)) {
                        return true;
                    }
                }
                (0..ar.args(t).len()).any(|i| self.scaled(ar, l, t, c, i, depth))
            }
            Op::Wrap => {
                let Some(x) = Form::of(ar, ar.arg(t, 0)) else { return false };
                let (lo, hi) = crate::term::int_bounds(crate::term::int_ty_of(ar.payload(t)));
                if !self.at_least(ar, ar.arg(t, 0), lo, depth) || !self.nonpositive(ar, &x.more(-hi), depth - 1) {
                    return false;
                }
                let r = l.add(-1, &Form::one(t, c)).and_then(|r| r.add(c, &x));
                r.is_some_and(|r| self.nonpositive(ar, &r, depth - 1))
            }
            _ => false,
        }
    }
}
