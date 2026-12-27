use super::egraph::Reason;
use super::sat::Solver;
use crate::term::{Arena, Op, Patterns, Sort, T, int_bounds, int_ty_of};
use std::cell::Cell;

const MATCH_LIMIT: usize = 400;
const STEPS_OF_ONE: u64 = 8;

type Binding = Vec<Option<T>>;

struct Matcher<'a> {
    s: &'a Solver,
    base: u32,
    n: u32,
    steps: Cell<u64>,
    most: u64,
}

fn has_vars(ar: &Arena, t: T, base: u32) -> bool {
    ar.node(t).free as u32 > base
}
fn vars_in(ar: &Arena, t: T, base: u32, n: u32) -> u64 {
    let nd = ar.node(t);
    if nd.free as u32 <= base {
        return 0;
    }
    if nd.op == Op::BVar {
        let i = nd.payload as u32;
        return if i >= base && i < base + n { 1 << (i - base) } else { 0 };
    }
    ar.args(t).iter().fold(0, |m, a| m | vars_in(ar, *a, base, n))
}

fn has_inner(ar: &Arena, t: T, base: u32) -> bool {
    let nd = ar.node(t);
    if nd.free == 0 {
        return false;
    }
    match nd.op {
        Op::BVar => (nd.payload as u32) < base,
        Op::Forall => true,
        _ => ar.args(t).iter().any(|a| has_inner(ar, *a, base)),
    }
}

fn fits(ar: &Arena, ty: u64, t: T) -> bool {
    let ((lo, hi), (low, high)) = (int_bounds(int_ty_of(ty)), ar.range(t));
    lo <= low && high <= hi
}
fn is_trigger(op: Op) -> bool {
    matches!(op, Op::Sel | Op::App | Op::Cnt | Op::Idx | Op::Fld | Op::Tag | Op::Len | Op::Sorted | Op::Perm | Op::Rank | Op::Div | Op::Mul | Op::Shr)
}

fn matchable(ar: &Arena, t: T, base: u32) -> bool {
    let nd = ar.node(t);
    if nd.free as u32 <= base {
        return true;
    }
    match nd.op {
        Op::BVar => true,
        Op::Lin => ar.args(t).iter().zip(ar.lin_coefs(t)).filter(|(a, _)| has_vars(ar, **a, base)).all(|(a, c)| ar.op(*a) == Op::BVar && c.abs() == 1) && ar.args(t).iter().filter(|a| has_vars(ar, **a, base)).count() == 1,
        Op::Forall | Op::Choice | Op::Wit => false,
        _ if nd.sort == Sort::Bool && !is_trigger(nd.op) => false,
        _ => ar.args(t).iter().all(|a| matchable(ar, *a, base)),
    }
}

fn collect(ar: &Arena, t: T, base: u32, out: &mut Vec<T>, seen: &mut Vec<T>) {
    if !has_vars(ar, t, base) || seen.contains(&t) {
        return;
    }
    seen.push(t);
    let before = out.len();
    for &a in ar.args(t) {
        collect(ar, a, base, out, seen);
    }
    let op = ar.op(t);
    if is_trigger(op) && matchable(ar, t, base) && !has_inner(ar, t, base) {
        let weak = matches!(op, Op::Fld | Op::Tag | Op::Len | Op::Rank | Op::Div | Op::Mul);
        if !weak || out.len() == before {
            out.push(t);
        }
    }
}

fn behind_a_name(ar: &Arena, t: T, base: u32, out: &mut Vec<T>, seen: &mut Vec<T>) {
    if !has_vars(ar, t, base) || seen.contains(&t) || ar.op(t) == Op::Forall {
        return;
    }
    seen.push(t);
    if ar.op(t) == Op::Ite && ar.op(ar.arg(t, 2)) == Op::App {
        out.push(ar.arg(t, 1));
    }
    for &a in ar.args(t) {
        behind_a_name(ar, a, base, out, seen);
    }
}

pub fn triggers(ar: &Arena, f: T) -> Vec<Vec<T>> {
    let (base, n) = ar.forall_shape(f);
    let all = (1u64 << n) - 1;
    let mut c = vec![];
    collect(ar, ar.arg(f, 0), base, &mut c, &mut vec![]);
    let strong = |t: &T| !matches!(ar.op(*t), Op::Fld | Op::Tag | Op::Len | Op::Rank | Op::Div | Op::Mul);
    let whole = |t: &T| vars_in(ar, *t, base, n) == all;
    let mut full: Vec<Vec<T>> = c.iter().filter(|t| strong(t) && whole(t)).map(|t| vec![*t]).collect();
    if !full.is_empty() {
        let mut opened = vec![];
        behind_a_name(ar, ar.arg(f, 0), base, &mut opened, &mut vec![]);
        for body in opened {
            let mut inner = vec![];
            collect(ar, body, base, &mut inner, &mut vec![]);
            if !inner.iter().any(strong) {
                full.extend(inner.into_iter().filter(whole).map(|t| vec![t]));
            }
        }
        return full;
    }
    let mut multi = vec![];
    let mut have = 0;
    for strict in [true, false] {
        for &t in c.iter().filter(|t| strong(t) == strict) {
            let v = vars_in(ar, t, base, n);
            if v & !have != 0 {
                have |= v;
                multi.push(t);
            }
        }
    }
    if have == all { vec![multi] } else { vec![] }
}

fn grows(ar: &Arena, pat: T, t: T, base: u32) -> bool {
    if ar.op(pat) == Op::BVar {
        return matches!(ar.op(t), Op::Sel | Op::App | Op::Fld | Op::Idx) && has_vars(ar, t, base);
    }
    ar.op(pat) != Op::Lin && ar.args(pat).iter().zip(ar.args(t)).any(|(p, a)| grows(ar, *p, *a, base))
}
fn covers(ar: &Arena, pat: T, t: T, base: u32) -> bool {
    let (p, q) = (ar.node(pat), ar.node(t));
    p.op == Op::BVar
        || pat == t
        || p.op != Op::Lin && p.op == q.op && p.payload == q.payload && ar.args(pat).len() == ar.args(t).len() && ar.args(pat).iter().zip(ar.args(t)).all(|(x, y)| covers(ar, *x, *y, base))
}
fn feeds_itself(ar: &Arena, f: T, pat: T) -> bool {
    fn walk(ar: &Arena, t: T, pat: T, base: u32) -> bool {
        has_vars(ar, t, base) && (t != pat && ar.sort(t) == ar.sort(pat) && covers(ar, pat, t, base) && grows(ar, pat, t, base) || ar.args(t).iter().any(|a| walk(ar, *a, pat, base)))
    }
    walk(ar, ar.arg(f, 0), pat, ar.forall_shape(f).0)
}

pub fn patterns(ar: &mut Arena, f: T) -> Patterns {
    ar.patterns.remove(&f).unwrap_or_else(|| {
        let sets = triggers(ar, f);
        let ground = ground_parts(ar, f, &sets);
        Patterns { sets: sets.into_iter().map(|s| s.into_iter().map(|t| (t, feeds_itself(ar, f, t))).collect()).collect(), ground }
    })
}
fn ground_parts(ar: &Arena, f: T, sets: &[Vec<T>]) -> Vec<T> {
    fn walk(ar: &Arena, t: T, base: u32, out: &mut Vec<T>) {
        if !has_vars(ar, t, base) {
            if !out.contains(&t) && ar.node(t).free == 0 {
                out.push(t);
            }
        } else {
            for &a in ar.args(t) {
                walk(ar, a, base, out);
            }
        }
    }
    let (base, _) = ar.forall_shape(f);
    let (mut out, mut body) = (vec![], vec![]);
    for p in sets.iter().flatten() {
        walk(ar, *p, base, &mut out);
    }
    walk(ar, ar.arg(f, 0), base, &mut body);
    out.extend(body.into_iter().filter(|t| matches!(ar.op(*t), Op::Sel | Op::App | Op::Fld)));
    out
}

impl Matcher<'_> {
    fn gives_up(&self) -> bool {
        self.steps.get() / STEPS_OF_ONE > self.most
    }
    fn same(&self, ar: &mut Arena, a: T, b: T) -> bool {
        a == b || self.s.eg.root_of(a).is_some_and(|r| self.s.eg.root_of(b) == Some(r)) || ar.sort(a) == ar.sort(b) && ar.eq(a, b) == Arena::TRUE
    }
    fn unify(&self, ar: &mut Arena, pat: T, target: T, envs: Vec<Binding>) -> Vec<Binding> {
        let nd = ar.node(pat);
        self.steps.set(self.steps.get() + envs.len() as u64);
        if envs.is_empty() || self.gives_up() {
            return vec![];
        }
        if nd.free as u32 <= self.base {
            return if self.same(ar, pat, target) { envs } else { vec![] };
        }
        if nd.op == Op::BVar {
            let i = nd.payload as u32 - self.base;
            return if ar.stands_for(target, nd.k) { self.bind(ar, i, target, envs) } else { vec![] };
        }
        if nd.op == Op::Lin {
            let l = ar.lin(pat);
            let (v, c) = *l.v.iter().find(|x| has_vars(ar, x.0, self.base)).unwrap();
            let one = ar.scale(c, v);
            let rest = ar.sub(pat, one);
            let d = ar.sub(target, rest);
            let value = ar.scale(c, d);
            let i = ar.payload(v) as u32 - self.base;
            return self.bind(ar, i, value, envs);
        }
        let within = |(low, high): (i128, i128), (l, h): (i128, i128)| low <= l && h <= high;
        if nd.op == Op::Wrap && ar.op(target) != Op::Wrap && within(ar.range(pat), ar.range(target)) {
            return self.unify(ar, ar.arg(pat, 0), target, envs);
        }
        let Some(&t) = self.s.eg.of.get(&target) else { return vec![] };
        let mut members: Vec<u32> = vec![];
        for m in self.s.eg.members(t).filter(|&m| self.shape(ar, pat, self.s.eg.nodes[m as usize].t)) {
            self.steps.set(self.steps.get() + members.len() as u64);
            if !members.iter().any(|x| self.s.eg.congruent(ar, *x, m) == Some(Reason::Congruence)) {
                members.push(m);
            }
        }
        if members.is_empty() && nd.op == Op::Wrap && fits(ar, nd.payload, target) {
            return self.unify(ar, ar.arg(pat, 0), target, envs);
        }
        let mut out = vec![];
        for m in &members {
            let mt = self.s.eg.nodes[*m as usize].t;
            for e in self.unify_args(ar, pat, mt, envs.clone()) {
                if members.len() == 1 || !out.contains(&e) {
                    out.push(e);
                }
            }
            if out.len() > MATCH_LIMIT {
                break;
            }
        }
        if out.is_empty() && nd.op == Op::Sub && ar.node(ar.arg(pat, 0)).free as u32 <= self.base {
            for m in members {
                let mt = self.s.eg.nodes[m as usize].t;
                out.extend(self.unify_part_of_a_part(ar, pat, mt, &envs));
            }
        }
        out
    }
    fn unify_part_of_a_part(&self, ar: &mut Arena, pat: T, target: T, envs: &[Binding]) -> Vec<Binding> {
        let Some(&part) = self.s.eg.of.get(&ar.arg(pat, 0)) else { return vec![] };
        let parts: Vec<T> = self.s.eg.members(part).map(|m| self.s.eg.nodes[m as usize].t).filter(|t| ar.op(*t) == Op::Sub).take(4).collect();
        let whole = ar.arg(target, 0);
        for p in parts {
            if !self.same(ar, ar.arg(p, 0), whole) {
                continue;
            }
            let from = ar.arg(p, 1);
            let mut found = envs.to_vec();
            for i in [1, 2] {
                let at = ar.sub(ar.arg(target, i), from);
                found = self.unify(ar, ar.arg(pat, i), at, found);
            }
            if !found.is_empty() {
                return found;
            }
        }
        vec![]
    }
    fn shape(&self, ar: &Arena, pat: T, t: T) -> bool {
        let (p, q) = (ar.node(pat), ar.node(t));
        p.op == q.op && p.payload == q.payload && ar.args(pat).len() == ar.args(t).len() && (p.k == q.k || p.sort == q.sort)
    }
    fn unify_args(&self, ar: &mut Arena, pat: T, t: T, mut envs: Vec<Binding>) -> Vec<Binding> {
        for i in 0..ar.args(pat).len() {
            let (p, a) = (ar.arg(pat, i), ar.arg(t, i));
            envs = self.unify(ar, p, a, envs);
            if envs.is_empty() {
                break;
            }
        }
        envs
    }
    fn bind(&self, ar: &mut Arena, i: u32, value: T, envs: Vec<Binding>) -> Vec<Binding> {
        debug_assert!(i < self.n);
        let mut out = vec![];
        for mut e in envs {
            match e[i as usize] {
                Some(v) => {
                    if self.same(ar, v, value) {
                        out.push(e);
                    }
                }
                None => {
                    e[i as usize] = Some(value);
                    out.push(e);
                }
            }
        }
        out
    }
}

impl Solver {
    pub(super) fn matches(&self, ar: &mut Arena, f: T, most: u64) -> (Vec<(Vec<T>, u8)>, u64, bool) {
        let (base, n) = ar.forall_shape(f);
        let m = Matcher { s: self, base, n, steps: Cell::new(0), most };
        let depth = self.limits.unwrap().depth + 3;
        let mut found: Vec<(Vec<T>, u8)> = vec![];
        let mut tried = 0;
        let patterns = patterns(ar, f);
        if patterns.sets.is_empty() {
            ar.patterns.insert(f, patterns);
            let kinds = ar.bvar_kinds(f);
            if n == 1 && ar.kind(kinds[0]).sort == Sort::Int {
                for op in [Op::Choice, Op::Sym] {
                    for &e in &self.eg.by_op[op as usize] {
                        let t = self.eg.nodes[e as usize].t;
                        if ar.sort(t) == Sort::Int && self.node_gen[e as usize] < depth {
                            found.push((vec![t], self.node_gen[e as usize]));
                        }
                    }
                }
            }
            return (found, tried, true);
        }
        for set in &patterns.sets {
            let mut envs: Vec<(Binding, u8)> = vec![(vec![None; n as usize], 0)];
            for &(pat, feeds_itself) in set {
                let depth = if feeds_itself { 1 } else { depth };
                let mut next = vec![];
                for (env, g) in envs {
                    for &c in &self.eg.by_op[ar.op(pat) as usize] {
                        tried += 1;
                        let cg = self.node_gen[c as usize];
                        let t = self.eg.nodes[c as usize].t;
                        if cg >= depth || !m.shape(ar, pat, t) {
                            self.stopped_early.set(self.stopped_early.get() || cg >= depth);
                            continue;
                        }
                        next.extend(m.unify_args(ar, pat, t, vec![env.clone()]).into_iter().map(|e| (e, g.max(cg))));
                        if next.len() > MATCH_LIMIT {
                            break;
                        }
                    }
                }
                envs = next;
            }
            for (e, g) in envs {
                let args: Vec<T> = e.into_iter().map(|x| x.unwrap()).collect();
                if !found.iter().any(|x| x.0 == args) {
                    found.push((args, g));
                }
            }
        }
        ar.patterns.insert(f, patterns);
        found.sort_by_key(|x| x.1);
        (found, tried + m.steps.get() / STEPS_OF_ONE, !m.gives_up())
    }
}
