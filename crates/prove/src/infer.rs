use crate::ctx::*;
use crate::ops::Ops;
use crate::term::{Arena, INF, Lin, NEG_INF, Op, Sort, T, gcd};
use dream_base::{FxHashMap, FxHashSet};

const MOST_PLACES: usize = 16;
const MOST_GOALS_WANTED: usize = 64;
const MOST_GOALS_LOOKED_AT: usize = 512;
const ENTRY_FACTS: usize = 24;
const PATHS: usize = 12;

type Range = (i128, i128);

fn plus(a: i128, b: i128) -> i128 {
    match (a, b) {
        (NEG_INF, _) | (_, NEG_INF) => NEG_INF,
        (INF, _) | (_, INF) => INF,
        _ => a.saturating_add(b),
    }
}
fn finite(a: i128) -> bool {
    a.unsigned_abs() < 1 << 80
}
fn gradual(a: i128) -> bool {
    a.unsigned_abs() <= 1 << 33
}
fn product(a: Range, b: Range) -> Range {
    let times = |x: i128, y: i128| match (x, y) {
        (0, _) | (_, 0) => 0,
        _ => match x.checked_mul(y) {
            Some(v) if finite(x) && finite(y) => v,
            _ if (x > 0) == (y > 0) => INF,
            _ => NEG_INF,
        },
    };
    let all = [times(a.0, b.0), times(a.0, b.1), times(a.1, b.0), times(a.1, b.1)];
    (*all.iter().min().unwrap(), *all.iter().max().unwrap())
}

pub fn pairs(a: &[T], b: &[T]) -> Vec<(T, T)> {
    a.iter().copied().zip(b.iter().copied()).filter(|x| x.0 != x.1).collect()
}

fn choice(ar: &Arena, l: &Lin) -> Option<T> {
    l.v.iter().find(|x| ar.op(x.0) == Op::Ite).map(|x| ar.arg(x.0, 0))
}
fn choose(ar: &Arena, l: &Lin, cond: T, side: bool) -> Option<Lin> {
    let mut out = Lin::konst(l.k);
    for &(t, c) in &l.v {
        let picked = ar.op(t) == Op::Ite && ar.arg(t, 0) == cond;
        let part = if picked { ar.lin(ar.arg(t, if side { 1 } else { 2 })) } else { Lin { k: 0, v: vec![(t, 1)] } };
        out = out.add_scaled(c, &part)?;
    }
    Some(out)
}

fn reach(ar: &mut Arena, inner: &[Loop], l: &Lin, fuel: &mut u32) -> Range {
    if *fuel == 0 {
        return (NEG_INF, INF);
    }
    *fuel -= 1;
    if let Some(cond) = choice(ar, l) {
        let mut all = (INF, NEG_INF);
        for side in [true, false] {
            let r = choose(ar, l, cond, side).map_or((NEG_INF, INF), |l| reach(ar, inner, &l, fuel));
            all = (all.0.min(r.0), all.1.max(r.1));
        }
        return all;
    }
    for &(t, c) in &l.v {
        for i in inner {
            let Some(&(_, by)) = i.growth.iter().find(|g| g.0 == t) else { continue };
            let first = ar.replace(t, &pairs(&i.heads, &i.entry));
            let total = product(by, i.trips);
            let total = product((total.0.min(0), total.1.max(0)), (c, c));
            let rest = l.add_scaled(-c, &Lin { k: 0, v: vec![(t, 1)] }).and_then(|l| l.add_scaled(c, &ar.lin(first)));
            let r = rest.map_or((NEG_INF, INF), |l| reach(ar, inner, &l, fuel));
            return (plus(r.0, total.0), if total.1 == INF || r.1 == INF { INF } else { r.1.saturating_add(total.1) });
        }
    }
    let (mut lo, mut hi) = (l.k, l.k);
    for &(t, c) in &l.v {
        let r = product(ar.range(t), (c, c));
        lo = plus(lo, r.0);
        hi = if hi == INF || r.1 == INF { INF } else { hi.saturating_add(r.1) };
    }
    (lo, hi)
}

pub fn growth(ar: &mut Arena, l: &Loop, inner: &[Loop]) -> Vec<(T, Range)> {
    let mut out = vec![];
    for t in &l.leaves {
        let mut all = (INF, NEG_INF);
        for (_, vals) in &l.backs {
            let next = ar.replace(*t, &pairs(&l.heads, vals));
            let by = ar.lin(next).add_scaled(-1, &ar.lin(*t));
            let r = by.map_or((NEG_INF, INF), |by| reach(ar, inner, &by, &mut 64));
            all = (all.0.min(r.0), all.1.max(r.1));
        }
        if all.0 <= all.1 {
            out.push((*t, all));
        }
    }
    out
}

fn split_paths(ar: &Arena, deltas: Vec<Lin>, out: &mut Vec<Vec<Lin>>) {
    if out.len() > PATHS {
        return;
    }
    let Some(cond) = deltas.iter().find_map(|d| choice(ar, d)) else {
        out.push(deltas);
        return;
    };
    for side in [true, false] {
        if let Some(d) = deltas.iter().map(|d| choose(ar, d, cond, side)).collect() {
            split_paths(ar, d, out);
        }
    }
}

fn null_space(mut rows: Vec<Vec<i128>>, width: usize) -> Vec<Vec<i128>> {
    let (mut pivots, mut at) = (vec![], 0);
    for col in 0..width {
        let Some(r) = (at..rows.len()).find(|r| rows[*r][col] != 0) else { continue };
        rows.swap(at, r);
        let pivot = rows[at].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i != at && row[col] != 0 {
                let (a, b) = (pivot[col], row[col]);
                let mut g = 0;
                for (x, p) in row.iter_mut().zip(&pivot) {
                    let (Some(l), Some(r)) = (x.checked_mul(a), p.checked_mul(b)) else { return vec![] };
                    *x = l - r;
                    g = gcd(g, *x);
                }
                if g > 1 {
                    row.iter_mut().for_each(|x| *x /= g);
                }
            }
        }
        pivots.push(col);
        at += 1;
    }
    let mut out = vec![];
    for free in (0..width).filter(|c| !pivots.contains(c)) {
        let mut scale: i128 = 1;
        for (r, &p) in pivots.iter().enumerate() {
            let need = rows[r][p].abs() / gcd(rows[r][p], rows[r][free]).max(1);
            scale = scale / gcd(scale, need) * need;
            if scale > 1 << 20 {
                break;
            }
        }
        if scale > 1 << 20 {
            continue;
        }
        let mut v = vec![0; width];
        v[free] = scale;
        for (r, &p) in pivots.iter().enumerate() {
            v[p] = -rows[r][free] * scale / rows[r][p];
        }
        out.push(v);
    }
    out
}

fn equalities(ar: &mut Arena, l: &Loop, first: &[T], out: &mut Vec<T>) {
    let mut paths: Vec<Vec<Lin>> = vec![];
    for (_, vals) in &l.backs {
        let map = pairs(&l.heads, vals);
        let deltas: Option<Vec<Lin>> = l
            .leaves
            .iter()
            .map(|t| {
                let next = ar.replace(*t, &map);
                ar.lin(next).add_scaled(-1, &ar.lin(*t))
            })
            .collect();
        let Some(deltas) = deltas else { return };
        split_paths(ar, deltas, &mut paths);
    }
    if paths.is_empty() || paths.len() > PATHS {
        return;
    }
    let steady: Vec<usize> = (0..l.leaves.len()).filter(|i| paths.iter().all(|p| p[*i].v.is_empty())).collect();
    let rows: Vec<Vec<i128>> = paths.iter().map(|p| steady.iter().map(|i| p[*i].k).collect()).collect();
    for v in null_space(rows, steady.len()) {
        if v.iter().filter(|c| **c != 0).count() < 2 {
            continue;
        }
        let sum = |ar: &mut Arena, terms: &[T]| {
            let mut s = Some(Lin::konst(0));
            for (c, i) in v.iter().zip(&steady) {
                s = s.and_then(|s| s.add_scaled(*c, &ar.lin(terms[*i])));
            }
            s.map(|s| ar.mk_lin(&s))
        };
        if let (Some(now), Some(then)) = (sum(ar, &l.leaves), sum(ar, first)) {
            out.push(ar.le(now, then));
            out.push(ar.le(then, now));
        }
    }
}

fn paced(ar: &mut Arena, l: &Loop, first: &[T], out: &mut Vec<T>) {
    let start = |t: T| l.leaves.iter().position(|x| *x == t).map(|i| first[i]);
    let index = l.index.and_then(|i| l.growth.iter().find(|g| g.0 == i)).copied();
    let clock = index.or_else(|| l.growth.iter().find(|g| g.1.0 >= 1 && gradual(g.1.0)).copied()).or_else(|| l.growth.iter().find(|g| g.1.1 <= -1 && gradual(g.1.1)).copied());
    let Some((clock, by)) = clock else { return };
    let Some(origin) = start(clock) else { return };
    let (since, step) = if by.0 >= 1 { (ar.sub(clock, origin), by.0) } else { (ar.sub(origin, clock), -by.1) };
    for &(t, (lo, hi)) in &l.growth {
        if t == clock || lo == hi && finite(lo) {
            continue;
        }
        let Some(from) = start(t) else { continue };
        let moved = ar.sub(t, from);
        let moved = ar.scale(step, moved);
        if hi > 0 && gradual(hi) {
            let most = ar.scale(hi, since);
            out.push(ar.le(moved, most));
        }
        if lo != 0 && gradual(lo) {
            let least = ar.scale(lo, since);
            out.push(ar.le(least, moved));
        }
    }
}

fn shapes(ar: &mut Arena, l: &Loop, inner: &[Loop], first: &[T], out: &mut Vec<T>) {
    for (t, e) in l.leaves.iter().zip(first) {
        let entry = ar.lin(*e);
        let mut all = reach(ar, inner, &entry, &mut 32);
        for (_, vals) in &l.backs {
            let next = ar.replace(*t, &pairs(&l.heads, vals));
            let mut ends = vec![next];
            let mut n = 0;
            while let Some(x) = ends.pop() {
                n += 1;
                if ar.op(x) == Op::Ite && n < 24 {
                    ends.extend([ar.arg(x, 1), ar.arg(x, 2)]);
                } else if x != *t {
                    if ar.op(x) == Op::Rem {
                        out.push(ar.lt(*t, ar.arg(x, 1)));
                    }
                    let x = ar.lin(x);
                    let r = reach(ar, inner, &x, &mut 32);
                    all = (all.0.min(r.0), all.1.max(r.1));
                }
            }
        }
        let known = ar.range(*t);
        if all.1 < known.1 {
            let top = ar.int(all.1);
            out.push(ar.le(*t, top));
        }
        if all.0 > known.0 {
            let bottom = ar.int(all.0);
            out.push(ar.le(bottom, *t));
        }
    }
}

fn atoms(ar: &Arena, t: T, out: &mut Vec<T>) {
    match ar.op(t) {
        Op::Not | Op::And | Op::Or | Op::Iff => ar.args(t).iter().for_each(|a| atoms(ar, *a, out)),
        Op::Le => out.push(t),
        Op::Eq if ar.sort(ar.arg(t, 0)) == Sort::Int => out.push(t),
        _ => {}
    }
}

fn places(ar: &Arena, t: T, out: &mut dyn FnMut(T)) {
    let reads = |a: &T| ar.op(*a) == Op::Le && ar.args(*a).iter().any(|x| ar.op(*x) == Op::Sel || ar.args(*x).iter().any(|y| ar.op(*y) == Op::Sel));
    match ar.op(t) {
        Op::And => ar.args(t).iter().for_each(|a| places(ar, *a, out)),
        Op::Or if ar.args(t).iter().any(reads) => out(t),
        _ => {}
    }
}

pub fn wanted_places(ar: &Arena, loops: &mut [Loop], goals: impl Iterator<Item = T>) {
    for goal in goals {
        places(ar, goal, &mut |c| {
            loops.iter_mut().for_each(|l| _ = want(ar, l, c));
        });
    }
}
pub fn wanted_goals(ar: &mut Arena, loops: &mut [Loop], goals: impl Iterator<Item = T>) {
    let mut open: Vec<(T, std::ops::Range<usize>)> = vec![];
    for goal in goals {
        parts_of(ar, goal, &mut |c| open.push((c, 0..loops.len())));
    }
    let (mut at, mut left) = (0, MOST_GOALS_WANTED);
    while let Some((c, among)) = open.get(at).cloned() {
        at += 1;
        if let Some(t) = either(ar, c) {
            for side in [1, 2] {
                if open.len() >= MOST_GOALS_LOOKED_AT {
                    break;
                }
                let one = ar.replace(c, &[(t, ar.arg(t, side))]);
                parts_of(ar, one, &mut |c| open.push((c, among.clone())));
            }
            continue;
        }
        for i in among.rev() {
            if left == 0 || !want(ar, &mut loops[i], c) {
                continue;
            }
            left -= 1;
            let l = &loops[i];
            let entry = pairs(&l.heads, &l.entry);
            open.push((ar.replace(c, &entry), 0..i));
            for (_, next) in &l.backs {
                let next = pairs(&l.heads, next);
                open.push((ar.replace(c, &next), i + 1..l.inner as usize));
            }
        }
    }
}
fn either(ar: &Arena, c: T) -> Option<T> {
    let (mut stack, mut seen) = (vec![c], FxHashSet::default());
    while let Some(t) = stack.pop() {
        if ar.op(t) == Op::Ite {
            return Some(t);
        }
        if seen.insert(t) && ar.node(t).free == 0 {
            stack.extend_from_slice(ar.args(t));
        }
    }
    None
}
fn parts_of(ar: &Arena, t: T, out: &mut dyn FnMut(T)) {
    match ar.op(t) {
        Op::And => ar.args(t).iter().for_each(|a| parts_of(ar, *a, out)),
        _ => out(t),
    }
}
fn want(ar: &Arena, l: &mut Loop, c: T) -> bool {
    if l.wanted.len() >= MOST_PLACES || l.wanted.contains(&c) {
        return false;
    }
    let mut named = false;
    syms(ar, c, &mut |s| named |= l.heads.contains(&s));
    if named {
        l.wanted.push(c);
    }
    named
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum Guesses {
    #[default]
    Few,
    All,
}
impl Guesses {
    fn most(self) -> usize {
        if self == Guesses::All { 480 } else { 48 }
    }
    fn paired(self) -> usize {
        if self == Guesses::All { 12 } else { 5 }
    }
}

pub fn candidates(o: &mut Ops, tree: &Tree, loops: &[Loop], at: usize, guesses: Guesses) -> (Vec<T>, FxHashSet<T>) {
    let ar = &mut o.ar;
    let l = &loops[at];
    let inner = &loops[at + 1..l.inner as usize];
    let entry = pairs(&l.heads, &l.entry);
    let mut out: Vec<T> = vec![];
    let first: Vec<T> = l.leaves.iter().map(|t| ar.replace(*t, &entry)).collect();
    let mut allowed: FxHashSet<T> = FxHashSet::default();
    for h in &l.heads {
        syms(ar, *h, &mut |s| {
            allowed.insert(s);
        });
    }
    let (mut found, mut wanted) = (vec![], FxHashSet::default());
    for f in &l.whole {
        if wanted.insert(*f) {
            out.push(*f);
        }
    }
    for h in &l.wanted {
        let whole = if guesses == Guesses::All { parts_of } else { places };
        whole(ar, *h, &mut |c| {
            if wanted.insert(c) {
                out.push(c);
            }
        });
        atoms(ar, *h, &mut found);
    }
    for a in std::mem::take(&mut found) {
        for c in weaker(ar, a) {
            if wanted.insert(c) {
                out.push(c);
            }
        }
    }
    for (t, e) in l.leaves.iter().zip(&first) {
        out.push(ar.le(*e, *t));
        out.push(ar.le(*t, *e));
    }
    equalities(ar, l, &first, &mut out);
    paced(ar, l, &first, &mut out);
    shapes(ar, l, inner, &first, &mut out);
    let mut spoken_of = FxHashSet::default();
    let mut stack: Vec<T> = l.hints.iter().chain(&l.wanted).copied().collect();
    while let Some(t) = stack.pop() {
        if spoken_of.insert(t) {
            stack.extend_from_slice(ar.args(t));
        }
    }
    let mut guessed: FxHashMap<T, usize> = FxHashMap::default();
    for i in 0..l.leaves.len().min(guesses.paired()) {
        for j in 0..i {
            let (d, e) = (ar.sub(l.leaves[i], l.leaves[j]), ar.sub(first[i], first[j]));
            let pair = [ar.le(d, e), ar.le(e, d), ar.le(l.leaves[i], l.leaves[j]), ar.le(l.leaves[j], l.leaves[i])];
            let named = [i, j].iter().filter(|k| spoken_of.contains(&l.leaves[**k])).count();
            for (c, worth) in pair.iter().zip([1, 1, 0, 0]) {
                let known = guessed.entry(*c).or_default();
                *known = (*known).max(2 * named + worth);
            }
            out.extend(pair);
        }
    }
    let start: Vec<(T, T)> = first.iter().copied().zip(l.leaves.iter().copied()).filter(|x| ar.as_int(x.0).is_none()).collect();
    let mut at = l.before;
    for _ in 0..ENTRY_FACTS {
        if at == ROOT || start.is_empty() {
            break;
        }
        if let NodeKind::Fact(f) = tree.nodes[at as usize].kind {
            let g = ar.replace(f, &start);
            if g != f {
                atoms(ar, g, &mut found);
            }
        }
        at = tree.nodes[at as usize].prev;
    }
    l.hints.iter().for_each(|h| atoms(ar, *h, &mut found));
    let mut seen = FxHashSet::default();
    for a in found {
        for c in weaker(ar, a) {
            if seen.insert(c) {
                out.push(c);
            }
        }
    }
    out.retain(|c| {
        let (mut inside, mut ok) = (false, true);
        syms(ar, *c, &mut |s| {
            inside |= allowed.contains(&s);
            ok &= s < l.first || allowed.contains(&s);
        });
        inside && ok && *c != Arena::TRUE && *c != Arena::FALSE
    });
    let mut unique = FxHashSet::default();
    out.retain(|c| unique.insert(*c));
    let most = guesses.most().max(l.whole.len());
    let mut over = out.len().saturating_sub(most);
    guessed.retain(|c, _| !seen.contains(c) && !wanted.contains(c));
    out.reverse();
    for worth in 0..=5 {
        out.retain(|c| {
            let goes = over > 0 && guessed.get(c).is_some_and(|n| *n == worth);
            over -= goes as usize;
            !goes
        });
    }
    out.reverse();
    out.truncate(most);
    (out, wanted)
}
fn weaker(ar: &mut Arena, a: T) -> Vec<T> {
    let zero = ar.int(0);
    let mut out = vec![];
    if ar.op(a) == Op::Eq {
        let (x, y) = (ar.arg(a, 0), ar.arg(a, 1));
        out.push(ar.le(x, y));
        out.push(ar.le(y, x));
        return out;
    }
    let l = ar.arg(a, 0);
    out.push(a);
    let less = ar.add_k(l, -1);
    out.push(ar.le(less, zero));
    let n = ar.not(a);
    if ar.op(n) == Op::Le || ar.op(n) == Op::Not {
        let flip = ar.neg(l);
        out.push(ar.le(flip, zero));
        let next = ar.add_k(flip, 1);
        out.push(ar.le(next, zero));
    }
    out
}
fn syms(ar: &Arena, t: T, f: &mut dyn FnMut(T)) {
    let (mut stack, mut seen) = (vec![t], FxHashSet::default());
    while let Some(t) = stack.pop() {
        if seen.insert(t) {
            if ar.op(t) == Op::Sym {
                f(t);
            }
            stack.extend_from_slice(ar.args(t));
        }
    }
}
