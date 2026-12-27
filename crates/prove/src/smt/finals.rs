use super::rules::{Rule, bit_of, bit_parts, ends_of_runs, kept_of, left_of, part_at};
use super::sat::{Origin, Solver, Task};
use crate::rat::Rat;
use crate::term::{Arena, Op, Sort, T};
use dream_base::{FxHashMap, FxHashSet};
use std::hash::Hasher;

pub(super) enum Lemma {
    Rule(Rule, u8),
    Split(T, bool),
    Touch(T, u8),
    Instance(T, Vec<T>, u8),
}

const NONLINEAR_PER_ROUND: usize = 6;
const INSTANCES_PER_ROUND: usize = 48;
const ALIKE_AT_MOST: usize = 40;
const SPLITS_AT_FIRST: u32 = 8;
const MASKS_OF_A_WORD: usize = 10;

#[derive(Default)]
struct Word {
    kept: Vec<(T, u8)>,
    parts: Vec<(T, u8)>,
    is: Vec<T>,
    ends: i128,
}

fn is_builder(op: Op) -> bool {
    matches!(op, Op::Mk | Op::Upd | Op::Store | Op::Sub | Op::Cat | Op::Rep | Op::Lit | Op::Str)
}

impl Solver {
    pub(super) fn final_check(&mut self, ar: &mut Arena) -> Option<bool> {
        let stages: [fn(&mut Solver, &mut Arena) -> Option<Vec<Lemma>>; 13] =
            [|s, ar| s.integrality(ar, SPLITS_AT_FIRST), Solver::cuts_of_joined, Solver::equalities, Solver::observers, Solver::parts, Solver::sequences, Solver::factors, Solver::scaled, Solver::quantifiers, Solver::casts, Solver::nonlinear, |s, ar| s.integrality(ar, u32::MAX), Solver::masks];
        let begun: &[fn(&mut Solver, &mut Arena) -> Option<Vec<Lemma>>] = if self.before_masks.is_some() { &[Solver::masks] } else { &[] };
        for stage in begun.iter().chain(&stages) {
            let mut ls = stage(self, ar)?;
            ls.retain(|l| if let Lemma::Rule(r, _) = l { !self.done.contains(&Task::Rule(*r)) } else { true });
            if ls.is_empty() {
                continue;
            }
            self.backtrack(0);
            for l in ls {
                match l {
                    Lemma::Rule(r, g) => {
                        if self.done.insert(Task::Rule(r)) {
                            self.cur_gen = g.saturating_add(!r.descends() as u8);
                            self.add_rule(ar, r);
                        }
                    }
                    Lemma::Split(t, phase) => {
                        let fresh = !self.var_of.contains_key(&t);
                        let l = self.lit(ar, t);
                        if fresh {
                            self.phase[super::sat::var(l)] = phase ^ (l & 1 == 1);
                        }
                    }
                    Lemma::Touch(t, g) => {
                        self.cur_gen = g.saturating_add(1);
                        self.enode(ar, t);
                    }
                    Lemma::Instance(f, args, g) => {
                        self.cur_gen = g.saturating_add(1);
                        let body = ar.instantiate(f, &args);
                        let nf = ar.not(f);
                        self.add_terms(ar, &[nf, body], Origin::Instance(f, args));
                    }
                }
            }
            self.cur_gen = 0;
            return Some(true);
        }
        Some(false)
    }

    fn integrality(&mut self, ar: &mut Arena, at_most: u32) -> Option<Vec<Lemma>> {
        for v in 0..self.aterm.len() {
            let t = self.aterm[v];
            if ar.op(t) == Op::Lin {
                continue;
            }
            let x = self.sx.value(v as u32);
            if !x.is_int() && self.splits.get(&t).is_none_or(|n| *n < at_most) {
                let apart = self.whole_numbers_apart(ar)?;
                if !apart.is_empty() {
                    return Some(apart);
                }
                let tried = self.splits.entry(t).or_default();
                *tried += 1;
                if *tried > SPLITS_AT_FIRST
                    && let Some(apart) = self.split_apart(ar, v as u32)
                {
                    return Some(vec![apart]);
                }
                let k = ar.int(x.floor()?);
                return Some(vec![Lemma::Split(ar.le(t, k), true)]);
            }
        }
        Some(vec![])
    }

    fn split_apart(&mut self, ar: &mut Arena, v: u32) -> Option<Lemma> {
        let others = self.sx.whole_part(v)?;
        let mut whole = self.aterm[v as usize];
        for (u, c) in others {
            whole = ar.combine(whole, -c, self.aterm[u as usize]);
        }
        let x = self.arith_value(ar, whole)?;
        let k = ar.int(x.floor()?);
        let split = ar.le(whole, k);
        (!x.is_int() && !self.var_of.contains_key(&split)).then_some(Lemma::Split(split, true))
    }
    fn whole_numbers_apart(&mut self, ar: &mut Arena) -> Option<Vec<Lemma>> {
        let mut out = vec![];
        for v in 0..self.atoms.len() {
            let t = self.atoms[v];
            if self.val[v] < 0 && ar.op(t) == Op::Eq && ar.sort(ar.arg(t, 0)) == Sort::Int {
                let (a, b) = (ar.arg(t, 0), ar.arg(t, 1));
                let between = self.arith_value(ar, a)?.sub(self.arith_value(ar, b)?).ok()?;
                if !between.is_int() && matches!(between.floor()?, -1 | 0) && !self.done.contains(&Task::Rule(Rule::Trichotomy(a, b))) {
                    out.push(Lemma::Rule(Rule::Trichotomy(a, b), 0));
                }
            }
        }
        Some(out)
    }

    fn equalities(&mut self, ar: &mut Arena) -> Option<Vec<Lemma>> {
        let mut out = vec![];
        let n = self.eg.nodes.len();
        self.sx.work += 4 * n as u64;
        let mut vals: Vec<Option<Rat>> = vec![None; n];
        let mut rep: FxHashMap<u32, usize> = FxHashMap::default();
        for i in 0..n {
            let t = self.eg.nodes[i].t;
            if ar.sort(t) != Sort::Int {
                continue;
            }
            vals[i] = Some(self.arith_value(ar, t)?);
            let r = self.eg.root(i as u32);
            let j = *rep.entry(r).or_insert(i);
            if vals[j] != vals[i] {
                out.push(Lemma::Split(ar.eq_raw(self.eg.nodes[j].t, t), true));
            }
        }
        if !out.is_empty() {
            return Some(out);
        }
        for v in 0..self.atoms.len() {
            let t = self.atoms[v];
            if self.val[v] < 0 && ar.op(t) == Op::Eq && ar.sort(ar.arg(t, 0)) == Sort::Int {
                let (a, b) = (ar.arg(t, 0), ar.arg(t, 1));
                if self.arith_value(ar, a)? == self.arith_value(ar, b)? {
                    out.push(Lemma::Rule(Rule::Trichotomy(a, b), 0));
                }
            }
        }
        if !out.is_empty() {
            return Some(out);
        }
        let mut table: FxHashMap<u64, u32> = FxHashMap::default();
        for i in 0..n as u32 {
            let nd = &self.eg.nodes[i as usize];
            let op = ar.op(nd.t);
            if nd.opaque || matches!(op, Op::Lin | Op::Eq) {
                continue;
            }
            let args = ar.args(nd.t).len();
            if !(0..args).any(|k| ar.sort(ar.arg(nd.t, k)) == Sort::Int) {
                continue;
            }
            let mut h = dream_base::hash::FxHasher::default();
            h.write_u64(op as u64 | (ar.node(nd.t).k.0 as u64) << 8);
            h.write_u64(ar.payload(nd.t));
            for k in 0..args {
                let a = self.eg.node_arg(i, k);
                match vals[a as usize] {
                    Some(v) => h.write_u64(v.n as u64 ^ v.d as u64),
                    None => h.write_u32(self.eg.root(a)),
                }
            }
            let j = *table.entry(h.finish()).or_insert(i);
            if self.eg.root(j) == self.eg.root(i) || ar.op(self.eg.nodes[j as usize].t) != op {
                continue;
            }
            for k in 0..args.min(ar.args(self.eg.nodes[j as usize].t).len()) {
                let (a, b) = (self.eg.node_arg(i, k), self.eg.node_arg(j, k));
                if self.eg.root(a) != self.eg.root(b) && vals[a as usize].is_some() && vals[a as usize] == vals[b as usize] {
                    out.push(Lemma::Split(ar.eq_raw(self.eg.nodes[a as usize].t, self.eg.nodes[b as usize].t), self.limits.is_some_and(|l| l.alike)));
                }
            }
        }
        out.retain(|l| if let Lemma::Split(t, _) = l { !self.var_of.contains_key(t) } else { true });
        let ranks = &self.eg.by_op[Op::Rank as usize];
        let mut by_value: FxHashMap<(u64, i128), u32> = FxHashMap::default();
        for &r in ranks {
            let t = self.eg.nodes[r as usize].t;
            let j = *by_value.entry((ar.payload(t), vals[r as usize]?.n)).or_insert(r);
            if j != r && ar.payload(t) & 1 == 1 {
                let (a, b) = (self.eg.node_arg(r, 0), self.eg.node_arg(j, 0));
                if self.eg.root(a) != self.eg.root(b) {
                    out.push(Lemma::Rule(Rule::RankInjective(self.eg.nodes[j as usize].t, t), 0));
                }
            }
        }
        Some(out)
    }

    fn observers(&mut self, ar: &mut Arena) -> Option<Vec<Lemma>> {
        let mut out = vec![];
        for op in [Op::Fld, Op::Tag, Op::Len, Op::Sel, Op::Cnt] {
            for &o in &self.eg.by_op[op as usize] {
                let x = self.eg.node_arg(o, 0);
                let ot = self.eg.nodes[o as usize].t;
                for u in self.eg.members(x) {
                    let ut = self.eg.nodes[u as usize].t;
                    if u != x && is_builder(ar.op(ut)) && ar.same_kind(ut, self.eg.nodes[x as usize].t) {
                        out.push(Lemma::Rule(Rule::Observe(ot, ut), self.node_gen[o as usize]));
                    }
                }
            }
        }
        for &o in &self.eg.by_op[Op::Div as usize] {
            let t = self.eg.nodes[o as usize].t;
            let Some((w, _)) = bit_of(ar, t) else { continue };
            let Some(&n) = self.eg.of.get(&w) else { continue };
            for u in self.eg.members(n) {
                let ut = self.eg.nodes[u as usize].t;
                out.extend((0..bit_parts(ar, ut)).map(|k| Lemma::Rule(Rule::Bit(t, ut, k), self.node_gen[o as usize])));
            }
        }
        let mut seen: FxHashMap<u32, u32> = FxHashMap::default();
        for &m in &self.eg.by_op[Op::Mk as usize] {
            let j = *seen.entry(self.eg.root(m)).or_insert(m);
            if j != m {
                out.push(Lemma::Rule(Rule::MkInjective(self.eg.nodes[j as usize].t, self.eg.nodes[m as usize].t), 0));
            }
        }
        Some(out)
    }

    fn parts(&mut self, ar: &mut Arena) -> Option<Vec<Lemma>> {
        let mut wanted: Vec<(T, u32, u8)> = vec![];
        for v in 0..self.atoms.len() {
            let t = self.atoms[v];
            if self.val[v] < 0 && ar.op(t) == Op::Eq && ar.sort(ar.arg(t, 0)) == Sort::Val && !(ar.shape(ar.arg(t, 0)).is_empty() && ar.shape(ar.arg(t, 1)).is_empty()) {
                self.alike(ar, ar.arg(t, 0), ar.arg(t, 1), 0, &mut wanted);
            }
        }
        let mut same: FxHashMap<u64, Vec<T>> = FxHashMap::default();
        for &n in &self.eg.by_op[Op::App as usize] {
            let t = self.eg.nodes[n as usize].t;
            if ar.args(t).iter().any(|a| !ar.shape(*a).is_empty() || ar.op(*a) == Op::Mk) {
                same.entry(ar.payload(t)).or_default().push(t);
            }
        }
        for ts in same.values() {
            for (i, &a) in ts.iter().enumerate().take(ALIKE_AT_MOST) {
                for &b in &ts[..i] {
                    self.sx.work += 1;
                    let n = ar.args(a).len();
                    if self.eg.root(self.eg.of[&a]) == self.eg.root(self.eg.of[&b]) || n != ar.args(b).len() {
                        continue;
                    }
                    let known = wanted.len();
                    if !(0..n).all(|k| self.alike(ar, ar.arg(a, k), ar.arg(b, k), 0, &mut wanted)) {
                        wanted.truncate(known);
                    }
                }
            }
        }
        Some(wanted.into_iter().map(|(t, v, g)| Lemma::Rule(Rule::Parts(t, v), g)).collect())
    }
    fn alike(&mut self, ar: &mut Arena, a: T, b: T, depth: u32, wanted: &mut Vec<(T, u32, u8)>) -> bool {
        if a == b {
            return true;
        }
        match ar.sort(a) {
            Sort::Int => return self.poly_value(ar, a).is_some_and(|v| Some(v) == self.poly_value(ar, b)),
            Sort::Bool => return self.holds(ar, a, 0).is_some_and(|v| Some(v) == self.holds(ar, b, 0)),
            Sort::Val => {}
        }
        let (Some(&x), Some(&y)) = (self.eg.of.get(&a), self.eg.of.get(&b)) else { return false };
        if self.eg.root(x) == self.eg.root(y) {
            return true;
        }
        let shape = if ar.shape(a).is_empty() { ar.shape(b) } else { ar.shape(a) }.to_vec();
        self.sx.work += 2;
        if shape.is_empty() || depth > 4 {
            return false;
        }
        let known = wanted.len();
        let variant = self.variant(ar, x, shape.len() as u32);
        let Some(v) = variant.filter(|_| variant == self.variant(ar, y, shape.len() as u32)) else { return false };
        for (i, k) in shape[v as usize].iter().enumerate() {
            let parts = (self.known(ar, x, |ar, t| ar.fld(v, i as u32, t, *k)), self.known(ar, y, |ar, t| ar.fld(v, i as u32, t, *k)));
            if !matches!(parts, (Some(p), Some(q)) if self.alike(ar, p, q, depth + 1, wanted)) {
                wanted.truncate(known);
                return false;
            }
        }
        for (n, t) in [(x, a), (y, b)] {
            if ar.op(t) != Op::Mk {
                wanted.push((t, v, self.node_gen[n as usize]));
            }
        }
        true
    }
    fn variant(&self, ar: &mut Arena, x: u32, n: u32) -> Option<u32> {
        let tag = self.known(ar, x, |ar, t| ar.tag(t, n))?;
        let v = ar.as_int(tag).or_else(|| self.arith_value(ar, tag).and_then(|v| v.as_int()))?;
        (0..n as i128).contains(&v).then_some(v as u32)
    }
    fn known(&self, ar: &mut Arena, x: u32, part: impl Fn(&mut Arena, T) -> T) -> Option<T> {
        self.eg.members(x).find_map(|m| {
            let p = part(ar, self.eg.nodes[m as usize].t);
            (self.eg.of.contains_key(&p) || self.var_of.contains_key(&p) || ar.sort(p) != Sort::Val && !matches!(ar.op(p), Op::Fld | Op::Tag)).then_some(p)
        })
    }

    fn sequences(&mut self, ar: &mut Arena) -> Option<Vec<Lemma>> {
        let mut out = vec![];
        for i in 0..self.eg.by_op[Op::Sel as usize].len() {
            let o = self.eg.by_op[Op::Sel as usize][i];
            let g = self.node_gen[o as usize];
            if g > 3 {
                continue;
            }
            let root = self.eg.root(self.eg.node_arg(o, 0));
            let j = ar.arg(self.eg.nodes[o as usize].t, 1);
            for k in 0..self.eg.nodes[root as usize].parents.len() {
                let p = self.eg.nodes[root as usize].parents[k];
                let pt = self.eg.nodes[p as usize].t;
                let first = matches!(ar.op(pt), Op::Store | Op::Sub | Op::Cat) && self.eg.root(self.eg.node_arg(p, 0)) == root;
                let second = ar.op(pt) == Op::Cat && self.eg.root(self.eg.node_arg(p, 1)) == root;
                if !(first || second) || !self.touched.insert((o, p)) {
                    continue;
                }
                if first {
                    let at = if ar.op(pt) == Op::Sub {
                        let lo = ar.arg(pt, 1);
                        ar.sub(j, lo)
                    } else {
                        j
                    };
                    out.push(Lemma::Touch(ar.sel(pt, at), g));
                }
                if second {
                    let left = ar.arg(pt, 0);
                    let n = ar.seq_len(left);
                    let at = ar.add(j, n);
                    out.push(Lemma::Touch(ar.sel(pt, at), g));
                }
            }
        }
        self.multisets(ar, &mut out);
        Some(out)
    }

    fn cuts_of_joined(&mut self, ar: &mut Arena) -> Option<Vec<Lemma>> {
        let mut out = vec![];
        for i in 0..self.eg.by_op[Op::Sub as usize].len() {
            let o = self.eg.by_op[Op::Sub as usize][i];
            let (t, g) = (self.eg.nodes[o as usize].t, self.node_gen[o as usize]);
            let cat = ar.arg(t, 0);
            if g > 4 || ar.op(cat) != Op::Cat {
                continue;
            }
            let root = self.eg.root(o);
            let whole = |p: &u32| matches!(ar.op(self.eg.nodes[*p as usize].t), Op::App | Op::Eq | Op::Perm | Op::Cnt | Op::Sorted);
            if !self.eg.nodes[root as usize].parents.iter().any(whole) {
                continue;
            }
            let first = ar.arg(cat, 0);
            let edge = ar.seq_len(first);
            let within = |s: &Self, a: T, b: T| Some(!s.arith_value(ar, b)?.less(s.arith_value(ar, a)?));
            if within(self, ar.arg(t, 2), edge) == Some(true) {
                out.push(Lemma::Rule(Rule::SubCatLeft(t), g));
            } else if within(self, edge, ar.arg(t, 1)) == Some(true) {
                out.push(Lemma::Rule(Rule::SubCatRight(t), g));
            }
        }
        Some(out)
    }

    fn multisets(&mut self, ar: &mut Arena, out: &mut Vec<Lemma>) {
        let cnts = self.eg.by_op[Op::Cnt as usize].clone();
        for (x, &c) in cnts.iter().enumerate() {
            for &d in &cnts[..x] {
                let (ct, dt) = (self.eg.nodes[c as usize].t, self.eg.nodes[d as usize].t);
                let (u, v) = (ar.arg(ct, 0), ar.arg(dt, 0));
                if ar.op(u) != Op::Sub || ar.op(v) != Op::Sub || ar.arg(u, 0) != ar.arg(v, 0) || ar.arg(ct, 1) != ar.arg(dt, 1) {
                    continue;
                }
                let g = self.node_gen[c as usize].max(self.node_gen[d as usize]);
                if g > 4 {
                    continue;
                }
                for (p, q, a, b) in [(ct, dt, u, v), (dt, ct, v, u)] {
                    if self.arith_value(ar, ar.arg(a, 2)) == self.arith_value(ar, ar.arg(b, 1)) {
                        out.push(Lemma::Rule(Rule::CntJoin(p, q), g));
                    }
                }
            }
        }
        let perms: Vec<T> = (0..self.atoms.len()).filter(|&v| self.val[v] > 0 && ar.op(self.atoms[v]) == Op::Perm).map(|v| self.atoms[v]).collect();
        for p in perms {
            for side in 0..2 {
                let root = self.eg.root(self.eg.of[&ar.arg(p, side)]);
                for &c in &cnts {
                    if self.eg.root(self.eg.node_arg(c, 0)) != root {
                        continue;
                    }
                    let g = self.node_gen[c as usize];
                    let ct = self.eg.nodes[c as usize].t;
                    let w = ar.arg(ct, 1);
                    out.push(Lemma::Rule(Rule::PermPos(p, w), g));
                    let wr = self.eg.root(self.eg.of[&w]);
                    let present = self.eg.members(wr).any(|m| ar.op(self.eg.nodes[m as usize].t) == Op::Sel && self.eg.root(self.eg.node_arg(m, 0)) == root);
                    if g < 5 && !present {
                        out.push(Lemma::Rule(Rule::CntIdx(ct), g));
                    }
                }
                for &o in &self.eg.by_op[Op::Sel as usize] {
                    let g = self.node_gen[o as usize];
                    let ot = self.eg.nodes[o as usize].t;
                    if g < 3 && ar.op(ar.arg(ot, 1)) != Op::Idx && self.eg.root(self.eg.node_arg(o, 0)) == root {
                        out.push(Lemma::Rule(Rule::CntSel(ar.arg(ot, 0), ar.arg(ot, 1)), g));
                    }
                }
            }
        }
    }

    fn poly_value(&self, ar: &Arena, t: T) -> Option<Rat> {
        let l = ar.lin(t);
        let mut r = Rat::whole(l.k).ok()?;
        for (a, c) in l.v {
            let v = match self.arith_value(ar, a) {
                Some(v) => v,
                None if ar.op(a) == Op::Mul => {
                    let mut p = Rat::ONE;
                    for &f in ar.args(a) {
                        p = p.mul(self.arith_value(ar, f)?).ok()?;
                    }
                    p
                }
                None => return None,
            };
            r = r.add(v.mul(Rat::whole(c).ok()?).ok()?).ok()?;
        }
        Some(r)
    }

    fn signed_forms(&mut self, ar: &mut Arena, p: T) -> Vec<T> {
        let mut out = vec![];
        let mut same: Vec<T> = self.eg.of.get(&p).map_or(vec![p], |&n| self.eg.members(n).map(|x| self.eg.nodes[x as usize].t).take(4).collect());
        if ar.op(p) == Op::Wrap {
            same.push(ar.arg(p, 0));
        }
        for t in same {
            let l = ar.lin(t);
            let [(x, by)] = l.v[..] else { continue };
            let Some(&v) = self.avar.get(&x).filter(|_| by.abs() == 1) else { continue };
            let (lo, hi) = self.sx.bounds(v);
            for (b, sign) in [(lo, 1), (hi, -1)] {
                let Some(b) = b else { continue };
                let end = l.k.saturating_add(b.v.saturating_mul(by));
                let term = if sign == by { p } else { ar.neg(p) };
                out.push(ar.add_k(term, if sign == by { end.saturating_neg() } else { end }));
            }
        }
        for v in 0..self.atoms.len() {
            let t = self.atoms[v];
            if self.val[v] == 0 || ar.op(t) != Op::Le {
                continue;
            }
            let f = ar.arg(t, 0);
            if ar.op(f) != Op::Lin || ar.args(f).len() < 2 || !ar.args(f).contains(&p) || ar.args(f).iter().any(|&a| ar.op(a) == Op::Mul) {
                continue;
            }
            out.push(if self.val[v] > 0 { ar.neg(f) } else { ar.add_k(f, -1) });
        }
        out.truncate(12);
        out
    }

    fn masks(&mut self, ar: &mut Arena) -> Option<Vec<Lemma>> {
        let mut words: Vec<(T, Word)> = vec![];
        if self.eg.by_op[Op::BitAnd as usize].is_empty() && self.eg.by_op[Op::BitOr as usize].is_empty() {
            return Some(vec![]);
        }
        for op in [Op::BitAnd, Op::BitOr, Op::Lin] {
            for &n in &self.eg.by_op[op as usize] {
                let (t, g) = (self.eg.nodes[n as usize].t, self.node_gen[n as usize]);
                let Some((x, mask, _)) = kept_of(ar, t).filter(|_| g <= 2) else { continue };
                let at = words.iter().position(|w| w.0 == x).unwrap_or_else(|| {
                    words.push((x, Word::default()));
                    words.len() - 1
                });
                let w = &mut words[at].1;
                if w.kept.len() < MASKS_OF_A_WORD {
                    w.kept.push((t, g));
                    w.ends |= ends_of_runs(mask);
                }
            }
        }
        let lefts: Vec<(T, T)> = self.eg.by_op[Op::Lin as usize].iter().map(|&n| self.eg.nodes[n as usize].t).filter_map(|u| left_of(ar, u).filter(|l| self.eg.root_of(l.1) == self.eg.root_of(u)).map(|l| (l.0, u))).collect();
        for &n in &self.eg.by_op[Op::Div as usize] {
            let (t, g) = (self.eg.nodes[n as usize].t, self.node_gen[n as usize]);
            let Some((x, at)) = part_at(ar, t).filter(|_| g <= 2) else { continue };
            let is_other = |w: &(T, Word)| w.1.kept.iter().any(|k| self.eg.root_of(k.0) == self.eg.root_of(x));
            let i = match words.iter().position(|w| w.0 == x) {
                Some(i) => i,
                None if words.iter().any(is_other) || lefts.iter().any(|l| l.0 == x) => {
                    words.push((x, Word::default()));
                    words.len() - 1
                }
                None => continue,
            };
            words[i].1.parts.push((t, g));
            words[i].1.ends |= 1 << at;
        }
        for i in 0..words.len() {
            let x = words[i].0;
            words[i].1.is = words.iter().flat_map(|w| &w.1.kept).map(|k| k.0).filter(|k| *k != x && self.eg.root_of(*k) == self.eg.root_of(x)).chain(lefts.iter().filter(|l| l.0 == x).map(|l| l.1)).take(2).collect();
        }
        words.sort_unstable_by_key(|w| std::cmp::Reverse(w.0));
        let mut out = vec![];
        for (x, w) in &words {
            let value = self.whole_value(ar, *x);
            let is = |t: T, v: Option<i128>| v.is_some() && self.whole_value(ar, t) == v;
            let fine = w.kept.iter().all(|k| kept_of(ar, k.0).is_some_and(|(_, mask, more)| is(k.0, value.map(|v| v & mask | more)))) && w.parts.iter().all(|p| part_at(ar, p.0).is_some_and(|(_, at)| is(p.0, value.map(|v| v >> at))));
            if fine {
                continue;
            }
            let g = w.kept.iter().chain(&w.parts).map(|k| k.1).max().unwrap_or(0);
            out.extend(w.kept.iter().map(|k| Lemma::Rule(Rule::Runs(k.0), k.1)));
            out.extend(w.is.iter().map(|u| Lemma::Rule(Rule::Runs(*u), g)));
            let mut low = *x;
            for at in (1..100).filter(|at| w.ends >> at & 1 == 1) {
                let end = ar.int(1 << at);
                let part = ar.div(*x, end);
                if part_at(ar, part).is_none() {
                    break;
                }
                out.extend([false, true].map(|above| Lemma::Rule(Rule::RunFits(low, part, above), g)));
                out.extend(w.is.iter().map(|u| Lemma::Rule(Rule::RunsAbove(part, *u), g)));
                low = part;
            }
            out.retain(|l| if let Lemma::Rule(r, _) = l { !self.done.contains(&Task::Rule(*r)) } else { true });
            if !out.is_empty() {
                break;
            }
        }
        if !out.is_empty() {
            self.masks_begin(ar);
        }
        Some(out)
    }
    fn whole_value(&self, ar: &Arena, t: T) -> Option<i128> {
        self.arith_value(ar, t).filter(|v| v.is_int()).and_then(|v| v.floor())
    }

    fn casts(&mut self, ar: &mut Arena) -> Option<Vec<Lemma>> {
        let mut out = vec![];
        for &m in &self.eg.by_op[Op::Mul as usize] {
            let (t, g) = (self.eg.nodes[m as usize].t, self.node_gen[m as usize]);
            if g > 2 {
                continue;
            }
            let have = self.arith_value(ar, t)?;
            for f in ar.args(t).to_vec() {
                if ar.op(f) != Op::Wrap || ar.op(ar.arg(f, 0)) != Op::Lin {
                    continue;
                }
                let whole = ar.arg(f, 0);
                let r = Rule::Factor(t, f, whole);
                if self.done.contains(&Task::Rule(r)) || self.arith_value(ar, f) != self.poly_value(ar, whole) {
                    continue;
                }
                let result = super::rules::clause(ar, r).last().copied().unwrap_or(Arena::TRUE);
                let known = ar.op(result) == Op::Eq && [0, 1].iter().all(|&k| self.poly_value(ar, ar.arg(result, k)) == Some(have));
                if !known && out.len() < NONLINEAR_PER_ROUND {
                    out.push(Lemma::Rule(r, g));
                }
            }
        }
        Some(out)
    }

    fn factors(&mut self, ar: &mut Arena) -> Option<Vec<Lemma>> {
        let mut out = vec![];
        let products: Vec<(T, u8)> = self.eg.by_op[Op::Mul as usize].iter().map(|&m| (self.eg.nodes[m as usize].t, self.node_gen[m as usize])).collect();
        for &(m, g) in &products {
            if g > 2 {
                continue;
            }
            let have = self.arith_value(ar, m)?;
            let mut parts: Vec<T> = ar.args(m).to_vec();
            parts.dedup();
            parts.extend(products.iter().map(|p| p.0).filter(|&p| p != m && ar.args(p).len() < ar.args(m).len()));
            for s in parts {
                let Some(&n) = self.eg.of.get(&s) else { continue };
                let folds = ar.op(s) == Op::Mul;
                if !folds && (!matches!(ar.op(s), Op::App | Op::Sel) || self.node_gen[n as usize] > 0) {
                    continue;
                }
                let useful = |t: T| t != s && if folds { ar.op(t) != Op::Mul } else { matches!(ar.op(t), Op::Mul | Op::Lin) };
                let others: Vec<T> = self.eg.members(n).map(|x| self.eg.nodes[x as usize].t).filter(|&t| useful(t)).take(4).collect();
                for t in others {
                    if out.len() >= NONLINEAR_PER_ROUND {
                        return Some(out);
                    }
                    let r = Rule::Factor(m, s, t);
                    if self.done.contains(&Task::Rule(r)) {
                        continue;
                    }
                    self.sx.work += 1;
                    let result = match self.factored.get(&(m, s, t)) {
                        Some(&result) => result,
                        None => {
                            self.sx.work += 15;
                            let result = super::rules::clause(ar, r).last().copied().unwrap_or(Arena::TRUE);
                            self.factored.insert((m, s, t), result);
                            result
                        }
                    };
                    if self.sx.work > self.limits.unwrap().work {
                        return None;
                    }
                    if result == Arena::TRUE {
                        continue;
                    }
                    let known = ar.op(result) == Op::Eq && self.poly_value(ar, ar.arg(result, 0)).is_some_and(|x| x == have) && self.poly_value(ar, ar.arg(result, 1)).is_some_and(|x| x == have);
                    if !known {
                        out.push(Lemma::Rule(r, g));
                    }
                }
            }
        }
        Some(out)
    }

    fn scaled(&mut self, ar: &mut Arena) -> Option<Vec<Lemma>> {
        let mut out = vec![];
        let products: Vec<(T, u8)> = self.eg.by_op[Op::Mul as usize].iter().map(|&m| (self.eg.nodes[m as usize].t, self.node_gen[m as usize])).filter(|p| p.1 <= 2).collect();
        if products.len() < 2 {
            return Some(out);
        }
        for v in 0..self.atoms.len() {
            let e = self.atoms[v];
            if self.val[v] <= 0 || ar.op(e) != Op::Eq || ar.sort(ar.arg(e, 0)) != Sort::Int {
                continue;
            }
            let (x, y) = (ar.arg(e, 0), ar.arg(e, 1));
            let parts: Vec<T> = ar.lin(x).v.iter().chain(&ar.lin(y).v).map(|p| p.0).collect();
            let mut tried: Vec<T> = vec![];
            for &(m, g) in &products {
                self.sx.work += 1;
                for k in 0..ar.args(m).len() {
                    if !parts.contains(&ar.arg(m, k)) {
                        continue;
                    }
                    let rest: Vec<T> = (0..ar.args(m).len()).filter(|&i| i != k).map(|i| ar.arg(m, i)).collect();
                    let q = rest[1..].iter().fold(rest[0], |a, b| ar.mul(a, *b));
                    if tried.contains(&q) || self.done.contains(&Task::Rule(Rule::Scaled(e, q))) {
                        continue;
                    }
                    tried.push(q);
                    self.sx.work += 8 * parts.len() as u64;
                    let (left, right) = (ar.mul(x, q), ar.mul(y, q));
                    let there = [left, right].iter().all(|&t| ar.lin(t).v.iter().all(|p| ar.op(p.0) != Op::Mul || self.eg.of.contains_key(&p.0)));
                    if !there || self.poly_value(ar, left).is_some_and(|a| Some(a) == self.poly_value(ar, right)) {
                        continue;
                    }
                    out.push(Lemma::Rule(Rule::Scaled(e, q), g));
                    if out.len() >= NONLINEAR_PER_ROUND {
                        return Some(out);
                    }
                }
            }
        }
        Some(out)
    }

    fn nonlinear(&mut self, ar: &mut Arena) -> Option<Vec<Lemma>> {
        let (mut out, mut near, mut unsure) = (vec![], vec![], false);
        for i in 0..self.eg.by_op[Op::Mul as usize].len() {
            let m = self.eg.by_op[Op::Mul as usize][i];
            let g = self.node_gen[m as usize];
            let t = self.eg.nodes[m as usize].t;
            let fs = ar.args(t).to_vec();
            let have = self.arith_value(ar, t)?;
            let mut want = Some(Rat::ONE);
            for &f in &fs {
                let v = self.arith_value(ar, f)?;
                want = want.and_then(|w| w.mul(v).ok());
            }
            let Some(want) = want else {
                unsure = true;
                continue;
            };
            if have == want || g > 4 {
                continue;
            }
            for k in 0..fs.len() {
                if k > 0 && fs[k] == fs[k - 1] {
                    continue;
                }
                let p = fs[k];
                let mut rest = fs.clone();
                rest.remove(k);
                let q = rest[1..].iter().fold(rest[0], |a, b| ar.mul(a, *b));
                if self.arith_value(ar, p)?.is_zero() && !have.is_zero() {
                    out.push(Lemma::Rule(Rule::MulZero(p, q), g));
                }
                let (ps, qs) = (self.signed_forms(ar, p), self.signed_forms(ar, q));
                for &a in &ps {
                    for &b in &qs {
                        let e = ar.mul(a, b);
                        if self.poly_value(ar, e).is_some_and(|v| v.n < 0) && !self.done.contains(&Task::Rule(Rule::MulPos(a, b))) {
                            let l = Lemma::Rule(Rule::MulPos(a, b), g);
                            let news = [a, b].iter().any(|x| ar.lin(*x).k.abs() >= 1 << 62) || ar.lin(e).v.iter().any(|x| ar.op(x.0) == Op::Mul && !self.eg.of.contains_key(&x.0));
                            let kind = if news { &mut out } else { &mut near };
                            if kind.len() < NONLINEAR_PER_ROUND {
                                kind.push(l);
                            }
                        }
                    }
                }
                if fs.len() == 2 {
                    break;
                }
            }
            if out.is_empty() && fs.len() == 2 {
                let (Some(x), Some(y)) = (self.arith_value(ar, fs[0])?.as_int(), self.arith_value(ar, fs[1])?.as_int()) else {
                    unsure = true;
                    continue;
                };
                let (p, q) = (ar.add_k(fs[0], -x), ar.add_k(fs[1], -y));
                let (np, nq) = (ar.neg(p), ar.neg(q));
                let pairs = if want.less(have) { [(p, nq), (np, q)] } else { [(p, q), (np, nq)] };
                out.extend(pairs.map(|(a, b)| Lemma::Rule(Rule::MulPos(a, b), g)));
            }
        }
        let out = if near.is_empty() { out } else { near };
        (!unsure || !out.is_empty()).then_some(out)
    }

    fn quantifiers(&mut self, ar: &mut Arena) -> Option<Vec<Lemma>> {
        let mut out = vec![];
        let place = |s: &Solver, args: &[T]| args.iter().map(|a| s.eg.root_of(*a).ok_or(*a)).collect::<Vec<_>>();
        let mut alike: FxHashSet<(T, Vec<Result<u32, T>>)> = self.instances.iter().map(|(f, args)| (*f, place(self, args))).collect();
        for i in 0..self.foralls.len() {
            let f = self.foralls[i].0;
            if self.val[self.var_of[&f] as usize] <= 0 {
                continue;
            }
            let (found, tried, is_whole) = self.matches(ar, f, self.limits.unwrap().work.saturating_sub(self.sx.work));
            self.sx.work += tried;
            if !is_whole {
                return None;
            }
            for (args, g) in found {
                if out.len() >= INSTANCES_PER_ROUND {
                    break;
                }
                if self.instances.contains(&(f, args.clone())) {
                    continue;
                }
                let body = ar.instantiate(f, &args);
                if self.holds(ar, body, 0) == Some(true) {
                    continue;
                }
                if !alike.insert((f, place(self, &args))) {
                    continue;
                }
                self.instances.insert((f, args.clone()));
                out.push(Lemma::Instance(f, args, g));
            }
        }
        if self.instances.len() > self.limits.unwrap().instances as usize {
            return None;
        }
        Some(out)
    }

    fn holds(&self, ar: &Arena, t: T, depth: u32) -> Option<bool> {
        if let Some(&v) = self.var_of.get(&t)
            && self.val[v as usize] != 0
        {
            return Some(self.val[v as usize] > 0);
        }
        if depth > 12 {
            return None;
        }
        let sub = |x: T| self.holds(ar, x, depth + 1);
        match ar.op(t) {
            Op::True => Some(true),
            Op::False => Some(false),
            Op::Not => sub(ar.arg(t, 0)).map(|b| !b),
            Op::And | Op::Or => {
                let stop = ar.op(t) == Op::Or;
                let mut unknown = false;
                for &a in ar.args(t) {
                    match sub(a) {
                        Some(b) if b == stop => return Some(stop),
                        None => unknown = true,
                        _ => {}
                    }
                }
                (!unknown).then_some(!stop)
            }
            Op::Iff => Some(sub(ar.arg(t, 0))? == sub(ar.arg(t, 1))?),
            Op::Ite => {
                if sub(ar.arg(t, 0))? {
                    sub(ar.arg(t, 1))
                } else {
                    sub(ar.arg(t, 2))
                }
            }
            Op::Le => self.arith_value(ar, ar.arg(t, 0)).map(|v| v.n <= 0),
            _ => None,
        }
    }
}
