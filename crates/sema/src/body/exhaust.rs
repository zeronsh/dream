use crate::types::{int_max, int_min};
use dream_base::{BitSet, FxHashSet, Symbol, sym};
use dream_thir::*;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Ctor {
    Variant(u32),
    Whole,
    Bool(bool),
    Range(i128, i128),
    Str(Symbol),
    Float(u64),
    Len(u32),
    AtLeast(u32),
    Error(Ty),
    Unique(u32),
    Missing,
}
#[derive(Clone, Debug)]
enum Shape {
    Wild,
    Ctor(Ctor, Vec<Shape>),
    Seq { before: Vec<Shape>, rest: bool, after: Vec<Shape> },
    Or(Vec<Shape>),
}
static WILD: Shape = Shape::Wild;

pub struct Coverer<'a> {
    pub p: &'a Program,
    pub b: &'a Body,
    steps: u32,
}
const BUDGET: u32 = 200_000;

pub enum Gap {
    None,
    Witness(String),
    TooComplex,
}

impl<'a> Coverer<'a> {
    pub fn new(p: &'a Program, b: &'a Body) -> Self {
        Coverer { p, b, steps: 0 }
    }

    pub fn irrefutable(&self, p: PatId) -> bool {
        if p.is_none() {
            return true;
        }
        let q = self.b.pats[p];
        match q.kind {
            PatKind::Error | PatKind::Wild => true,
            PatKind::Bind { sub, .. } => self.irrefutable(sub),
            PatKind::Struct { fields } => self.b.field_pats[fields].iter().all(|f| self.irrefutable(f.1)),
            PatKind::Tuple(ps) => self.b.pat_lists[ps].iter().all(|p| self.irrefutable(*p)),
            PatKind::Seq { before, rest, has_rest, after } => {
                let n = (before.len() + after.len()) as i128;
                let fits = match unview(q.ty).kind() {
                    TyKind::Array(_, len) => len.as_const().is_none_or(|l| l == n || has_rest && l > n) && (len.as_const().is_some() || n == 0 && has_rest),
                    _ => n == 0 && has_rest,
                };
                fits && self.irrefutable(rest) && self.b.pat_lists[before].iter().chain(&self.b.pat_lists[after]).all(|p| self.irrefutable(*p))
            }
            PatKind::Variant { fields, .. } => {
                let one = unview(q.ty).as_adt().is_some_and(|(d, _)| self.p.adts[&d].variants.len() == 1);
                one && self.b.field_pats[fields].iter().all(|f| self.irrefutable(f.1))
            }
            PatKind::ErrorCase { pat, .. } => matches!(q.ty.kind(), TyKind::ErrorSet([_])) && self.irrefutable(pat),
            PatKind::Or(ps) => self.b.pat_lists[ps].iter().any(|p| self.irrefutable(*p)),
            PatKind::Lit(_) | PatKind::Range { .. } | PatKind::IterSeq { .. } => false,
        }
    }

    fn quick(&self, arms: &[Arm], ty: Ty) -> Option<bool> {
        let (d, _) = ty.as_adt()?;
        let a = self.p.adts.get(&d)?;
        if !a.is_enum {
            return None;
        }
        let mut seen = BitSet::new(a.variants.len());
        for arm in arms {
            let PatKind::Variant { variant, fields } = self.b.pats[arm.pat].kind else { return None };
            if arm.guard.is_some() || !seen.insert(variant as usize) || !self.b.field_pats[fields].iter().all(|f| self.irrefutable(f.1)) {
                return None;
            }
        }
        (arms.len() == a.variants.len()).then_some(true)
    }

    fn numbers(&self, arms: &[Arm], shapes: &[Shape], ty: Ty) -> Option<(Gap, Vec<usize>)> {
        if !matches!(ty.kind(), TyKind::Int(_) | TyKind::Char) {
            return None;
        }
        let (min, max) = bounds(ty);
        let mut covered = Covered::default();
        let mut dead = vec![];
        let mut ranges = vec![];
        for (i, (arm, shape)) in arms.iter().zip(shapes).enumerate() {
            ranges.clear();
            if !ranges_of(shape, (min, max), &mut ranges) {
                return None;
            }
            if ranges.iter().all(|r| covered.contains(*r)) {
                dead.push(i);
            }
            if arm.guard.is_none() {
                ranges.iter().for_each(|r| covered.add(*r));
            }
        }
        Some(match covered.gap(min, max) {
            Some((a, b)) => (Gap::Witness(self.describe(Ctor::Range(a, b), ty, vec![])), dead),
            None => (Gap::None, dead),
        })
    }

    pub fn arms(&mut self, arms: &[Arm], ty: Ty) -> (Gap, Vec<usize>) {
        let ty = ty.erase_views();
        if self.quick(arms, ty).is_some() {
            return (Gap::None, vec![]);
        }
        let shapes: Vec<Shape> = arms.iter().map(|a| self.shape(a.pat)).collect();
        if let Some(answer) = self.numbers(arms, &shapes, ty) {
            return answer;
        }
        let mut rows: Vec<Vec<&Shape>> = vec![];
        let mut dead = vec![];
        for (i, a) in arms.iter().enumerate() {
            let row = vec![&shapes[i]];
            if self.useful(&rows, &row, &[ty]).is_none() && self.steps < BUDGET {
                dead.push(i);
            }
            if a.guard.is_none() {
                rows.push(row);
            }
        }
        let gap = self.useful(&rows, &[&WILD], &[ty]);
        if self.steps >= BUDGET {
            return (Gap::TooComplex, vec![]);
        }
        match gap {
            Some(w) => (Gap::Witness(w[0].clone()), dead),
            None => (Gap::None, dead),
        }
    }
    pub fn refutation(&mut self, p: PatId) -> Option<String> {
        if self.irrefutable(p) {
            return None;
        }
        let s = self.shape(p);
        let r = self.useful(&[vec![&s]], &[&WILD], &[self.b.pats[p].ty.erase_views()]);
        r.map(|w| w[0].clone())
    }

    fn int(&self, e: ExprId, none: i128) -> Option<i128> {
        if e.is_none() {
            return Some(none);
        }
        match self.b.exprs[e].kind {
            ExprKind::Int(n) => Some(n),
            ExprKind::Char(c) => Some(c as i128),
            _ => None,
        }
    }
    fn shape(&self, p: PatId) -> Shape {
        if p.is_none() {
            return Shape::Wild;
        }
        let q = self.b.pats[p];
        let all = |ps: &[PatId]| ps.iter().map(|p| self.shape(*p)).collect::<Vec<_>>();
        let unique = Shape::Ctor(Ctor::Unique(p.0), vec![]);
        match q.kind {
            PatKind::Error | PatKind::Wild => Shape::Wild,
            PatKind::Bind { sub, .. } => self.shape(sub),
            PatKind::Lit(e) => match self.b.exprs[e].kind {
                ExprKind::Int(n) => Shape::Ctor(Ctor::Range(n, n), vec![]),
                ExprKind::Char(c) => Shape::Ctor(Ctor::Range(c as i128, c as i128), vec![]),
                ExprKind::Bool(b) => Shape::Ctor(Ctor::Bool(b), vec![]),
                ExprKind::Str(s) | ExprKind::Bytes(s) => Shape::Ctor(Ctor::Str(s), vec![]),
                ExprKind::Float(b) => Shape::Ctor(Ctor::Float(b), vec![]),
                _ => unique,
            },
            PatKind::Range { lo, hi, inclusive } => {
                let (min, max) = bounds(q.ty);
                match (self.int(lo, min), self.int(hi, max)) {
                    (Some(a), Some(b)) if !q.ty.is_float() => {
                        let b = if hi.is_some() && !inclusive { b - 1 } else { b };
                        if a > b { unique } else { Shape::Ctor(Ctor::Range(a, b), vec![]) }
                    }
                    _ => unique,
                }
            }
            PatKind::Variant { variant, fields } => {
                let n = unview(q.ty).as_adt().map_or(0, |(d, _)| self.p.adts[&d].variants[variant as usize].fields.len());
                Shape::Ctor(Ctor::Variant(variant), self.fill(n, fields))
            }
            PatKind::Struct { fields } => {
                let n = unview(q.ty).as_adt().map_or(0, |(d, _)| self.p.adts[&d].variants[0].fields.len());
                Shape::Ctor(Ctor::Whole, self.fill(n, fields))
            }
            PatKind::Tuple(ps) => Shape::Ctor(Ctor::Whole, all(&self.b.pat_lists[ps])),
            PatKind::ErrorCase { ty, pat } => Shape::Ctor(Ctor::Error(ty), vec![self.shape(pat)]),
            PatKind::Seq { before, has_rest, after, .. } => Shape::Seq { before: all(&self.b.pat_lists[before]), rest: has_rest, after: all(&self.b.pat_lists[after]) },
            PatKind::IterSeq { .. } => unique,
            PatKind::Or(ps) => Shape::Or(all(&self.b.pat_lists[ps])),
        }
    }
    fn fill(&self, n: usize, fields: dream_base::List<(u32, PatId)>) -> Vec<Shape> {
        let mut v = vec![Shape::Wild; n];
        for (i, p) in &self.b.field_pats[fields] {
            v[*i as usize] = self.shape(*p);
        }
        v
    }

    fn field_tys(&self, c: Ctor, ty: Ty) -> Vec<Ty> {
        match (c, ty.kind()) {
            (Ctor::Variant(_) | Ctor::Whole, TyKind::Adt(d, args)) => {
                let i = if let Ctor::Variant(i) = c { i as usize } else { 0 };
                self.p.adts[&d].variants[i].fields.iter().map(|f| crate::resolve::normalize(self.p, f.ty.subst(args)).erase_views()).collect()
            }
            (Ctor::Whole, TyKind::Tuple(ts)) => ts.to_vec(),
            (Ctor::Error(t), _) => vec![t],
            (Ctor::Len(n) | Ctor::AtLeast(n), _) => vec![element(ty); n as usize],
            _ => vec![],
        }
    }

    fn specialize<'s>(&self, c: Ctor, arity: usize, row: &[&'s Shape], out: &mut Vec<Vec<&'s Shape>>) {
        let rest = &row[1..];
        let mut push = |fields: Vec<&'s Shape>| {
            let mut v = fields;
            v.extend_from_slice(rest);
            out.push(v);
        };
        match row[0] {
            Shape::Wild => push(vec![&WILD; arity]),
            Shape::Or(ps) => {
                for p in ps {
                    let mut r = vec![p];
                    r.extend_from_slice(rest);
                    self.specialize(c, arity, &r, out);
                }
            }
            Shape::Ctor(d, fs) => {
                let covers = match (*d, c) {
                    (Ctor::Range(a, b), Ctor::Range(x, y)) => a <= x && y <= b,
                    (a, b) => a == b,
                };
                if covers {
                    push(fs.iter().collect());
                }
            }
            Shape::Seq { before, rest: open, after } => {
                let n = match c {
                    Ctor::Len(n) | Ctor::AtLeast(n) => n as usize,
                    _ => return,
                };
                let have = before.len() + after.len();
                if have > n || !open && (have != n || matches!(c, Ctor::AtLeast(_))) {
                    return;
                }
                let mut v: Vec<&Shape> = before.iter().collect();
                v.resize(n - after.len(), &WILD);
                v.extend(after.iter());
                push(v);
            }
        }
    }

    fn heads(&self, rows: &[Vec<&Shape>], q: &Shape, out: &mut Vec<Ctor>, longest: &mut u32) {
        fn add(s: &Shape, seen: &mut FxHashSet<Ctor>, out: &mut Vec<Ctor>, longest: &mut u32) {
            match s {
                Shape::Wild => {}
                Shape::Ctor(c, _) => {
                    if seen.insert(*c) {
                        out.push(*c)
                    }
                }
                Shape::Seq { before, rest, after } => *longest = (*longest).max((before.len() + after.len() + !*rest as usize) as u32),
                Shape::Or(ps) => ps.iter().for_each(|p| add(p, seen, out, longest)),
            }
        }
        let mut seen = FxHashSet::default();
        rows.iter().for_each(|r| add(r[0], &mut seen, out, longest));
        add(q, &mut seen, out, longest);
    }

    fn split(&self, ty: Ty, heads: &[Ctor], longest: u32) -> (Vec<Ctor>, bool) {
        match ty.kind() {
            TyKind::Never => (vec![], true),
            TyKind::Bool => (vec![Ctor::Bool(true), Ctor::Bool(false)], true),
            TyKind::Tuple(_) => (vec![Ctor::Whole], true),
            TyKind::Adt(d, _) if self.is_sequence(ty) => {
                let _ = d;
                (lengths(longest), true)
            }
            TyKind::Adt(d, args) => {
                let a = &self.p.adts[&d];
                if !a.is_enum {
                    return if heads.iter().any(|h| matches!(h, Ctor::Str(_))) { (vec![], false) } else { (vec![Ctor::Whole], true) };
                }
                let live = |v: &Variant| !v.fields.iter().any(|f| f.ty.subst(args) == Ty::NEVER);
                (a.variants.iter().enumerate().filter(|(_, v)| live(v)).map(|(i, _)| Ctor::Variant(i as u32)).collect(), true)
            }
            TyKind::ErrorSet(ts) => (ts.iter().map(|t| Ctor::Error(*t)).collect(), true),
            TyKind::Slice(_) => (lengths(longest), true),
            TyKind::Array(_, n) => match n.as_const() {
                Some(n) if n <= 4096 => (vec![Ctor::Len(n as u32)], true),
                _ => (lengths(longest), true),
            },
            TyKind::Int(_) | TyKind::Char => {
                let (min, max) = bounds(ty);
                let mut cuts = vec![min, max + 1];
                for h in heads {
                    if let Ctor::Range(a, b) = h {
                        cuts.push((*a).clamp(min, max + 1));
                        cuts.push((*b + 1).clamp(min, max + 1));
                    }
                }
                cuts.sort();
                cuts.dedup();
                (cuts.windows(2).map(|w| Ctor::Range(w[0], w[1] - 1)).collect(), true)
            }
            _ => (vec![], false),
        }
    }
    fn is_sequence(&self, ty: Ty) -> bool {
        ty.as_adt().is_some_and(|(d, _)| self.p.lang.items.get(&sym::VEC) == Some(&d))
    }

    fn useful(&mut self, rows: &[Vec<&Shape>], q: &[&Shape], tys: &[Ty]) -> Option<Vec<String>> {
        self.steps += 1;
        if self.steps >= BUDGET {
            return None;
        }
        if q.is_empty() {
            return rows.is_empty().then(Vec::new);
        }
        let ty = tys[0];
        if let Shape::Or(ps) = q[0] {
            for p in ps {
                let mut r = vec![p];
                r.extend_from_slice(&q[1..]);
                if let Some(w) = self.useful(rows, &r, tys) {
                    return Some(w);
                }
            }
            return None;
        }
        let mut heads = vec![];
        let mut longest = 0;
        self.heads(rows, q[0], &mut heads, &mut longest);
        let only_wild = heads.is_empty() && longest == 0;
        let (mut all, closed) = if only_wild && !matches!(ty.kind(), TyKind::Never) { (vec![Ctor::Missing], true) } else { self.split(ty, &heads, longest) };
        if !closed || heads.iter().any(|h| matches!(h, Ctor::Unique(_))) {
            all.extend(heads.iter().filter(|h| !all.contains(h)).copied().collect::<Vec<_>>());
            all.push(Ctor::Missing);
        }
        for c in all {
            let mut arity_tys = self.field_tys(c, ty);
            let arity = arity_tys.len();
            let mut qs = vec![];
            self.specialize(c, arity, q, &mut qs);
            if qs.is_empty() {
                continue;
            }
            let mut sub = vec![];
            for r in rows {
                self.specialize(c, arity, r, &mut sub);
            }
            arity_tys.extend_from_slice(&tys[1..]);
            for r in qs {
                if let Some(mut w) = self.useful(&sub, &r, &arity_tys) {
                    let tail = w.split_off(arity);
                    let mut out = vec![self.describe(c, ty, w)];
                    out.extend(tail);
                    return Some(out);
                }
            }
        }
        None
    }

    fn describe(&self, c: Ctor, ty: Ty, fields: Vec<String>) -> String {
        match (c, ty.kind()) {
            (Ctor::Variant(_) | Ctor::Whole, TyKind::Adt(d, _)) => {
                let i = if let Ctor::Variant(i) = c { i as usize } else { 0 };
                let v = &self.p.adts[&d].variants[i];
                if fields.is_empty() {
                    return v.name.to_string();
                }
                if v.tuple {
                    return format!("{}({})", v.name, fields.join(", "));
                }
                let known: Vec<String> = v.fields.iter().zip(&fields).filter(|(_, w)| *w != "_").map(|(f, w)| format!("{}: {w}", f.name)).collect();
                if known.is_empty() { format!("{} {{ .. }}", v.name) } else if known.len() < fields.len() { format!("{} {{ {}, .. }}", v.name, known.join(", ")) } else { format!("{} {{ {} }}", v.name, known.join(", ")) }
            }
            (Ctor::Whole, _) => format!("({})", fields.join(", ")),
            (Ctor::Bool(b), _) => b.to_string(),
            (Ctor::Range(a, b), _) => {
                let (min, max) = bounds(ty);
                let show = |n: i128| match ty.kind() {
                    TyKind::Char => char::from_u32(n as u32).map_or(n.to_string(), |c| format!("{c:?}")),
                    _ => n.to_string(),
                };
                match (a == min, b == max) {
                    (true, true) => "_".into(),
                    _ if a == b => show(a),
                    (true, false) => format!("..={}", show(b)),
                    (false, true) => format!("{}..", show(a)),
                    _ => format!("{}..={}", show(a), show(b)),
                }
            }
            (Ctor::Str(s), _) => format!("{:?}", s.as_str()),
            (Ctor::Len(_), _) => format!("[{}]", fields.join(", ")),
            (Ctor::AtLeast(_), _) => format!("[{}..]", fields.iter().map(|f| format!("{f}, ")).collect::<String>()),
            (Ctor::Error(t), _) => match &fields[0][..] {
                "_" => self.p.ty_str(t),
                w => w.to_string(),
            },
            _ => "_".into(),
        }
    }
}
#[derive(Default)]
struct Covered {
    ends: BTreeMap<i128, i128>,
}
impl Covered {
    fn contains(&self, (a, b): (i128, i128)) -> bool {
        self.ends.range(..=a).next_back().is_some_and(|(_, end)| *end >= b)
    }
    fn add(&mut self, (mut a, mut b): (i128, i128)) {
        while let Some((&start, &end)) = self.ends.range(..=b + 1).next_back()
            && end + 1 >= a
        {
            self.ends.remove(&start);
            (a, b) = (a.min(start), b.max(end));
        }
        self.ends.insert(a, b);
    }
    fn gap(&self, min: i128, max: i128) -> Option<(i128, i128)> {
        let mut free = min;
        for (&a, &b) in &self.ends {
            if a > free {
                return Some((free, a - 1));
            }
            free = free.max(b + 1);
        }
        (free <= max).then_some((free, max))
    }
}
fn ranges_of(s: &Shape, whole: (i128, i128), out: &mut Vec<(i128, i128)>) -> bool {
    match s {
        Shape::Wild => out.push(whole),
        Shape::Ctor(Ctor::Range(a, b), _) if *a >= whole.0 && *b <= whole.1 => out.push((*a, *b)),
        Shape::Or(ps) => return ps.iter().all(|p| ranges_of(p, whole, out)),
        _ => return false,
    }
    true
}
fn lengths(longest: u32) -> Vec<Ctor> {
    (0..longest).map(Ctor::Len).chain([Ctor::AtLeast(longest)]).collect()
}
fn element(ty: Ty) -> Ty {
    match ty.kind() {
        TyKind::Slice(x) | TyKind::Array(x, _) => x,
        TyKind::Adt(_, [x]) => *x,
        _ => Ty::ERROR,
    }
}
fn bounds(ty: Ty) -> (i128, i128) {
    match ty.kind() {
        TyKind::Int(i) => (int_min(i), int_max(i)),
        TyKind::Char => (0, 0x10ffff),
        _ => (i64::MIN as i128, i64::MAX as i128),
    }
}
fn unview(t: Ty) -> Ty {
    if let TyKind::View(x) = t.kind() { x } else { t }
}
