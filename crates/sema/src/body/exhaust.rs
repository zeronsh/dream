use crate::types::{int_max, int_min};
use dream_base::{FxHashMap, Symbol, sym};
use dream_thir::*;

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
}
#[derive(Clone, Debug)]
enum Shape {
    Wild,
    Ctor(Ctor, Vec<Shape>),
    Seq { before: Vec<Shape>, rest: bool, after: Vec<Shape> },
    Or(Vec<Shape>),
}
static WILD: Shape = Shape::Wild;

#[derive(Clone)]
struct Row<'s> {
    arm: usize,
    guarded: bool,
    todo: Vec<&'s Shape>,
}
#[derive(Default)]
struct Group {
    ctor: Option<Ctor>,
    rows: Vec<usize>,
}

pub struct Coverer<'a> {
    pub p: &'a Program,
    pub b: &'a Body,
    work: usize,
    useful: Vec<bool>,
}
const MOST_WORK: usize = 2_000_000;
pub const MOST_NAMED: usize = 4;

pub enum Gap {
    None,
    Witness(Vec<String>),
    TooComplex,
}

impl<'a> Coverer<'a> {
    pub fn new(p: &'a Program, b: &'a Body) -> Self {
        Coverer { p, b, work: 0, useful: vec![] }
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
                let fits = match bare(q.ty).kind() {
                    TyKind::Array(_, len) => len.as_const().is_none_or(|l| l == n || has_rest && l > n) && (len.as_const().is_some() || n == 0 && has_rest),
                    _ => n == 0 && has_rest,
                };
                fits && self.irrefutable(rest) && self.b.pat_lists[before].iter().chain(&self.b.pat_lists[after]).all(|p| self.irrefutable(*p))
            }
            PatKind::Variant { fields, .. } => {
                let one = bare(q.ty).as_adt().is_some_and(|(d, _)| self.p.adts[&d].variants.len() == 1);
                one && self.b.field_pats[fields].iter().all(|f| self.irrefutable(f.1))
            }
            PatKind::ErrorCase { pat, .. } => matches!(q.ty.kind(), TyKind::ErrorSet([_])) && self.irrefutable(pat),
            PatKind::Or(ps) => self.b.pat_lists[ps].iter().any(|p| self.irrefutable(*p)),
            PatKind::Lit(_) | PatKind::Range { .. } | PatKind::IterSeq { .. } => false,
        }
    }

    fn tells_numbers_apart(&self, arms: &[Arm], ty: Ty) -> bool {
        let [first @ .., last] = arms else { return false };
        if !matches!(ty.kind(), TyKind::Int(_)) || arms.iter().any(|a| a.guard.is_some()) || !matches!(self.b.pats[last.pat].kind, PatKind::Wild | PatKind::Bind { sub: PatId::NONE, .. }) {
            return false;
        }
        let mut named = vec![];
        for a in first {
            let one = [a.pat];
            let of = if let PatKind::Or(ps) = self.b.pats[a.pat].kind { &self.b.pat_lists[ps] } else { &one[..] };
            for p in of {
                let PatKind::Lit(e) = self.b.pats[*p].kind else { return false };
                let ExprKind::Int(n) = self.b.exprs[e].kind else { return false };
                named.push(n);
            }
        }
        named.sort_unstable();
        let (min, max) = bounds(ty);
        named.windows(2).all(|w| w[0] != w[1]) && named.iter().all(|n| (min..=max).contains(n)) && (named.len() as i128) <= max - min
    }
    fn quick(&self, arms: &[Arm], ty: Ty) -> Option<bool> {
        if self.tells_numbers_apart(arms, ty) {
            return Some(true);
        }
        let (d, _) = ty.as_adt()?;
        let a = self.p.adts.get(&d)?;
        if !a.is_enum || a.variants.len() > 64 {
            return None;
        }
        let mut seen = 0u64;
        for arm in arms {
            let PatKind::Variant { variant, fields } = self.b.pats[arm.pat].kind else { return None };
            if arm.guard.is_some() || seen >> variant & 1 != 0 || !self.b.field_pats[fields].iter().all(|f| self.irrefutable(f.1)) {
                return None;
            }
            seen |= 1 << variant;
        }
        (seen.count_ones() as usize == a.variants.len()).then_some(true)
    }

    pub fn arms(&mut self, arms: &[Arm], ty: Ty) -> (Gap, Vec<usize>) {
        let ty = bare(ty);
        if self.quick(arms, ty).is_some() {
            return (Gap::None, vec![]);
        }
        let shapes: Vec<Shape> = arms.iter().map(|a| self.shape(a.pat)).collect();
        let rows = arms.iter().zip(&shapes).enumerate().map(|(arm, (a, s))| Row { arm, guarded: a.guard.is_some(), todo: vec![s] }).collect();
        self.useful = vec![false; arms.len()];
        let gap = self.uncovered(rows, &[ty]);
        if self.work >= MOST_WORK {
            let caught = arms.iter().any(|a| a.guard.is_none() && self.irrefutable(a.pat));
            return (if caught { Gap::None } else { Gap::TooComplex }, vec![]);
        }
        let dead = self.useful.iter().enumerate().filter(|(_, u)| !**u).map(|(i, _)| i).collect();
        match gap {
            Some(_) => (Gap::Witness(self.missing(arms, ty, gap)), dead),
            None => (Gap::None, dead),
        }
    }
    fn missing(&self, arms: &[Arm], ty: Ty, gap: Option<Vec<String>>) -> Vec<String> {
        let mut all: Vec<String> = gap.into_iter().flatten().collect();
        let Some((d, _)) = ty.as_adt().filter(|(d, _)| self.p.adts[d].is_enum) else { return all };
        let mut named = vec![false; self.p.adts[&d].variants.len()];
        let mut work: Vec<PatId> = arms.iter().map(|a| a.pat).collect();
        while let Some(p) = work.pop() {
            match self.b.pats[p].kind {
                PatKind::Variant { variant, .. } => named[variant as usize] = true,
                PatKind::Or(ps) => work.extend_from_slice(&self.b.pat_lists[ps]),
                PatKind::Bind { sub, .. } if sub.is_some() => work.push(sub),
                _ => return all,
            }
        }
        let live = self.live(ty);
        for c in live.into_iter().filter(|c| matches!(c, Ctor::Variant(i) if !named[*i as usize])) {
            let w = self.describe(c, ty, vec!["_".into(); self.field_tys(c, ty).len()]);
            if !all.contains(&w) {
                all.push(w);
            }
        }
        all
    }
    pub fn refutation(&mut self, p: PatId) -> Gap {
        if self.irrefutable(p) {
            return Gap::None;
        }
        let s = self.shape(p);
        self.useful = vec![false];
        let w = self.uncovered(vec![Row { arm: 0, guarded: false, todo: vec![&s] }], &[bare(self.b.pats[p].ty)]);
        match w {
            _ if self.work >= MOST_WORK => Gap::TooComplex,
            Some(w) => Gap::Witness(w),
            None => Gap::None,
        }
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
                ExprKind::Str(s) => Shape::Ctor(Ctor::Str(s), vec![]),
                ExprKind::Bytes(s) => Shape::Seq { before: s.as_str().chars().map(|c| Shape::Ctor(Ctor::Range(c as i128, c as i128), vec![])).collect(), rest: false, after: vec![] },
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
                let n = bare(q.ty).as_adt().map_or(0, |(d, _)| self.p.adts[&d].variants[variant as usize].fields.len());
                Shape::Ctor(Ctor::Variant(variant), self.fill(n, fields))
            }
            PatKind::Struct { fields } => {
                let n = bare(q.ty).as_adt().map_or(0, |(d, _)| self.p.adts[&d].variants[0].fields.len());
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
                self.p.adts[&d].variants[i].fields.iter().map(|f| bare(crate::resolve::normalize(self.p, f.ty.subst(args)))).collect()
            }
            (Ctor::Whole, TyKind::Tuple(ts)) => ts.iter().map(|t| bare(*t)).collect(),
            (Ctor::Error(t), _) => vec![t],
            (Ctor::Len(n) | Ctor::AtLeast(n), _) => vec![bare(element(ty)); n as usize],
            _ => vec![],
        }
    }

    fn live(&self, ty: Ty) -> Vec<Ctor> {
        let Some((d, args)) = ty.as_adt() else { return vec![] };
        let live = |v: &Variant| !v.fields.iter().any(|f| self.has_no_value(f.ty.subst(args)));
        self.p.adts[&d].variants.iter().enumerate().filter(|(_, v)| live(v)).map(|(i, _)| Ctor::Variant(i as u32)).collect()
    }
    fn told_apart(&self, rows: &[Row], ty: Ty) -> Option<Vec<Ctor>> {
        let (d, args) = ty.as_adt().filter(|(d, _)| self.p.adts[d].is_enum)?;
        let variants = &self.p.adts[&d].variants;
        let live = |i: u32| !variants[i as usize].fields.iter().any(|f| self.has_no_value(f.ty.subst(args)));
        let mut named: Vec<u32> = rows.iter().filter_map(|r| if let Some(Shape::Ctor(Ctor::Variant(i), _)) = r.todo.last() { Some(*i) } else { None }).collect();
        named.sort_unstable();
        named.dedup();
        let other = (0..variants.len() as u32).find(|i| named.binary_search(i).is_err() && live(*i));
        named.retain(|i| live(*i));
        named.extend(other);
        named.sort_unstable();
        Some(named.into_iter().map(Ctor::Variant).collect())
    }
    fn closed(&self, ty: Ty, longest: u32) -> Option<Vec<Ctor>> {
        Some(match ty.kind() {
            TyKind::Never => vec![],
            TyKind::Bool => vec![Ctor::Bool(true), Ctor::Bool(false)],
            TyKind::Tuple(_) => vec![Ctor::Whole],
            TyKind::Adt(..) if self.is_sequence(ty) => lengths(longest),
            TyKind::Adt(d, _) if self.p.adts[&d].is_enum => self.live(ty),
            TyKind::Adt(..) => vec![Ctor::Whole],
            TyKind::ErrorSet(ts) => ts.iter().map(|t| Ctor::Error(*t)).collect(),
            TyKind::Slice(_) => lengths(longest),
            TyKind::Array(_, n) => match n.as_const() {
                Some(n) if n <= 4096 => vec![Ctor::Len(n as u32)],
                _ => lengths(longest),
            },
            _ => return None,
        })
    }
    fn has_no_value(&self, ty: Ty) -> bool {
        ty == Ty::NEVER || ty.as_adt().is_some_and(|(d, _)| self.p.adts.get(&d).is_some_and(|a| a.is_enum && a.variants.is_empty()))
    }
    fn is_sequence(&self, ty: Ty) -> bool {
        ty.as_adt().is_some_and(|(d, _)| self.p.lang.items.get(&sym::VEC) == Some(&d))
    }

    fn groups(&mut self, rows: &[Row], ty: Ty) -> Vec<Group> {
        let (mut before_most, mut after_most, mut fixed) = (0, 0, 0);
        let (mut literals, mut numbers) = (false, matches!(ty.kind(), TyKind::Int(_) | TyKind::Char));
        for r in rows {
            match r.todo.last().unwrap() {
                Shape::Seq { before, rest: true, after } => {
                    before_most = before_most.max(before.len() as u32);
                    after_most = after_most.max(after.len() as u32);
                }
                Shape::Seq { before, after, .. } => fixed = fixed.max((before.len() + after.len() + 1) as u32),
                Shape::Ctor(Ctor::Str(_) | Ctor::Float(_), _) => literals = true,
                Shape::Ctor(Ctor::Range(..), _) => numbers = true,
                _ => {}
            }
        }
        let longest = fixed.max(before_most + after_most);
        let mut groups: Vec<Group> = vec![];
        let mut index: FxHashMap<Ctor, usize> = FxHashMap::default();
        let mut starts = vec![];
        let mut open = true;
        if numbers {
            let (min, max) = bounds(ty);
            starts = vec![min, max + 1];
            for r in rows {
                if let Shape::Ctor(Ctor::Range(a, b), _) = r.todo.last().unwrap() {
                    starts.push((*a).clamp(min, max + 1));
                    starts.push((*b + 1).clamp(min, max + 1));
                }
            }
            starts.sort();
            starts.dedup();
            groups.extend(starts.windows(2).map(|w| Group { ctor: Some(Ctor::Range(w[0], w[1] - 1)), rows: vec![] }));
            open = false;
        } else if !literals && let Some(all) = self.told_apart(rows, ty).or_else(|| self.closed(ty, longest)) {
            index.extend(all.iter().enumerate().map(|(i, c)| (*c, i)));
            groups.extend(all.into_iter().map(|c| Group { ctor: Some(c), rows: vec![] }));
            open = false;
        }
        let known = groups.len();
        let mut seen = vec![false; known];
        for r in rows {
            match r.todo.last().unwrap() {
                Shape::Ctor(Ctor::Range(a, b), _) => {
                    let from = starts.partition_point(|s| s < a);
                    let to = starts.partition_point(|s| s <= b);
                    seen[from.min(known)..to.min(known)].fill(true);
                }
                Shape::Ctor(c, _) => match index.get(c) {
                    Some(i) if *i < known => seen[*i] = true,
                    Some(_) => {}
                    None if literals || matches!(c, Ctor::Unique(_)) => {
                        index.insert(*c, groups.len());
                        groups.push(Group { ctor: Some(*c), rows: vec![] });
                    }
                    None => {}
                },
                Shape::Seq { .. } => seen.fill(true),
                Shape::Wild | Shape::Or(_) => {}
            }
        }
        let first_unseen = seen.iter().position(|s| !*s);
        let mut kept: Vec<Group> = vec![];
        let mut place = vec![usize::MAX; groups.len()];
        for (i, g) in groups.into_iter().enumerate() {
            if i >= known || seen[i] || first_unseen == Some(i) {
                place[i] = kept.len();
                kept.push(g);
            }
        }
        if open {
            kept.push(Group::default());
        }
        let groups_kept = kept.len();
        let mut partly = vec![false; groups_kept];
        let mut next_open: Vec<usize> = (0..=groups_kept).collect();
        for (at, r) in rows.iter().enumerate() {
            let (top, rest) = r.todo.split_last().unwrap();
            let wild = |s: &Shape| matches!(s, Shape::Wild);
            let whole = rest.iter().all(|s| wild(s)) && if let Shape::Ctor(_, fields) = top { fields.iter().all(wild) } else { wild(top) };
            let mut cover = |mut from: usize, to: usize| loop {
                from = open_from(&mut next_open, from);
                if from >= to {
                    break;
                }
                if whole && r.guarded && !partly[from] && !matches!(kept[from].ctor, Some(Ctor::Whole | Ctor::Error(_))) {
                    self.useful[r.arm] = true;
                    break;
                }
                kept[from].rows.push(at);
                partly[from] |= !whole && !r.guarded;
                if whole && !r.guarded {
                    next_open[from] = from + 1;
                }
                from += 1;
            };
            match top {
                Shape::Ctor(Ctor::Range(a, b), _) => {
                    let from = starts.partition_point(|s| s < a).min(known);
                    let to = starts.partition_point(|s| s <= b).min(known);
                    if from < to {
                        cover(place[from], place[to - 1] + 1);
                    }
                }
                Shape::Ctor(c, _) => {
                    if let Some(i) = index.get(c) {
                        cover(place[*i], place[*i] + 1);
                    }
                }
                Shape::Seq { before, rest, after } => {
                    let have = (before.len() + after.len()) as u32;
                    for (g, partly) in kept.iter_mut().zip(&mut partly) {
                        if matches!(g.ctor, Some(Ctor::Len(n)) if n == have || *rest && n > have) || matches!(g.ctor, Some(Ctor::AtLeast(n)) if *rest && n >= have) {
                            g.rows.push(at);
                            *partly |= !r.guarded;
                        }
                    }
                }
                Shape::Wild | Shape::Or(_) => cover(0, groups_kept),
            }
        }
        kept
    }

    fn uncovered(&mut self, mut rows: Vec<Row>, tys: &[Ty]) -> Option<Vec<String>> {
        self.work += 1 + rows.len() * (tys.len() + 1);
        if self.work >= MOST_WORK || tys.contains(&Ty::NEVER) {
            return None;
        }
        let mut guarded = 0;
        let column = loop {
            let Some(r) = rows.get(guarded) else { return Some(vec!["_".into(); tys.len()]) };
            if let Some(column) = r.todo.iter().rposition(|s| !matches!(s, Shape::Wild)) {
                break column;
            }
            self.useful[r.arm] = true;
            if !r.guarded {
                return None;
            }
            guarded += 1;
        };
        rows.drain(..guarded);
        rows.iter_mut().for_each(|r| {
            let s = r.todo.remove(column);
            r.todo.push(s);
        });
        let ty = tys[column];
        let mut below = tys.to_vec();
        below.remove(column);
        let rows = if rows.iter().any(|r| matches!(r.todo.last(), Some(Shape::Or(_)))) { alternatives(rows) } else { rows };
        let mut found = None;
        for g in self.groups(&rows, ty) {
            let fields = g.ctor.map_or(vec![], |c| self.field_tys(c, ty));
            let arity = fields.len();
            let mut next = below.clone();
            next.extend(fields.iter().rev());
            let narrowed = g.rows.iter().map(|i| &rows[*i]).filter(|r| !r.guarded || !self.useful[r.arm]).map(|r| {
                let (first, rest) = r.todo.split_last().unwrap();
                let mut todo = Vec::with_capacity(rest.len() + arity);
                todo.extend_from_slice(rest);
                match first {
                    Shape::Ctor(_, fs) => todo.extend(fs.iter().rev()),
                    Shape::Seq { before, after, .. } => {
                        todo.extend(after.iter().rev());
                        todo.resize(rest.len() + arity - before.len(), &WILD);
                        todo.extend(before.iter().rev());
                    }
                    Shape::Wild | Shape::Or(_) => todo.resize(rest.len() + arity, &WILD),
                }
                Row { todo, ..*r }
            });
            let narrowed = narrowed.collect();
            let gap = self.uncovered(narrowed, &next);
            if found.is_none()
                && let Some(mut w) = gap
            {
                let mut fields = w.split_off(below.len());
                fields.reverse();
                w.insert(column, g.ctor.map_or("_".into(), |c| self.describe(c, ty, fields)));
                found = Some(w);
            }
        }
        found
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
fn open_from(next: &mut [usize], from: usize) -> usize {
    let mut end = from;
    while next[end] != end {
        end = next[end];
    }
    let mut at = from;
    while at != end {
        at = std::mem::replace(&mut next[at], end);
    }
    end
}
fn alternatives(rows: Vec<Row>) -> Vec<Row> {
    let mut out = Vec::with_capacity(rows.len());
    for mut r in rows {
        let first = r.todo.pop().unwrap();
        spread(first, &r, &mut out);
    }
    out
}
fn spread<'s>(s: &'s Shape, r: &Row<'s>, out: &mut Vec<Row<'s>>) {
    if let Shape::Or(ps) = s {
        return ps.iter().for_each(|p| spread(p, r, out));
    }
    let mut r = r.clone();
    r.todo.push(s);
    out.push(r);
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
fn bare(t: Ty) -> Ty {
    match t.erase_views().kind() {
        TyKind::MutRef(x) => bare(x),
        _ => t.erase_views(),
    }
}
