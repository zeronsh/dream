use crate::ops::{Key, Ops, Proj};
use crate::shared::Shared;
use crate::term::{Arena, Op, T, int_bounds};
use dream_base::{FxHashMap, StableHasher, Symbol, sym};
use dream_lower::KnownValue as Known;
use dream_thir::reads::separately;
use dream_thir::*;
use std::sync::Arc;

const MOST_WRITTEN_OUT: usize = 64;
const MOST_IN_A_ROW: usize = 32;
const MOST_VARIANTS: usize = 16;
const MOST_STEPS: usize = 12;
const WIDEST: i128 = 1 << 62;

#[derive(Clone, Debug, PartialEq)]
enum Bounds {
    Int(i128, i128),
    Bool(bool),
    Text(usize, usize, Option<Symbol>),
    Fields(Box<[Bounds]>),
    Variants(Box<[(u32, Box<[Bounds]>)]>),
    Elements(Box<Bounds>),
    List(usize, usize, Box<Bounds>),
    Anything,
}

pub struct Table {
    value: Known,
    bounds: Bounds,
}

pub fn is_written_out(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) | ExprKind::Bytes(_) | ExprKind::Binary(..) | ExprKind::Unary(..) | ExprKind::Cast(_) | ExprKind::Const(..) | ExprKind::Block { .. } | ExprKind::If { .. } | ExprKind::Comptime(_) | ExprKind::Coerce(..) | ExprKind::Array(_) | ExprKind::VecLit(_) | ExprKind::Repeat(..) | ExprKind::Adt { base: ExprId::NONE, .. })
}

fn fields_of(all: &[&Known], variant: u32) -> Box<[Bounds]> {
    let rows: Vec<&[Known]> = all.iter().filter_map(|k| if let Known::Fields(v, f) = k { (*v == variant).then_some(&f[..]) } else { None }).collect();
    (0..rows.first().map_or(0, |r| r.len())).map(|i| bounds(&rows.iter().map(|r| &r[i]).collect::<Vec<_>>())).collect()
}

fn bounds(all: &[&Known]) -> Bounds {
    let within = |n: &mut dyn Iterator<Item = i128>| n.fold((i128::MAX, i128::MIN), |(l, h), v| (l.min(v), h.max(v)));
    let Some(first) = all.first() else { return Bounds::Anything };
    if all.iter().any(|k| std::mem::discriminant(*k) != std::mem::discriminant(*first)) {
        return Bounds::Anything;
    }
    let lens = |of: fn(&Known) -> usize| {
        let (l, h) = within(&mut all.iter().map(|k| of(k) as i128));
        (l as usize, h as usize)
    };
    let inside = || {
        let inner: Vec<&Known> = all.iter().flat_map(|k| if let Known::Elements(e) | Known::List(e) = k { &e[..] } else { &[] }).collect();
        Box::new(bounds(&inner))
    };
    match first {
        Known::Int(_) => {
            let (l, h) = within(&mut all.iter().map(|k| if let Known::Int(v) = k { *v } else { 0 }));
            Bounds::Int(l, h)
        }
        Known::Bool(b) if all.iter().all(|k| k == first) => Bounds::Bool(*b),
        Known::Text(t) => {
            let (l, h) = lens(|k| if let Known::Text(t) = k { t.len() } else { 0 });
            let same = (l == h && all.iter().all(|k| k == first)).then(|| std::str::from_utf8(t).ok().map(Symbol::intern)).flatten();
            Bounds::Text(l, h, same)
        }
        Known::Fields(..) => {
            let mut variants: Vec<u32> = all.iter().filter_map(|k| if let Known::Fields(v, _) = k { Some(*v) } else { None }).collect();
            variants.sort_unstable();
            variants.dedup();
            match variants[..] {
                [0] => Bounds::Fields(fields_of(all, 0)),
                _ => Bounds::Variants(variants.into_iter().map(|v| (v, fields_of(all, v))).collect()),
            }
        }
        Known::Elements(_) => Bounds::Elements(inside()),
        Known::List(_) => {
            let (l, h) = lens(|k| if let Known::List(t) = k { t.len() } else { 0 });
            Bounds::List(l, h, inside())
        }
        Known::Bool(_) | Known::Unknown => Bounds::Anything,
    }
}

fn size(k: &Known, left: usize) -> Option<usize> {
    match k {
        Known::Int(_) | Known::Bool(_) => left.checked_sub(1),
        Known::Text(t) => std::str::from_utf8(t).ok().and(left.checked_sub(1)),
        Known::Elements(e) | Known::List(e) if e.len() > MOST_IN_A_ROW => None,
        Known::Fields(_, e) | Known::Elements(e) | Known::List(e) => e.iter().try_fold(left.checked_sub(1)?, |left, k| size(k, left)),
        Known::Unknown => None,
    }
}

impl Table {
    pub fn note(&self, h: &mut StableHasher) {
        fn each(all: &[Known], h: &mut StableHasher) {
            h.u64(all.len() as u64);
            all.iter().for_each(|k| note(k, h));
        }
        fn note(k: &Known, h: &mut StableHasher) {
            match k {
                Known::Int(v) => _ = h.u32(0).u64(*v as u64).u64((*v >> 64) as u64),
                Known::Bool(b) => _ = h.u32(1 + *b as u32),
                Known::Text(t) => _ = h.u32(3).u64(t.len() as u64).bytes(t),
                Known::Fields(v, all) => each(all, h.u32(4).u32(*v)),
                Known::Elements(all) => each(all, h.u32(5)),
                Known::List(all) => each(all, h.u32(6)),
                Known::Unknown => _ = h.u32(7),
            }
        }
        note(&self.value, h);
    }
}

impl Shared<'_> {
    pub fn table(&self, d: DefId, ty: Ty) -> Option<Arc<Table>> {
        let (table, reads) = self.tables.get_or_init(d.0 as usize, || {
            separately(|| {
                let around = self.p.defs[d].parent;
                if self.p.traits.contains_key(&around) || self.p.impls.get(&around).is_some_and(|i| !i.generics.params.is_empty()) {
                    return None;
                }
                let value = self.values.get_or_init(|| dream_lower::Values::new(self.p)).of(self.p, d, ty)?;
                let bounds = bounds(&[&value]);
                Some(Arc::new(Table { value, bounds }))
            })
        });
        dream_thir::reads::replay(reads);
        table.clone()
    }
}

#[derive(Default)]
pub struct Tables {
    known: FxHashMap<DefId, (T, Option<Vec<T>>)>,
}
impl Tables {
    pub fn clear(&mut self) {
        self.known.clear();
    }
}

impl Ops<'_> {
    pub fn table(&mut self, d: DefId, ty: Ty) -> Option<T> {
        let t = match self.tables.known.get(&d) {
            Some(known) => known.0,
            None => {
                let table = self.sh.table(d, ty)?;
                let written = size(&table.value, MOST_WRITTEN_OUT).and_then(|_| self.written(&table.value, ty));
                let k = self.kind(ty);
                let t = written.unwrap_or_else(|| self.app(Key::Fn(d, &[]), &[], k));
                self.tables.known.insert(d, (t, None));
                t
            }
        };
        self.array_len(t, ty);
        self.is_read(t);
        Some(t)
    }

    fn table_of(&self, t: T) -> Option<(DefId, Ty, Arc<Table>)> {
        let Some(&Key::Fn(d, [])) = (self.ar.payload(t) as usize).checked_sub(crate::ops::OWN_KEYS).and_then(|i| self.keys.get(i)) else { return None };
        let ty = self.sh.p.consts.get(&d).copied().filter(|_| self.tables.known.contains_key(&d))?;
        Some((d, ty, self.sh.table(d, ty)?))
    }

    pub fn is_read(&mut self, x: T) {
        let (mut steps, mut root) = (vec![], x);
        while let Op::Fld | Op::Sel = self.ar.op(root) {
            steps.push(root);
            root = self.ar.arg(root, 0);
        }
        if self.ar.op(root) != Op::App || steps.len() > MOST_STEPS {
            return;
        }
        let Some((d, ty, table)) = self.table_of(root) else { return };
        let (mut ty, mut bounds, mut given) = (self.bare(ty), &table.bounds, vec![]);
        for step in steps.into_iter().rev() {
            let (v, at) = (self.ar.arg(step, 0), self.ar.payload(step));
            let (variant, i) = ((at >> 32) as u32, at as u32);
            match (self.ar.op(step), bounds) {
                (Op::Sel, Bounds::Elements(all) | Bounds::List(_, _, all)) => {
                    let i = self.ar.arg(step, 1);
                    if let (Some(k), Known::Elements(rows), true) = (self.ar.as_int(i), &table.value, v == root) {
                        self.is_row(step, ty, usize::try_from(k).ok().and_then(|k| rows.get(k)));
                    }
                    let (zero, n) = (self.ar.int(0), if let TyKind::Array(_, n) = ty.kind() { self.const_ty(n) } else { self.ar.seq_len(v) });
                    given.extend([self.ar.le(zero, i), self.ar.lt(i, n)]);
                    let Some(of) = self.elements_of(ty) else { return };
                    (ty, bounds) = (of, all);
                }
                (Op::Fld, Bounds::Fields(all)) => {
                    let Some(b) = all.get(i as usize) else { return };
                    (ty, bounds) = (self.field_ty(ty, 0, i), b);
                }
                (Op::Fld, Bounds::Variants(all)) => {
                    let Some(b) = all.iter().find(|a| a.0 == variant).and_then(|a| a.1.get(i as usize)) else { return };
                    let n = self.variants(ty);
                    let (tag, k) = (self.ar.tag(v, n), self.ar.int(variant as i128));
                    given.push(self.ar.eq(tag, k));
                    (ty, bounds) = (self.field_ty(ty, variant, i), b);
                }
                (Op::Fld, Bounds::List(..)) if self.is_vec(ty) && at == 0 => {}
                _ => return,
            }
            ty = self.bare(ty);
        }
        let mut facts = vec![];
        self.within(x, ty, bounds, false, &mut facts);
        let given = self.ar.and(&given);
        if self.closed(given) {
            for f in facts {
                let f = self.ar.implies(given, f);
                self.fact(f);
            }
            return;
        }
        let known = self.tables.known.get(&d).and_then(|k| k.1.clone());
        let all = known.unwrap_or_else(|| {
            self.tables.known.insert(d, (root, Some(vec![])));
            let (mut all, ty) = (vec![], self.sh.p.consts[&d]);
            self.within(root, ty, &table.bounds, true, &mut all);
            self.tables.known.insert(d, (root, Some(all.clone())));
            all
        });
        all.into_iter().for_each(|f| self.fact(f));
    }

    fn is_row(&mut self, x: T, table: Ty, row: Option<&Known>) {
        let (Some(row), Some(of)) = (row, self.elements_of(table)) else { return };
        if size(row, MOST_WRITTEN_OUT).is_some() && let Some(row) = self.written(row, of) {
            let f = self.ar.eq(x, row);
            self.fact(f);
        }
    }
    fn elements_of(&self, ty: Ty) -> Option<Ty> {
        match ty.kind() {
            TyKind::Array(of, _) | TyKind::Slice(of) => Some(of),
            TyKind::Adt(d, args) if d == self.sh.ids.vec => Some(args[0]),
            _ => None,
        }
    }

    fn written(&mut self, k: &Known, ty: Ty) -> Option<T> {
        let ty = self.bare(ty);
        Some(match k {
            Known::Int(v) => self.ar.int(*v),
            Known::Bool(b) => Arena::boolean(*b),
            Known::Text(t) => self.ar.str_lit(Symbol::intern(std::str::from_utf8(t).ok()?)),
            Known::Elements(all) | Known::List(all) => {
                let (TyKind::Array(of, _) | TyKind::Slice(of)) = ty.kind() else { return None };
                let all = all.iter().map(|k| self.written(k, of)).collect::<Option<Vec<T>>>()?;
                self.sequence(&all, ty)
            }
            Known::Fields(v, all) => {
                let fields = all.iter().zip(0..).map(|(k, i)| Some((i, self.written(k, self.field_ty(ty, *v, i))?))).collect::<Option<Vec<(u32, T)>>>()?;
                match ty.kind() {
                    TyKind::Adt(..) => self.build(ty, *v, &fields, None),
                    _ => self.ar.mk(0, 1, &fields.iter().map(|f| f.1).collect::<Vec<_>>()),
                }
            }
            Known::Unknown => return None,
        })
    }

    fn between(&mut self, v: T, lo: i128, hi: i128, out: &mut Vec<T>) {
        let (l, h) = (self.ar.int(lo), self.ar.int(hi));
        if lo == hi {
            out.push(self.ar.eq(v, l));
        } else {
            out.extend([self.ar.le(l, v), self.ar.le(v, h)]);
        }
    }
    fn within(&mut self, v: T, ty: Ty, b: &Bounds, all_of_it: bool, out: &mut Vec<T>) {
        let ty = self.bare(ty);
        match b {
            Bounds::Int(l, h) => {
                let (lo, hi) = if let TyKind::Int(i) = ty.kind() { int_bounds(i) } else { (0, 0x10ffff) };
                if (lo, hi) != (*l, *h) && h - l < WIDEST {
                    self.between(v, *l, *h, out);
                }
            }
            Bounds::Bool(b) => out.push(if *b { v } else { self.ar.not(v) }),
            Bounds::Text(l, h, same) => {
                if let Some(s) = same {
                    let s = self.ar.str_lit(*s);
                    out.push(self.ar.eq(v, s));
                } else {
                    let n = self.ar.seq_len(v);
                    self.between(n, *l as i128, *h as i128, out);
                }
            }
            Bounds::Fields(all) if all_of_it => self.fields_within(v, ty, 0, all, out),
            Bounds::Variants(all) => {
                let n = self.variants(ty);
                let tag = self.ar.tag(v, n);
                self.between(tag, all[0].0 as i128, all[all.len() - 1].0 as i128, out);
                for (variant, fields) in all.iter().filter(|_| all_of_it).take(MOST_VARIANTS) {
                    let mut inside = vec![];
                    self.fields_within(v, ty, *variant, fields, &mut inside);
                    if !inside.is_empty() {
                        let k = self.ar.int(*variant as i128);
                        let here = self.ar.eq(tag, k);
                        let all = self.ar.and(&inside);
                        out.push(self.ar.implies(here, all));
                    }
                }
            }
            Bounds::Elements(all) if all_of_it => {
                if let TyKind::Array(of, _) = ty.kind() {
                    let n = self.length(v, ty, false);
                    self.each_within(v, n, of, all, out);
                }
            }
            Bounds::List(l, h, all) => {
                let Some(of) = self.elements_of(ty) else { return };
                let s = self.seq_of(v, ty);
                let n = self.ar.seq_len(s);
                self.between(n, *l as i128, *h as i128, out);
                if all_of_it {
                    self.each_within(s, n, of, all, out);
                }
            }
            Bounds::Anything | Bounds::Fields(_) | Bounds::Elements(_) => {}
        }
    }
    fn fields_within(&mut self, v: T, ty: Ty, variant: u32, all: &[Bounds], out: &mut Vec<T>) {
        for (i, b) in (0..).zip(all) {
            if *b != Bounds::Anything {
                let (of, p) = (self.field_ty(ty, variant, i), if let TyKind::Tuple(_) = ty.kind() { None } else { Some(self.field_proj(ty, variant, i)) });
                let p = p.unwrap_or_else(|| Proj::Field { i, k: self.kind(of) });
                let x = self.get(v, p);
                self.within(x, of, b, true, out);
            }
        }
    }
    fn each_within(&mut self, s: T, n: T, of: Ty, b: &Bounds, out: &mut Vec<T>) {
        if *b == Bounds::Anything {
            return;
        }
        let i = self.ar.sym(crate::term::K::MATH, sym::EMPTY);
        self.bound.push(i);
        let (x, mut inside) = (self.ar.sel(s, i), vec![]);
        self.within(x, of, b, true, &mut inside);
        self.bound.pop();
        let zero = self.ar.int(0);
        let within = [self.ar.le(zero, i), self.ar.lt(i, n)];
        let within = self.ar.and(&within);
        for f in inside {
            let f = self.ar.implies(within, f);
            out.push(self.quantify(&[i], f));
        }
    }
}
