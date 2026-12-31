use dream_base::{FxHashMap, FxHashSet, Symbol};
use dream_thir::*;
use std::mem::{Discriminant, discriminant};

const ALIKE: usize = 2;
const APART: usize = 16;
const MOST_CLOSED: usize = 64;
const JOINED: i128 = i128::MIN + 1;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Head {
    Leaf(Ty),
    Of(Discriminant<TyKind>, DefId, Option<Symbol>, usize),
}

#[derive(Default)]
pub struct Grown {
    forms: FxHashMap<Ty, (FxHashSet<Ty>, Vec<Ty>)>,
    closed: FxHashMap<Ty, (FxHashSet<Ty>, Vec<Ty>)>,
    pub is_exact: bool,
}
impl Grown {
    pub fn new() -> Grown {
        Grown { is_exact: true, ..Grown::default() }
    }
    pub fn fit(&mut self, t: Ty) -> Ty {
        let x = folded(t);
        self.is_exact &= x == t;
        let open = open_in(x);
        let base = joined(open.clone());
        let like = with_base(x, base);
        if let Some(x) = self.fit_closed(x, like) {
            return x;
        }
        let (forms, all) = self.forms.entry(like).or_default();
        if forms.len() < APART {
            forms.insert(x);
        }
        if forms.contains(&x) {
            return x;
        }
        self.is_exact = false;
        let before = all.len();
        if before == 0 {
            all.extend(open);
            forms.iter().for_each(|x| add_pieces(*x, base, all));
        }
        add_pieces(x, base, all);
        if all.len() != before {
            all.sort_unstable();
            all.dedup();
        }
        let whole = joined(all.clone());
        map_args(x, &mut |x| if x.has(OPEN) { whole } else { x })
    }
    fn fit_closed(&mut self, x: Ty, like: Ty) -> Option<Ty> {
        let (likes, all) = self.closed.entry(map_args(x, &mut |_| Ty::const_int(JOINED))).or_default();
        if likes.len() < MOST_CLOSED {
            let mut grows = false;
            map_args(like, &mut |x| {
                grows |= !is_joined(x) && !matches!(head_of(x), Head::Leaf(_));
                x
            });
            if grows {
                likes.insert(like);
            }
            return None;
        }
        if likes.contains(&like) {
            return None;
        }
        self.is_exact = false;
        let before = all.len();
        map_args(x, &mut |x| {
            add_all(x, all);
            x
        });
        if all.len() != before {
            all.sort_unstable();
            all.dedup();
        }
        let whole = joined(all.clone());
        Some(map_args(x, &mut |x| if matches!(x.kind(), TyKind::ConstInt(_)) { x } else { whole }))
    }
}

fn add_all(t: Ty, all: &mut Vec<Ty>) {
    if is_mark(t) {
        return;
    }
    if !is_joined(t) {
        let base = joined(vec![]);
        all.push(if matches!(head_of(t), Head::Leaf(_)) { t } else { t.map(&mut |x| if matches!(x.kind(), TyKind::ConstInt(_)) { x } else { base }) });
    }
    t.any_part(&mut |x| {
        add_all(x, all);
        false
    });
}

pub fn may_be(found: Ty, t: Ty) -> bool {
    if found == t {
        return true;
    }
    let is_joined = found.any(&mut |x| is_mark(x));
    if is_joined { heads(t).is_subset(&heads(found)) } else { folded(found) == folded(t) }
}

const OPEN: u16 = flags::PARAM | flags::OPAQUE | flags::ASSOC;

fn is_mark(t: Ty) -> bool {
    matches!(t.kind(), TyKind::ConstInt(JOINED))
}

fn joined(all: Vec<Ty>) -> Ty {
    Ty::tuple(&[vec![Ty::const_int(JOINED)], all].concat())
}

fn is_joined(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Tuple([first, ..]) if is_mark(*first))
}

fn open_in(t: Ty) -> Vec<Ty> {
    let mut open = vec![];
    t.any(&mut |x| {
        if matches!(x.kind(), TyKind::Param(..)) && !open.contains(&x) {
            open.push(x);
        }
        false
    });
    open.sort_unstable();
    open
}

fn map_args(t: Ty, f: &mut dyn FnMut(Ty) -> Ty) -> Ty {
    if let TyKind::Any(_) = t.kind() { t.map(&mut |x| x.map(f)) } else { t.map(f) }
}

fn with_base(t: Ty, base: Ty) -> Ty {
    map_args(t, &mut |x| if x.has(OPEN) { base } else { folded(x) })
}

fn add_pieces(t: Ty, base: Ty, all: &mut Vec<Ty>) {
    map_args(t, &mut |x| {
        if x.has(OPEN) && !matches!(x.kind(), TyKind::Param(..)) {
            if !is_joined(x) {
                all.push(with_base(x, base));
            }
            add_pieces(x, base, all);
        }
        x
    });
}

pub fn folded(mut t: Ty) -> Ty {
    while t.size() as usize > ALIKE + 1
        && let Some(x) = without_one(t, ALIKE)
    {
        t = x;
    }
    t
}

fn without_one(t: Ty, most: usize) -> Option<Ty> {
    let mut alike = vec![];
    find_alike(t, most, &mut vec![], &mut alike);
    if alike.is_empty() {
        return None;
    }
    let all = heads(t);
    alike.into_iter().map(|(outer, inner)| put(t, &mut FxHashMap::from_iter([(outer, inner)]))).find(|x| heads(*x) == all)
}

fn find_alike(t: Ty, most: usize, path: &mut Vec<(Head, Ty)>, found: &mut Vec<(Ty, Ty)>) {
    let head = head_of(t);
    if matches!(head, Head::Leaf(_)) {
        return;
    }
    let around = path.iter().rev().filter(|x| x.0 == head);
    if around.clone().count() >= most {
        found.extend(around.map(|x| (x.1, t)).filter(|x| !found.contains(x)).collect::<Vec<_>>());
    }
    path.push((head, t));
    let mut seen = vec![];
    t.any_part(&mut |x| {
        if !seen.contains(&x) {
            seen.push(x);
            find_alike(x, most, path, found);
        }
        false
    });
    path.pop();
}

fn put(t: Ty, known: &mut FxHashMap<Ty, Ty>) -> Ty {
    if t.has_no_parts() {
        return known.get(&t).copied().unwrap_or(t);
    }
    if let Some(x) = known.get(&t) {
        return *x;
    }
    let x = t.map(&mut |x| put(x, known));
    known.insert(t, x);
    x
}

fn heads(t: Ty) -> FxHashSet<Head> {
    let mut seen = FxHashSet::default();
    let mut open = vec![t];
    while let Some(t) = open.pop() {
        if seen.insert(t) {
            t.any_part(&mut |x| {
                open.push(x);
                false
            });
        }
    }
    seen.into_iter().map(head_of).collect()
}

fn head_of(t: Ty) -> Head {
    let k = t.kind();
    let (def, name, n) = match k {
        TyKind::Slice(_) | TyKind::MutRef(_) | TyKind::View(_) | TyKind::Ptr(_) | TyKind::Array(..) | TyKind::Simd(..) => (DefId::NONE, None, 0),
        TyKind::Tuple(ts) | TyKind::ErrorSet(ts) | TyKind::Any(ts) if !ts.is_empty() => (DefId::NONE, None, ts.len()),
        TyKind::Adt(d, ts) | TyKind::Opaque(d, ts) | TyKind::Service(d, ts) if !ts.is_empty() => (d, None, 0),
        TyKind::Closure(d, i, ts) if !ts.is_empty() => (d, None, i as usize),
        TyKind::Fn(ft) => (DefId::NONE, None, ft.params.len()),
        TyKind::Assoc { trait_, name, .. } => (trait_, Some(name), 0),
        _ => return Head::Leaf(t),
    };
    Head::Of(discriminant(&k), def, name, n)
}
