use dream_base::{FxHashMap, FxHashSet, Symbol, newtype_index};
use dream_thir::IntTy;
use std::hash::Hasher;

newtype_index!(pub struct T, "t");

pub const INF: i128 = i128::MAX;
pub const NEG_INF: i128 = i128::MIN;

pub fn end_of(mask: i128) -> i128 {
    1 << (128 - mask.leading_zeros())
}
pub fn is_low_mask(k: i128) -> bool {
    k > 0 && k < INF && (k + 1) & k == 0
}
const COEF_LIMIT: i128 = 1 << 100;
const MOST_TERMS: usize = 64;
const MOST_UNWRAPPED: usize = 64;
const MOST_BITS: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum Sort {
    Bool,
    Int,
    Val,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(transparent)]
pub struct K(pub u16);
impl K {
    pub const VAL: K = K(0);
    pub const BOOL: K = K(1);
    pub const MATH: K = K(2);
    pub const CHAR: K = K(13);
    pub const LEN: K = K(14);
    pub const NAT: K = K(15);
    pub const STR: K = K(16);
    pub const SEQ: K = K(17);
    pub fn int(t: IntTy) -> K {
        K(3 + t as u16)
    }
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Kind {
    pub sort: Sort,
    pub lo: i128,
    pub hi: i128,
    pub elem: K,
    pub shape: u32,
}
pub fn int_bounds(t: IntTy) -> (i128, i128) {
    let b = t.bits();
    if t.signed() { (-(1 << (b - 1)), (1 << (b - 1)) - 1) } else { (0, (1 << b) - 1) }
}
pub fn int_ty_of(payload: u64) -> IntTy {
    [IntTy::I8, IntTy::I16, IntTy::I32, IntTy::I64, IntTy::Isize, IntTy::U8, IntTy::U16, IntTy::U32, IntTy::U64, IntTy::Usize][payload as usize]
}
const MOST_KINDS: usize = 4000;
fn builtin_kinds() -> Vec<Kind> {
    let int = |lo, hi| Kind { sort: Sort::Int, lo, hi, elem: K::VAL, shape: 0 };
    let other = |sort, elem| Kind { sort, lo: NEG_INF, hi: INF, elem, shape: 0 };
    let mut v = vec![other(Sort::Val, K::VAL), other(Sort::Bool, K::VAL), int(NEG_INF, INF)];
    for t in 0..10 {
        let (lo, hi) = int_bounds(int_ty_of(t));
        v.push(int(lo, hi));
    }
    v.extend([int(0, 0x10ffff), int(0, dream_base::word::longest()), int(0, INF), other(Sort::Val, K::int(IntTy::U8)), other(Sort::Val, K::VAL)]);
    v
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(u8)]
pub enum Op {
    True,
    False,
    Sym,
    BVar,
    Lin,
    Mul,
    Div,
    Rem,
    Wrap,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Big,
    Not,
    And,
    Or,
    Iff,
    Ite,
    Le,
    Eq,
    Forall,
    Choice,
    Diff,
    Tag,
    Mk,
    Fld,
    Upd,
    Len,
    Sel,
    Store,
    Sub,
    Cat,
    Rep,
    Lit,
    Str,
    App,
    Cnt,
    Idx,
    Rank,
    Sorted,
    Perm,
    Wit,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Node {
    pub op: Op,
    pub sort: Sort,
    pub k: K,
    pub height: u8,
    pub free: u8,
    pub loose: bool,
    pub payload: u64,
    start: u32,
    len: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Made {
    Of(Op, K, u64, Vec<T>),
    Lin(Lin),
    Below(Lin),
    Sum(T, i128, T),
    Le(T, T),
    LenValid(T),
    SelValid(T, T),
    ForAll(Vec<T>, T),
    Again(T, Vec<T>),
    Swap(T, Vec<(T, T)>),
    Instance(T, Vec<T>),
}

#[derive(Clone, Default, Debug, PartialEq, Eq, Hash)]
pub struct Lin {
    pub k: i128,
    pub v: Vec<(T, i128)>,
}
impl Lin {
    pub fn konst(k: i128) -> Lin {
        Lin { k, v: vec![] }
    }
    pub fn add_scaled(&self, c: i128, o: &Lin) -> Option<Lin> {
        let mut r = Lin { k: self.k.checked_add(o.k.checked_mul(c)?)?, v: Vec::with_capacity(self.v.len() + o.v.len()) };
        let (mut i, mut j) = (0, 0);
        while i < self.v.len() || j < o.v.len() {
            let a = self.v.get(i).map_or(u32::MAX, |x| x.0.0);
            let b = o.v.get(j).map_or(u32::MAX, |x| x.0.0);
            let (t, n) = if a < b {
                i += 1;
                self.v[i - 1]
            } else if b < a {
                j += 1;
                (o.v[j - 1].0, o.v[j - 1].1.checked_mul(c)?)
            } else {
                i += 1;
                j += 1;
                (self.v[i - 1].0, self.v[i - 1].1.checked_add(o.v[j - 1].1.checked_mul(c)?)?)
            };
            if n != 0 {
                if n.unsigned_abs() > COEF_LIMIT.unsigned_abs() {
                    return None;
                }
                r.v.push((t, n));
            }
        }
        (r.k.unsigned_abs() <= COEF_LIMIT.unsigned_abs() << 20).then_some(r)
    }
    fn sum(k: i128, mut terms: Vec<(T, i128)>) -> Option<Lin> {
        terms.sort_unstable_by_key(|x| x.0);
        let mut v: Vec<(T, i128)> = Vec::with_capacity(terms.len());
        for (t, c) in terms {
            match v.last_mut() {
                Some(last) if last.0 == t => last.1 = last.1.checked_add(c)?,
                _ => v.push((t, c)),
            }
        }
        v.retain(|x| x.1 != 0);
        (k.unsigned_abs() <= COEF_LIMIT.unsigned_abs() << 20 && v.iter().all(|x| x.1.unsigned_abs() <= COEF_LIMIT.unsigned_abs())).then_some(Lin { k, v })
    }
    pub fn coef(&self, t: T) -> i128 {
        self.v.iter().find(|x| x.0 == t).map_or(0, |x| x.1)
    }
}

fn common(c: &[i128]) -> i128 {
    let mut g = 0;
    for c in c {
        if g == 1 || *c == 1 || *c == -1 {
            return 1;
        }
        g = gcd(g, *c);
    }
    g
}

pub fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.unsigned_abs(), b.unsigned_abs());
    while b != 0 {
        if a <= u64::MAX as u128 && b <= u64::MAX as u128 {
            let (mut x, mut y) = (a as u64, b as u64);
            while y != 0 {
                (x, y) = (y, x % y);
            }
            return x as i128;
        }
        (a, b) = (b, a % b);
    }
    a as i128
}

#[derive(Default)]
pub struct Arena {
    pub nodes: Vec<Node>,
    ranges: Vec<(i128, i128)>,
    args: Vec<T>,
    coefs: Vec<i128>,
    table: Vec<Entry>,
    epoch: u32,
    syms: u32,
    pub hints: Vec<Symbol>,
    pub kinds: Vec<Kind>,
    shapes: Vec<Vec<Vec<K>>>,
    scratch: Vec<T>,
    sum: Sum,
    swaps: Swaps,
    bound: FxHashMap<T, Vec<K>>,
    pub patterns: FxHashMap<T, Patterns>,
    pub made: Option<FxHashSet<(Made, T)>>,
    pub hold_parts: Vec<u64>,
    through: FxHashMap<(Op, u64, K, T), T>,
    lengths: FxHashMap<(T, bool), T>,
}

#[derive(Clone, Copy)]
struct Entry {
    epoch: u32,
    hash: u32,
    t: T,
}
const EMPTY: Entry = Entry { epoch: 0, hash: 0, t: T(0) };

pub struct ByTerm {
    round: u32,
    of: Vec<(u32, u32)>,
}
impl Default for ByTerm {
    fn default() -> ByTerm {
        ByTerm { round: 1, of: vec![] }
    }
}
impl ByTerm {
    pub fn clear(&mut self) {
        self.round = self.round.wrapping_add(1);
        if self.round == 0 {
            self.of.clear();
            self.round = 1;
        }
    }
    #[inline]
    pub fn get(&self, t: &T) -> Option<&u32> {
        self.of.get(t.0 as usize).filter(|x| x.0 == self.round).map(|x| &x.1)
    }
    #[inline]
    pub fn contains_key(&self, t: &T) -> bool {
        self.get(t).is_some()
    }
    pub fn insert(&mut self, t: T, to: u32) {
        let i = t.0 as usize;
        if self.of.len() <= i {
            self.of.resize((i + 1).next_power_of_two(), (0, 0));
        }
        self.of[i] = (self.round, to);
    }
}
impl std::ops::Index<&T> for ByTerm {
    type Output = u32;
    #[inline]
    fn index(&self, t: &T) -> &u32 {
        self.get(t).expect("a term that is known")
    }
}

#[derive(Default)]
pub struct Patterns {
    pub sets: Vec<Vec<(T, bool)>>,
    pub ground: Vec<T>,
}

#[derive(Default)]
struct Sum {
    t: Vec<T>,
    c: Vec<i128>,
}
impl Sum {
    fn to_lin(&self) -> Lin {
        Lin { k: self.c[0], v: self.t.iter().copied().zip(self.c[1..].iter().copied()).collect() }
    }
}

#[derive(Default)]
struct Swaps {
    round: u32,
    of: Vec<(u32, T)>,
}
impl Swaps {
    fn start(&mut self, terms: usize, map: &[(T, T)]) {
        self.round = self.round.wrapping_add(1);
        if self.round == 0 {
            self.of.clear();
            self.round = 1;
        }
        if self.of.len() < terms {
            self.of.resize(terms.next_power_of_two(), (0, T(0)));
        }
        for &(from, to) in map {
            self.put(from, to);
        }
    }
    #[inline]
    fn get(&self, t: T) -> Option<T> {
        let (round, to) = self.of[t.0 as usize];
        (round == self.round).then_some(to)
    }
    #[inline]
    fn put(&mut self, from: T, to: T) {
        self.of[from.0 as usize] = (self.round, to);
    }
}

fn add_least(a: i128, b: i128) -> i128 {
    if a == NEG_INF || b == NEG_INF { NEG_INF } else { a.saturating_add(b) }
}
fn sat_mul(a: i128, b: i128) -> i128 {
    if a == 0 || b == 0 {
        return 0;
    }
    let neg = (a < 0) != (b < 0);
    if a == INF || a == NEG_INF || b == INF || b == NEG_INF {
        return if neg { NEG_INF } else { INF };
    }
    a.checked_mul(b).unwrap_or(if neg { NEG_INF } else { INF })
}
fn most(x: i128) -> i128 {
    x.max(NEG_INF + 1)
}
fn times((lo, hi): (i128, i128), c: i128) -> (i128, i128) {
    let (a, b) = if c > 0 { (lo, hi) } else { (hi, lo) };
    (sat_mul(a, c), most(sat_mul(b, c)))
}
pub fn known((lo, hi): (i128, i128)) -> (i128, i128) {
    (lo.min(INF - 1), most(hi))
}
const MOST_FACTORS: usize = 12;

pub fn mul_range(a: (i128, i128), b: (i128, i128)) -> (i128, i128) {
    let c = [sat_mul(a.0, b.0), sat_mul(a.0, b.1), sat_mul(a.1, b.0), sat_mul(a.1, b.1)];
    known((*c.iter().min().unwrap(), *c.iter().max().unwrap()))
}

pub fn wrap_const(t: IntTy, v: i128) -> i128 {
    let b = t.bits();
    let m = v & ((1i128 << b) - 1);
    if t.signed() && m >> (b - 1) & 1 == 1 { m - (1i128 << b) } else { m }
}

impl Arena {
    pub const TRUE: T = T(0);
    pub const FALSE: T = T(1);

    pub fn new() -> Arena {
        let mut a = Arena { table: vec![EMPTY; 1024], kinds: builtin_kinds(), ..Arena::default() };
        a.reset();
        a
    }
    pub fn reset(&mut self) {
        self.nodes.clear();
        self.ranges.clear();
        self.args.clear();
        self.coefs.clear();
        self.hints.clear();
        self.kinds.truncate(18);
        self.shapes.clear();
        self.through.clear();
        self.lengths.clear();
        self.hold_parts.clear();
        self.bound.clear();
        self.patterns.clear();
        self.made.iter_mut().for_each(FxHashSet::clear);
        self.syms = 0;
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 || self.table.len() > 1 << 16 {
            self.table.clear();
            self.table.resize(1024, EMPTY);
            self.epoch = 1;
        }
        self.intern(Op::True, K::BOOL, 0, &[], NEG_INF, INF);
        self.intern(Op::False, K::BOOL, 0, &[], NEG_INF, INF);
    }
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[inline]
    pub fn node(&self, t: T) -> Node {
        self.nodes[t.0 as usize]
    }
    #[inline]
    pub fn op(&self, t: T) -> Op {
        self.nodes[t.0 as usize].op
    }
    #[inline]
    pub fn sort(&self, t: T) -> Sort {
        self.nodes[t.0 as usize].sort
    }
    #[inline]
    pub fn args(&self, t: T) -> &[T] {
        let n = &self.nodes[t.0 as usize];
        &self.args[n.start as usize..(n.start + n.len) as usize]
    }
    #[inline]
    pub fn arg(&self, t: T, i: usize) -> T {
        self.args[self.nodes[t.0 as usize].start as usize + i]
    }
    pub fn payload(&self, t: T) -> u64 {
        self.nodes[t.0 as usize].payload
    }
    #[inline]
    pub fn range(&self, t: T) -> (i128, i128) {
        self.ranges[t.0 as usize]
    }
    #[inline]
    pub fn lin_const(&self, t: T) -> i128 {
        self.coefs[self.nodes[t.0 as usize].payload as usize]
    }
    #[inline]
    pub fn lin_coefs(&self, t: T) -> &[i128] {
        let n = &self.nodes[t.0 as usize];
        &self.coefs[n.payload as usize + 1..n.payload as usize + 1 + n.len as usize]
    }
    pub fn as_int(&self, t: T) -> Option<i128> {
        let n = &self.nodes[t.0 as usize];
        (n.op == Op::Lin && n.len == 0).then(|| self.coefs[n.payload as usize])
    }
    pub fn lin(&self, t: T) -> Lin {
        if self.op(t) == Op::Lin {
            Lin { k: self.lin_const(t), v: self.args(t).iter().copied().zip(self.lin_coefs(t).iter().copied()).collect() }
        } else {
            Lin { k: 0, v: vec![(t, 1)] }
        }
    }

    fn grow(&mut self) {
        let old = std::mem::take(&mut self.table);
        self.table = vec![EMPTY; old.len() * 2];
        let m = self.table.len() - 1;
        for e in old {
            if e.epoch == self.epoch {
                let mut h = e.hash as usize & m;
                while self.table[h].epoch == self.epoch {
                    h = (h + 1) & m;
                }
                self.table[h] = e;
            }
        }
    }
    #[inline]
    fn hash(op: Op, k: K, payload: u64, args: &[T], coefs: &[i128]) -> u32 {
        let mut h = dream_base::hash::FxHasher::default();
        h.write_u64(op as u64 | (k.0 as u64) << 8 | (args.len() as u64) << 32);
        h.write_u64(payload);
        for a in args {
            h.write_u32(a.0);
        }
        for c in coefs {
            h.write_u64(*c as u64 ^ (*c >> 64) as u64);
        }
        let h = h.finish();
        (h ^ h >> 32) as u32
    }

    #[allow(clippy::too_many_arguments)]
    fn intern(&mut self, op: Op, k: K, payload: u64, args: &[T], lo: i128, hi: i128) -> T {
        self.intern_full(op, k, payload, args, &[], lo, hi)
    }
    #[allow(clippy::too_many_arguments)]
    fn intern_full(&mut self, op: Op, k: K, payload: u64, args: &[T], coefs: &[i128], lo: i128, hi: i128) -> T {
        if self.nodes.len() * 2 >= self.table.len() {
            self.grow();
        }
        let m = self.table.len() - 1;
        let hash = Self::hash(op, k, payload, args, coefs);
        let mut h = hash as usize & m;
        loop {
            let e = self.table[h];
            if e.epoch != self.epoch {
                break;
            }
            if e.hash == hash {
                let n = &self.nodes[e.t.0 as usize];
                if n.op == op && n.k == k && self.args(e.t) == args {
                    let same = if op == Op::Lin { &self.coefs[n.payload as usize..n.payload as usize + 1 + args.len()] == coefs } else { n.payload == payload };
                    if same {
                        return e.t;
                    }
                }
            }
            h = (h + 1) & m;
        }
        let id = T(self.nodes.len() as u32);
        let mut height = 0;
        let mut free = 0;
        for a in args {
            let n = &self.nodes[a.0 as usize];
            height = height.max(n.height);
            free = free.max(n.free);
        }
        match op {
            Op::BVar => free = payload as u8 + 1,
            Op::Forall => {
                let (base, n) = (payload as u8, (payload >> 8) as u8);
                height = height.max(base + n);
                if free <= base + n {
                    free = 0;
                }
            }
            _ => {}
        }
        let loose = self.is_loose(op, k, args, lo, hi);
        let (lo, hi) = if loose && matches!(op, Op::Sel | Op::Fld) { (NEG_INF, INF) } else { (lo, hi) };
        let payload = if op == Op::Lin {
            self.coefs.extend_from_slice(coefs);
            (self.coefs.len() - coefs.len()) as u64
        } else {
            payload
        };
        let start = self.args.len() as u32;
        self.args.extend_from_slice(args);
        self.nodes.push(Node { op, sort: self.kinds[k.0 as usize].sort, k, height, free, loose, payload, start, len: args.len() as u32 });
        self.ranges.push(known((lo, hi)));
        self.table[h] = Entry { epoch: self.epoch, hash, t: id };
        id
    }

    #[cold]
    fn note(&mut self, how: Made, r: T) {
        if let Some(m) = &mut self.made {
            m.insert((how, r));
        }
    }
    fn is_loose(&self, op: Op, k: K, args: &[T], lo: i128, hi: i128) -> bool {
        let loose = |t: &T| self.nodes[t.0 as usize].loose;
        let into = |t: &T| {
            let (Kind { lo, hi, .. }, r) = (self.kind(self.kind(k).elem), self.range(*t));
            if self.sort(*t) == Sort::Int { r.0 < lo || r.1 > hi } else { loose(t) }
        };
        match op {
            Op::Sym => k == K::MATH,
            Op::Lin if args.is_empty() => false,
            Op::Lin | Op::Mul | Op::Big | Op::Shl => lo < 0 || hi > 127,
            Op::Div => (lo < 0 || hi > 127) && (args.iter().any(loose) || self.range(args[0]).0 < 0),
            Op::Rem | Op::BitAnd | Op::BitOr | Op::BitXor | Op::Shr => (lo < 0 || hi > 127) && args.iter().any(loose),
            Op::Ite => args[1..].iter().any(loose),
            Op::Mk | Op::Upd => args.iter().any(loose),
            Op::Fld | Op::Sel | Op::Sub => loose(&args[0]),
            Op::Cat => args.iter().any(loose),
            Op::Store => loose(&args[0]) || into(&args[2]),
            Op::Rep => into(&args[0]),
            Op::Lit => args.iter().any(into),
            _ => false,
        }
    }
    pub fn boolean(b: bool) -> T {
        if b { Self::TRUE } else { Self::FALSE }
    }
    pub fn kind(&self, k: K) -> Kind {
        self.kinds[k.0 as usize]
    }
    pub fn seq_kind(&mut self, elem: K) -> K {
        if elem == K::VAL {
            return K::SEQ;
        }
        if let Some(i) = self.kinds.iter().position(|x| x.sort == Sort::Val && x.elem == elem) {
            return K(i as u16);
        }
        self.kinds.push(Kind { sort: Sort::Val, lo: NEG_INF, hi: INF, elem, shape: 0 });
        K(self.kinds.len() as u16 - 1)
    }
    pub fn shaped(&mut self) -> K {
        if self.kinds.len() >= MOST_KINDS {
            return K::VAL;
        }
        self.shapes.push(vec![]);
        self.kinds.push(Kind { sort: Sort::Val, lo: NEG_INF, hi: INF, elem: K::VAL, shape: self.shapes.len() as u32 });
        K(self.kinds.len() as u16 - 1)
    }
    pub fn holds_a_part(&self, payload: u64) -> bool {
        self.hold_parts.contains(&payload)
    }
    pub fn give_shape(&mut self, k: K, variants: Vec<Vec<K>>) {
        if let Some(i) = self.kind(k).shape.checked_sub(1) {
            self.shapes[i as usize] = variants;
        }
    }
    pub fn shape(&self, t: T) -> &[Vec<K>] {
        self.shape_of(self.node(t).k)
    }
    pub fn shape_of(&self, k: K) -> &[Vec<K>] {
        self.kind(k).shape.checked_sub(1).map_or(&[], |i| &self.shapes[i as usize])
    }
    pub fn same_kind(&self, a: T, b: T) -> bool {
        let (a, b) = (self.node(a).k, self.node(b).k);
        let bare = |k: K| if self.kind(k).shape > 0 { K::VAL } else { k };
        bare(a) == bare(b)
    }
    pub fn stands_for(&self, t: T, var: K) -> bool {
        let of = self.node(t).k;
        self.kind(of).sort == Sort::Int && self.kind(var).sort == Sort::Int || self.is_part_of(of, var)
    }
    fn is_part_of(&self, a: K, b: K) -> bool {
        let (x, y) = (self.kind(a), self.kind(b));
        let is_list = |k: K, of: &Kind| k == K::SEQ || of.elem != K::VAL;
        a == b
            || x.sort == y.sort
                && match x.sort {
                    Sort::Bool => true,
                    Sort::Int => y.lo <= x.lo && x.hi <= y.hi,
                    Sort::Val if is_list(b, &y) => is_list(a, &x) && self.is_part_of(x.elem, y.elem),
                    Sort::Val => b == K::VAL && !is_list(a, &x),
                }
    }
    pub fn sym(&mut self, k: K, hint: Symbol) -> T {
        let id = self.syms;
        self.syms += 1;
        self.hints.push(hint);
        let Kind { lo, hi, .. } = self.kind(k);
        self.intern(Op::Sym, k, id as u64, &[], lo, hi)
    }
    pub fn hint(&self, t: T) -> Option<Symbol> {
        (self.op(t) == Op::Sym).then(|| self.hints[self.payload(t) as usize])
    }
    fn wide(&self, k: K) -> K {
        if self.kind(k).sort == Sort::Int { K::MATH } else { k }
    }
    pub fn bvar(&mut self, i: u32, k: K) -> T {
        let k = self.wide(k);
        self.intern(Op::BVar, k, i as u64, &[], NEG_INF, INF)
    }

    pub fn int(&mut self, k: i128) -> T {
        self.intern_full(Op::Lin, K::MATH, 0, &[], &[k], k, k)
    }
    fn left_over(&self, t: &[T], c: &[i128]) -> Option<(i128, i128)> {
        let at = t.iter().position(|x| self.op(*x) == Op::Div)?;
        let (q, by) = (t[at], c[at + 1]);
        let (x, d) = (self.arg(q, 0), self.as_int(self.arg(q, 1))?);
        if d <= 0 || by != -d && by != d {
            return None;
        }
        let side = if by == -d { 1 } else { -1 };
        let one = ([x], [0, 1]);
        let (of, times) = if self.op(x) == Op::Lin { (self.args(x), self.lin_all(x)) } else { (&one.0[..], &one.1[..]) };
        let mut others = t.iter().zip(&c[1..]).filter(|t| *t.0 != q);
        if of.len() + 1 != t.len() || !others.by_ref().zip(of.iter().zip(&times[1..])).all(|(a, b)| a.0 == b.0 && *a.1 == *b.1 * side) {
            return None;
        }
        let (lo, hi) = self.range(x);
        let (lo, hi) = (if lo >= 0 { 0 } else { 1 - d }, if hi <= 0 { 0 } else { d - 1 });
        let k = c[0].checked_sub(times[0].checked_mul(side)?)?;
        Some(if side == 1 { (k + lo, k + hi) } else { (k - hi, k - lo) })
    }
    pub fn mk_lin(&mut self, l: &Lin) -> T {
        let mut sum = std::mem::take(&mut self.sum);
        sum.t.clear();
        sum.c.clear();
        sum.t.extend(l.v.iter().map(|x| x.0));
        sum.c.push(l.k);
        sum.c.extend(l.v.iter().map(|x| x.1));
        let r = self.mk_sum(&sum);
        self.sum = sum;
        r
    }
    fn mk_sum(&mut self, s: &Sum) -> T {
        let r = self.mk_sum_of(&s.t, &s.c);
        if self.made.is_some() {
            self.note(Made::Lin(s.to_lin()), r);
        }
        r
    }
    fn mk_sum_of(&mut self, t: &[T], c: &[i128]) -> T {
        if t.len() == 1 && c[0] == 0 && c[1] == 1 {
            return t[0];
        }
        let (mut lo, mut hi) = (c[0], c[0]);
        for (&t, &c) in t.iter().zip(&c[1..]) {
            let (a, b) = times(self.range(t), c);
            lo = add_least(lo, a);
            hi = if hi == INF || b == INF { INF } else { hi.saturating_add(b) };
        }
        if let Some((least, most)) = self.left_over(t, c) {
            (lo, hi) = (lo.max(least), hi.min(most));
        }
        self.intern_full(Op::Lin, K::MATH, 0, t, c, lo, hi)
    }
    #[inline]
    fn lin_all(&self, t: T) -> &[i128] {
        let n = &self.nodes[t.0 as usize];
        &self.coefs[n.payload as usize..n.payload as usize + 1 + n.len as usize]
    }
    fn sum_of(&self, a: T, by: i128, b: T, sum: &mut Sum) -> Option<()> {
        sum.t.clear();
        sum.c.clear();
        let one = ([a], [0, 1], [b]);
        let (at, ac) = if self.op(a) == Op::Lin { (self.args(a), self.lin_all(a)) } else { (&one.0[..], &one.1[..]) };
        let (bt, bc) = if self.op(b) == Op::Lin { (self.args(b), self.lin_all(b)) } else { (&one.2[..], &one.1[..]) };
        let k = ac[0].checked_add(bc[0].checked_mul(by)?)?;
        sum.c.push(k);
        let (mut i, mut j) = (0, 0);
        while i < at.len() || j < bt.len() {
            let x = at.get(i).map_or(u32::MAX, |x| x.0);
            let y = bt.get(j).map_or(u32::MAX, |x| x.0);
            let mut n = 0;
            if x <= y {
                i += 1;
                n = ac[i];
            }
            if y <= x {
                j += 1;
                n = n.checked_add(bc[j].checked_mul(by)?)?;
            }
            if n != 0 {
                if n.unsigned_abs() > COEF_LIMIT.unsigned_abs() {
                    return None;
                }
                sum.t.push(T(x.min(y)));
                sum.c.push(n);
            }
        }
        (k.unsigned_abs() <= COEF_LIMIT.unsigned_abs() << 20).then_some(())
    }
    pub fn combine(&mut self, a: T, c: i128, b: T) -> T {
        let r = self.combine_of(a, c, b);
        if self.made.is_some() {
            self.note(Made::Sum(a, c, b), r);
        }
        r
    }
    fn combine_of(&mut self, a: T, c: i128, b: T) -> T {
        debug_assert!(self.sort(a) == Sort::Int && self.sort(b) == Sort::Int);
        let ((lo, hi), (x, y)) = (self.range(a), times(self.range(b), c));
        let (least, most) = (add_least(lo, x), if hi == INF || y == INF { INF } else { hi.saturating_add(y) });
        let mut sum = std::mem::take(&mut self.sum);
        let r = if self.sum_of(a, c, b, &mut sum).is_some() && sum.t.len() <= MOST_TERMS {
            let t = self.mk_sum(&sum);
            self.within(t, least, most)
        } else {
            let c = self.int(c);
            self.intern(Op::Big, K::MATH, 0, &[a, c, b], least, most)
        };
        self.sum = sum;
        r
    }
    fn within(&mut self, t: T, lo: i128, hi: i128) -> T {
        let i = t.0 as usize;
        let (lo, hi) = known((lo, hi));
        if self.op(t) == Op::Lin && self.nodes[i].len > 0 {
            let r = &mut self.ranges[i];
            *r = (r.0.max(lo), r.1.min(hi));
        }
        t
    }
    pub fn add(&mut self, a: T, b: T) -> T {
        self.combine(a, 1, b)
    }
    pub fn sub(&mut self, a: T, b: T) -> T {
        self.combine(a, -1, b)
    }
    pub fn add_k(&mut self, a: T, k: i128) -> T {
        if k == 0 {
            return a;
        }
        let k = self.int(k);
        self.combine(a, 1, k)
    }
    pub fn scale(&mut self, c: i128, a: T) -> T {
        let z = self.int(0);
        self.combine(z, c, a)
    }
    pub fn neg(&mut self, a: T) -> T {
        self.scale(-1, a)
    }

    fn mul_atoms(&mut self, a: T, b: T) -> T {
        let factors = |s: &Self, t: T| if s.op(t) == Op::Mul { s.args(t).len() } else { 1 };
        let mut f = vec![];
        if factors(self, a) + factors(self, b) > MOST_FACTORS {
            f.extend([a, b]);
        } else {
            for t in [a, b] {
                if self.op(t) == Op::Mul { f.extend_from_slice(self.args(t)) } else { f.push(t) }
            }
        }
        f.sort();
        let mut r = (1, 1);
        for &t in &f {
            r = mul_range(r, self.range(t));
        }
        if f.len() == 2 && f[0] == f[1] {
            r.0 = r.0.max(0);
        }
        self.intern(Op::Mul, K::MATH, 0, &f, r.0, r.1)
    }
    pub fn mul(&mut self, a: T, b: T) -> T {
        let r = self.mul_of(a, b);
        if self.made.is_some() {
            self.note(Made::Of(Op::Mul, K::MATH, 0, vec![a, b]), r);
        }
        r
    }
    fn mul_of(&mut self, a: T, b: T) -> T {
        if let Some(k) = self.as_int(a) {
            return self.scale(k, b);
        }
        if let Some(k) = self.as_int(b) {
            return self.scale(k, a);
        }
        let (la, lb) = (self.lin(a), self.lin(b));
        if la.v.len() * lb.v.len() > 16 {
            return self.mul_atoms(a.min(b), a.max(b));
        }
        let mut terms: Vec<(T, Option<i128>)> = Vec::with_capacity((la.v.len() + 1) * (lb.v.len() + 1));
        for &(x, c) in &la.v {
            for &(y, d) in &lb.v {
                terms.push((self.mul_atoms(x, y), c.checked_mul(d)));
            }
            terms.push((x, c.checked_mul(lb.k)));
        }
        terms.extend(lb.v.iter().map(|&(y, d)| (y, d.checked_mul(la.k))));
        let terms: Option<Vec<(T, i128)>> = terms.into_iter().filter(|x| x.1 != Some(0)).map(|(t, c)| Some((t, c?))).collect();
        let l = la.k.checked_mul(lb.k).zip(terms).and_then(|(k, terms)| Lin::sum(k, terms));
        match l {
            Some(l) => {
                let (lo, hi) = mul_range(self.range(a), self.range(b));
                let t = self.mk_lin(&l);
                self.within(t, lo, hi)
            }
            None => self.mul_atoms(a.min(b), a.max(b)),
        }
    }
    pub fn div(&mut self, a: T, b: T) -> T {
        let r = self.div_of(a, b);
        if self.made.is_some() {
            self.note(Made::Of(Op::Div, K::MATH, 0, vec![a, b]), r);
        }
        r
    }
    fn div_of(&mut self, a: T, b: T) -> T {
        if let Some(d) = self.as_int(b) {
            if d == 1 {
                return a;
            }
            if d == -1 {
                return self.neg(a);
            }
            if d != 0 {
                if let Some(q) = self.as_int(a).and_then(|a| a.checked_div(d)) {
                    return self.int(q);
                }
                let l = self.lin(a);
                if l.k % d == 0 && l.v.iter().all(|x| x.1 % d == 0) {
                    return self.mk_lin(&Lin { k: l.k / d, v: l.v.iter().map(|x| (x.0, x.1 / d)).collect() });
                }
                if d > 0 && self.range(a).0 >= 0 && l.v.iter().any(|x| x.1 % d == 0) {
                    let (whole, rest): (Vec<_>, Vec<_>) = l.v.iter().copied().partition(|x| x.1 % d == 0);
                    let rest = self.mk_lin(&Lin { k: l.k, v: rest });
                    if self.range(rest).0 >= 0 {
                        let whole = self.mk_lin(&Lin { k: 0, v: whole.into_iter().map(|x| (x.0, x.1 / d)).collect() });
                        let q = self.div(rest, b);
                        return self.combine(whole, 1, q);
                    }
                }
            }
        }
        if let Some(q) = self.part_of_wrapped(a, b) {
            return q;
        }
        if self.op(a) == Op::BitOr
            && let (Some(c), Some(d)) = (self.as_int(self.arg(a, 1)), self.as_int(b))
            && d > 1
            && d.count_ones() == 1
            && c >= 0
            && self.range(self.arg(a, 0)).0 >= 0
        {
            let (x, c) = (self.div(self.arg(a, 0), b), self.int(c / d));
            return self.bit(Op::BitOr, x, c);
        }
        let (ra, rb) = (self.range(a), self.range(b));
        let (mut lo, mut hi) = (NEG_INF, INF);
        if rb.0 > 0 {
            let q = |x: i128, open: i128| if x == open { [x, x] } else { [x / rb.0, if rb.1 == INF { 0 } else { x / rb.1 }] };
            let (least, most) = (q(ra.0, NEG_INF), q(ra.1, INF));
            lo = least[0].min(least[1]);
            hi = most[0].max(most[1]);
        }
        self.intern(Op::Div, K::MATH, 0, &[a, b], lo, hi)
    }
    fn sign_flipping(&mut self, flipped: T, x: T) -> Option<T> {
        if self.op(flipped) != Op::Ite || self.arg(flipped, 1) != x {
            return None;
        }
        let less = self.neg(x);
        if self.add_k(less, -1) != self.arg(flipped, 2) {
            return None;
        }
        let (is_clear, zero, all) = (self.arg(flipped, 0), self.int(0), self.int(-1));
        if self.op(is_clear) == Op::Eq
            && let Some(sign) = [(0, 1), (1, 0)].into_iter().find(|i| self.arg(is_clear, i.1) == zero).map(|i| self.arg(is_clear, i.0))
            && self.range(sign) == (-1, 0)
        {
            return Some(sign);
        }
        Some(self.ite(is_clear, zero, all))
    }
    fn part_of_wrapped(&mut self, a: T, b: T) -> Option<T> {
        let d = self.as_int(b).filter(|d| *d > 1 && d.count_ones() == 1)?;
        if self.op(a) != Op::Wrap || self.lowest_bit(a)? % d != 0 {
            return None;
        }
        let (ty, inner) = (int_ty_of(self.payload(a)), self.arg(a, 0));
        if ty.signed() || self.range(inner).0 < 0 {
            return None;
        }
        let (part, most) = (self.div(inner, b), self.int((1 << ty.bits()) / d));
        Some(self.rem(part, most))
    }
    pub fn divided_by(&self, a: T) -> Vec<T> {
        let mut all: Vec<T> = (0..self.len()).map(|i| T(i as u32)).filter(|t| matches!(self.op(*t), Op::Div | Op::Rem) && self.arg(*t, 0) == a).map(|t| self.arg(t, 1)).collect();
        all.sort_unstable();
        all.dedup();
        all
    }
    pub fn rem(&mut self, a: T, b: T) -> T {
        let r = self.rem_of(a, b);
        if self.made.is_some() {
            self.note(Made::Of(Op::Rem, K::MATH, 0, vec![a, b]), r);
        }
        r
    }
    fn rem_of(&mut self, a: T, b: T) -> T {
        if let Some(d) = self.as_int(b)
            && d != 0
            && d != NEG_INF
        {
            if self.op(a) == Op::Wrap && d > 0 && d & (d - 1) == 0 {
                let (of, inner) = (int_ty_of(self.payload(a)), self.arg(a, 0));
                if !of.signed() && d < 1 << of.bits() && self.range(inner).0 >= 0 {
                    return self.rem(inner, b);
                }
            }
            let q = self.div(a, b);
            let r = self.combine(a, -d, q);
            let ((lo, hi), most) = (self.range(a), d.abs() - 1);
            return self.within(r, if lo >= 0 { 0 } else { lo.max(-most) }, if hi <= 0 { 0 } else { hi.min(most) });
        }
        let (ra, rb) = (self.range(a), self.range(b));
        let (mut lo, mut hi) = (NEG_INF, INF);
        if rb.0 > 0 {
            let most = if rb.1 == INF { INF } else { rb.1 - 1 };
            lo = if ra.0 >= 0 { 0 } else if most == INF { ra.0 } else { ra.0.max(-most) };
            hi = if ra.1 <= 0 { 0 } else { ra.1.min(most) };
        }
        self.intern(Op::Rem, K::MATH, 0, &[a, b], lo, hi)
    }
    pub fn wrap(&mut self, t: IntTy, a: T) -> T {
        let r = self.wrap_of(t, a);
        if self.made.is_some() {
            self.note(Made::Of(Op::Wrap, K::MATH, t as u64, vec![a]), r);
        }
        r
    }
    fn wrap_of(&mut self, t: IntTy, a: T) -> T {
        if let Some(k) = self.as_int(a) {
            return self.int(wrap_const(t, k));
        }
        let (lo, hi) = int_bounds(t);
        let (l, h) = self.range(a);
        if l >= lo && h <= hi {
            return a;
        }
        let inner = self.modulo(t.bits(), a);
        if inner != a {
            return self.wrap(t, inner);
        }
        self.intern(Op::Wrap, K::MATH, t as u64, &[a], lo, hi)
    }
    pub fn lowest_bit(&self, t: T) -> Option<i128> {
        if self.op(t) == Op::Wrap {
            return self.lowest_bit(self.arg(t, 0)).filter(|by| *by < 1 << int_ty_of(self.payload(t)).bits());
        }
        if self.op(t) != Op::Lin {
            return None;
        }
        let bits = std::iter::once(self.lin_const(t)).chain(self.lin_coefs(t).iter().copied()).filter(|k| *k != 0).map(i128::trailing_zeros).min()?;
        (1..=64).contains(&bits).then(|| 1 << bits)
    }
    fn modulo(&mut self, bits: u32, a: T) -> T {
        let l = self.lin(a);
        let near = |c: i128| {
            let c = c & ((1 << bits) - 1);
            if c > 1 << (bits - 1) { c - (1 << bits) } else { c }
        };
        let mut constant = near(l.k);
        let mut terms: Vec<(T, i128)> = Vec::with_capacity(l.v.len());
        for &(t, c) in &l.v {
            let c = near(c);
            let strip = |ar: &Arena, x: T| if ar.op(x) == Op::Wrap && int_ty_of(ar.payload(x)).bits() >= bits { ar.arg(x, 0) } else { x };
            let u = match self.op(t) {
                Op::Mul => {
                    let f: Vec<T> = self.args(t).iter().map(|x| strip(self, *x)).collect();
                    if f == self.args(t) { t } else { f[1..].iter().fold(f[0], |p, x| self.mul(p, *x)) }
                }
                _ => strip(self, t),
            };
            if u == t {
                terms.push((t, c));
                continue;
            }
            let term = self.lin(u);
            if terms.len() + term.v.len() > MOST_UNWRAPPED {
                return a;
            }
            let Some(k) = term.k.checked_mul(c).and_then(|k| k.checked_add(constant)) else { return a };
            constant = k;
            for (x, d) in term.v {
                let Some(d) = d.checked_mul(c) else { return a };
                terms.push((x, d));
            }
        }
        match Lin::sum(constant, terms) {
            Some(out) if out != l => self.mk_lin(&out),
            _ => a,
        }
    }
    pub fn bit(&mut self, op: Op, a: T, b: T) -> T {
        let r = self.bit_of(op, a, b);
        if self.made.is_some() {
            self.note(Made::Of(op, K::MATH, 0, vec![a, b]), r);
        }
        r
    }
    fn bit_of(&mut self, op: Op, a: T, b: T) -> T {
        if !matches!(op, Op::BitAnd | Op::BitOr | Op::BitXor) || self.op(a) != op && self.op(b) != op {
            return self.bit_pair(op, a, b);
        }
        let (mut todo, mut all, mut constant) = (vec![a, b], vec![], None);
        while let Some(t) = todo.pop() {
            if all.len() + todo.len() > MOST_BITS {
                return self.bit_pair(op, a, b);
            }
            if self.op(t) == op {
                todo.extend_from_slice(self.args(t));
            } else if let Some(k) = self.as_int(t) {
                constant = Some(match (constant, op) {
                    (None, _) => k,
                    (Some(c), Op::BitAnd) => c & k,
                    (Some(c), Op::BitOr) => c | k,
                    (Some(c), _) => c ^ k,
                });
            } else {
                all.push(t);
            }
        }
        all.sort();
        if op == Op::BitXor {
            let mut odd: Vec<T> = vec![];
            for t in all {
                if odd.last() == Some(&t) {
                    odd.pop();
                } else {
                    odd.push(t)
                }
            }
            all = odd;
        } else {
            all.dedup();
        }
        all.extend(constant.map(|k| self.int(k)));
        let Some((&first, rest)) = all.split_first() else { return self.int(0) };
        rest.iter().fold(first, |r, x| self.bit_pair(op, r, *x))
    }
    fn bit_pair(&mut self, op: Op, a: T, b: T) -> T {
        let (a, b) = if op != Op::Shl && op != Op::Shr && (self.as_int(a).is_some() || self.as_int(b).is_none() && b < a) { (b, a) } else { (a, b) };
        if let (Some(x), Some(y)) = (self.as_int(a), self.as_int(b)) {
            let r = match op {
                Op::BitAnd => x & y,
                Op::BitOr => x | y,
                Op::BitXor => x ^ y,
                Op::Shl if (0..64).contains(&y) && x.unsigned_abs() < 1 << 63 => x << y,
                Op::Shr if (0..64).contains(&y) => x >> y,
                _ => return self.intern(op, K::MATH, 0, &[a, b], NEG_INF, INF),
            };
            return self.int(r);
        }
        let (ra, rb) = (self.range(a), self.range(b));
        if let Some(k) = self.as_int(b) {
            match op {
                Op::BitAnd if k == 0 => return b,
                Op::BitAnd if ra.0 >= 0 && is_low_mask(k) && self.op(a) == Op::BitOr && self.as_int(self.arg(a, 1)).is_some() => {
                    let [x, c] = [0, 1].map(|i| self.arg(a, i));
                    let (x, c) = (self.bit(op, x, b), self.bit(op, c, b));
                    return self.bit(Op::BitOr, x, c);
                }
                Op::BitAnd if ra.0 < 0 && ra.0 > -(1 << 64) && k < 1 << 60 && is_low_mask(k) => {
                    let above = (-ra.0 + k) & !k;
                    let a = self.add_k(a, above);
                    let m = self.int(k + 1);
                    return self.rem(a, m);
                }
                Op::BitOr if ra.0 >= 0 && ra.1 < INF && ra.1 <= k && is_low_mask(k) => return b,
                Op::BitAnd if ra.0 >= 0 && is_low_mask(k) => {
                    let m = self.int(k + 1);
                    return self.rem(a, m);
                }
                Op::BitAnd if ra.0 >= 0 && k > 0 && ra.1 < INF && ra.1 <= k | ((1 << k.trailing_zeros()) - 1) && is_low_mask(k >> k.trailing_zeros()) => {
                    let m = self.int(1 << k.trailing_zeros());
                    let many = self.div(a, m);
                    return self.scale(1 << k.trailing_zeros(), many);
                }
                Op::BitAnd if k < 0 && k > -(1 << 63) && -k & (-k - 1) == 0 => {
                    let low = self.int(-k - 1);
                    let rest = self.bit(op, a, low);
                    return self.combine(a, -1, rest);
                }
                Op::BitAnd if k > 0 && k < 1 << 100 && self.op(a) == Op::Lin && self.lin(a).v.iter().any(|x| x.1 % end_of(k) == 0) => {
                    let mut l = self.lin(a);
                    l.v.retain(|x| x.1 % end_of(k) != 0);
                    l.k = l.k.rem_euclid(end_of(k));
                    let a = self.mk_lin(&l);
                    return self.bit(op, a, b);
                }
                Op::BitAnd if k > 0 && self.op(a) == Op::BitOr && self.as_int(self.arg(a, 1)).is_some_and(|c| c >= 0) => {
                    let (x, c) = (self.arg(a, 0), self.as_int(self.arg(a, 1)).unwrap());
                    let left = self.int(k & !c);
                    let kept = self.bit(op, x, left);
                    return self.add_k(kept, k & c);
                }
                Op::BitOr | Op::BitXor if k == 0 => return a,
                Op::Shl if (0..64).contains(&k) => return self.scale(1 << k, a),
                Op::Shr if k == 0 => return a,
                Op::Shr if ra.0 >= 0 && (0..100).contains(&k) => {
                    let d = self.int(1 << k);
                    return self.div(a, d);
                }
                _ => {}
            }
        }
        if op == Op::BitXor && self.as_int(b) == Some(-1) {
            let less = self.neg(a);
            return self.add_k(less, -1);
        }
        if op == Op::BitXor
            && let Some(sign) = self.sign_flipping(a, b).or_else(|| self.sign_flipping(b, a))
        {
            return sign;
        }
        if op == Op::BitXor
            && let Some((sign, x)) = [(a, b), (b, a)].into_iter().find(|p| self.range(p.0) == (-1, 0))
        {
            let zero = self.int(0);
            let (is_clear, less) = (self.eq(sign, zero), self.neg(x));
            let flipped = self.add_k(less, -1);
            return self.ite(is_clear, x, flipped);
        }
        if a == b {
            match op {
                Op::BitAnd | Op::BitOr => return a,
                Op::BitXor => return self.int(0),
                _ => {}
            }
        }
        let pow = |x: i128| if x == INF || x > 1 << 120 { INF } else { ((x + 1) as u128).next_power_of_two() as i128 - 1 };
        let (lo, hi) = match op {
            Op::BitAnd if ra.0 >= 0 && rb.0 >= 0 => (0, ra.1.min(rb.1)),
            Op::BitAnd if ra.0 >= 0 => (0, ra.1),
            Op::BitAnd if rb.0 >= 0 => (0, rb.1),
            Op::BitOr if ra.0 >= 0 && rb.0 >= 0 => (ra.0.max(rb.0), pow(ra.1.max(rb.1))),
            Op::Shl if ra.0 >= 0 && rb.0 >= 0 => (if rb.0 < 64 { sat_mul(ra.0, 1 << rb.0) } else { ra.0 }, if rb.1 < 64 { sat_mul(ra.1, 1 << rb.1) } else { INF }),
            Op::BitXor if ra.0 >= 0 && rb.0 >= 0 => (0, pow(ra.1.max(rb.1))),
            Op::Shr if ra.0 < 0 && ra.0 > -(1 << 100) && ra.1 < 1 << 100 && rb.0 == rb.1 && (0..100).contains(&rb.0) && ra.0 >> rb.0 == -1 && ra.1 >> rb.0 == 0 => (-1, 0),
            Op::Shr if ra.0 >= 0 => (0, if (0..120).contains(&rb.0) && ra.1 != INF { ra.1 >> rb.0 } else { ra.1 }),
            _ => (NEG_INF, INF),
        };
        self.intern(op, K::MATH, 0, &[a, b], lo, hi)
    }

    pub fn not(&mut self, a: T) -> T {
        let r = self.not_of(a);
        if self.made.is_some() {
            self.note(Made::Of(Op::Not, K::BOOL, 0, vec![a]), r);
        }
        r
    }
    fn not_of(&mut self, a: T) -> T {
        match self.op(a) {
            Op::True => Self::FALSE,
            Op::False => Self::TRUE,
            Op::Not => self.arg(a, 0),
            _ => self.intern(Op::Not, K::BOOL, 0, &[a], NEG_INF, INF),
        }
    }
    fn junction(&mut self, op: Op, ts: &[T]) -> T {
        let r = self.junction_of(op, ts);
        if self.made.is_some() {
            self.note(Made::Of(op, K::BOOL, 0, ts.to_vec()), r);
        }
        r
    }
    fn junction_of(&mut self, op: Op, ts: &[T]) -> T {
        let (unit, zero) = if op == Op::And { (Self::TRUE, Self::FALSE) } else { (Self::FALSE, Self::TRUE) };
        let mut v = std::mem::take(&mut self.scratch);
        v.clear();
        for &t in ts {
            debug_assert_eq!(self.sort(t), Sort::Bool);
            if self.op(t) == op {
                v.extend_from_slice(self.args(t));
            } else if t != unit {
                v.push(t);
            }
        }
        v.sort();
        v.dedup();
        let bad = v.contains(&zero) || v.iter().any(|&t| self.op(t) == Op::Not && v.binary_search(&self.arg(t, 0)).is_ok());
        let r = if bad {
            zero
        } else if v.is_empty() {
            unit
        } else if v.len() == 1 {
            v[0]
        } else {
            self.intern(op, K::BOOL, 0, &v, NEG_INF, INF)
        };
        self.scratch = v;
        r
    }
    pub fn and(&mut self, ts: &[T]) -> T {
        self.junction(Op::And, ts)
    }
    pub fn or(&mut self, ts: &[T]) -> T {
        self.junction(Op::Or, ts)
    }
    pub fn all_of(&self, f: T) -> Vec<T> {
        match self.op(f) {
            Op::True => vec![],
            Op::And => self.args(f).iter().flat_map(|x| self.all_of(*x)).collect(),
            _ => vec![f],
        }
    }
    pub fn premise_of(&self, f: T, then: T) -> Option<T> {
        let [a, b] = self.args(f) else { return None };
        let is = |x: T, y: T| self.op(f) == Op::Or && self.op(x) == Op::Not && self.all_of(y).contains(&then);
        [(*a, *b), (*b, *a)].into_iter().find(|(x, y)| is(*x, *y)).map(|(x, _)| self.arg(x, 0))
    }
    pub fn speaks_of(&self, t: T, of: &[T]) -> bool {
        let (mut work, mut seen) = (vec![t], FxHashSet::default());
        while let Some(x) = work.pop() {
            if of.contains(&x) {
                return true;
            }
            if seen.insert(x) {
                work.extend_from_slice(self.args(x));
            }
        }
        false
    }
    pub fn implies(&mut self, a: T, b: T) -> T {
        let na = self.not(a);
        self.or(&[na, b])
    }
    pub fn iff(&mut self, a: T, b: T) -> T {
        let r = self.iff_of(a, b);
        if self.made.is_some() {
            self.note(Made::Of(Op::Iff, K::BOOL, 0, vec![a, b]), r);
        }
        r
    }
    fn iff_of(&mut self, a: T, b: T) -> T {
        if a == b {
            return Self::TRUE;
        }
        if a == Self::TRUE {
            return b;
        }
        if b == Self::TRUE {
            return a;
        }
        if a == Self::FALSE {
            return self.not(b);
        }
        if b == Self::FALSE {
            return self.not(a);
        }
        let mut flip = false;
        let mut p = [a, b];
        for x in &mut p {
            if self.op(*x) == Op::Not {
                *x = self.arg(*x, 0);
                flip = !flip;
            }
        }
        if p[0] == p[1] {
            return Self::boolean(!flip);
        }
        p.sort();
        let r = self.intern(Op::Iff, K::BOOL, 0, &p, NEG_INF, INF);
        if flip { self.not(r) } else { r }
    }

    pub fn ite(&mut self, c: T, a: T, b: T) -> T {
        let r = self.ite_of(c, a, b);
        if self.made.is_some() {
            self.note(Made::Of(Op::Ite, K::MATH, 0, vec![c, a, b]), r);
        }
        r
    }
    fn ite_of(&mut self, c: T, a: T, b: T) -> T {
        if a == b || c == Self::TRUE {
            return a;
        }
        if c == Self::FALSE {
            return b;
        }
        if self.op(c) == Op::Not {
            let c = self.arg(c, 0);
            return self.ite(c, b, a);
        }
        let sort = self.sort(a);
        debug_assert_eq!(sort, self.sort(b));
        if sort == Sort::Bool {
            if a == Self::TRUE {
                return self.or(&[c, b]);
            }
            if a == Self::FALSE {
                let n = self.not(c);
                return self.and(&[n, b]);
            }
            if b == Self::TRUE {
                return self.implies(c, a);
            }
            if b == Self::FALSE {
                return self.and(&[c, a]);
            }
        }
        let a = if self.op(a) == Op::Ite && self.arg(a, 0) == c { self.arg(a, 1) } else { a };
        let b = if self.op(b) == Op::Ite && self.arg(b, 0) == c { self.arg(b, 2) } else { b };
        if a == b {
            return a;
        }
        let ((al, ah), (bl, bh)) = (self.range(a), self.range(b));
        let k = if self.shape(a).is_empty() { self.node(b).k } else { self.node(a).k };
        let k = if self.kind(k).shape > 0 { k } else { self.wide(self.node(a).k) };
        self.intern(Op::Ite, k, 0, &[c, a, b], al.min(bl), ah.max(bh))
    }

    pub fn le0(&mut self, l: &Lin) -> T {
        let mut sum = Sum { t: l.v.iter().map(|x| x.0).collect(), c: vec![l.k] };
        sum.c.extend(l.v.iter().map(|x| x.1));
        self.sum_le0(&mut sum)
    }
    fn sum_le0(&mut self, sum: &mut Sum) -> T {
        let below = self.made.is_some().then(|| Made::Below(sum.to_lin()));
        let r = self.sum_le0_of(sum);
        if let Some(below) = below {
            self.note(below, r);
        }
        r
    }
    fn sum_le0_of(&mut self, sum: &mut Sum) -> T {
        if sum.t.is_empty() {
            return Self::boolean(sum.c[0] <= 0);
        }
        let g = common(&sum.c[1..]);
        let neg = sum.c[1] < 0;
        if g != 1 {
            sum.c[0] = -(-sum.c[0]).div_euclid(g);
            sum.c[1..].iter_mut().for_each(|c| *c /= g);
        }
        if neg {
            sum.c[0] = 1 - sum.c[0];
            sum.c[1..].iter_mut().for_each(|c| *c = -*c);
        }
        let t = self.mk_sum(sum);
        let (lo, hi) = self.range(t);
        let r = if hi <= 0 {
            Self::TRUE
        } else if lo > 0 {
            Self::FALSE
        } else {
            self.intern(Op::Le, K::BOOL, 0, &[t], NEG_INF, INF)
        };
        if neg { self.not(r) } else { r }
    }
    fn const_split(&mut self, a: T, b: T) -> Option<(T, T, T, T)> {
        for (x, y, sw) in [(a, b, false), (b, a, true)] {
            if self.op(x) == Op::Ite && self.as_int(y).is_some() {
                let (c, p, q) = (self.arg(x, 0), self.arg(x, 1), self.arg(x, 2));
                if self.as_int(p).is_some() || self.as_int(q).is_some() {
                    return Some(if sw { (c, y, p, q) } else { (c, p, q, y) });
                }
            }
        }
        None
    }
    pub fn le(&mut self, a: T, b: T) -> T {
        let r = self.le_of(a, b);
        if self.made.is_some() {
            self.note(Made::Le(a, b), r);
        }
        r
    }
    fn le_of(&mut self, a: T, b: T) -> T {
        if let Some((c, x, y, z)) = self.const_split(a, b) {
            let (p, q) = if self.op(a) == Op::Ite && self.as_int(b).is_some() { (self.le(x, z), self.le(y, z)) } else { (self.le(x, y), self.le(x, z)) };
            return self.ite(c, p, q);
        }
        let (ra, rb) = (self.range(a), self.range(b));
        if ra.1 <= rb.0 && ra.1 < INF && rb.0 > NEG_INF {
            return Self::TRUE;
        }
        if ra.0 > rb.1 && ra.0 > NEG_INF && rb.1 < INF {
            return Self::FALSE;
        }
        let mut sum = std::mem::take(&mut self.sum);
        let r = if self.sum_of(a, -1, b, &mut sum).is_some() {
            self.sum_le0(&mut sum)
        } else {
            let d = self.sub(a, b);
            self.intern(Op::Le, K::BOOL, 0, &[d], NEG_INF, INF)
        };
        self.sum = sum;
        r
    }
    pub fn lt(&mut self, a: T, b: T) -> T {
        let a = self.add_k(a, 1);
        self.le(a, b)
    }
    pub fn eq_raw(&mut self, a: T, b: T) -> T {
        if a == b {
            return Self::TRUE;
        }
        self.intern(Op::Eq, K::BOOL, 0, &[a.min(b), a.max(b)], NEG_INF, INF)
    }
    pub fn comparable(&self, a: T, b: T) -> bool {
        let (na, nb) = (self.node(a), self.node(b));
        let alike = na.op == Op::Mk && nb.op == Op::Mk && na.payload >> 32 == nb.payload >> 32 && na.len == nb.len;
        a == b || na.sort == nb.sort && (!alike || (0..na.len as usize).all(|i| self.comparable(self.arg(a, i), self.arg(b, i))))
    }
    pub fn eq(&mut self, a: T, b: T) -> T {
        let r = self.eq_of(a, b);
        if self.made.is_some() {
            self.note(Made::Of(Op::Eq, K::BOOL, 0, vec![a, b]), r);
        }
        r
    }
    fn eq_of(&mut self, a: T, b: T) -> T {
        if a == b {
            return Self::TRUE;
        }
        debug_assert_eq!(self.sort(a), self.sort(b));
        match self.sort(a) {
            Sort::Bool => self.iff(a, b),
            Sort::Int => {
                let (ra, rb) = (self.range(a), self.range(b));
                if ra.1 < rb.0 || rb.1 < ra.0 {
                    return Self::FALSE;
                }
                if let Some((c, x, y, z)) = self.const_split(a, b) {
                    let (p, q) = if self.op(a) == Op::Ite && self.as_int(b).is_some() { (self.eq(x, z), self.eq(y, z)) } else { (self.eq(x, y), self.eq(x, z)) };
                    return self.ite(c, p, q);
                }
                let Some(l) = self.lin(a).add_scaled(-1, &self.lin(b)) else { return self.eq_raw(a, b) };
                if l.v.is_empty() {
                    return Self::boolean(l.k == 0);
                }
                let g = common(&l.v.iter().map(|x| x.1).collect::<Vec<_>>());
                if g != 1 && l.k % g != 0 {
                    return Self::FALSE;
                }
                let g = if l.v[0].1 < 0 { -g } else { g };
                let pos = Lin { k: 0, v: l.v.iter().filter(|x| x.1 / g > 0).map(|x| (x.0, x.1 / g)).collect() };
                let neg = Lin { k: -l.k / g, v: l.v.iter().filter(|x| x.1 / g < 0).map(|x| (x.0, -x.1 / g)).collect() };
                let (p, n) = (self.mk_lin(&pos), self.mk_lin(&neg));
                self.eq_raw(p, n)
            }
            Sort::Val => {
                let (na, nb) = (self.node(a), self.node(b));
                if na.op == Op::Mk && nb.op == Op::Mk {
                    if na.payload >> 32 != nb.payload >> 32 || na.len != nb.len {
                        return Self::FALSE;
                    }
                    let v: Vec<T> = (0..na.len as usize)
                        .map(|i| {
                            let (x, y) = (self.arg(a, i), self.arg(b, i));
                            self.eq(x, y)
                        })
                        .collect();
                    return self.and(&v);
                }
                if na.op == Op::Str && nb.op == Op::Str {
                    return Self::FALSE;
                }
                self.eq_raw(a, b)
            }
        }
    }

    pub fn forall(&mut self, vars: &[T], body: T) -> T {
        let Some(r) = self.forall_of(vars, body) else {
            return self.sym(K::BOOL, dream_base::sym::EMPTY);
        };
        if self.made.is_some() {
            self.note(Made::ForAll(vars.to_vec(), body), r);
        }
        r
    }
    fn forall_of(&mut self, vars: &[T], body: T) -> Option<T> {
        if body == Self::TRUE || body == Self::FALSE && vars.is_empty() {
            return Some(body);
        }
        let base = self.node(body).height as u32;
        if base as usize + vars.len() > 200 {
            return None;
        }
        let map: Vec<(T, T)> = vars.iter().enumerate().map(|(i, v)| (*v, self.bvar(base + i as u32, self.node(*v).k))).collect();
        let mut parts = vec![self.replace(body, &map)];
        for (v, bound) in map {
            let (lo, hi) = if self.sort(v) == Sort::Int { self.range(v) } else { (NEG_INF, INF) };
            for (limit, end) in [(lo, NEG_INF), (hi, INF)] {
                if limit != end {
                    let limit = self.int(limit);
                    let inside = if end == INF { self.le(bound, limit) } else { self.le(limit, bound) };
                    parts.push(self.not(inside));
                }
            }
        }
        let b = if parts.len() == 1 { parts[0] } else { self.or(&parts) };
        Some(self.intern(Op::Forall, K::BOOL, base as u64 | (vars.len() as u64) << 8, &[b], NEG_INF, INF))
    }
    pub fn forall_shape(&self, t: T) -> (u32, u32) {
        let p = self.payload(t);
        (p as u8 as u32, (p >> 8) as u8 as u32)
    }
    pub fn instantiate(&mut self, f: T, ts: &[T]) -> T {
        let r = self.instantiate_of(f, ts);
        if self.made.is_some() {
            self.note(Made::Instance(f, ts.to_vec()), r);
        }
        r
    }
    fn instantiate_of(&mut self, f: T, ts: &[T]) -> T {
        let (base, n) = self.forall_shape(f);
        debug_assert_eq!(n as usize, ts.len());
        let body = self.arg(f, 0);
        let map: Vec<(T, T)> = ts.iter().zip(0..).map(|(t, i)| {
            let k = self.kind_of_bvar(f, i);
            (self.bvar(base + i, k), *t)
        }).collect();
        debug_assert!(ts.iter().all(|t| self.node(*t).free == 0));
        self.substitute(body, &map, Some(base as u8))
    }
    pub fn bvar_kinds(&self, f: T) -> Vec<K> {
        let (base, n) = self.forall_shape(f);
        let mut out = vec![K::MATH; n as usize];
        let mut seen = dream_base::FxHashSet::default();
        let mut stack = vec![self.arg(f, 0)];
        while let Some(t) = stack.pop() {
            let nd = self.node(t);
            if nd.free as u32 <= base || !seen.insert(t) {
                continue;
            }
            if nd.op == Op::BVar && (base..base + n).contains(&(nd.payload as u32)) {
                out[nd.payload as usize - base as usize] = nd.k;
            }
            stack.extend_from_slice(self.args(t));
        }
        out
    }
    fn kind_of_bvar(&mut self, f: T, i: u32) -> K {
        if !self.bound.contains_key(&f) {
            let kinds = self.bvar_kinds(f);
            self.bound.insert(f, kinds);
        }
        self.bound[&f][i as usize]
    }
    pub fn choice(&mut self, f: T, i: u32) -> T {
        let k = self.kind_of_bvar(f, i);
        self.intern(Op::Choice, k, i as u64, &[f], NEG_INF, INF)
    }

    fn through(&mut self, op: Op, of: u64, k: K, x: T, side: impl Fn(&mut Arena, T) -> T) -> T {
        if let Some(known) = self.through.get(&(op, of, k, x)) {
            return *known;
        }
        let (c, a, b) = (self.arg(x, 0), self.arg(x, 1), self.arg(x, 2));
        let (a, b) = (side(self, a), side(self, b));
        let r = self.ite(c, a, b);
        self.through.insert((op, of, k, x), r);
        r
    }
    pub fn tag(&mut self, x: T, n: u32) -> T {
        let r = self.tag_of(x, n);
        if self.made.is_some() {
            self.note(Made::Of(Op::Tag, K::MATH, n as u64, vec![x]), r);
        }
        r
    }
    fn tag_of(&mut self, x: T, n: u32) -> T {
        if n <= 1 {
            return self.int(0);
        }
        match self.op(x) {
            Op::Mk => return self.int((self.payload(x) >> 32) as i128),
            Op::Ite if [1, 2].iter().any(|&j| matches!(self.op(self.arg(x, j)), Op::Mk | Op::Upd | Op::Ite)) => {
                return self.through(Op::Tag, n as u64, K::MATH, x, |t, side| t.tag(side, n));
            }
            Op::Upd => {
                let y = self.arg(x, 0);
                return self.tag(y, n);
            }
            _ => {}
        }
        self.tag_raw(x, n)
    }
    pub fn tag_raw(&mut self, x: T, n: u32) -> T {
        self.intern(Op::Tag, K::MATH, n as u64, &[x], 0, n as i128 - 1)
    }
    pub fn mk(&mut self, variant: u32, nvariants: u32, fields: &[T]) -> T {
        self.intern(Op::Mk, K::VAL, (variant as u64) << 32 | nvariants as u64, fields, NEG_INF, INF)
    }
    pub fn mk_shape(&self, t: T) -> (u32, u32) {
        let p = self.payload(t);
        ((p >> 32) as u32, p as u32)
    }
    pub fn fld_raw(&mut self, variant: u32, i: u32, x: T, k: K) -> T {
        let Kind { lo, hi, .. } = self.kind(k);
        self.intern(Op::Fld, k, (variant as u64) << 32 | i as u64, &[x], lo, hi)
    }
    pub fn fld(&mut self, variant: u32, i: u32, x: T, k: K) -> T {
        let r = self.fld_of(variant, i, x, k);
        if self.made.is_some() {
            self.note(Made::Of(Op::Fld, k, (variant as u64) << 32 | i as u64, vec![x]), r);
        }
        r
    }
    fn fld_of(&mut self, variant: u32, i: u32, mut x: T, k: K) -> T {
        while self.op(x) == Op::Upd {
            if self.payload(x) == (variant as u64) << 32 | i as u64 {
                return self.arg(x, 1);
            }
            x = self.arg(x, 0);
        }
        match self.op(x) {
            Op::Mk if (self.payload(x) >> 32) as u32 == variant => return self.arg(x, i as usize),
            Op::Ite if [1, 2].iter().any(|&j| matches!(self.op(self.arg(x, j)), Op::Mk | Op::Upd | Op::Ite)) => {
                return self.through(Op::Fld, (variant as u64) << 32 | i as u64, k, x, |t, side| t.fld(variant, i, side, k));
            }
            _ => {}
        }
        self.fld_raw(variant, i, x, k)
    }
    pub fn upd(&mut self, i: u32, x: T, v: T) -> T {
        let r = self.upd_of(i, x, v);
        if self.made.is_some() {
            self.note(Made::Of(Op::Upd, K::VAL, i as u64, vec![x, v]), r);
        }
        r
    }
    fn upd_of(&mut self, i: u32, x: T, v: T) -> T {
        if self.op(x) == Op::Mk {
            assert_eq!(self.payload(x), 1, "only what has one shape is changed in a part");
            let mut f = self.args(x).to_vec();
            f[i as usize] = v;
            return self.mk(0, 1, &f);
        }
        let place = i as u64;
        if self.op(v) == Op::Fld && self.payload(v) == place && self.arg(v, 0) == x {
            return x;
        }
        if self.op(x) == Op::Upd {
            let (y, other, w) = (self.arg(x, 0), self.payload(x), self.arg(x, 1));
            if other == place {
                return self.upd_of(i, y, v);
            }
            if place < other {
                let z = self.upd_of(i, y, v);
                return self.intern(Op::Upd, self.node(x).k, other, &[z, w], NEG_INF, INF);
            }
        }
        self.intern(Op::Upd, self.node(x).k, place, &[x, v], NEG_INF, INF)
    }

    pub fn len_raw(&mut self, s: T) -> T {
        let (lo, hi) = (0, dream_base::word::longest());
        self.intern(Op::Len, K::LEN, 0, &[s], lo, hi)
    }
    pub fn seq_len(&mut self, s: T) -> T {
        let r = self.seq_len_of(s);
        if self.made.is_some() {
            self.note(Made::Of(Op::Len, K::LEN, 0, vec![s]), r);
        }
        r
    }
    fn seq_len_of(&mut self, s: T) -> T {
        match self.op(s) {
            Op::Store => {
                let a = self.arg(s, 0);
                self.seq_len(a)
            }
            Op::Cat => self.length_of_both(s, false),
            Op::Lit => self.int(self.args(s).len() as i128),
            Op::Str => {
                let n = Symbol(self.payload(s) as u32).as_str().len();
                self.int(n as i128)
            }
            Op::Ite => self.through(Op::Len, 0, K::MATH, s, |t, side| t.seq_len(side)),
            _ => self.len_raw(s),
        }
    }
    pub fn seq_len_valid(&mut self, s: T) -> T {
        let r = self.seq_len_valid_of(s);
        if self.made.is_some() {
            self.note(Made::LenValid(s), r);
        }
        r
    }
    fn seq_len_valid_of(&mut self, s: T) -> T {
        match self.op(s) {
            Op::Sub => {
                let (l, h) = (self.arg(s, 1), self.arg(s, 2));
                self.sub(h, l)
            }
            Op::Rep => self.arg(s, 1),
            Op::Store => {
                let a = self.arg(s, 0);
                self.seq_len_valid(a)
            }
            Op::Cat => self.length_of_both(s, true),
            _ => self.seq_len(s),
        }
    }
    fn length_of_both(&mut self, s: T, is_valid: bool) -> T {
        if let Some(known) = self.lengths.get(&(s, is_valid)).filter(|_| self.made.is_none()) {
            return *known;
        }
        let [a, b] = [0, 1].map(|i| {
            let part = self.arg(s, i);
            if is_valid { self.seq_len_valid(part) } else { self.seq_len(part) }
        });
        let both = self.add(a, b);
        self.lengths.insert((s, is_valid), both);
        both
    }
    pub fn is_seq(&self, t: T) -> bool {
        let k = self.node(t).k;
        k == K::SEQ || self.kind(k).elem != K::VAL
    }
    pub fn elem_kind(&self, s: T) -> K {
        self.kind(self.node(s).k).elem
    }
    pub fn sel(&mut self, s: T, i: T) -> T {
        let r = self.sel_of(s, i);
        if self.made.is_some() {
            self.note(Made::Of(Op::Sel, self.elem_kind(s), 0, vec![s, i]), r);
        }
        r
    }
    fn sel_of(&mut self, s: T, i: T) -> T {
        if let Some(k) = self.as_int(i) {
            if self.op(s) == Op::Lit && k >= 0 && (k as usize) < self.args(s).len() {
                return self.arg(s, k as usize);
            }
            if self.op(s) == Op::Str && k >= 0 {
                let b = Symbol(self.payload(s) as u32).as_str().as_bytes().get(k as usize).copied();
                if let Some(b) = b {
                    return self.int(b as i128);
                }
            }
        }
        let k = self.elem_kind(s);
        let Kind { mut lo, mut hi, .. } = self.kind(k);
        let known = match self.op(s) {
            Op::Str => Symbol(self.payload(s) as u32).as_str().bytes().fold(Some((0, 0)), |r: Option<(i128, i128)>, b| r.map(|r| (0, r.1.max(b as i128)))),
            Op::Lit | Op::Sel => self.numbers_in(s, 1, &mut 512),
            _ => None,
        };
        if let Some(r) = known {
            (lo, hi) = (lo.max(r.0), hi.min(r.1));
        }
        self.intern(Op::Sel, k, 0, &[s, i], lo, hi)
    }
    fn numbers_in(&self, t: T, levels: u32, left: &mut u32) -> Option<(i128, i128)> {
        if levels == 0 {
            *left = left.checked_sub(1)?;
            return self.as_int(t).map(|v| (v, v));
        }
        match self.op(t) {
            Op::Sel if levels < 4 => self.numbers_in(self.arg(t, 0), levels + 1, left),
            Op::Lit => self.args(t).iter().try_fold((0, 0), |(l, h), a| self.numbers_in(*a, levels - 1, left).map(|(x, y)| (l.min(x), h.max(y)))),
            Op::Rep => self.numbers_in(self.arg(t, 0), levels - 1, left).map(|(x, y)| (x.min(0), y.max(0))),
            _ => None,
        }
    }
    pub fn is_table(&self, t: T) -> bool {
        match self.op(t) {
            Op::Lit => self.args(t).iter().all(|a| self.as_int(*a).is_some() || self.is_table(*a)),
            Op::Rep => self.as_int(self.arg(t, 0)).is_some() || self.is_table(self.arg(t, 0)),
            _ => false,
        }
    }
    pub fn sel_valid(&mut self, s: T, i: T) -> T {
        let r = self.sel_valid_of(s, i);
        if self.made.is_some() {
            self.note(Made::SelValid(s, i), r);
        }
        r
    }
    fn sel_valid_of(&mut self, s: T, i: T) -> T {
        match self.op(s) {
            Op::Store => {
                let (a, j, v) = (self.arg(s, 0), self.arg(s, 1), self.arg(s, 2));
                if j == i {
                    return v;
                }
                if self.eq(i, j) == Self::FALSE {
                    return self.sel_valid(a, i);
                }
            }
            Op::Sub => {
                let (a, l) = (self.arg(s, 0), self.arg(s, 1));
                let j = self.add(i, l);
                return self.sel_valid(a, j);
            }
            Op::Rep => return self.arg(s, 0),
            _ => {}
        }
        self.sel(s, i)
    }
    pub fn store(&mut self, s: T, i: T, v: T) -> T {
        let r = self.store_of(s, i, v);
        if self.made.is_some() {
            self.note(Made::Of(Op::Store, K::SEQ, 0, vec![s, i, v]), r);
        }
        r
    }
    fn store_of(&mut self, s: T, i: T, v: T) -> T {
        if self.op(s) == Op::Store && self.arg(s, 1) == i {
            let a = self.arg(s, 0);
            return self.store(a, i, v);
        }
        self.intern(Op::Store, self.node(s).k, 0, &[s, i, v], NEG_INF, INF)
    }
    pub fn sub_seq(&mut self, s: T, lo: T, hi: T) -> T {
        self.intern(Op::Sub, self.node(s).k, 0, &[s, lo, hi], NEG_INF, INF)
    }
    pub fn split_seq(&mut self, s: T, to: T, from: T) -> (T, T) {
        let (z, n) = (self.int(0), self.seq_len(s));
        (self.sub_seq(s, z, to), self.sub_seq(s, from, n))
    }
    pub fn cat(&mut self, a: T, b: T) -> T {
        let r = self.cat_of(a, b);
        if self.made.is_some() {
            self.note(Made::Of(Op::Cat, K::SEQ, 0, vec![a, b]), r);
        }
        r
    }
    fn cat_of(&mut self, a: T, b: T) -> T {
        if self.op(a) == Op::Lit && self.args(a).is_empty() {
            return b;
        }
        if self.op(b) == Op::Lit && self.args(b).is_empty() {
            return a;
        }
        self.intern(Op::Cat, self.node(a).k, 0, &[a, b], NEG_INF, INF)
    }
    pub fn rep(&mut self, v: T, n: T, k: K) -> T {
        self.intern(Op::Rep, k, 0, &[v, n], NEG_INF, INF)
    }
    pub fn lit(&mut self, elems: &[T], k: K) -> T {
        self.intern(Op::Lit, k, 0, elems, NEG_INF, INF)
    }
    pub fn str_lit(&mut self, s: Symbol) -> T {
        self.intern(Op::Str, K::STR, s.0 as u64, &[], NEG_INF, INF)
    }
    pub fn app(&mut self, f: u64, args: &[T], k: K) -> T {
        let Kind { lo, hi, .. } = self.kind(k);
        self.intern(Op::App, k, f, args, lo, hi)
    }
    pub fn diff(&mut self, a: T, b: T) -> T {
        self.intern(Op::Diff, K::MATH, 0, &[a.min(b), a.max(b)], NEG_INF, INF)
    }
    pub fn cnt(&mut self, s: T, w: T) -> T {
        self.intern(Op::Cnt, K::NAT, 0, &[s, w], 0, INF)
    }
    pub fn idx(&mut self, s: T, w: T) -> T {
        self.intern(Op::Idx, K::MATH, 0, &[s, w], NEG_INF, INF)
    }
    pub fn rank(&mut self, key: u64, x: T) -> T {
        let r = self.rank_of(key, x);
        if self.made.is_some() {
            self.note(Made::Of(Op::Rank, K::MATH, key, vec![x]), r);
        }
        r
    }
    fn rank_of(&mut self, key: u64, x: T) -> T {
        match self.sort(x) {
            Sort::Int => x,
            Sort::Bool => {
                let (o, z) = (self.int(1), self.int(0));
                self.ite(x, o, z)
            }
            Sort::Val => self.intern(Op::Rank, K::MATH, key, &[x], NEG_INF, INF),
        }
    }
    pub fn sorted(&mut self, key: u64, s: T) -> T {
        self.intern(Op::Sorted, K::BOOL, key, &[s], NEG_INF, INF)
    }
    pub fn perm(&mut self, a: T, b: T) -> T {
        let r = self.perm_of(a, b);
        if self.made.is_some() {
            self.note(Made::Of(Op::Perm, K::BOOL, 0, vec![a, b]), r);
        }
        r
    }
    fn perm_of(&mut self, a: T, b: T) -> T {
        if a == b {
            return Self::TRUE;
        }
        self.intern(Op::Perm, K::BOOL, 0, &[a.min(b), a.max(b)], NEG_INF, INF)
    }
    pub fn witness(&mut self, perm: T) -> T {
        let k = self.wide(self.elem_kind(self.arg(perm, 0)));
        self.intern(Op::Wit, k, 0, &[perm], NEG_INF, INF)
    }

    pub fn replace(&mut self, t: T, map: &[(T, T)]) -> T {
        let r = self.replace_of(t, map);
        if self.made.is_some() {
            self.note(Made::Swap(t, map.to_vec()), r);
        }
        r
    }
    fn replace_of(&mut self, t: T, map: &[(T, T)]) -> T {
        self.substitute(t, map, None)
    }
    fn substitute(&mut self, t: T, map: &[(T, T)], bound: Option<u8>) -> T {
        let low = map.iter().map(|m| m.0).min().unwrap_or(T(u32::MAX));
        let mut swaps = std::mem::take(&mut self.swaps);
        swaps.start(self.nodes.len(), map);
        let r = self.rebuild(t, low, bound, &mut swaps);
        if swaps.of.len() >= self.swaps.of.len() {
            self.swaps = swaps;
        }
        r
    }
    fn rebuild(&mut self, t: T, low: T, bound: Option<u8>, swaps: &mut Swaps) -> T {
        if t < low {
            return t;
        }
        if let Some(r) = swaps.get(t) {
            return r;
        }
        let n = self.node(t);
        if n.len == 0 || bound.is_some_and(|b| n.free <= b) {
            return t;
        }
        let mut few = [T(0); 4];
        let mut many = vec![];
        let (start, len) = (n.start as usize, n.len as usize);
        let to = if len <= few.len() {
            &mut few[..len]
        } else {
            many.resize(len, T(0));
            &mut many[..]
        };
        let mut changed = false;
        for (i, b) in to.iter_mut().enumerate() {
            let a = self.args[start + i];
            *b = self.rebuild(a, low, bound, swaps);
            changed |= a != *b;
        }
        let r = if changed { self.remake(t, to) } else { t };
        swaps.put(t, r);
        r
    }
    pub fn again(&mut self, t: T) -> T {
        let a = match self.op(t) {
            Op::Not | Op::And | Op::Or => self.args(t).to_vec().into_iter().map(|x| self.again(x)).collect(),
            Op::Le => self.args(t).to_vec(),
            _ => return t,
        };
        self.remake(t, &a)
    }
    pub fn remake(&mut self, t: T, a: &[T]) -> T {
        let r = self.remake_of(t, a);
        if self.made.is_some() {
            self.note(Made::Again(t, a.to_vec()), r);
        }
        r
    }
    fn rest_of(&mut self, t: T) -> Option<(usize, T)> {
        let args = self.args(t).to_vec();
        args.into_iter().enumerate().find_map(|(i, x)| {
            let c = self.lin_coefs(t)[i];
            if c >= 0 || self.op(x) != Op::Div || self.as_int(self.arg(x, 1)) != Some(-c) {
                return None;
            }
            (self.combine(t, -c, x) == self.arg(x, 0)).then(|| (i, self.arg(x, 1)))
        })
    }
    fn remake_of(&mut self, t: T, a: &[T]) -> T {
        let n = self.node(t);
        match n.op {
            Op::Lin => {
                let rest = self.rest_of(t);
                let k = self.lin_const(t);
                let mut acc = self.int(k);
                for (i, x) in a.iter().enumerate().filter(|p| rest.is_none_or(|r| r.0 != p.0)) {
                    let c = self.lin_coefs(t)[i];
                    acc = self.combine(acc, c, *x);
                }
                match rest {
                    Some((_, by)) => self.rem(acc, by),
                    None => acc,
                }
            }
            Op::Mul => a[1..].iter().fold(a[0], |x, y| self.mul(x, *y)),
            Op::Div => self.div(a[0], a[1]),
            Op::Rem => self.rem(a[0], a[1]),
            Op::Wrap => self.wrap(int_ty_of(n.payload), a[0]),
            Op::BitAnd | Op::BitOr | Op::BitXor | Op::Shl | Op::Shr => self.bit(n.op, a[0], a[1]),
            Op::Not => self.not(a[0]),
            Op::And | Op::Or => self.junction(n.op, a),
            Op::Iff => self.iff(a[0], a[1]),
            Op::Ite => self.ite(a[0], a[1], a[2]),
            Op::Le => {
                let z = self.int(0);
                self.le(a[0], z)
            }
            Op::Eq => self.eq(a[0], a[1]),
            Op::Tag => self.tag(a[0], n.payload as u32),
            Op::Fld => self.fld((n.payload >> 32) as u32, n.payload as u32, a[0], n.k),
            Op::Upd => self.upd(n.payload as u32, a[0], a[1]),
            Op::Len => self.seq_len(a[0]),
            Op::Sel => self.sel(a[0], a[1]),
            Op::Store => self.store(a[0], a[1], a[2]),
            Op::Cat => self.cat(a[0], a[1]),
            Op::Diff => self.diff(a[0], a[1]),
            Op::Rank => self.rank(n.payload, a[0]),
            Op::Perm => self.perm(a[0], a[1]),
            Op::Big => {
                let c = self.as_int(a[1]).unwrap_or(0);
                self.combine(a[0], c, a[2])
            }
            Op::Forall => {
                if a[0] == Self::TRUE {
                    return a[0];
                }
                let (lo, hi) = (NEG_INF, INF);
                self.intern(Op::Forall, K::BOOL, n.payload, a, lo, hi)
            }
            Op::App => {
                let Kind { lo, hi, .. } = self.kind(n.k);
                self.intern(Op::App, n.k, n.payload, a, lo, hi)
            }
            _ => {
                let (lo, hi) = self.range(t);
                self.intern(n.op, n.k, n.payload, a, lo, hi)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_part_of_what_is_past_the_largest_number() {
        let mut ar = Arena::new();
        let (x, y) = (ar.sym(K::NAT, Symbol::intern("x")), ar.sym(K::NAT, Symbol::intern("y")));
        let (a, b) = (ar.add_k(x, 1 << 64), ar.add_k(y, 1 << 64));
        let (product, by) = (ar.mul(a, b), ar.int(1 << 20));
        assert_eq!(ar.range(product).0, INF - 1);
        let part = ar.div(product, by);
        assert!(ar.range(part).0 <= 1 << 108 && ar.range(part).1 == INF, "{:?}", ar.range(part));
        let minus = ar.neg(b);
        let product = ar.mul(a, minus);
        let part = ar.div(product, by);
        assert!(ar.range(part).1 >= -(1 << 108) && ar.range(part).0 == NEG_INF, "{:?}", ar.range(part));
    }
    #[test]
    fn what_is_left_of_a_part_without_a_largest_size() {
        let mut ar = Arena::new();
        let [x, y] = ["x", "y"].map(|n| ar.sym(K::NAT, Symbol::intern(n)));
        let by = ar.add_k(y, 1);
        let left = ar.rem(x, by);
        assert_eq!(ar.range(left), (0, INF));
        let minus = ar.neg(x);
        let left = ar.rem(minus, by);
        assert_eq!(ar.range(left), (NEG_INF, 0));
    }
    #[test]
    fn a_part_that_is_one_only_at_the_edge() {
        let mut ar = Arena::new();
        let x = ar.sym(K::int(IntTy::U64), Symbol::intern("x"));
        let [u, v] = ["u", "v"].map(|n| ar.sym(K::NAT, Symbol::intern(n)));
        let (u, v) = (ar.add_k(u, 1 << 126), ar.add_k(v, 1 << 126));
        let by = ar.add(u, v);
        let less = ar.scale(-(1 << 63), x);
        let less = ar.add_k(less, 1 - (1 << 63));
        assert_eq!((ar.range(less).0, ar.range(by).0), (-INF, INF - 1));
        let part = ar.div(less, by);
        assert_eq!(ar.range(part), (-1, 0));
    }
    #[test]
    fn less_than_the_largest_number_by_nothing() {
        let mut ar = Arena::new();
        let from = |ar: &mut Arena| {
            let x = ar.sym(K::NAT, Symbol::intern("x"));
            ar.add_k(x, 1 << 63)
        };
        let [a, b, c, d] = [0; 4].map(|_| from(&mut ar));
        let (p, q) = (ar.mul(a, b), ar.mul(c, d));
        let sum = ar.add(p, q);
        let sum = ar.add_k(sum, -1);
        assert_eq!(ar.range(sum).0, INF - 1);
        let minus = ar.neg(sum);
        assert!(ar.range(minus).1 > NEG_INF, "{:?}", ar.range(minus));
        let by = ar.int(1 << 10);
        let part = ar.div(minus, by);
        assert!(ar.range(part).1 >= 1 - (1 << 117), "{:?}", ar.range(part));
    }
    #[test]
    fn a_product_of_exactly_the_least_number() {
        let mut ar = Arena::new();
        let (x, y) = (ar.sym(K::MATH, Symbol::intern("x")), ar.sym(K::MATH, Symbol::intern("y")));
        let (a, b) = (ar.add_k(x, -(1 << 63)), ar.add_k(y, 1 << 64));
        let product = ar.mul(a, b);
        assert_eq!(ar.op(product), Op::Mul);
        assert_eq!(Lin::sum(i128::MIN, vec![]), None);
        assert_eq!(Lin::sum(0, vec![(x, i128::MIN)]), None);
        assert_eq!(Lin::konst(i128::MIN).add_scaled(1, &Lin::konst(0)), None);
    }
}
