use crate::pm::ModCx;
use crate::summary::{Range, Touch};
use dream_base::{BitSet, FxHashMap, List};
use dream_ir::cfg::Cfg;
use dream_ir::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Root {
    Unknown,
    Param(u32),
    Slot(Slot),
    Global(GlobalId),
}

#[derive(Clone, Copy, Debug)]
pub struct Place {
    pub ptr: Value,
    pub off: i64,
    pub size: u64,
    pub alias: AliasId,
    pub frozen: bool,
    pub private: bool,
    pub apart: bool,
    context: bool,
    noalias: bool,
    fixed: bool,
    narrow: bool,
    scale: u32,
    root: Root,
    base: Value,
    index: Value,
    at: i64,
    from_root: i64,
    span: Option<(i64, i64)>,
}
pub const UNBOUNDED: u64 = u64::MAX;

const WORDS: u64 = 1 << 32;
const NEAR: i64 = 1 << 30;

fn apart(narrow: bool, a: i64, an: u64, b: i64, bn: u64) -> bool {
    let (d, first, second) = if a <= b { (b.wrapping_sub(a) as u64, an, bn) } else { (a.wrapping_sub(b) as u64, bn, an) };
    if narrow { d % WORDS >= first && WORDS - d % WORDS >= second } else { d >= first }
}

pub struct Effects {
    pub reads: Touch,
    pub writes: Touch,
    pub args: Vec<(usize, Place)>,
}

#[derive(Clone, Default)]
pub struct Reach {
    anything: bool,
    places: Vec<Place>,
}
impl Reach {
    pub fn is_nothing(&self) -> bool {
        !self.anything && self.places.is_empty()
    }
    pub fn changes(&self, f: &Function, read: &Reach) -> bool {
        let open = |r: &Reach| r.anything || r.places.iter().any(|p| !p.private && !p.frozen);
        self.anything && open(read) || read.anything && open(self) || read.places.iter().filter(|r| !r.frozen).any(|r| self.places.iter().any(|w| may_meet(f, w, r)))
    }
}

struct Group {
    like: Place,
    members: Vec<u64>,
}

const FEW: usize = 64;

#[derive(Default)]
struct Line {
    sorted: Vec<(i64, u32)>,
    longest: u64,
    members: Vec<u64>,
}
fn on_the_line(narrow: bool, at: i64) -> i64 {
    if narrow { at as u32 as i64 } else { at }
}
impl Line {
    fn push(&mut self, p: &Place, at: i64, l: u32) {
        self.sorted.push((on_the_line(p.narrow, at), l));
        self.longest = self.longest.max(p.size);
    }
    fn settle(&mut self, words: usize) {
        if self.sorted.len() > FEW {
            self.sorted.sort_unstable();
            self.members.resize(words, 0);
            self.sorted.iter().for_each(|(_, l)| put(&mut self.members, *l, true));
        }
    }
    fn near(&self, p: &Place, at: i64) -> impl Iterator<Item = u32> {
        let (at, all) = (on_the_line(p.narrow, at) as i128, &self.sorted[..]);
        let within = |from: i128, to: i128| &all[all.partition_point(|a| (a.0 as i128) < from)..all.partition_point(|a| a.0 as i128 <= to)];
        let is_long = p.narrow && (p.size as u128 + self.longest as u128) >= WORDS as u128 / 2;
        let turn = WORDS as i128;
        let parts = if self.members.is_empty() || is_long {
            [all, &[], &[]]
        } else {
            let (from, to) = (at - self.longest as i128, at + p.size as i128);
            if p.narrow { [within(from, to), within(from + turn, to + turn), within(from - turn, to - turn)] } else { [within(from, to), &[], &[]] }
        };
        parts.into_iter().flatten().map(|a| a.1)
    }
    fn leave(&self, row: &mut [u64]) {
        if self.members.is_empty() {
            self.sorted.iter().for_each(|(_, l)| put(row, *l, false));
        } else {
            row.iter_mut().zip(&self.members).for_each(|(r, m)| *r &= !m);
        }
    }
}

pub struct Overlaps {
    pub words: usize,
    places: Vec<Place>,
    groups: Vec<Group>,
    fixed: FxHashMap<Root, Line>,
    loose: FxHashMap<Root, Vec<u32>>,
    by_base: FxHashMap<(Value, Value, u32), Line>,
    frozen: Vec<u64>,
    shared: Vec<u64>,
}

fn put(row: &mut [u64], l: u32, on: bool) {
    let (word, bit) = (&mut row[l as usize / 64], l % 64);
    *word = *word & !(1 << bit) | (on as u64) << bit;
}

impl Overlaps {
    pub fn new(places: Vec<Place>) -> Overlaps {
        let words = places.len().div_ceil(64);
        let mut o = Overlaps { words, places, groups: vec![], fixed: FxHashMap::default(), loose: FxHashMap::default(), by_base: FxHashMap::default(), frozen: vec![0; words], shared: vec![0; words] };
        let mut groups: FxHashMap<(Root, AliasId, bool), usize> = FxHashMap::default();
        for (l, p) in o.places.iter().enumerate() {
            let g = *groups.entry((p.root, p.alias, p.apart)).or_insert_with(|| {
                o.groups.push(Group { like: *p, members: vec![0; words] });
                o.groups.len() - 1
            });
            let l = l as u32;
            put(&mut o.groups[g].members, l, true);
            put(&mut o.frozen, l, p.frozen);
            put(&mut o.shared, l, !p.private);
            if p.span.is_some() && p.root != Root::Unknown {
                if p.fixed {
                    o.fixed.entry(p.root).or_default().push(p, p.from_root, l);
                } else {
                    o.loose.entry(p.root).or_default().push(l);
                }
            }
            o.by_base.entry((p.base, p.index, p.scale)).or_default().push(p, p.at, l);
        }
        o.fixed.values_mut().chain(o.by_base.values_mut()).for_each(|line| line.settle(words));
        o
    }
    pub fn shared(&self) -> &[u64] {
        &self.shared
    }
    pub fn thaw(&self, row: &mut [u64]) {
        row.iter_mut().zip(&self.frozen).for_each(|(r, f)| *r &= !f);
    }
    pub fn add(&self, f: &Function, p: &Place, row: &mut [u64]) {
        let (mut few, mut many) = ([0u64; 8], vec![]);
        let own = if self.words <= few.len() {
            &mut few[..self.words]
        } else {
            many.resize(self.words, 0u64);
            &mut many[..]
        };
        for g in self.groups.iter().filter(|g| may_meet(f, p, &g.like)) {
            own.iter_mut().zip(&g.members).for_each(|(o, m)| *o |= m);
        }
        if let Some(line) = self.by_base.get(&(p.base, p.index, p.scale)) {
            let meets = |l: &u32| {
                let q = &self.places[*l as usize];
                own[*l as usize / 64] >> (l % 64) & 1 != 0 && !apart(p.narrow, p.at, p.size, q.at, q.size)
            };
            let met: Vec<u32> = line.near(p, p.at).filter(meets).collect();
            line.leave(own);
            met.into_iter().for_each(|l| put(own, l, true));
        }
        if p.span.is_some() {
            if let Some(line) = self.fixed.get(&p.root) {
                if p.fixed {
                    line.leave(own);
                    for l in line.near(p, p.from_root) {
                        let q = &self.places[l as usize];
                        put(own, l, !apart(p.narrow, p.from_root, p.size, q.from_root, q.size));
                    }
                } else {
                    line.sorted.iter().filter(|(_, l)| p.beyond(&self.places[*l as usize])).for_each(|(_, l)| put(own, *l, false));
                }
            }
            for &l in self.loose.get(&p.root).map_or(&[][..], |v| v) {
                if p.beyond(&self.places[l as usize]) {
                    put(own, l, false);
                }
            }
        }
        row.iter_mut().zip(own).for_each(|(r, o)| *r |= *o);
    }
    pub fn touched(&self, f: &Function, t: Touch, args: &[(usize, Place)], row: &mut [u64]) {
        if t == Touch::Anything {
            row.iter_mut().zip(&self.shared).for_each(|(r, s)| *r |= s);
        }
        args.iter().filter(|(k, _)| t.reaches(*k)).for_each(|(_, whole)| self.add(f, whole, row));
    }
}

pub fn meet(f: &Function, a: &Place, b: &Place) -> bool {
    if a.same_origin(b) {
        return !apart(a.narrow, a.at, a.size, b.at, b.size);
    }
    if a.beyond(b) {
        return false;
    }
    if a.fixed && b.fixed && a.root == b.root && a.root != Root::Unknown {
        return !apart(a.narrow, a.from_root, a.size, b.from_root, b.size);
    }
    may_meet(f, a, b)
}

pub fn overlap_for_sure(a: &Place, b: &Place) -> bool {
    a.same_origin(b) && !apart(false, a.at, a.size, b.at, b.size)
}

impl Place {
    fn beyond(&self, o: &Place) -> bool {
        self.span.zip(o.span).is_some_and(|(a, b)| self.root == o.root && self.root != Root::Unknown && (a.1 <= b.0 || b.1 <= a.0))
    }
    pub fn indexed(&self) -> Option<Value> {
        (self.span.is_none() && self.root != Root::Unknown).then_some(self.index).and_then(|v| v.some())
    }
    pub fn bound(&mut self, base: Option<i64>, least: u64, most: u64) {
        let reach = if self.narrow { NEAR as u64 } else { u64::MAX };
        let end = |k: u64| i64::try_from(k).ok()?.checked_mul(self.scale as i64)?.checked_add(self.at)?.checked_add(base?).filter(|e| e.unsigned_abs() < reach);
        self.span = end(least).zip(end(most).and_then(|e| e.checked_add(i64::try_from(self.size).ok()?)));
    }
    pub fn widen(&mut self, o: &Place) {
        self.span = self.span.zip(o.span).map(|(a, b)| (a.0.min(b.0), a.1.max(b.1)));
    }
    fn same_origin(&self, o: &Place) -> bool {
        self.base == o.base && self.index == o.index && self.scale == o.scale
    }
    pub fn parts(&self) -> (Value, Value, u32, i64) {
        (self.base, self.index, self.scale, self.at)
    }
    pub fn covers(&self, o: &Place) -> bool {
        self.same_origin(o) && self.at <= o.at && o.at + o.size as i64 <= self.at + self.size as i64
    }
}

fn may_meet(f: &Function, a: &Place, b: &Place) -> bool {
    if a.root != b.root {
        let owned = |x: &Place, y: &Place| {
            x.private || x.noalias && y.root != Root::Unknown || matches!((x.root, y.root), (Root::Slot(_), Root::Slot(_) | Root::Global(_) | Root::Param(_)) | (Root::Global(_), Root::Global(_)))
        };
        if owned(a, b) || owned(b, a) || a.apart && b.context || b.apart && a.context {
            return false;
        }
    }
    a.alias.is_none() || b.alias.is_none() || !f.alias_disjoint(a.alias, b.alias, 0)
}

#[derive(Clone, Copy)]
struct Info {
    root: Root,
    off: Option<i64>,
}

pub struct Pointers<'a> {
    pub cx: &'a ModCx<'a>,
    own: Option<(FuncId, u64)>,
    info: Vec<Info>,
    captured_slots: BitSet,
    captured_params: BitSet,
    returned_params: BitSet,
    noalias: u64,
    readonly: u64,
    context: Option<u32>,
}

impl<'a> Pointers<'a> {
    pub fn compute(f: &Function, cfg: &Cfg, cx: &'a ModCx<'a>) -> Pointers<'a> {
        Pointers::with(f, cfg, cx, None)
    }
    pub fn of_recursive(f: &Function, cfg: &Cfg, cx: &'a ModCx<'a>, id: FuncId) -> Pointers<'a> {
        let mut kept = 0;
        loop {
            let p = Pointers::with(f, cfg, cx, Some((id, kept)));
            let now = p.captures(f);
            if now == kept {
                return p;
            }
            kept = now;
        }
    }
    pub fn captures(&self, f: &Function) -> u64 {
        (0..f.sig.params.len().min(64) as u32).filter(|k| self.is_captured(Root::Param(*k))).fold(0, |m, k| m | 1 << k)
    }
    fn with(f: &Function, cfg: &Cfg, cx: &'a ModCx<'a>, own: Option<(FuncId, u64)>) -> Pointers<'a> {
        let flag = |bit: u8| f.sig.params.iter().take(64).enumerate().fold(0u64, |m, (k, p)| m | (p.has(bit) as u64) << k);
        let mut p = Pointers {
            cx,
            own,
            info: vec![Info { root: Root::Unknown, off: None }; f.values.len()],
            captured_slots: BitSet::new(f.slots.len()),
            captured_params: BitSet::new(f.sig.params.len()),
            returned_params: BitSet::new(f.sig.params.len()),
            noalias: flag(Param::NOALIAS),
            readonly: flag(Param::READONLY),
            context: f.sig.params.iter().position(|p| p.has(Param::CTX)).map(|k| k as u32),
        };
        for (k, v) in f.blocks[Function::ENTRY].params.iter().enumerate() {
            if f.ty(*v).is_ptr() {
                p.info[v.0 as usize] = Info { root: Root::Param(k as u32), off: Some(0) };
            }
        }
        for &b in &cfg.rpo {
            for &i in &f.blocks[b].insts {
                let node = &f.insts[i];
                match node.op {
                    Inst::SlotAddr(s, o) => p.info[node.first.0 as usize] = Info { root: Root::Slot(s), off: Some(o as i64) },
                    Inst::GlobalAddr(g, o) => p.info[node.first.0 as usize] = Info { root: Root::Global(g), off: Some(o as i64) },
                    Inst::Addr { base, index, disp, .. } => {
                        let b = p.info[base.0 as usize];
                        p.info[node.first.0 as usize] = Info { root: b.root, off: b.off.filter(|_| index.is_none()).map(|o| f.wrapped(o + disp as i64)) };
                    }
                    Inst::Select(_, x, y) if f.ty(x).is_ptr() => {
                        let (a, b) = (p.info[x.0 as usize], p.info[y.0 as usize]);
                        if a.root == b.root {
                            p.info[node.first.0 as usize] = Info { root: a.root, off: a.off.filter(|_| a.off == b.off) };
                        } else {
                            p.capture(x);
                            p.capture(y);
                        }
                    }
                    Inst::Cast(CastOp::PtrToInt | CastOp::Bitcast, _, x) | Inst::BlackBox(x) | Inst::Splat(_, x) | Inst::Insert(_, x, _) => p.capture(x),
                    Inst::Store(v, ..) | Inst::AtomicStore(v, ..) | Inst::AtomicRmw(_, _, v, _) => p.capture(v),
                    Inst::CmpXchg(_, e, v, _) => {
                        p.capture(e);
                        p.capture(v);
                    }
                    Inst::SwitchStack { save, to, arg, block } => [save, to, arg, block].into_iter().filter(|v| v.is_some()).for_each(|v| p.capture(v)),
                    Inst::Privileged(_, _, a, b) => [a, b].into_iter().for_each(|v| p.capture(v)),
                    Inst::Syscall(l) => f.vals[l].iter().for_each(|v| p.capture(*v)),
                    Inst::Call(c, l) => p.capture_args(f, c, l),
                    _ => {}
                }
            }
            match f.blocks[b].term {
                Term::Invoke { callee, args, .. } | Term::TailCall(callee, args) => p.capture_args(f, callee, args),
                Term::Ret(l) | Term::Fail(l) => {
                    for v in &f.vals[l] {
                        match p.root(*v) {
                            Root::Param(k) => _ = p.returned_params.insert(k as usize),
                            _ => p.capture(*v),
                        }
                    }
                }
                _ => {}
            }
            f.successors(b, |t| f.vals[t.args].iter().for_each(|v| p.capture(*v)));
        }
        p
    }
    fn capture(&mut self, v: Value) {
        match self.info[v.0 as usize].root {
            Root::Slot(s) => {
                self.captured_slots.insert(s.0 as usize);
            }
            Root::Param(k) => {
                self.captured_params.insert(k as usize);
            }
            _ => {}
        }
    }
    fn capture_args(&mut self, f: &Function, c: Callee, l: List<Value>) {
        let mask = match c {
            Callee::Func(g) => self.own.filter(|o| o.0 == g).map_or_else(|| self.cx.summary(g).captures, |o| o.1),
            Callee::Indirect(..) => u64::MAX,
        };
        for (k, v) in f.vals[l].iter().enumerate() {
            if k >= 64 || mask >> k & 1 != 0 {
                self.capture(*v);
            }
        }
    }

    pub fn root(&self, v: Value) -> Root {
        self.info.get(v.0 as usize).map_or(Root::Unknown, |i| i.root)
    }
    pub fn offset(&self, v: Value) -> Option<i64> {
        self.info.get(v.0 as usize).and_then(|i| i.off)
    }
    pub fn place(&self, f: &Function, ptr: Value, off: i64, size: u64, mem: Mem) -> Place {
        let root = self.root(ptr);
        let frozen = mem.has(Mem::INVARIANT)
            || match root {
                Root::Param(k) => k < 64 && self.readonly >> k & 1 != 0,
                Root::Global(g) => !self.cx.m.globals[g].writable,
                _ => false,
            };
        let (mut base, mut index, mut scale, mut at) = (ptr, Value::NONE, 1, off);
        while let Some(Inst::Addr { base: b, index: i, scale: s, disp }) = f.def_inst(base) {
            if i.is_some() {
                if index.is_some() {
                    break;
                }
                (index, scale) = (i, s);
            }
            base = b;
            at += disp as i64;
        }
        let from_root = self.offset(ptr);
        let narrow = f.counts_in_words();
        let span = from_root.and_then(|o| o.checked_add(off)).filter(|o| !narrow || (-NEAR..NEAR).contains(o)).and_then(|o| Some((o, o.checked_add(i64::try_from(size).ok()?)?)));
        Place { ptr, off, size, alias: mem.alias, frozen, private: self.private(root), apart: mem.has(Mem::APART), context: self.is_context(root), noalias: self.is_noalias(root), fixed: from_root.is_some(), narrow, scale, root, base, index, at, from_root: from_root.unwrap_or(0) + off, span }
    }
    pub fn anywhere(&self, f: &Function, ptr: Value) -> Place {
        self.place(f, ptr, i64::MIN / 4, UNBOUNDED / 2, Mem::align(1))
    }
    pub fn is_captured(&self, r: Root) -> bool {
        match r {
            Root::Slot(s) => self.captured_slots.contains(s.0 as usize),
            Root::Param(k) => self.captured_params.contains(k as usize) || self.returned_params.contains(k as usize),
            _ => true,
        }
    }
    pub fn stays_inside(&self, k: u32) -> bool {
        !self.captured_params.contains(k as usize)
    }
    fn is_noalias(&self, r: Root) -> bool {
        matches!(r, Root::Param(k) if k < 64 && self.noalias >> k & 1 != 0)
    }
    pub fn is_context(&self, r: Root) -> bool {
        matches!(r, Root::Param(k) if self.context == Some(k))
    }
    pub fn private(&self, r: Root) -> bool {
        (matches!(r, Root::Slot(_)) || self.is_noalias(r)) && !self.is_captured(r)
    }
    pub fn effects(&self, f: &Function, c: Callee, args: List<Value>) -> Effects {
        let (reads, writes) = match c {
            Callee::Func(g) => {
                let s = self.cx.summary(g);
                (s.reads, if self.cx.m.decls[g].attrs.pure_ { Touch::Nothing } else { s.writes })
            }
            Callee::Indirect(..) => (Touch::Anything, Touch::Anything),
        };
        let args = if (reads, writes) == (Touch::Nothing, Touch::Nothing) { vec![] } else { f.vals[args].iter().enumerate().filter_map(|(k, v)| Some((k, self.given(f, c, k, *v)?))).collect() };
        Effects { reads, writes, args }
    }

    pub fn within(&self, c: Callee, k: usize) -> Option<Range> {
        match c {
            Callee::Func(g) => self.cx.summary(g).within.of(k),
            Callee::Indirect(..) => None,
        }
    }
    fn given(&self, f: &Function, c: Callee, k: usize, v: Value) -> Option<Place> {
        if !f.ty(v).is_ptr() {
            return None;
        }
        match self.within(c, k) {
            Some(r) if r.is_empty() => None,
            Some(r) => Some(self.place(f, v, r.from as i64, r.size(), Mem::align(1))),
            None => Some(self.anywhere(f, v)),
        }
    }

    fn passed(&self, f: &Function, t: Touch, g: FuncId, args: List<Value>) -> Reach {
        let given = f.vals[args].iter().enumerate().filter(|(k, _)| t.reaches(*k));
        Reach { anything: t == Touch::Anything, places: given.filter_map(|(k, v)| self.given(f, Callee::Func(g), k, *v)).collect() }
    }
    pub fn read_at(&self, place: Place) -> Reach {
        Reach { anything: false, places: vec![place] }
    }
    pub fn read_by_call(&self, f: &Function, g: FuncId, args: List<Value>) -> Reach {
        self.passed(f, self.cx.summary(g).reads, g, args)
    }
    pub fn written_by(&self, f: &Function, op: &Inst) -> Reach {
        match *op {
            Inst::Store(v, p, off, m) if !m.has(Mem::VOLATILE) => Reach { anything: false, places: vec![self.place(f, p, off as i64, f.ty(v).bytes() as u64, m)] },
            Inst::MemSet(p, ..) | Inst::MemCopy(p, ..) | Inst::MemMove(p, ..) | Inst::MaskStore(_, _, p, ..) => Reach { anything: false, places: vec![self.anywhere(f, p)] },
            Inst::Call(Callee::Func(g), args) if !self.cx.summary(g).io => self.passed(f, self.cx.summary(g).writes, g, args),
            Inst::Check(..) | Inst::Ck(..) | Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_) => Reach::default(),
            _ if !op.has_effect() => Reach::default(),
            _ => {
                let mut places = vec![];
                f.operands(op, |v| {
                    if f.ty(v).is_ptr() {
                        places.push(self.anywhere(f, v));
                    }
                });
                Reach { anything: true, places }
            }
        }
    }

    pub fn dereferenceable(&self, f: &Function, ptr: Value, off: i64, size: u64) -> bool {
        let Some(o) = self.offset(ptr) else { return false };
        let limit = match self.root(ptr) {
            Root::Unknown => return false,
            Root::Param(k) => f.sig.params[k as usize].deref as u64,
            Root::Slot(s) => f.slots[s].size as u64,
            Root::Global(g) => self.cx.m.globals[g].data.len() as u64 + self.cx.m.globals[g].zeroed,
        };
        o + off >= 0 && (o + off) as u64 + size <= limit
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn many_places_meet_as_each_two_do() {
        let mut x = 88172645463325252u64;
        let mut next = |n: u64| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x >> 11) % n
        };
        let mut m = Module::default();
        let sig = Sig { params: vec![Param::new(Type::PTR); 3], rets: vec![], errs: None, conv: Conv::Dream };
        let id = m.declare("main", sig.clone(), FuncAttrs::default());
        let mut f = Function { sig, ..Default::default() };
        Builder::start(&mut f).ret(&[]);
        m.define(id, f);
        let f = m.bodies[id].as_ref().unwrap();
        let (mut met, mut all) = (0, 0);
        for turn in 0..60 {
            let narrow = turn % 2 == 0;
            let wide = turn % 3 == 0;
            let mut place = || {
                let root = [Root::Unknown, Root::Param(0), Root::Slot(Slot(0)), Root::Slot(Slot(1))][next(4) as usize];
                let at = match next(30) {
                    0 => i64::MAX - next(40) as i64,
                    1 => i64::MIN + next(40) as i64,
                    2 => WORDS as i64 - 20 + next(40) as i64,
                    3 => -(next(4000) as i64),
                    _ => next(if wide { 40_000 } else { 900 }) as i64,
                };
                let size = [0, 1, 2, 4, 8, 16, 32, 100, 1 << 31, UNBOUNDED / 2, UNBOUNDED][next(if turn % 5 == 0 { 11 } else { 8 }) as usize];
                let fixed = root != Root::Unknown && next(4) > 0;
                let from_root = at.wrapping_add(next(3) as i64 * 8);
                let span = (fixed || next(2) == 0).then(|| (from_root, from_root.saturating_add_unsigned(size)));
                Place { ptr: Value(0), off: 0, size, alias: AliasId::NONE, frozen: next(5) == 0, private: next(2) == 0, apart: false, context: false, noalias: false, fixed, narrow, scale: 1 << next(2), root, base: Value(next(2) as u32), index: if next(3) == 0 { Value(2) } else { Value::NONE }, at, from_root, span }
            };
            let places: Vec<Place> = (0..700).map(|_| place()).collect();
            let table = Overlaps::new(places.clone());
            for p in places.iter().step_by(7) {
                let mut row = vec![0; table.words];
                table.add(f, p, &mut row);
                for (l, q) in places.iter().enumerate() {
                    let mut meets = may_meet(f, p, q_like(&places, q));
                    if p.base == q.base && p.index == q.index && p.scale == q.scale && super::apart(narrow, p.at, p.size, q.at, q.size) {
                        meets = false;
                    }
                    if p.span.is_some() && q.span.is_some() && q.root != Root::Unknown && p.root == q.root {
                        if p.fixed && q.fixed {
                            meets = !super::apart(narrow, p.from_root, p.size, q.from_root, q.size);
                        } else if p.beyond(q) {
                            meets = false;
                        }
                    }
                    assert_eq!(row[l / 64] >> (l % 64) & 1 != 0, meets, "{p:?} {q:?}");
                    met += meets as u32;
                    all += 1;
                }
            }
        }
        assert!(met > all / 20 && met < all / 2, "{met} of {all}");
    }
    fn q_like<'a>(places: &'a [Place], q: &Place) -> &'a Place {
        places.iter().find(|p| (p.root, p.alias, p.apart) == (q.root, q.alias, q.apart)).unwrap()
    }
}
