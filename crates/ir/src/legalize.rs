use crate::build::Builder;
use crate::cfg::reverse_postorder;
use crate::*;

pub const LARGEST: u32 = 32;
const FAR: i32 = i32::MAX - 64;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ByMask {
    Load,
    Store,
    Pack,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Source {
    Inst(InstId),
    Term(Block),
}
pub struct Sources {
    pub insts: IndexVec<InstId, Source>,
    pub terms: IndexVec<Block, Source>,
}

impl Function {
    pub fn has_wide_or_masked(&self) -> bool {
        self.has_wider_or_masked(LARGEST)
    }
    pub fn has_wider_or_masked(&self, part: u32) -> bool {
        let mut vectors = false;
        for v in self.values.iter() {
            if v.ty.bytes() > part {
                return true;
            }
            vectors |= v.ty.is_vector();
        }
        vectors && self.blocks.iter().flat_map(|b| &b.insts).any(|i| self.insts[*i].op.asks_a_mask())
    }
    pub fn has_wider(&self, part: u32) -> bool {
        self.values.iter().any(|v| v.ty.bytes() > part)
    }
    pub fn halved(&self, split: bool, masked: &dyn Fn(Type, ByMask) -> bool) -> Function {
        self.halved_to(LARGEST, split, masked)
    }
    pub fn halved_to(&self, part: u32, split: bool, masked: &dyn Fn(Type, ByMask) -> bool) -> Function {
        self.halved_with_sources(part, split, masked).0
    }
    pub fn halved_with_sources(&self, part: u32, split: bool, masked: &dyn Fn(Type, ByMask) -> bool) -> (Function, Sources) {
        let halves = IndexVec::from_elem([Value::NONE; 2], self.values.len());
        let tails = IndexVec::from_raw(self.blocks.ids().collect());
        let sources = Sources { insts: IndexVec::from_raw(self.insts.ids().map(Source::Inst).collect()), terms: IndexVec::from_raw(self.blocks.ids().map(Source::Term).collect()) };
        let mut s = Splitter { f: self.clone(), halves, tails, part, split, masked, sources };
        let rpo = reverse_postorder(self);
        for &b in &rpo {
            s.params(b);
        }
        for b in &rpo {
            s.block(*b);
        }
        for &b in &rpo {
            s.arguments(b);
        }
        let mut reached = IndexVec::from_elem(false, self.blocks.len());
        rpo.iter().for_each(|b| reached[*b] = true);
        for b in self.blocks.ids().filter(|b| !reached[*b]) {
            s.f.blocks[b].insts.clear();
            s.f.blocks[b].term = Term::Unreachable;
        }
        if split {
            for v in s.f.values.iter_mut().filter(|v| v.ty.bytes() > part) {
                v.ty = half(v.ty);
            }
            s.signature();
        }
        (s.f, s.sources)
    }
}

fn halved_list(f: &mut Function, halves: &IndexVec<Value, [Value; 2]>, l: List<Value>, wide: impl Fn(Type) -> bool) -> List<Value> {
    let old = f.vals[l].to_vec();
    if !old.iter().any(|v| wide(f.ty(*v))) {
        return l;
    }
    let new: Vec<Value> = old.iter().flat_map(|v| if wide(f.ty(*v)) { halves[*v].to_vec() } else { vec![*v] }).collect();
    f.vals.extend(new)
}

pub fn half(ty: Type) -> Type {
    ty.scalar().vec(ty.lanes() / 2)
}

impl Sig {
    pub fn has_wider(&self, part: u32) -> bool {
        self.widest() > part
    }
    fn widest(&self) -> u32 {
        self.params.iter().map(|p| p.ty).chain(self.rets.iter().copied()).chain(self.errs.iter().flatten().copied()).map(Type::bytes).max().unwrap_or(0)
    }
    pub fn halved_to(&self, part: u32) -> Sig {
        let halved = |tys: &[Type]| -> Vec<Type> { tys.iter().flat_map(|t| if t.bytes() > part { vec![half(*t); 2] } else { vec![*t] }).collect() };
        let params = self.params.iter().flat_map(|p| if p.ty.bytes() > part { vec![Param { ty: half(p.ty), ..*p }; 2] } else { vec![*p] }).collect();
        Sig { params, rets: halved(&self.rets), errs: self.errs.as_deref().map(halved), conv: self.conv }
    }
}

impl Module {
    pub fn halved_to(&self, part: u32) -> Module {
        let mut m = self.clone();
        let halve = |sig: &mut Sig| {
            while sig.has_wider(part) {
                *sig = sig.halved_to(sig.widest() / 2);
            }
        };
        m.decls.iter_mut().map(|d| &mut d.sig).chain(m.sigs.iter_mut()).for_each(halve);
        for f in m.bodies.iter_mut().flatten() {
            while f.has_wider(part) {
                *f = f.halved_to(f.values.iter().map(|v| v.ty.bytes()).max().unwrap_or(0) / 2, true, &|_, _| false);
            }
            halve(&mut f.sig);
        }
        m
    }
}

struct Splitter<'a> {
    f: Function,
    halves: IndexVec<Value, [Value; 2]>,
    tails: IndexVec<Block, Block>,
    part: u32,
    split: bool,
    masked: &'a dyn Fn(Type, ByMask) -> bool,
    sources: Sources,
}

impl Splitter<'_> {
    fn wide(&self, ty: Type) -> bool {
        self.split && ty.bytes() > self.part
    }
    fn params(&mut self, b: Block) {
        let old = std::mem::take(&mut self.f.blocks[b].params);
        for p in old {
            let ty = self.f.ty(p);
            if self.wide(ty) {
                self.halves[p] = [self.f.add_param(b, half(ty)), self.f.add_param(b, half(ty))];
            } else {
                self.f.values[p].def = Def::Param(b, self.f.blocks[b].params.len() as u32);
                self.f.blocks[b].params.push(p);
            }
        }
    }
    fn arguments(&mut self, b: Block) {
        let b = self.tails[b];
        let mut lists = vec![];
        self.f.map_targets(b, |t| {
            lists.push(t.args);
            t
        });
        for l in &mut lists {
            *l = self.halved_list(*l);
        }
        let mut lists = lists.into_iter();
        self.f.map_targets(b, |t| Target { args: lists.next().unwrap(), ..t });
        let mut term = self.f.blocks[b].term;
        if let Term::Ret(l) | Term::Fail(l) | Term::TailCall(_, l) | Term::Invoke { args: l, .. } = &mut term {
            *l = self.halved_list(*l);
            self.f.blocks[b].term = term;
        }
    }
    fn halved_list(&mut self, l: List<Value>) -> List<Value> {
        halved_list(&mut self.f, &self.halves, l, |ty| self.split && ty.bytes() > self.part)
    }
    fn signature(&mut self) {
        self.f.sig = self.f.sig.halved_to(self.part);
    }
    fn block(&mut self, b: Block) {
        let f = &self.f;
        let touched = |i: &InstId| {
            let n = &f.insts[*i];
            let mut wide = n.op.asks_a_mask() || n.results().any(|v| self.wide(f.ty(v)));
            f.operands(&n.op, |v| wide |= self.wide(f.ty(v)));
            wide
        };
        if !f.blocks[b].insts.iter().any(touched) {
            return;
        }
        let d = &mut self.f.blocks[b];
        let (insts, term, span, cold) = (std::mem::take(&mut d.insts), std::mem::replace(&mut d.term, Term::None), d.term_span, d.cold);
        let mut x = Lowerer { b: Builder::at(&mut self.f, b), halves: &mut self.halves, part: self.part, split: self.split, masked: self.masked };
        for i in insts {
            x.b.span = x.b.f.spans[i];
            let InstNode { op, first, count } = x.b.f.insts[i];
            let from = x.b.cur;
            let lowered = x.lower(op, first, count);
            self.sources.insts.raw.resize(x.b.f.insts.len(), Source::Inst(i));
            if x.b.cur != from {
                self.sources.terms[from] = Source::Inst(i);
                self.sources.terms.raw.resize(x.b.f.blocks.len(), Source::Inst(i));
            }
            match lowered {
                Out::Same => {}
                Out::Gone => {
                    x.b.f.insts[i].op = Inst::Nop;
                    continue;
                }
                Out::Halves(h) => {
                    x.b.f.insts[i].op = Inst::Nop;
                    x.halves[first] = h;
                    continue;
                }
                Out::Op(new) => x.b.f.insts[i].op = new,
            }
            let cur = x.b.cur;
            x.b.f.blocks[cur].insts.push(i);
        }
        let last = x.b.cur;
        self.tails[b] = last;
        self.sources.terms[last] = Source::Term(b);
        let d = &mut self.f.blocks[last];
        d.term = term;
        d.term_span = span;
        d.cold = cold;
    }
}

enum Out {
    Same,
    Gone,
    Halves([Value; 2]),
    Op(Inst),
}

struct Lowerer<'a> {
    b: Builder<'a>,
    halves: &'a mut IndexVec<Value, [Value; 2]>,
    part: u32,
    split: bool,
    masked: &'a dyn Fn(Type, ByMask) -> bool,
}

impl Lowerer<'_> {
    fn ty(&self, v: Value) -> Type {
        self.b.f.ty(v)
    }
    fn wide(&self, ty: Type) -> bool {
        self.split && ty.bytes() > self.part
    }
    fn is_wide(&self, v: Value) -> bool {
        self.wide(self.ty(v))
    }
    fn lanes(&mut self, a: Value, b: Value, lanes: impl IntoIterator<Item = u32>) -> Value {
        let c = lanes.into_iter().map(|l| l as u8).collect::<Vec<u8>>();
        let c = self.b.f.consts.push(c.into());
        self.b.ins(Inst::Shuffle(a, b, c))
    }
    fn join_op(&mut self, [lo, hi]: [Value; 2]) -> Inst {
        let c = (0..2 * self.ty(lo).lanes() as u8).collect::<Vec<u8>>();
        Inst::Shuffle(lo, hi, self.b.f.consts.push(c.into()))
    }
    fn parts(&mut self, v: Value) -> [Value; 2] {
        if self.is_wide(v) {
            return self.halves[v];
        }
        let n = self.ty(v).lanes();
        [self.lanes(v, v, 0..n / 2), self.lanes(v, v, n / 2..n)]
    }
    fn each(&mut self, mut f: impl FnMut(&mut Self, usize) -> Inst) -> Out {
        Out::Halves([0, 1].map(|k| {
            let op = f(self, k);
            self.b.ins(op)
        }))
    }
    fn near(&mut self, op: Inst) -> Inst {
        use Inst::*;
        let (Load(ty, p, o, _) | MaskLoad(ty, _, p, o, _)) = op else {
            let (Store(v, p, o, _) | MaskStore(v, _, p, o, _)) = op else { return op };
            return if o > FAR { self.based(op, p, o, self.ty(v)) } else { op };
        };
        if o > FAR { self.based(op, p, o, ty) } else { op }
    }
    fn based(&mut self, op: Inst, p: Value, o: i32, ty: Type) -> Inst {
        use Inst::*;
        if !ty.is_vector() {
            return op;
        }
        let p = self.b.ins(Inst::Addr { base: p, index: Value::NONE, scale: 1, disp: o });
        match op {
            Load(ty, _, _, m) => Load(ty, p, 0, m),
            MaskLoad(ty, k, _, _, m) => MaskLoad(ty, k, p, 0, m),
            Store(v, _, _, m) => Store(v, p, 0, m),
            MaskStore(v, k, _, _, m) => MaskStore(v, k, p, 0, m),
            _ => op,
        }
    }
    fn lower(&mut self, op: Inst, result: Value, count: u32) -> Out {
        use Inst::*;
        let to = if result.is_some() { self.ty(result) } else { Type::B1 };
        let op = self.near(op);
        match op {
            MaskLoad(ty, k, p, o, m) if self.wide(ty) => {
                let k = self.halves[k];
                let h = half(ty);
                Out::Halves([(k[0], o), (k[1], o + self.part as i32)].map(|(k, o)| self.masked_load(h, k, p, o, self.part_of(m))))
            }
            MaskStore(v, k, p, o, m) if self.is_wide(v) => {
                let (v, k) = (self.halves[v], self.halves[k]);
                for n in 0..2 {
                    self.masked_store(v[n], k[n], p, o + n as i32 * self.part as i32, self.part_of(m));
                }
                Out::Gone
            }
            MaskLoad(ty, ..) if (self.masked)(ty, ByMask::Load) => Out::Same,
            MaskLoad(ty, k, p, o, m) => {
                let v = self.masked_load(ty, k, p, o, m);
                Out::Op(Cast(CastOp::Bitcast, ty, v))
            }
            MaskStore(v, ..) if (self.masked)(self.ty(v), ByMask::Store) => Out::Same,
            MaskStore(v, k, p, o, m) => {
                self.masked_store(v, k, p, o, m);
                Out::Gone
            }
            Load(ty, p, o, m) if self.wide(ty) => self.each(|s, k| Load(half(ty), p, o + k as i32 * s.part as i32, s.part_of(m))),
            Store(v, p, o, m) if self.is_wide(v) => {
                let v = self.halves[v];
                for k in 0..2 {
                    let m = self.part_of(m);
                    self.b.emit(Store(v[k], p, o + k as i32 * self.part as i32, m));
                }
                Out::Gone
            }
            Vconst(ty, c) if self.wide(ty) => {
                let bytes = self.b.f.consts[c].clone();
                let n = self.part as usize;
                Out::Halves([0, 1].map(|k| self.b.vconst(half(ty), &bytes[k * n..][..n])))
            }
            Splat(ty, x) if self.wide(ty) => {
                let v = self.b.ins(Splat(half(ty), x));
                Out::Halves([v; 2])
            }
            Bin(o, x, y) if self.wide(to) => {
                let (x, y) = (self.halves[x], self.halves[y]);
                self.each(|_, k| Bin(o, x[k], y[k]))
            }
            Un(UnOp::MoveMask, x) if self.is_wide(x) => {
                let n = self.ty(x).lanes() as i64 / 2;
                let [lo, hi] = self.halves[x].map(|x| {
                    let m = self.b.un(UnOp::MoveMask, x);
                    if to == Type::I64 { self.b.cast(CastOp::Zext, to, m) } else { m }
                });
                let by = self.b.iconst(to, n);
                let hi = self.b.bin(BinOp::Shl, hi, by);
                Out::Op(Bin(BinOp::Or, lo, hi))
            }
            Un(o, x) if self.wide(to) => {
                let x = self.halves[x];
                self.each(|_, k| Un(o, x[k]))
            }
            BlackBox(x) if self.wide(to) => {
                let x = self.halves[x];
                self.each(|_, k| BlackBox(x[k]))
            }
            Cmp(c, x, y) if self.is_wide(x) => {
                let (x, y) = (self.halves[x], self.halves[y]);
                self.each(|_, k| Cmp(c, x[k], y[k]))
            }
            Fcmp(c, x, y) if self.is_wide(x) => {
                let (x, y) = (self.halves[x], self.halves[y]);
                self.each(|_, k| Fcmp(c, x[k], y[k]))
            }
            Select(c, x, y) if self.wide(to) => {
                let c = if self.is_wide(c) { self.halves[c] } else { [c; 2] };
                let (x, y) = (self.halves[x], self.halves[y]);
                self.each(|_, k| Select(c[k], x[k], y[k]))
            }
            Fma(x, y, z) if self.wide(to) => {
                let (x, y, z) = (self.halves[x], self.halves[y], self.halves[z]);
                self.each(|_, k| Fma(x[k], y[k], z[k]))
            }
            ShuffleBytes(x, y) if self.wide(to) => {
                let (x, y) = (self.halves[x], self.halves[y]);
                self.each(|_, k| ShuffleBytes(x[k], y[k]))
            }
            Digest(DigestOp::PackLanes, x, k) if self.wide(to) => {
                let (x, k) = (self.halves[x], self.halves[k]);
                let all = self.packed(&x, &k);
                Out::Halves([all[0], all[1]])
            }
            Digest(DigestOp::PackLanes, ..) if (self.masked)(to, ByMask::Pack) => Out::Same,
            Digest(DigestOp::PackLanes, x, k) => {
                let all = self.packed(&[x], &[k]);
                Out::Op(Cast(CastOp::Bitcast, to, all[0]))
            }
            Digest(o, x, y) if self.wide(to) => {
                let (x, y) = (self.halves[x], self.halves[y]);
                self.each(|_, k| Digest(o, x[k], y[k]))
            }
            Cast(o, _, x) if self.wide(to) || self.is_wide(x) => {
                let x = self.parts(x);
                let h = if o == CastOp::Bitcast { to.scalar().vec(self.part / to.scalar_bytes()) } else { half(to) };
                let v = x.map(|x| self.b.cast(o, h, x));
                if self.wide(to) { Out::Halves(v) } else { Out::Op(self.join_op(v)) }
            }
            Extract(x, l) if self.is_wide(x) => {
                let n = self.ty(x).lanes() as u8 / 2;
                Out::Op(Extract(self.halves[x][(l / n) as usize], l % n))
            }
            Insert(x, y, l) if self.wide(to) => {
                let n = to.lanes() as u8 / 2;
                let mut h = self.halves[x];
                let k = (l / n) as usize;
                h[k] = self.b.ins(Insert(h[k], y, l % n));
                Out::Halves(h)
            }
            Reduce(o, x) if self.is_wide(x) => {
                let [lo, hi] = self.halves[x];
                Out::Op(Reduce(o, self.b.bin(o.bin(), lo, hi)))
            }
            Shuffle(x, y, c) if self.wide(to) || self.is_wide(x) => {
                let mask: Vec<u32> = self.b.f.consts[c].iter().map(|l| *l as u32).collect();
                let from: Vec<Value> = [x, y].iter().flat_map(|v| if self.is_wide(*v) { self.halves[*v].to_vec() } else { vec![*v] }).collect();
                if self.wide(to) {
                    let (lo, hi) = mask.split_at(mask.len() / 2);
                    Out::Halves([lo, hi].map(|m| {
                        let op = self.pick(&from, m);
                        self.b.ins(op)
                    }))
                } else {
                    Out::Op(self.pick(&from, &mask))
                }
            }
            Call(callee, l) => self.call(callee, l, result, count),
            _ => Out::Same,
        }
    }
    fn call(&mut self, callee: Callee, l: List<Value>, first: Value, count: u32) -> Out {
        let (split, part) = (self.split, self.part);
        let l = halved_list(self.b.f, self.halves, l, |ty| split && ty.bytes() > part);
        let results: Vec<Value> = (0..count).map(|k| Value(first.0 + k)).collect();
        if !results.iter().any(|v| self.is_wide(*v)) {
            return Out::Op(Inst::Call(callee, l));
        }
        let tys: Vec<Type> = results.iter().flat_map(|v| if self.is_wide(*v) { vec![half(self.ty(*v)); 2] } else { vec![self.ty(*v)] }).collect();
        let call = self.b.f.make_inst(Inst::Call(callee, l), &tys, self.b.span);
        let cur = self.b.cur;
        self.b.f.blocks[cur].insts.push(call);
        let mut new = self.b.f.insts[call].results();
        for v in results {
            if self.is_wide(v) {
                self.halves[v] = [new.next().unwrap(), new.next().unwrap()];
            } else {
                let i = self.b.f.insts.push(InstNode { op: Inst::BlackBox(new.next().unwrap()), first: v, count: 1 });
                self.b.f.spans.push(self.b.span);
                self.b.f.values[v].def = Def::Inst(i, 0);
                self.b.f.blocks[cur].insts.push(i);
            }
        }
        Out::Gone
    }
    fn pick(&mut self, from: &[Value], mask: &[u32]) -> Inst {
        let n = self.ty(from[0]).lanes();
        let mut used: Vec<u32> = vec![];
        for m in mask {
            if !used.contains(&(m / n)) {
                used.push(m / n);
            }
        }
        let at = |used: &[u32], l: u32| used.iter().position(|u| *u == l / n).map(|k| k as u32 * n + l % n);
        let two = |s: &mut Self, used: &[u32]| {
            let c = mask.iter().map(|l| at(used, *l).unwrap_or(0) as u8).collect::<Vec<u8>>();
            let c = s.b.f.consts.push(c.into());
            Inst::Shuffle(from[used[0] as usize], from[used[used.len() - 1] as usize], c)
        };
        if used.len() <= 2 {
            return two(self, &used);
        }
        let (first, rest) = used.split_at(2);
        let (a, b) = (two(self, first), two(self, rest));
        let (a, b) = (self.b.ins(a), self.b.ins(b));
        let lanes = mask.len() as u32;
        let c = mask.iter().zip(0..).map(|(l, k)| if first.contains(&(l / n)) { k } else { lanes + k } as u8).collect::<Vec<u8>>();
        Inst::Shuffle(a, b, self.b.f.consts.push(c.into()))
    }
    fn part_of(&self, m: Mem) -> Mem {
        Mem { align_log2: m.align_log2.min(self.part.trailing_zeros() as u8), ..m }
    }
    fn per_lane(&mut self, k: Value, cur: Vec<Value>, mut f: impl FnMut(&mut Self, u32, &[Value]) -> Vec<Value>) -> Vec<Value> {
        let ty = self.ty(k);
        let bits = self.b.un(UnOp::MoveMask, k);
        let mut cur = cur;
        for lane in 0..ty.lanes() {
            let one = self.b.iconst(self.ty(bits), 1 << lane);
            let bit = self.b.bin(BinOp::And, bits, one);
            let zero = self.b.iconst(self.ty(bits), 0);
            let on = self.b.cmp(Cc::Ne, bit, zero);
            let (yes, next) = (self.b.block(), self.b.block());
            self.b.br(on, yes, &[], next, &cur);
            self.b.switch_to(yes);
            let new = f(self, lane, &cur);
            self.b.jump(next, &new);
            self.b.switch_to(next);
            cur = new
                .into_iter()
                .map(|v| {
                    let ty = self.ty(v);
                    self.b.f.add_param(next, ty)
                })
                .collect();
        }
        cur
    }
    fn lane_access(ty: Type, o: i32, lane: u32, m: Mem) -> (i32, Mem) {
        let n = ty.scalar_bytes();
        (o + (lane * n) as i32, Mem { align_log2: m.align_log2.min(n.trailing_zeros() as u8), flags: m.flags & !Mem::NONTEMPORAL, ..m })
    }
    fn masked_load(&mut self, ty: Type, k: Value, p: Value, o: i32, m: Mem) -> Value {
        if (self.masked)(ty, ByMask::Load) {
            return self.b.ins(Inst::MaskLoad(ty, k, p, o, m));
        }
        let zero = self.b.vconst(ty, &vec![0; ty.bytes() as usize]);
        let all = self.per_lane(k, vec![zero], |s, lane, cur| {
            let (o, m) = Self::lane_access(ty, o, lane, m);
            let x = s.b.ins(Inst::Load(ty.scalar(), p, o, m));
            vec![s.b.ins(Inst::Insert(cur[0], x, lane as u8))]
        });
        all[0]
    }
    fn masked_store(&mut self, v: Value, k: Value, p: Value, o: i32, m: Mem) {
        let ty = self.ty(v);
        if (self.masked)(ty, ByMask::Store) {
            self.b.emit(Inst::MaskStore(v, k, p, o, m));
            return;
        }
        self.per_lane(k, vec![], |s, lane, _| {
            let (o, m) = Self::lane_access(ty, o, lane, m);
            let x = s.b.ins(Inst::Extract(v, lane as u8));
            s.b.emit(Inst::Store(x, p, o, m));
            vec![]
        });
    }
    fn packed(&mut self, from: &[Value], chosen: &[Value]) -> Vec<Value> {
        let ty = self.ty(from[0]);
        let last = ty.lanes() as u8 - 1;
        let none = self.b.vconst(ty, &vec![0; ty.bytes() as usize]);
        let backwards = self.b.f.consts.push((0..=last).rev().collect());
        let up = self.b.f.consts.push((last..=2 * last).collect());
        let mut all = vec![none; from.len()];
        for (x, k) in from.iter().zip(chosen).rev() {
            let k = self.b.ins(Inst::Shuffle(*k, *k, backwards));
            all = self.per_lane(k, all, |s, lane, cur| {
                let new = s.b.ins(Inst::Extract(*x, last - lane as u8));
                let mut moved: Vec<Value> = (0..cur.len()).map(|j| s.b.ins(Inst::Shuffle(cur[j.saturating_sub(1)], cur[j], up))).collect();
                moved[0] = s.b.ins(Inst::Insert(moved[0], new, 0));
                moved
            });
        }
        all
    }
}
