use crate::build::Builder;
use crate::cfg::reverse_postorder;
use crate::legalize::{Source, Sources};
use crate::*;
use dream_base::FxHashMap;

const WORD: u32 = 8;
const LOOKUP: u32 = 16;

impl Type {
    pub const fn is_packed(self) -> bool {
        self.is_vector() && self.scalar_bytes() < 4
    }
    pub const fn scalar_parts(self) -> (u32, Type) {
        if self.is_packed() { (self.bytes().div_ceil(WORD), Type::I64) } else { (self.lanes(), self.scalar()) }
    }
}

const RESULTS: [u32; 2] = [8, 16];

struct Results {
    kept: Vec<Type>,
    places: Vec<Option<u32>>,
    bytes: u32,
}
fn results(tys: &[Type]) -> Results {
    let mut out = Results { kept: vec![], places: vec![], bytes: 0 };
    let mut used = [0; 2];
    for ty in apart(tys) {
        let n = &mut used[ty.is_float() as usize];
        *n += 1;
        if *n <= RESULTS[ty.is_float() as usize] {
            out.kept.push(ty);
            out.places.push(None);
        } else {
            out.places.push(Some(out.bytes));
            out.bytes += WORD;
        }
    }
    out
}

fn apart(tys: &[Type]) -> Vec<Type> {
    tys.iter().map(|t| t.scalar_parts()).flat_map(|(n, ty)| std::iter::repeat_n(ty, n as usize)).collect()
}

impl Sig {
    pub fn has_vectors(&self) -> bool {
        self.params.iter().map(|p| p.ty).chain(self.rets.iter().copied()).chain(self.errs.iter().flatten().copied()).any(Type::is_vector)
    }
    fn returns_in_memory(&self) -> bool {
        results(&self.rets).bytes > 0 || self.errs.as_deref().is_some_and(|e| results(e).bytes > 0)
    }
    fn attrs_without_vectors(&self, attrs: FuncAttrs) -> FuncAttrs {
        let laws = if self.has_vectors() { Laws::NONE } else { attrs.laws };
        FuncAttrs { pure_: attrs.pure_ && !self.returns_in_memory(), laws, ..attrs }
    }
    pub fn without_vectors(&self) -> Sig {
        let params = self.params.iter().flat_map(|p| {
            let (n, ty) = p.ty.scalar_parts();
            std::iter::repeat_n(Param { ty, ..*p }, n as usize)
        });
        let mut params: Vec<Param> = params.collect();
        let (rets, errs) = (results(&self.rets), self.errs.as_deref().map(results));
        if self.returns_in_memory() {
            params.push(Param::new(Type::PTR));
        }
        Sig { params, rets: rets.kept, errs: errs.map(|e| e.kept), conv: self.conv }
    }
}

impl Module {
    pub fn without_vectors(&mut self) {
        for d in self.decls.iter_mut().filter(|d| d.sig.has_vectors()) {
            d.attrs = d.sig.attrs_without_vectors(d.attrs);
        }
        for sig in self.decls.iter_mut().map(|d| &mut d.sig).chain(self.sigs.iter_mut()).filter(|s| s.has_vectors()) {
            *sig = sig.without_vectors();
        }
        for f in self.bodies.iter_mut().flatten().filter(|f| f.has_vectors()) {
            *f = f.without_vectors();
        }
    }
}

impl Function {
    pub fn has_vectors(&self) -> bool {
        self.sig.has_vectors() || self.values.iter().any(|v| v.ty.is_vector()) || self.insts.iter().any(|n| matches!(n.op, Inst::Digest(..)))
    }
    pub fn without_vectors(&self) -> Function {
        self.without_vectors_and_sources().0
    }
    pub fn without_vectors_and_sources(&self) -> (Function, Sources) {
        if self.insts.iter().any(|n| matches!(n.op, Inst::MaskLoad(..) | Inst::MaskStore(..))) {
            let (plain, first) = self.halved_with_sources(Type::MAX_BYTES, true, &|_, _| false);
            let (f, mut second) = apart_from(&plain);
            second.insts.iter_mut().chain(second.terms.iter_mut()).for_each(|s| {
                *s = match *s {
                    Source::Inst(i) => first.insts[i],
                    Source::Term(b) => first.terms[b],
                }
            });
            return (f, second);
        }
        apart_from(self)
    }
}

fn apart_from(old: &Function) -> (Function, Sources) {
    let mut f = Function { sig: old.sig.without_vectors(), attrs: old.sig.attrs_without_vectors(old.attrs), slots: old.slots.clone(), alias: old.alias.clone(), ..Function::default() };
    old.blocks.iter().for_each(|b| {
        let new = f.add_block();
        f.blocks[new].cold = b.cold;
        f.blocks[new].term = Term::Unreachable;
    });
    let mut s = Scalars {
        old,
        b: Builder::at(&mut f, Function::ENTRY),
        places: IndexVec::from_elem((0, 0), old.values.len()),
        parts: Vec::with_capacity(old.values.len()),
        consts: FxHashMap::default(),
        first: vec![],
        truths: FxHashMap::default(),
        from: IndexVec::default(),
        slot: None,
        room: None,
        area: None,
    };
    let rpo = reverse_postorder(old);
    for &b in &rpo {
        for &p in &old.blocks[b].params {
            let (n, ty) = old.ty(p).scalar_parts();
            let parts: Vec<Value> = (0..n).map(|_| s.b.f.add_param(b, ty)).collect();
            s.set(p, &parts);
        }
    }
    if s.b.f.sig.params.len() > s.b.f.blocks[Function::ENTRY].params.len() {
        s.area = Some(s.b.f.add_param(Function::ENTRY, Type::PTR));
    }
    let mut terms: IndexVec<Block, Source> = IndexVec::from_raw(old.blocks.ids().map(Source::Term).collect());
    for &b in &rpo {
        s.b.cur = b;
        s.b.f.blocks[b].term = Term::None;
        for &i in &old.blocks[b].insts {
            s.b.span = old.spans[i];
            s.inst(i);
            s.from.raw.resize(s.b.f.insts.len(), Source::Inst(i));
        }
        s.b.span = old.blocks[b].term_span;
        s.term(b);
        s.from.raw.resize(s.b.f.insts.len(), Source::Term(b));
        terms.raw.resize(s.b.f.blocks.len(), Source::Term(b));
    }
    let Scalars { first, from, .. } = s;
    f.blocks[Function::ENTRY].insts.splice(0..0, first);
    (f, Sources { insts: from, terms })
}

struct Scalars<'a> {
    old: &'a Function,
    b: Builder<'a>,
    places: IndexVec<Value, (u32, u32)>,
    parts: Vec<Value>,
    consts: FxHashMap<(Type, u64), Value>,
    first: Vec<InstId>,
    truths: FxHashMap<Value, Value>,
    from: IndexVec<InstId, Source>,
    slot: Option<Slot>,
    room: Option<Slot>,
    area: Option<Value>,
}

const fn spread(lane: u64, bits: u32) -> u64 {
    if bits == 8 { lane * 0x0101_0101_0101_0101 } else { lane * 0x0001_0001_0001_0001 }
}
const fn ones(bits: u32) -> u64 {
    if bits == 64 { !0 } else { (1 << bits) - 1 }
}

impl Scalars<'_> {
    fn set(&mut self, v: Value, parts: &[Value]) {
        self.places[v] = (self.parts.len() as u32, parts.len() as u32);
        self.parts.extend(parts);
    }
    fn of(&self, v: Value) -> Vec<Value> {
        let (at, n) = self.places[v];
        debug_assert!(n > 0, "{v} is used before it is defined");
        self.parts[at as usize..(at + n) as usize].to_vec()
    }
    fn one(&self, v: Value) -> Value {
        self.parts[self.places[v].0 as usize]
    }
    fn list(&mut self, l: List<Value>) -> List<Value> {
        let new: Vec<Value> = self.old.vals[l].iter().flat_map(|v| self.of(*v)).collect();
        self.b.list(&new)
    }
    fn callee(&self, c: Callee) -> Callee {
        if let Callee::Indirect(v, s) = c { Callee::Indirect(self.one(v), s) } else { c }
    }
    fn constant(&mut self, ty: Type, v: u64) -> Value {
        if let Some(c) = self.consts.get(&(ty, v)) {
            return *c;
        }
        let bits = ty.scalar_bits();
        let op = if ty.is_float() { Inst::Fconst(ty, v) } else { Inst::Iconst(ty, if bits == 1 { v as i64 & 1 } else { (v << (64 - bits)) as i64 >> (64 - bits) }) };
        let i = self.b.f.make_inst(op, &[ty], Span::NONE);
        self.first.push(i);
        let c = self.b.f.insts[i].first;
        self.consts.insert((ty, v), c);
        c
    }
    fn word(&mut self, v: u64) -> Value {
        self.constant(Type::I64, v)
    }
    fn known(&self, v: Value) -> Option<u64> {
        self.b.f.as_iconst(v).map(|c| c as u64)
    }
    fn bin(&mut self, op: BinOp, x: Value, y: Value) -> Value {
        use BinOp::*;
        let (a, b) = (self.known(x), self.known(y));
        if self.b.f.ty(x) == Type::I64
            && let (Some(a), Some(b)) = (a, b)
            && let Some(r) = match op {
                And => Some(a & b),
                Or => Some(a | b),
                Xor => Some(a ^ b),
                AndNot => Some(a & !b),
                Add => Some(a.wrapping_add(b)),
                Sub => Some(a.wrapping_sub(b)),
                Mul => Some(a.wrapping_mul(b)),
                Shl => Some(a << (b & 63)),
                LShr => Some(a >> (b & 63)),
                _ => None,
            }
        {
            return self.word(r);
        }
        match (op, a, b) {
            (Or | Xor | Add, Some(0), _) => y,
            (Or | Xor | Add | Sub | Shl | LShr | AShr | AndNot, _, Some(0)) => x,
            _ => self.b.bin(op, x, y),
        }
    }
    fn with(&mut self, op: BinOp, x: Value, c: u64) -> Value {
        let c = self.word(c);
        self.bin(op, x, c)
    }
    fn not(&mut self, x: Value) -> Value {
        match self.known(x) {
            Some(c) => self.word(!c),
            None => self.b.un(UnOp::Not, x),
        }
    }
    fn wide(&mut self, x: Value) -> Value {
        match self.b.f.ty(x) {
            Type::I64 => x,
            _ => match self.known(x) {
                Some(c) => {
                    let bits = self.b.f.ty(x).scalar_bits();
                    self.word(c & ones(bits))
                }
                None => self.b.cast(CastOp::Zext, Type::I64, x),
            },
        }
    }
    fn narrow(&mut self, x: Value, ty: Type) -> Value {
        match (self.known(x), ty) {
            (_, Type::I64) => x,
            (Some(c), _) => self.constant(ty, c & ones(ty.scalar_bits())),
            _ => self.b.cast(CastOp::Trunc, ty, x),
        }
    }

    fn add(&mut self, bits: u32, x: Value, y: Value) -> Value {
        let top = spread(1 << (bits - 1), bits);
        let (a, b) = (self.with(BinOp::And, x, !top), self.with(BinOp::And, y, !top));
        let sum = self.bin(BinOp::Add, a, b);
        let other = self.bin(BinOp::Xor, x, y);
        let other = self.with(BinOp::And, other, top);
        self.bin(BinOp::Xor, sum, other)
    }
    fn apart_by(&mut self, bits: u32, x: Value, y: Value) -> Value {
        let top = spread(1 << (bits - 1), bits);
        let (a, b) = (self.with(BinOp::Or, x, top), self.with(BinOp::And, y, !top));
        self.bin(BinOp::Sub, a, b)
    }
    fn sub(&mut self, bits: u32, x: Value, y: Value) -> Value {
        let d = self.apart_by(bits, x, y);
        let other = self.bin(BinOp::Xor, x, y);
        let same = self.not(other);
        let same = self.with(BinOp::And, same, spread(1 << (bits - 1), bits));
        self.bin(BinOp::Xor, d, same)
    }
    fn filled(&mut self, bits: u32, tops: Value) -> Value {
        let low = self.with(BinOp::LShr, tops, bits as u64 - 1);
        let below = self.bin(BinOp::Sub, tops, low);
        self.bin(BinOp::Or, below, tops)
    }
    fn filled_from_low(&mut self, x: Value) -> Value {
        let up = self.with(BinOp::Shl, x, 8);
        self.bin(BinOp::Sub, up, x)
    }
    fn tops(&mut self, bits: u32, x: Value) -> Value {
        self.with(BinOp::And, x, spread(1 << (bits - 1), bits))
    }
    fn equal(&mut self, bits: u32, x: Value, y: Value) -> Value {
        let low = !spread(1 << (bits - 1), bits);
        let d = self.bin(BinOp::Xor, x, y);
        let a = self.with(BinOp::And, d, low);
        let a = self.with(BinOp::Add, a, low);
        let a = self.bin(BinOp::Or, a, d);
        let a = self.not(a);
        self.tops(bits, a)
    }
    fn less(&mut self, bits: u32, signed: bool, x: Value, y: Value) -> Value {
        let d = self.apart_by(bits, x, y);
        let (a, b) = if signed { (x, y) } else { (y, x) };
        let above = self.bin(BinOp::AndNot, a, b);
        let other = self.bin(BinOp::Xor, x, y);
        let either = self.bin(BinOp::Or, other, d);
        let below = self.not(either);
        let r = self.bin(BinOp::Or, above, below);
        self.tops(bits, r)
    }
    fn pick(&mut self, mask: Value, x: Value, y: Value) -> Value {
        let other = self.bin(BinOp::Xor, x, y);
        let taken = self.bin(BinOp::And, other, mask);
        self.bin(BinOp::Xor, y, taken)
    }
    fn compared(&mut self, bits: u32, cc: Cc, x: Value, y: Value) -> Value {
        let (tops, not) = match cc {
            Cc::Eq | Cc::Ne => (self.equal(bits, x, y), cc == Cc::Ne),
            Cc::Ult | Cc::Uge => (self.less(bits, false, x, y), cc == Cc::Uge),
            Cc::Ugt | Cc::Ule => (self.less(bits, false, y, x), cc == Cc::Ule),
            Cc::Slt | Cc::Sge => (self.less(bits, true, x, y), cc == Cc::Sge),
            Cc::Sgt | Cc::Sle => (self.less(bits, true, y, x), cc == Cc::Sle),
        };
        let all = self.filled(bits, tops);
        if not { self.not(all) } else { all }
    }
    fn saturated(&mut self, bits: u32, x: Value, r: Value, over: Value) -> Value {
        let over = self.tops(bits, over);
        let over = self.filled(bits, over);
        let sign = self.with(BinOp::LShr, x, bits as u64 - 1);
        let sign = self.with(BinOp::And, sign, spread(1, bits));
        let limit = self.with(BinOp::Add, sign, !spread(1 << (bits - 1), bits));
        self.pick(over, limit, r)
    }
    fn lane(&mut self, words: &[Value], ty: Type, k: u32) -> Value {
        let bits = ty.scalar_bytes() * 8;
        let per = 64 / bits;
        let x = self.with(BinOp::LShr, words[(k / per) as usize], (k % per * bits) as u64);
        self.narrow(x, ty.scalar())
    }
    fn packed(&mut self, ty: Type, lanes: &[Value]) -> Vec<Value> {
        let bits = ty.scalar_bytes() * 8;
        let lanes = lanes.chunks(64 / bits as usize);
        let one = |s: &mut Self, lanes: &[Value]| {
            let mut all = s.word(0);
            for (k, x) in lanes.iter().enumerate() {
                let x = s.wide(*x);
                let x = s.with(BinOp::Shl, x, k as u64 * bits as u64);
                all = s.bin(BinOp::Or, all, x);
            }
            all
        };
        lanes.map(|l| one(self, l)).collect()
    }
    fn lanewise(&mut self, ty: Type, xs: &[Value], ys: &[Value], mut f: impl FnMut(&mut Self, Value, Value) -> Value) -> Vec<Value> {
        let lanes: Vec<Value> = (0..ty.lanes())
            .map(|k| {
                let x = self.lane(xs, ty, k);
                let y = if ys.is_empty() { x } else { self.lane(ys, ty, k) };
                f(self, x, y)
            })
            .collect();
        self.packed(ty, &lanes)
    }
    fn repeated(&self, words: &[Value], ty: Type) -> Option<u64> {
        let bits = ty.scalar_bytes() * 8;
        let first = self.known(words[0])?;
        let lane = first & ones(bits);
        let used = if ty.bytes() < WORD { ones(ty.bytes() * 8) } else { !0 };
        let same = |w: &Value| self.known(*w).is_some_and(|c| (c ^ spread(lane, bits)) & used == 0);
        words.iter().all(same).then_some(lane)
    }

    fn bits_bin(&mut self, op: BinOp, ty: Type, xs: &[Value], ys: &[Value]) -> Vec<Value> {
        use BinOp::*;
        let both = |s: &mut Self, f: &mut dyn FnMut(&mut Self, Value, Value) -> Value| xs.iter().zip(ys).map(|(x, y)| f(s, *x, *y)).collect::<Vec<_>>();
        let op = if ty.scalar() == Type::B1 {
            match op {
                Add | Sub | Xor => Xor,
                Mul | And | UMin | SMax => And,
                Or | UMax | SMin | UAddSat | SAddSat => Or,
                AndNot | USubSat | SSubSat => AndNot,
                URem | SRem | SMulHi | UMulHi => {
                    let zero = self.word(0);
                    return vec![zero; xs.len()];
                }
                _ => return xs.to_vec(),
            }
        } else {
            op
        };
        let bits = ty.scalar_bytes() * 8;
        let by = if matches!(op, Shl | LShr | AShr | Rotl | Rotr) { self.repeated(ys, ty).map(|c| c & (bits as u64 - 1)) } else { None };
        match op {
            And | Or | Xor | AndNot => both(self, &mut |s, x, y| s.bin(op, x, y)),
            Add => both(self, &mut |s, x, y| s.add(bits, x, y)),
            Sub => both(self, &mut |s, x, y| s.sub(bits, x, y)),
            SMin | SMax | UMin | UMax => both(self, &mut |s, x, y| {
                let less = s.less(bits, matches!(op, SMin | SMax), x, y);
                let less = s.filled(bits, less);
                if matches!(op, SMin | UMin) { s.pick(less, x, y) } else { s.pick(less, y, x) }
            }),
            UAddSat => both(self, &mut |s, x, y| {
                let r = s.add(bits, x, y);
                let (all, any) = (s.bin(And, x, y), s.bin(Or, x, y));
                let any = s.bin(AndNot, any, r);
                let over = s.bin(Or, all, any);
                let over = s.tops(bits, over);
                let over = s.filled(bits, over);
                s.bin(Or, r, over)
            }),
            USubSat => both(self, &mut |s, x, y| {
                let r = s.sub(bits, x, y);
                let under = s.less(bits, false, x, y);
                let under = s.filled(bits, under);
                s.bin(AndNot, r, under)
            }),
            SAddSat | SSubSat => both(self, &mut |s, x, y| {
                let r = if op == SAddSat { s.add(bits, x, y) } else { s.sub(bits, x, y) };
                let (a, b) = (s.bin(Xor, x, r), s.bin(Xor, x, y));
                let over = if op == SAddSat { s.bin(AndNot, a, b) } else { s.bin(And, a, b) };
                s.saturated(bits, x, r, over)
            }),
            Shl | LShr if by.is_some() => {
                let by = by.unwrap();
                let kept = if op == Shl { ones(bits) << by & ones(bits) } else { ones(bits) >> by };
                xs.iter().map(|x| self.with(op, *x, by)).collect::<Vec<_>>().into_iter().map(|x| self.with(And, x, spread(kept, bits))).collect()
            }
            AShr if by.is_some() => {
                let by = by.unwrap();
                let sign = spread(1 << (bits - 1) >> by, bits);
                let one = |s: &mut Self, x: Value| {
                    let x = s.with(LShr, x, by);
                    let x = s.with(And, x, spread(ones(bits) >> by, bits));
                    let x = s.with(Xor, x, sign);
                    let sign = s.word(sign);
                    s.sub(bits, x, sign)
                };
                xs.iter().map(|x| one(self, *x)).collect()
            }
            Rotl | Rotr if by.is_some() => {
                let left = if op == Rotl { by.unwrap() } else { by.unwrap().wrapping_neg() & (bits as u64 - 1) };
                let one = |s: &mut Self, x: Value| {
                    let up = s.with(Shl, x, left);
                    let up = s.with(And, up, spread(ones(bits) << left & ones(bits), bits));
                    let down = s.with(LShr, x, bits as u64 - left);
                    let down = s.with(And, down, spread(ones(bits) >> (bits as u64 - left), bits));
                    s.bin(Or, up, down)
                };
                if left == 0 { xs.to_vec() } else { xs.iter().map(|x| one(self, *x)).collect() }
            }
            _ => self.lanewise(ty, xs, ys, |s, x, y| s.b.bin(op, x, y)),
        }
    }
    fn bits_un(&mut self, op: UnOp, ty: Type, xs: &[Value]) -> Vec<Value> {
        use BinOp::{Add, And, LShr, Or, Shl, Sub, Xor};
        let bits = ty.scalar_bytes() * 8;
        if ty.scalar() == Type::B1 {
            return match op {
                UnOp::Not | UnOp::Clz | UnOp::Ctz => xs.iter().map(|x| self.with(Xor, *x, spread(1, 8))).collect(),
                _ => xs.to_vec(),
            };
        }
        match op {
            UnOp::Not => xs.iter().map(|x| self.not(*x)).collect(),
            UnOp::Neg => {
                let zero = self.word(0);
                xs.iter().map(|x| self.sub(bits, zero, *x)).collect()
            }
            UnOp::Abs => {
                let one = |s: &mut Self, x: Value| {
                    let tops = s.tops(bits, x);
                    let all = s.filled(bits, tops);
                    let x = s.bin(Xor, x, all);
                    let low = s.with(LShr, tops, bits as u64 - 1);
                    s.bin(Add, x, low)
                };
                xs.iter().map(|x| one(self, *x)).collect()
            }
            UnOp::Popcnt => {
                let one = |s: &mut Self, x: Value| {
                    let half = s.with(LShr, x, 1);
                    let half = s.with(And, half, spread(0x55, 8));
                    let x = s.bin(Sub, x, half);
                    let (a, b) = (s.with(And, x, spread(0x33, 8)), s.with(LShr, x, 2));
                    let b = s.with(And, b, spread(0x33, 8));
                    let x = s.bin(Add, a, b);
                    let b = s.with(LShr, x, 4);
                    let x = s.bin(Add, x, b);
                    let x = s.with(And, x, spread(0x0f, 8));
                    if bits == 8 {
                        return x;
                    }
                    let b = s.with(LShr, x, 8);
                    let x = s.bin(Add, x, b);
                    s.with(And, x, spread(0x1f, 16))
                };
                xs.iter().map(|x| one(self, *x)).collect()
            }
            UnOp::Bswap if bits == 8 => xs.to_vec(),
            UnOp::Bswap => {
                let one = |s: &mut Self, x: Value| {
                    let (up, down) = (s.with(Shl, x, 8), s.with(LShr, x, 8));
                    let (up, down) = (s.with(And, up, spread(0xff00, 16)), s.with(And, down, spread(0xff, 16)));
                    s.bin(Or, up, down)
                };
                xs.iter().map(|x| one(self, *x)).collect()
            }
            _ => self.lanewise(ty, xs, &[], |s, x, _| s.b.un(op, x)),
        }
    }
    fn move_mask(&mut self, ty: Type, xs: &[Value], to: Type) -> Value {
        let mut all = self.word(0);
        if ty.is_packed() {
            let bits = ty.scalar_bytes() * 8;
            let (gather, down) = if bits == 8 { (0x0102_0408_1020_4080, 56) } else { (1 << 60 | 1 << 45 | 1 << 30 | 1 << 15, 60) };
            let used = if ty.bytes() < WORD { ones(ty.bytes() * 8) } else { !0 };
            for (k, x) in xs.iter().enumerate() {
                let x = if ty.scalar() == Type::B1 { *x } else { self.with(BinOp::LShr, *x, bits as u64 - 1) };
                let x = self.with(BinOp::And, x, spread(1, bits) & used);
                let x = self.with(BinOp::Mul, x, gather);
                let x = self.with(BinOp::LShr, x, down);
                let x = self.with(BinOp::Shl, x, k as u64 * (64 / bits) as u64);
                all = self.bin(BinOp::Or, all, x);
            }
        } else {
            for (k, x) in xs.iter().enumerate() {
                let int = Type::int_of_bytes(ty.scalar_bytes());
                let bit = match self.truths.get(x) {
                    Some(b) => *b,
                    None => {
                        let x = if ty.is_float() { self.b.cast(CastOp::Bitcast, int, *x) } else if ty.scalar().is_ptr() { self.b.cast(CastOp::PtrToInt, int, *x) } else { *x };
                        let zero = self.constant(int, 0);
                        self.b.cmp(Cc::Slt, x, zero)
                    }
                };
                let x = self.b.cast(CastOp::Zext, Type::I64, bit);
                let x = self.with(BinOp::Shl, x, k as u64);
                all = self.bin(BinOp::Or, all, x);
            }
        }
        self.narrow(all, to)
    }
    fn masked(&mut self, truth: Value, ty: Type) -> Value {
        let v = self.b.cast(CastOp::Sext, ty, truth);
        self.truths.insert(v, truth);
        v
    }
    fn truth(&mut self, mask: Value) -> Value {
        if let Some(b) = self.truths.get(&mask) {
            return *b;
        }
        let zero = self.constant(self.b.f.ty(mask), 0);
        self.b.cmp(Cc::Ne, mask, zero)
    }

    fn to_words(&mut self, ty: Type, xs: &[Value]) -> Vec<Value> {
        if ty.is_packed() {
            return xs.to_vec();
        }
        let int = Type::int_of_bytes(ty.scalar_bytes());
        let plain: Vec<Value> = xs
            .iter()
            .map(|x| {
                let x = if ty.is_float() { self.b.cast(CastOp::Bitcast, int, *x) } else if ty.scalar().is_ptr() { self.b.cast(CastOp::PtrToInt, int, *x) } else { *x };
                self.wide(x)
            })
            .collect();
        if ty.scalar_bytes() == WORD {
            return plain;
        }
        let one = |s: &mut Self, c: &[Value]| match *c {
            [low, high] => {
                let high = s.with(BinOp::Shl, high, 32);
                s.bin(BinOp::Or, low, high)
            }
            _ => c[0],
        };
        plain.chunks(2).map(|c| one(self, c)).collect()
    }
    fn from_words(&mut self, ty: Type, words: &[Value]) -> Vec<Value> {
        if ty.is_packed() {
            return words.to_vec();
        }
        let bytes = ty.scalar_bytes();
        let int = Type::int_of_bytes(bytes);
        (0..ty.lanes())
            .map(|k| {
                let at = k * bytes;
                let x = self.with(BinOp::LShr, words[(at / WORD) as usize], (at % WORD * 8) as u64);
                let x = self.narrow(x, int);
                if ty.is_float() { self.b.cast(CastOp::Bitcast, ty.scalar(), x) } else if ty.scalar().is_ptr() { self.b.cast(CastOp::IntToPtr, ty.scalar(), x) } else { x }
            })
            .collect()
    }
    fn widened(&mut self, half: Value, signed: bool) -> Value {
        let x = self.with(BinOp::And, half, ones(32));
        let up = self.with(BinOp::Shl, x, 16);
        let x = self.bin(BinOp::Or, x, up);
        let x = self.with(BinOp::And, x, 0x0000_ffff_0000_ffff);
        let up = self.with(BinOp::Shl, x, 8);
        let x = self.bin(BinOp::Or, x, up);
        let x = self.with(BinOp::And, x, spread(0xff, 16));
        if !signed {
            return x;
        }
        let signs = self.with(BinOp::And, x, spread(0x80, 16));
        let (a, b) = (self.with(BinOp::Shl, signs, 9), self.with(BinOp::Shl, signs, 1));
        let above = self.bin(BinOp::Sub, a, b);
        self.bin(BinOp::Or, x, above)
    }
    fn narrowed(&mut self, x: Value) -> Value {
        let x = self.with(BinOp::And, x, spread(0xff, 16));
        let down = self.with(BinOp::LShr, x, 8);
        let x = self.bin(BinOp::Or, x, down);
        let x = self.with(BinOp::And, x, 0x0000_ffff_0000_ffff);
        let down = self.with(BinOp::LShr, x, 16);
        let x = self.bin(BinOp::Or, x, down);
        self.with(BinOp::And, x, ones(32))
    }
    fn cast(&mut self, op: CastOp, from: Type, to: Type, xs: &[Value]) -> Vec<Value> {
        if op == CastOp::Bitcast {
            let small = from.bytes() < WORD;
            let words = if from.is_vector() {
                self.to_words(from, xs)
            } else {
                let int = Type::int_of_bytes(from.bytes());
                let x = if from.is_float() { self.b.cast(op, int, xs[0]) } else if from.is_ptr() { self.b.cast(CastOp::PtrToInt, int, xs[0]) } else { xs[0] };
                vec![if small { self.wide(x) } else { x }]
            };
            if to.is_vector() {
                return self.from_words(to, &words);
            }
            let int = Type::int_of_bytes(to.bytes());
            let x = self.narrow(words[0], int);
            return vec![if to.is_float() { self.b.cast(op, to, x) } else if to.is_ptr() { self.b.cast(CastOp::IntToPtr, to, x) } else { x }];
        }
        if !from.is_packed() && !to.is_packed() {
            if op == CastOp::Trunc && from.lanes() > 1 {
                let kept: Vec<Option<Value>> = xs.iter().map(|x| self.truths.get(x).copied()).collect();
                return xs.iter().zip(kept).map(|(x, t)| t.map(|t| self.masked(t, to.scalar())).unwrap_or_else(|| self.b.cast(op, to.scalar(), *x))).collect();
            }
            if op == CastOp::Sext {
                let kept: Vec<Option<Value>> = xs.iter().map(|x| self.truths.get(x).copied()).collect();
                return xs.iter().zip(kept).map(|(x, t)| t.map(|t| self.masked(t, to.scalar())).unwrap_or_else(|| self.b.cast(op, to.scalar(), *x))).collect();
            }
            return xs.iter().map(|x| self.b.cast(op, to.scalar(), *x)).collect();
        }
        if from.is_packed() && to.is_packed() {
            return self.repacked(op, from, to, xs);
        }
        let lanes: Vec<Value> = if from.is_packed() { (0..from.lanes()).map(|k| self.lane(xs, from, k)).collect() } else { xs.to_vec() };
        let lanes: Vec<Value> = lanes.iter().map(|x| self.b.cast(op, to.scalar(), *x)).collect();
        if to.is_packed() { self.packed(to, &lanes) } else { lanes }
    }
    fn repacked(&mut self, op: CastOp, from: Type, to: Type, xs: &[Value]) -> Vec<Value> {
        let truths = from.scalar() == Type::B1;
        let signed = op == CastOp::Sext && !truths;
        let mut out = match (from.scalar_bytes(), to.scalar_bytes()) {
            (1, 2) => (0..to.bytes().div_ceil(WORD))
                .map(|k| {
                    let half = self.with(BinOp::LShr, xs[(k / 2) as usize], (k % 2 * 32) as u64);
                    self.widened(half, signed)
                })
                .collect(),
            (2, 1) => {
                let halves: Vec<Value> = xs.iter().map(|x| self.narrowed(*x)).collect();
                let one = |s: &mut Self, c: &[Value]| match *c {
                    [low, high] => {
                        let high = s.with(BinOp::Shl, high, 32);
                        s.bin(BinOp::Or, low, high)
                    }
                    _ => c[0],
                };
                halves.chunks(2).map(|c| one(self, c)).collect()
            }
            _ => xs.to_vec(),
        };
        let bits = to.scalar_bytes() * 8;
        if to.scalar() == Type::B1 {
            out = out.into_iter().map(|x| self.with(BinOp::And, x, spread(1, 8))).collect();
        } else if truths && op == CastOp::Sext {
            let one = |s: &mut Self, x: Value| {
                let x = s.with(BinOp::And, x, spread(1, bits));
                let up = s.with(BinOp::Shl, x, bits as u64);
                s.bin(BinOp::Sub, up, x)
            };
            out = out.into_iter().map(|x| one(self, x)).collect();
        }
        out
    }

    fn shuffle(&mut self, ty: Type, xs: Vec<Value>, ys: Vec<Value>, mask: &[u8]) -> Vec<Value> {
        if !ty.is_packed() {
            return mask.iter().map(|k| if (*k as usize) < xs.len() { xs[*k as usize] } else { ys[*k as usize - xs.len()] }).collect();
        }
        let bytes = ty.scalar_bytes();
        let per = (WORD / bytes) as usize;
        let n = ty.lanes();
        let place = |l: u8| {
            let (from, l) = if (l as u32) < n { (&xs, l as u32) } else { (&ys, l as u32 - n) };
            (from[l as usize / per], l % per as u32 * bytes)
        };
        let one = |s: &mut Self, lanes: &[u8]| {
            let places: Vec<(Value, u32)> = lanes.iter().map(|l| place(*l)).collect();
            let (first, whole) = (places[0].0, lanes.len() == per);
            if whole && bytes == 1 && places.iter().zip(0..).all(|(p, k)| *p == (first, 7 - k)) {
                return s.b.un(UnOp::Bswap, first);
            }
            if whole && places.iter().all(|p| *p == places[0]) {
                let x = s.with(BinOp::LShr, first, places[0].1 as u64 * 8);
                let x = s.with(BinOp::And, x, ones(bytes * 8));
                return s.with(BinOp::Mul, x, spread(1, bytes * 8));
            }
            let mut groups: Vec<(Value, i32, u64)> = vec![];
            for (k, (from, at)) in places.iter().enumerate() {
                let to = k as u32 * bytes;
                let taken = ones(bytes * 8) << (at * 8);
                let by = to as i32 - *at as i32;
                match groups.iter_mut().find(|g| g.0 == *from && g.1 == by) {
                    Some(g) => g.2 |= taken,
                    None => groups.push((*from, by, taken)),
                }
            }
            let mut all = s.word(0);
            for (from, by, taken) in groups {
                let left_by_shift = if by >= 0 { !0 >> (by * 8) } else { !0 << (-by * 8) };
                let x = if taken == left_by_shift { from } else { s.with(BinOp::And, from, taken) };
                let x = s.with(if by >= 0 { BinOp::Shl } else { BinOp::LShr }, x, by.unsigned_abs() as u64 * 8);
                all = s.bin(BinOp::Or, all, x);
            }
            all
        };
        mask.chunks(per).map(|lanes| one(self, lanes)).collect()
    }
    fn looked_up(&mut self, xs: &[Value], ys: &[Value]) -> Vec<Value> {
        let slot = *self.slot.get_or_insert_with(|| self.b.slot(LOOKUP, LOOKUP));
        let mut out = vec![];
        for (table, index) in xs.chunks(2).zip(ys.chunks(2)) {
            let at = self.b.ins(Inst::SlotAddr(slot, 0));
            self.b.store(table[0], at, 0);
            self.b.store(table[1], at, WORD as i32);
            for &index in index {
                let lanes: Vec<Value> = (0..WORD)
                    .map(|k| {
                        let i = self.with(BinOp::LShr, index, k as u64 * 8);
                        let i = self.with(BinOp::And, i, LOOKUP as u64 - 1);
                        let p = self.b.addr(at, i, 1, 0);
                        self.b.load(Type::I8, p, 0)
                    })
                    .collect();
                let all = self.packed(Type::I8.vec(WORD), &lanes)[0];
                let tops = self.tops(8, index);
                let none = self.filled(8, tops);
                out.push(self.bin(BinOp::AndNot, all, none));
            }
        }
        out
    }
    fn reduce(&mut self, op: RedOp, ty: Type, xs: &[Value]) -> Value {
        let mut xs = xs.to_vec();
        if !ty.is_packed() {
            while xs.len() > 1 {
                let h = xs.len() / 2;
                xs = (0..h).map(|k| self.b.bin(op.bin(), xs[k], xs[k + h])).collect();
            }
            return xs[0];
        }
        while xs.len() > 1 {
            let h = xs.len() / 2;
            xs = (0..h).map(|k| self.bits_bin(op.bin(), ty.scalar().vec(8 / ty.scalar_bytes()), &[xs[k]], &[xs[k + h]])[0]).collect();
        }
        let mut x = xs[0];
        let mut bytes = ty.bytes().min(WORD);
        while bytes > ty.scalar_bytes() {
            bytes /= 2;
            let high = self.with(BinOp::LShr, x, bytes as u64 * 8);
            x = self.bits_bin(op.bin(), ty.scalar().vec(8 / ty.scalar_bytes()), &[x], &[high])[0];
        }
        self.narrow(x, ty.scalar())
    }
    fn part_loads(ty: Type) -> impl Iterator<Item = (u32, Type)> {
        let (n, part) = ty.scalar_parts();
        let small = ty.is_packed() && ty.bytes() < WORD;
        let loaded = if small { Type::int_of_bytes(ty.bytes()) } else { part };
        (0..n).map(move |k| (k * part.bytes(), loaded))
    }
    fn near(&mut self, p: Value, o: i32, ty: Type) -> (Value, i32) {
        if o.checked_add(ty.bytes() as i32).is_some() { (p, o) } else { (self.b.addr(p, Value::NONE, 1, o), 0) }
    }
    fn part_mem(m: Mem, at: u32, ty: Type) -> Mem {
        let align = if at == 0 { m.align_log2 } else { m.align_log2.min(at.trailing_zeros() as u8) };
        Mem { align_log2: align.min(ty.bytes().trailing_zeros() as u8), flags: m.flags & !Mem::NONTEMPORAL, ..m }
    }

    fn inst(&mut self, i: InstId) {
        use Inst::*;
        let old = self.old;
        let node = old.insts[i];
        let op = node.op;
        let ty = |v: Value| old.ty(v);
        let mut vectors = node.results().any(|v| ty(v).is_vector());
        old.operands(&op, |v| vectors |= ty(v).is_vector());
        if let Digest(..) | Sha(..) = op {
            let never = self.constant(Type::B1, 0);
            self.b.emit(Check(never, TrapCode::Unreachable));
            let to = ty(node.first);
            let (n, part) = to.scalar_parts();
            let zero = self.constant(part, 0);
            return self.set(node.first, &vec![zero; n as usize]);
        }
        if !vectors {
            return self.same(node, i);
        }
        let to = if node.count > 0 { ty(node.first) } else { Type::B1 };
        let out = match op {
            Vconst(ty, c) => {
                let bytes = &old.consts[c];
                let word = |b: &[u8]| b.iter().rev().fold(0u64, |w, b| w << 8 | *b as u64);
                let (n, part) = ty.scalar_parts();
                let size = if ty.is_packed() { WORD } else { part.bytes() } as usize;
                let words: Vec<u64> = bytes.chunks(size).map(word).collect();
                debug_assert_eq!(words.len(), n as usize);
                words.into_iter().map(|w| self.constant(part, w)).collect()
            }
            Splat(ty, x) => {
                let x = self.one(x);
                let (n, _) = ty.scalar_parts();
                let one = if ty.is_packed() {
                    let x = self.wide(x);
                    self.with(BinOp::Mul, x, spread(1, ty.scalar_bytes() * 8))
                } else {
                    x
                };
                vec![one; n as usize]
            }
            Bin(op, x, y) => {
                let (xs, ys) = (self.of(x), self.of(y));
                if to.is_packed() {
                    self.bits_bin(op, to, &xs, &ys)
                } else {
                    let truths: Vec<Option<(Value, Value)>> = xs.iter().zip(&ys).map(|(x, y)| Some((*self.truths.get(x)?, *self.truths.get(y)?))).collect();
                    let logic = matches!(op, BinOp::And | BinOp::Or | BinOp::Xor | BinOp::AndNot);
                    let each = xs.iter().zip(&ys).zip(truths);
                    each.map(|((x, y), t)| match t {
                        Some((a, b)) if logic => {
                            let t = self.b.bin(op, a, b);
                            self.masked(t, to.scalar())
                        }
                        _ => self.b.bin(op, *x, *y),
                    })
                    .collect()
                }
            }
            Un(UnOp::MoveMask, x) => {
                let xs = self.of(x);
                vec![self.move_mask(ty(x), &xs, to)]
            }
            Un(op, x) => {
                let xs = self.of(x);
                if to.is_packed() {
                    self.bits_un(op, to, &xs)
                } else {
                    let one = |s: &mut Self, x: Value| match s.truths.get(&x).copied() {
                        Some(t) if op == UnOp::Not => {
                            let t = s.b.un(op, t);
                            s.masked(t, to.scalar())
                        }
                        _ => s.b.un(op, x),
                    };
                    xs.iter().map(|x| one(self, *x)).collect()
                }
            }
            Cast(op, to, x) => {
                let xs = self.of(x);
                self.cast(op, ty(x), to, &xs)
            }
            Cmp(cc, x, y) => {
                let from = ty(x);
                let (xs, ys) = (self.of(x), self.of(y));
                let truths = from.scalar() == Type::B1;
                let cc = if truths && matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge) { cc.swap().unsigned() } else { cc };
                let one = |s: &mut Self, x: Value, y: Value| {
                    if from.is_packed() {
                        s.compared(from.scalar_bytes() * 8, cc, x, y)
                    } else {
                        let t = s.b.cmp(cc, x, y);
                        s.masked(t, to.scalar())
                    }
                };
                xs.iter().zip(&ys).map(|(x, y)| one(self, *x, *y)).collect()
            }
            Fcmp(cc, x, y) => {
                let (xs, ys) = (self.of(x), self.of(y));
                let one = |s: &mut Self, x: Value, y: Value| {
                    let t = s.b.ins(Fcmp(cc, x, y));
                    s.masked(t, to.scalar())
                };
                xs.iter().zip(&ys).map(|(x, y)| one(self, *x, *y)).collect()
            }
            Select(c, x, y) => {
                let (cs, xs, ys) = (self.of(c), self.of(x), self.of(y));
                let by_part = ty(c).is_vector();
                let one = |s: &mut Self, k: usize| {
                    if by_part && to.is_packed() {
                        let mask = if ty(c).scalar() == Type::B1 { s.filled_from_low(cs[k]) } else { cs[k] };
                        return s.pick(mask, xs[k], ys[k]);
                    }
                    let c = if by_part { s.truth(cs[k]) } else { cs[0] };
                    s.b.ins(Select(c, xs[k], ys[k]))
                };
                (0..xs.len()).map(|k| one(self, k)).collect()
            }
            Fma(x, y, z) => {
                let (xs, ys, zs) = (self.of(x), self.of(y), self.of(z));
                (0..xs.len()).map(|k| self.b.ins(Fma(xs[k], ys[k], zs[k]))).collect()
            }
            BlackBox(x) => self.of(x).into_iter().map(|x| self.b.ins(BlackBox(x))).collect(),
            Load(ty, p, o, m) => {
                let p = self.one(p);
                let (p, o) = self.near(p, o, ty);
                let one = |s: &mut Self, (at, part): (u32, Type)| {
                    let x = s.b.ins(Load(part, p, o + at as i32, Self::part_mem(m, at, part)));
                    if ty.is_packed() { s.wide(x) } else { x }
                };
                Self::part_loads(ty).map(|p| one(self, p)).collect()
            }
            AtomicLoad(ty, p, order) => {
                let p = self.one(p);
                let one = |s: &mut Self, (at, part): (u32, Type)| {
                    let p = if at == 0 { p } else { s.b.addr(p, Value::NONE, 1, at as i32) };
                    let x = s.b.ins(AtomicLoad(part, p, order));
                    if ty.is_packed() { s.wide(x) } else { x }
                };
                Self::part_loads(ty).map(|p| one(self, p)).collect()
            }
            Store(v, p, o, m) => {
                let (vs, p) = (self.of(v), self.one(p));
                let (p, o) = self.near(p, o, ty(v));
                for ((at, part), x) in Self::part_loads(ty(v)).zip(vs) {
                    let x = if ty(v).is_packed() { self.narrow(x, part) } else { x };
                    self.b.emit(Store(x, p, o + at as i32, Self::part_mem(m, at, part)));
                }
                return;
            }
            AtomicStore(v, p, order) => {
                let (vs, p) = (self.of(v), self.one(p));
                for ((at, part), x) in Self::part_loads(ty(v)).zip(vs) {
                    let x = if ty(v).is_packed() { self.narrow(x, part) } else { x };
                    let p = if at == 0 { p } else { self.b.addr(p, Value::NONE, 1, at as i32) };
                    self.b.emit(AtomicStore(x, p, order));
                }
                return;
            }
            Extract(x, l) => {
                let xs = self.of(x);
                vec![if ty(x).is_packed() { self.lane(&xs, ty(x), l as u32) } else { xs[l as usize] }]
            }
            Insert(x, y, l) => {
                let (mut xs, y) = (self.of(x), self.one(y));
                if to.is_packed() {
                    let bits = to.scalar_bytes() * 8;
                    let per = 64 / bits;
                    let (k, at) = ((l as u32 / per) as usize, l as u32 % per * bits);
                    let rest = self.with(BinOp::And, xs[k], !(ones(bits) << at));
                    let y = self.wide(y);
                    let y = self.with(BinOp::Shl, y, at as u64);
                    xs[k] = self.bin(BinOp::Or, rest, y);
                } else {
                    xs[l as usize] = y;
                }
                xs
            }
            Shuffle(x, y, c) => {
                let (xs, ys) = (self.of(x), self.of(y));
                self.shuffle(ty(x), xs, ys, &old.consts[c])
            }
            ShuffleBytes(x, y) => {
                let (xs, ys) = (self.of(x), self.of(y));
                self.looked_up(&xs, &ys)
            }
            Reduce(op, x) => {
                let xs = self.of(x);
                vec![self.reduce(op, ty(x), &xs)]
            }
            Call(callee, args) => {
                let tys: Vec<Type> = node.results().map(ty).collect();
                let results = results(&tys);
                let (callee, args) = (self.callee(callee), self.args(args, results.bytes));
                let i = self.b.f.make_inst(Call(callee, args), &results.kept, self.b.span);
                let cur = self.b.cur;
                self.b.f.blocks[cur].insts.push(i);
                let kept: Vec<Value> = self.b.f.insts[i].results().collect();
                let mut new = self.fetched(&results, &tys, &kept).into_iter();
                for v in node.results() {
                    let n = ty(v).scalar_parts().0 as usize;
                    let parts: Vec<Value> = new.by_ref().take(n).collect();
                    self.set(v, &parts);
                }
                return;
            }
            _ => unreachable!("{op:?} on vectors"),
        };
        self.set(node.first, &out);
    }
    fn same(&mut self, node: InstNode, i: InstId) {
        let mut op = node.op;
        if let Inst::Iconst(ty, c) = op {
            let c = self.constant(ty, c as u64 & ones(ty.scalar_bits()));
            return self.set(node.first, &[c]);
        }
        let list = visit_direct(&mut op, |v| *v = self.parts[self.places[*v].0 as usize]);
        if let Inst::Call(_, l) | Inst::Syscall(l) = &mut op {
            *l = self.list(list.unwrap());
        }
        let tys: Vec<Type> = node.results().map(|v| self.old.ty(v)).collect();
        let new = self.b.f.make_inst(op, &tys, self.old.spans[i]);
        let cur = self.b.cur;
        self.b.f.blocks[cur].insts.push(new);
        for (v, r) in node.results().zip(self.b.f.insts[new].results()) {
            self.set(v, &[r]);
        }
    }
    fn args(&mut self, l: List<Value>, bytes: u32) -> List<Value> {
        let mut new: Vec<Value> = self.old.vals[l].iter().flat_map(|v| self.of(*v)).collect();
        if bytes > 0 {
            let slot = *self.room.get_or_insert_with(|| self.b.slot(bytes, WORD));
            let size = &mut self.b.f.slots[slot].size;
            *size = (*size).max(bytes);
            new.push(self.b.ins(Inst::SlotAddr(slot, 0)));
        }
        self.b.list(&new)
    }
    fn fetched(&mut self, results: &Results, tys: &[Type], kept: &[Value]) -> Vec<Value> {
        if results.bytes == 0 {
            return kept.to_vec();
        }
        let area = self.b.ins(Inst::SlotAddr(self.room.expect("results have room"), 0));
        let mut kept = kept.iter();
        let one = |(place, ty): (&Option<u32>, &Type)| match place {
            None => *kept.next().unwrap(),
            Some(at) => self.b.load(*ty, area, *at as i32),
        };
        results.places.iter().zip(&apart(tys)).map(one).collect()
    }
    fn arriving(&self, t: Target) -> Vec<Type> {
        let params = &self.old.blocks[t.block].params;
        params[..params.len() - t.args.len()].iter().map(|v| self.old.ty(*v)).collect()
    }
    fn arrival(&mut self, t: Target) -> Target {
        let old = self.old;
        let tys = self.arriving(t);
        let results = results(&tys);
        if results.bytes == 0 {
            return self.target(t);
        }
        let cur = self.b.cur;
        let block = self.b.block();
        self.b.f.blocks[block].cold = old.blocks[t.block].cold;
        self.b.cur = block;
        let kept: Vec<Value> = results.kept.iter().map(|ty| self.b.f.add_param(block, *ty)).collect();
        let mut args = self.fetched(&results, &tys, &kept);
        args.extend(old.vals[t.args].iter().flat_map(|v| self.of(*v)));
        self.b.jump(t.block, &args);
        self.b.cur = cur;
        self.b.target(block, &[])
    }
    fn returned(&mut self, l: List<Value>) -> List<Value> {
        let old = self.old;
        let tys: Vec<Type> = old.vals[l].iter().map(|v| old.ty(*v)).collect();
        let results = results(&tys);
        let all: Vec<Value> = old.vals[l].iter().flat_map(|v| self.of(*v)).collect();
        let mut kept = vec![];
        for (v, place) in all.into_iter().zip(&results.places) {
            match place {
                None => kept.push(v),
                Some(at) => self.b.store(v, self.area.expect("a caller gives room for results"), *at as i32),
            }
        }
        self.b.list(&kept)
    }
    fn target(&mut self, t: Target) -> Target {
        Target { block: t.block, args: self.list(t.args) }
    }
    fn term(&mut self, b: Block) {
        let term = match self.old.blocks[b].term {
            Term::Jump(t) => Term::Jump(self.target(t)),
            Term::Br { cond, then, els, hint } => Term::Br { cond: self.one(cond), then: self.target(then), els: self.target(els), hint },
            Term::Switch { val, cases, default } => {
                let new: Vec<(i64, Target)> = self.old.cases[cases].iter().map(|(k, t)| (*k, self.target(*t))).collect();
                let cases = self.b.f.cases.extend(new);
                Term::Switch { val: self.one(val), cases, default: self.target(default) }
            }
            Term::Ret(l) => Term::Ret(self.returned(l)),
            Term::Fail(l) => Term::Fail(self.returned(l)),
            Term::Invoke { callee, args, ok, err } => {
                let sizes = [ok, err].map(|t| results(&self.arriving(t)).bytes);
                let args = self.args(args, sizes[0].max(sizes[1]));
                Term::Invoke { callee: self.callee(callee), args, ok: self.arrival(ok), err: self.arrival(err) }
            }
            Term::TailCall(c, l) => {
                let mut new: Vec<Value> = self.old.vals[l].iter().flat_map(|v| self.of(*v)).collect();
                new.extend(self.area);
                Term::TailCall(self.callee(c), self.b.list(&new))
            }
            t => t,
        };
        self.b.term(term);
    }
}
