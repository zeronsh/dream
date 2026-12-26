use crate::machine::Machine;
use dream_cpu::Cpu;
use dream_ir::build::Builder;
use dream_ir::*;
use std::marker::PhantomData;

const BYTES32: Type = Type::I8.vec(32);
const BYTES16: Type = Type::I8.vec(16);
const TWO: i64 = 64;
const PAGE: i64 = 4096;

pub fn expand_ops<M: Machine>(f: &Function, cpu: &Cpu, wide: bool) -> Option<Function> {
    let work: Vec<Block> = f.blocks.iter_enumerated().filter(|(_, d)| d.insts.iter().any(|i| M::needs_expansion(f, cpu, wide, d.cold, &f.insts[*i].op))).map(|b| b.0).collect();
    if work.is_empty() {
        return None;
    }
    let short = short_lengths(f);
    let mut f = f.clone();
    let before = f.blocks.len();
    let mut opened = work.clone();
    for b in work {
        let d = &mut f.blocks[b];
        let (insts, term, span, cold) = (std::mem::take(&mut d.insts), std::mem::replace(&mut d.term, Term::None), d.term_span, d.cold);
        let first = Block(f.blocks.len() as u32);
        let mut answer = None;
        let mut x = Expander { b: Builder::at(&mut f, b), cpu, wide, short: short.iter().find(|s| s.0 == b).map(|s| s.1), machine: PhantomData::<M> };
        for i in insts {
            let op = x.b.f.insts[i].op;
            if M::needs_expansion(x.b.f, cpu, wide, cold, &op) {
                x.b.span = x.b.f.spans[i];
                let new = x.lower(op);
                answer = matches!(op, Inst::MemEq(..)).then_some(i);
                x.b.f.insts[i].op = new;
                if new == Inst::Nop {
                    continue;
                }
            }
            let cur = x.b.cur;
            x.b.f.blocks[cur].insts.push(i);
        }
        let last = x.b.cur;
        let d = &mut f.blocks[last];
        d.term = term;
        d.term_span = span;
        d.cold = cold;
        if let (Some(i), [_, end]) = (answer, &d.insts[..])
            && i == *end
        {
            branch_at_once(&mut f, first, last, i);
        }
    }
    opened.extend((before..f.blocks.len()).map(|b| Block(b as u32)));
    take_known_ways(&mut f, &opened);
    Some(f)
}

fn short_lengths(f: &Function) -> Vec<(Block, Value)> {
    let below = |b: &BlockData| match b.term {
        Term::Br { cond, then, els, .. } if then.block != els.block => match f.def_inst(cond)? {
            Inst::Cmp(Cc::Ult, n, most) if f.as_iconst(most) == Some(32) => Some((then.block, n)),
            _ => None,
        },
        _ => None,
    };
    let mut found: Vec<(Block, Value)> = f.blocks.iter().filter_map(below).collect();
    if !found.is_empty() {
        let mut ways = vec![0u32; f.blocks.len()];
        f.blocks.ids().for_each(|b| f.successors(b, |t| ways[t.block.0 as usize] += 1));
        found.retain(|s| ways[s.0.0 as usize] == 1);
    }
    found
}

fn take_known_ways(f: &mut Function, blocks: &[Block]) {
    let mut any = false;
    for &b in blocks {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            let known = |v: Value| f.as_iconst(v).filter(|_| f.ty(v) == Type::I64);
            let op = match f.insts[i].op {
                Inst::Bin(o, x, y) => match (o, known(x), known(y)) {
                    (BinOp::Add, Some(x), Some(y)) => Inst::Iconst(Type::I64, x.wrapping_add(y)),
                    (BinOp::Sub, Some(x), Some(y)) => Inst::Iconst(Type::I64, x.wrapping_sub(y)),
                    (BinOp::And, Some(x), Some(y)) => Inst::Iconst(Type::I64, x & y),
                    (BinOp::UMin, Some(x), Some(y)) => Inst::Iconst(Type::I64, (x as u64).min(y as u64) as i64),
                    _ => continue,
                },
                Inst::Cmp(cc, x, y) => match (known(x), known(y)) {
                    (Some(x), Some(y)) => Inst::Iconst(Type::B1, cc.holds(x, y) as i64),
                    _ => continue,
                },
                _ => continue,
            };
            f.insts[i].op = op;
        }
        if let Term::Br { cond, then, els, .. } = f.blocks[b].term
            && let Some(k) = f.as_iconst(cond)
        {
            f.blocks[b].term = Term::Jump(if k & 1 != 0 { then } else { els });
            any = true;
        }
    }
    if any {
        f.compact();
    }
}

fn branch_at_once(f: &mut Function, first: Block, last: Block, i: InstId) {
    let r = f.insts[i].first;
    let Term::Br { cond, then, els, hint } = f.blocks[last].term else { return };
    if cond != r {
        return;
    }
    let mut uses = 0;
    for d in f.blocks.iter() {
        d.insts.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| uses += (v == r) as u32));
        f.term_operands(&d.term, |v| uses += (v == r) as u32);
    }
    if uses != 1 {
        return;
    }
    let same = |f: &mut Function, t: Target| {
        let args = f.vals[t.args].to_vec();
        Target { args: f.vals.extend(args), ..t }
    };
    for b in (first.0..f.blocks.len() as u32).map(Block).filter(|b| *b != last) {
        let known = |f: &Function, t: Target| if t.block == last { f.as_iconst(f.vals[t.args][0]).map(|k| if k & 1 != 0 { then } else { els }) } else { None };
        f.blocks[b].term = match f.blocks[b].term {
            Term::Jump(t) if t.block == last => match known(f, t) {
                Some(to) => Term::Jump(same(f, to)),
                None => Term::Br { cond: f.vals[t.args][0], then: same(f, then), els: same(f, els), hint },
            },
            Term::Br { cond, then: a, els: c, hint } => {
                let [a, c] = [a, c].map(|t| known(f, t).map_or(t, |to| same(f, to)));
                Term::Br { cond, then: a, els: c, hint }
            }
            t => t,
        };
    }
}

pub fn splat_bits(f: &Function, v: Value) -> Option<u64> {
    match f.def_inst(v)? {
        Inst::Splat(_, x) => f.as_iconst(x).map(|x| x as u64),
        Inst::Vconst(ty, c) => {
            let n = ty.scalar_bytes() as usize;
            let lanes = &f.consts[c];
            let mut first = [0; 8];
            first[..n].copy_from_slice(&lanes[..n]);
            lanes.chunks(n).all(|l| l == &lanes[..n]).then(|| u64::from_le_bytes(first))
        }
        _ => None,
    }
}
pub fn b1_op(o: BinOp) -> Option<BinOp> {
    use BinOp::*;
    Some(match o {
        Add | Sub | Xor => Xor,
        And | Mul | UMin | SMax => And,
        Or | UMax | SMin | UAddSat | SAddSat => Or,
        AndNot | USubSat | SSubSat => AndNot,
        _ => return None,
    })
}
struct Expander<'a, M> {
    b: Builder<'a>,
    cpu: &'a Cpu,
    wide: bool,
    short: Option<Value>,
    machine: PhantomData<M>,
}

impl<M: Machine> Expander<'_, M> {
    fn ty(&self, v: Value) -> Type {
        self.b.f.ty(v)
    }
    fn splat(&mut self, ty: Type, v: i64) -> Value {
        let c = self.b.iconst(ty.scalar(), v);
        self.b.ins(Inst::Splat(ty, c))
    }
    fn copy(&mut self, v: Value) -> Inst {
        if self.ty(v) == Type::B1 {
            let z = self.b.iconst(Type::B1, 0);
            return Inst::Bin(BinOp::Or, v, z);
        }
        Inst::Cast(CastOp::Bitcast, self.ty(v), v)
    }

    fn sum_up_to_most(&mut self, x: Value, y: Value) -> Inst {
        let ty = self.ty(x);
        let sum = self.b.ins(Inst::Ovf(CkOp::UAdd, x, y));
        let (full, done) = (self.b.block(), self.b.block());
        let r = self.b.f.add_param(done, ty);
        self.b.br(Value(sum.0 + 1), full, &[], done, &[sum]);
        let from = self.b.cur;
        if let Term::Br { hint, .. } = &mut self.b.f.blocks[from].term {
            *hint = Hint::Unlikely;
        }
        self.b.f.blocks[full].cold = true;
        self.b.switch_to(full);
        let most = self.b.iconst(ty, -1);
        self.b.jump(done, &[most]);
        self.b.switch_to(done);
        self.copy(r)
    }

    fn lower(&mut self, op: Inst) -> Inst {
        match op {
            Inst::Bin(BinOp::UAddSat, x, y) if !self.ty(x).is_vector() => self.sum_up_to_most(x, y),
            Inst::MemCopy(d, s, n, _) => self.copy_bytes(d, s, n, false),
            Inst::MemMove(d, s, n, _) => self.copy_bytes(d, s, n, true),
            Inst::MemSet(d, c, n, _) => self.set_bytes(d, c, n),
            Inst::MemEq(p, q, n) => self.equal_bytes(p, q, n),
            Inst::MemCmp(p, q, n) => self.compare_bytes(p, q, n),
            Inst::Bin(o, x, y) => self.bin(o, x, y),
            Inst::Un(o, x) => self.un(o, x),
            Inst::Cast(o, to, x) => self.cast(o, to, x),
            _ => unreachable!(),
        }
    }

    fn lanes(&mut self, to: Type, n: u32, mut f: impl FnMut(&mut Self, u8) -> Value) -> Inst {
        let zeros = vec![0u8; to.bytes() as usize];
        let mut acc = self.b.vconst(to, &zeros);
        for k in 0..n {
            let v = f(self, k as u8);
            let op = Inst::Insert(acc, v, k as u8);
            if k == n - 1 {
                return op;
            }
            acc = self.b.ins(op);
        }
        unreachable!()
    }
    fn bin(&mut self, o: BinOp, x: Value, y: Value) -> Inst {
        use BinOp::*;
        let ty = self.ty(x);
        let (sb, st) = (ty.scalar_bytes(), ty.scalar());
        let bits = ty.scalar_bits() as i64;
        if st == Type::B1 {
            return match o {
                Shl | LShr | AShr | Rotl | Rotr | UDiv | SDiv => {
                    let z = self.splat(ty, 0);
                    Inst::Bin(Or, x, z)
                }
                _ => Inst::Bin(Xor, x, x),
            };
        }
        match o {
            Rotl | Rotr if splat_bits(self.b.f, y).is_some() => {
                let left = splat_bits(self.b.f, y).unwrap() as i64 & (bits - 1);
                let left = if o == Rotl { left } else { -left & (bits - 1) };
                let (l, r) = (self.splat(ty, left), self.splat(ty, -left & (bits - 1)));
                let hi = self.shift(Shl, x, l);
                let lo = self.shift(LShr, x, r);
                Inst::Bin(Or, hi, lo)
            }
            Rotl | Rotr => {
                let m = self.splat(ty, bits - 1);
                let zero = self.splat(ty, 0);
                let n = self.b.bin(Sub, zero, y);
                let (n, y) = (self.b.bin(And, n, m), self.b.bin(And, y, m));
                let (l, r) = if o == Rotl { (y, n) } else { (n, y) };
                let hi = self.shift(Shl, x, l);
                let lo = self.shift(LShr, x, r);
                Inst::Bin(Or, hi, lo)
            }
            SMin | SMax | UMin | UMax => {
                let k = match o {
                    SMin => Cc::Slt,
                    SMax => Cc::Sgt,
                    UMin => Cc::Ult,
                    _ => Cc::Ugt,
                };
                let m = self.b.cmp(k, x, y);
                Inst::Select(m, x, y)
            }
            AShr if sb == 8 => {
                let sign = self.splat(ty, i64::MIN);
                let m = self.shift(LShr, sign, y);
                let t = self.shift(LShr, x, y);
                let t = self.b.bin(Xor, t, m);
                Inst::Bin(Sub, t, m)
            }
            Shl | LShr | AShr if sb < 4 => {
                let wide = Type::I32.vec(ty.lanes());
                let ext = if o == AShr { CastOp::Sext } else { CastOp::Zext };
                let m = self.splat(ty, bits - 1);
                let y = self.b.bin(And, y, m);
                let (a, n) = (self.b.cast(ext, wide, x), self.b.cast(CastOp::Zext, wide, y));
                let r = self.shift(o, a, n);
                Inst::Cast(CastOp::Trunc, ty, r)
            }
            SMulHi | UMulHi if sb == 1 => {
                let wide = Type::I16.vec(ty.lanes());
                let ext = if o == SMulHi { CastOp::Sext } else { CastOp::Zext };
                let (a, c) = (self.b.cast(ext, wide, x), self.b.cast(ext, wide, y));
                let p = self.b.bin(Mul, a, c);
                let eight = self.splat(wide, 8);
                let h = self.b.bin(LShr, p, eight);
                Inst::Cast(CastOp::Trunc, ty, h)
            }
            UAddSat if sb == 4 => {
                let ones = self.splat(ty, -1);
                let room = self.b.bin(Xor, y, ones);
                let most = self.b.bin(UMin, x, room);
                Inst::Bin(Add, most, y)
            }
            USubSat if sb == 4 => {
                let most = self.b.bin(UMax, x, y);
                Inst::Bin(Sub, most, y)
            }
            UAddSat => {
                let s = self.b.bin(Add, x, y);
                let m = self.b.cmp(Cc::Ult, s, x);
                Inst::Bin(Or, s, m)
            }
            USubSat => {
                let s = self.b.bin(Sub, x, y);
                let m = self.b.cmp(Cc::Ult, x, y);
                Inst::Bin(AndNot, s, m)
            }
            SAddSat | SSubSat => {
                let s = self.b.bin(if o == SAddSat { Add } else { Sub }, x, y);
                let a = self.b.bin(Xor, x, s);
                let c = if o == SAddSat { self.b.bin(Xor, y, s) } else { self.b.bin(Xor, x, y) };
                let v = self.b.bin(And, a, c);
                let zero = self.splat(ty, 0);
                let over = self.b.cmp(Cc::Slt, v, zero);
                let neg = self.b.cmp(Cc::Slt, s, zero);
                let min = self.splat(ty, if sb == 8 { i64::MIN } else { i32::MIN as i64 });
                let limit = self.b.bin(Xor, neg, min);
                Inst::Select(over, limit, s)
            }
            _ => self.lanes(ty, ty.lanes(), |s, k| {
                let (a, c) = (s.b.ins(Inst::Extract(x, k)), s.b.ins(Inst::Extract(y, k)));
                s.b.bin(o, a, c)
            }),
        }
    }
    fn shift(&mut self, o: BinOp, x: Value, n: Value) -> Value {
        let op = Inst::Bin(o, x, n);
        let op = if M::needs_expansion(self.b.f, self.cpu, self.wide, false, &op) { self.bin(o, x, n) } else { op };
        self.b.ins(op)
    }
    fn un(&mut self, o: UnOp, x: Value) -> Inst {
        let ty = self.ty(x);
        if ty.scalar() == Type::B1 {
            return if matches!(o, UnOp::Clz | UnOp::Ctz) {
                Inst::Un(UnOp::Not, x)
            } else {
                let z = self.splat(ty, 0);
                Inst::Bin(BinOp::Or, x, z)
            };
        }
        let x = if o == UnOp::Clz { self.b.un(UnOp::Bitrev, x) } else { x };
        let one = self.splat(ty, 1);
        let below = self.b.bin(BinOp::Sub, x, one);
        let m = self.b.bin(BinOp::AndNot, below, x);
        Inst::Un(UnOp::Popcnt, m)
    }
    fn cast(&mut self, o: CastOp, to: Type, x: Value) -> Inst {
        let from = self.ty(x);
        let (s, t, n) = (from.scalar(), to.scalar(), to.lanes());
        let ints = Type::I32.vec(n);
        let signed = matches!(o, CastOp::SiToFp | CastOp::FpToSi);
        match o {
            CastOp::SiToFp | CastOp::UiToFp if s.scalar_bits() < 32 => {
                let w = self.b.cast(if signed { CastOp::Sext } else { CastOp::Zext }, ints, x);
                return Inst::Cast(CastOp::SiToFp, to, w);
            }
            CastOp::UiToFp if s == Type::I32 && t == Type::F32 => {
                let sixteen = self.splat(from, 16);
                let halves = Type::I16.vec(2 * n);
                let places: Box<[u8]> = (0..2 * n).map(|k| if k % 2 == 0 { k } else { 2 * n + k } as u8).collect();
                let places = self.b.f.consts.push(places);
                let take = |e: &mut Self, v: Value, top: i64| {
                    let top = e.splat(from, top);
                    let (v, top) = (e.b.cast(CastOp::Bitcast, halves, v), e.b.cast(CastOp::Bitcast, halves, top));
                    let r = e.b.ins(Inst::Shuffle(v, top, places));
                    e.b.cast(CastOp::Bitcast, to, r)
                };
                let lo = take(self, x, 0x4b00_0000);
                let hi = self.b.bin(BinOp::LShr, x, sixteen);
                let hi = take(self, hi, 0x5300_0000);
                let both = self.b.f32(f32::from_bits(0x5300_0080));
                let both = self.b.ins(Inst::Splat(to, both));
                let hi = self.b.bin(BinOp::FSub, hi, both);
                return Inst::Bin(BinOp::FAdd, hi, lo);
            }
            CastOp::SiToFp | CastOp::UiToFp if s == Type::I64 && t == Type::F64 => {
                const LOW: i64 = 0x4330_0000_0000_0000;
                let (high, both) = if signed { (0x4530_0000_8000_0000i64, 0x4530_0000_8010_0000i64) } else { (0x4530_0000_0000_0000, 0x4530_0000_0010_0000) };
                let [mask, low, high, both, half] = [u32::MAX as i64, LOW, high, both, 32].map(|k| self.splat(from, k));
                let lo = self.b.bin(BinOp::And, x, mask);
                let lo = self.b.bin(BinOp::Or, lo, low);
                let hi = self.b.bin(BinOp::LShr, x, half);
                let hi = self.b.bin(BinOp::Xor, hi, high);
                let [lo, hi, both] = [lo, hi, both].map(|v| self.b.cast(CastOp::Bitcast, to, v));
                let hi = self.b.bin(BinOp::FSub, hi, both);
                return Inst::Bin(BinOp::FAdd, hi, lo);
            }
            CastOp::FpToSi | CastOp::FpToUi if matches!(t, Type::I8 | Type::I16) => {
                let w = self.b.cast(CastOp::FpToSi, ints, x);
                let bits = t.scalar_bits();
                let (lo, hi) = if signed { (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1) } else { (0, (1i64 << bits) - 1) };
                let (lo, hi) = (self.splat(ints, lo), self.splat(ints, hi));
                let w = self.b.bin(BinOp::SMin, w, hi);
                let w = self.b.bin(BinOp::SMax, w, lo);
                return Inst::Cast(CastOp::Trunc, to, w);
            }
            CastOp::FpToUi if s == Type::F32 && t == Type::I32 => {
                let k = self.b.f32(2147483648.0);
                let half = self.b.ins(Inst::Splat(from, k));
                let top = self.splat(ints, i32::MIN as i64);
                let zero = self.splat(ints, 0);
                let large = self.b.ins(Inst::Fcmp(Fcc::Ge, x, half));
                let rest = self.b.bin(BinOp::FSub, x, half);
                let low = self.b.ins(Inst::Select(large, rest, x));
                let low = self.b.cast(CastOp::FpToSi, ints, low);
                let low = self.b.bin(BinOp::SMax, low, zero);
                let top = self.b.bin(BinOp::And, large, top);
                return Inst::Bin(BinOp::Or, low, top);
            }
            _ => {}
        }
        self.lanes(to, n, |e, k| {
            let v = e.b.ins(Inst::Extract(x, k));
            e.b.cast(o, t, v)
        })
    }

    fn at(&mut self, p: Value, n: Value, back: i32) -> Value {
        self.b.addr(p, n, 1, -back)
    }
    fn get(&mut self, ty: Type, p: Value) -> Value {
        self.b.ins(Inst::Load(ty, p, 0, Mem::align(1)))
    }
    fn put(&mut self, v: Value, p: Value) {
        self.b.emit(Inst::Store(v, p, 0, Mem::align(1)));
    }
    fn at_least(&mut self, n: Value, k: i64, yes: Block, no: Block) {
        let k = self.b.i64(k);
        let c = self.b.cmp(Cc::Uge, n, k);
        self.b.br(c, yes, &[], no, &[]);
    }

    fn below_32(&mut self, n: Value, large: Option<Block>, done: Block, f: &mut dyn FnMut(&mut Self, Type)) {
        let mut part = |e: &mut Self, ty, at| {
            e.b.switch_to(at);
            f(e, ty);
            if !e.b.terminated() {
                e.b.jump(done, &[]);
            }
        };
        let (half, mut small) = (self.b.block(), self.b.block());
        let middle = if large.is_some() { self.b.block() } else { half };
        self.at_least(n, 16, middle, small);
        if let Some(large) = large {
            self.b.switch_to(middle);
            self.at_least(n, 32, large, half);
        }
        part(self, BYTES16, half);
        for ty in [Type::I64, Type::I32, Type::I16] {
            self.b.switch_to(small);
            let yes = self.b.block();
            small = self.b.block();
            self.at_least(n, ty.bytes() as i64, yes, small);
            part(self, ty, yes);
        }
        self.b.switch_to(small);
    }

    fn in_few_steps(&mut self, by_words: i64, n: Value, large: Option<Block>, done: Block, none: &[Value], f: &mut dyn FnMut(&mut Self, Type, &[Option<(Value, i32)>]) -> Vec<Value>) {
        let [middle, few, half, less, some] = std::array::from_fn(|_| self.b.block());
        if let Some(large) = large {
            let short = self.b.block();
            self.at_least(n, 32, large, short);
            self.b.switch_to(short);
        }
        let one = self.b.i64(1);
        let half_way = self.b.bin(BinOp::LShr, n, one);
        self.at_least(n, by_words, middle, few);
        self.b.switch_to(middle);
        let four = self.four_words(n, half_way);
        let given = f(self, Type::I64, &four);
        self.b.jump(done, &given);
        self.b.switch_to(few);
        self.at_least(n, 4, half, less);
        self.b.switch_to(half);
        let words = [None, Some((n, -4)), Some((half_way, -2))];
        let given = f(self, Type::I32, if by_words > 8 { &words } else { &words[..2] });
        self.b.jump(done, &given);
        self.b.switch_to(less);
        let zero = self.b.i64(0);
        let c = self.b.cmp(Cc::Ne, n, zero);
        self.b.br(c, some, &[], done, none);
        self.b.switch_to(some);
        let given = f(self, Type::I8, &[None, Some((half_way, 0)), Some((n, -1))]);
        self.b.jump(done, &given);
    }
    fn four_words(&mut self, n: Value, half_way: Value) -> [Option<(Value, i32)>; 4] {
        let eight = self.b.i64(8);
        let second = self.b.bin(BinOp::And, half_way, eight);
        let third = self.b.bin(BinOp::Sub, n, second);
        [None, Some((second, 0)), Some((third, -8)), Some((n, -8))]
    }
    fn places(&mut self, p: Value, at: &[Option<(Value, i32)>]) -> Vec<Value> {
        at.iter().map(|at| at.map_or(p, |(i, k)| self.b.addr(p, i, 1, k))).collect()
    }
    fn read_places(&mut self, ty: Type, p: Value, at: &[Option<(Value, i32)>]) -> Vec<Value> {
        self.places(p, at).into_iter().map(|p| self.get(ty, p)).collect()
    }
    fn copy_places(&mut self, ty: Type, d: Value, s: Value, at: &[Option<(Value, i32)>]) {
        let read = self.read_places(ty, s, at);
        for (v, p) in read.into_iter().zip(self.places(d, at)) {
            self.put(v, p);
        }
    }
    fn up_to_128(&mut self, n: Value, done: Block, f: &mut dyn FnMut(&mut Self, &[Option<(Value, i32)>])) {
        for lines in [1, 2] {
            let (within, beyond) = (self.b.block(), self.b.block());
            self.at_least(n, 64 * lines + 1, beyond, within);
            self.b.switch_to(within);
            let zero = self.b.i64(0);
            let first = (0..lines as i32).map(|k| if k == 0 { None } else { Some((zero, 32 * k)) });
            let last = (1..=lines as i32).rev().map(|k| Some((n, -32 * k)));
            let at: Vec<_> = first.chain(last).collect();
            f(self, &at);
            self.b.jump(done, &[]);
            self.b.switch_to(beyond);
        }
    }

    fn left_whole(&mut self, from: Option<i64>, n: Value, op: Inst, done: Block) {
        let Some(from) = from.filter(|&from| self.b.f.as_iconst(n).is_none_or(|k| k >= from)) else { return };
        let (long, loops) = (self.b.block(), self.b.block());
        self.at_least(n, from, long, loops);
        self.b.f.blocks[long].cold = from >= 1 << 20;
        self.b.switch_to(long);
        self.b.emit(op);
        self.b.jump(done, &[]);
        self.b.switch_to(loops);
    }

    fn copy_bytes(&mut self, d: Value, s: Value, n: Value, overlap: bool) -> Inst {
        let done = self.b.block();
        let large = (self.short != Some(n)).then(|| self.b.block());
        let zero = self.b.i64(0);
        if M::MASKS {
            self.in_few_steps(13, n, large, done, &[], &mut |e, ty, at| {
                e.copy_places(ty, d, s, at);
                vec![]
            });
        } else {
            self.below_32(n, large, done, &mut |e, ty| {
                let w = ty.bytes() as i32;
                let (st, dt) = (e.at(s, n, w), e.at(d, n, w));
                let (a, c) = (e.get(ty, s), e.get(ty, st));
                e.put(a, d);
                e.put(c, dt);
            });
            let one = self.b.block();
            let c = self.b.cmp(Cc::Ne, n, zero);
            self.b.br(c, one, &[], done, &[]);
            self.b.switch_to(one);
            let v = self.get(Type::I8, s);
            self.put(v, d);
            self.b.jump(done, &[]);
        }

        let Some(large) = large else {
            self.b.switch_to(done);
            return Inst::Nop;
        };
        self.b.switch_to(large);
        if !overlap {
            self.left_whole(M::COPIES, n, Inst::MemCopy(d, s, n, 0), done);
        }
        if M::MASKS {
            self.up_to_128(n, done, &mut |e, at| e.copy_places(BYTES32, d, s, at));
        }
        let (st, dt) = (self.at(s, n, 32), self.at(d, n, 32));
        let (head, tail) = (self.get(BYTES32, s), self.get(BYTES32, st));
        let width = self.b.i64(32);
        let limit = self.b.bin(BinOp::Sub, n, width);
        let lines = M::moves_whole_lines(self.cpu);
        let line = if lines { 64 } else { 32 };
        let forward = self.b.block();
        if overlap {
            let backward = self.b.block();
            let (x, y) = (self.b.cast(CastOp::PtrToInt, Type::I64, d), self.b.cast(CastOp::PtrToInt, Type::I64, s));
            let gap = self.b.bin(BinOp::Sub, x, y);
            let c = self.b.cmp(Cc::Uge, gap, n);
            self.b.br(c, forward, &[], backward, &[]);
            self.b.switch_to(backward);
            let (more, top, body, last) = (self.b.block(), self.b.block(), self.b.block(), self.b.block());
            let inner = lines.then(|| {
                let second = self.b.bin(BinOp::Sub, limit, width);
                let second = self.b.bin(BinOp::SMax, second, zero);
                self.held(d, s, second)
            });
            self.more_than(limit, line, more, last);
            let end = self.b.bin(BinOp::Add, x, n);
            let over = self.beyond_a_multiple(end, line);
            let start = self.b.bin(BinOp::Sub, limit, over);
            self.in_fours(line, start, limit, top, BinOp::Sub, &mut |e, at| e.copy_lines(d, s, at, line));
            self.b.switch_to(top);
            let i = self.b.f.add_param(top, Type::I64);
            let c = self.b.cmp(Cc::Sgt, i, zero);
            self.b.br(c, body, &[], last, &[]);
            self.b.switch_to(body);
            let below = self.b.bin(BinOp::Sub, i, width);
            let below = self.b.bin(BinOp::SMax, below, zero);
            self.copy_all(d, s, &[(i, 0), (below, 0)]);
            let step = self.b.i64(64);
            let i = self.b.bin(BinOp::Sub, i, step);
            self.b.jump(top, &[i]);
            self.b.switch_to(last);
            self.put(head, d);
            if let Some((v, p)) = inner {
                self.put(v, p);
            }
            self.put(tail, dt);
            self.b.jump(done, &[]);
        } else {
            self.b.jump(forward, &[]);
        }
        self.b.switch_to(forward);
        let inner = lines.then(|| {
            let second = self.b.bin(BinOp::UMin, width, limit);
            self.held(d, s, second)
        });
        if overlap || M::COPIES != Some(TWO) {
            self.up_to(d, line, limit, &mut |e, at, size| e.copy_lines(d, s, at, size));
        }
        self.put(head, d);
        if let Some((v, p)) = inner {
            self.put(v, p);
        }
        self.put(tail, dt);
        self.b.jump(done, &[]);
        self.b.switch_to(done);
        Inst::Nop
    }
    fn held(&mut self, d: Value, s: Value, at: Value) -> (Value, Value) {
        let (p, q) = (self.b.addr(s, at, 1, 0), self.b.addr(d, at, 1, 0));
        (self.get(BYTES32, p), q)
    }
    fn copy_lines(&mut self, d: Value, s: Value, at: &[(Value, i32)], size: i32) {
        if size == 32 {
            return self.copy_all(d, s, at);
        }
        let size = self.b.i64(size as i64);
        for &(i, k) in at {
            let (p, q) = (self.b.addr(s, i, 1, k), self.b.addr(d, i, 1, k));
            self.b.emit(Inst::MemMove(q, p, size, 0));
        }
    }
    fn copy_all(&mut self, d: Value, s: Value, at: &[(Value, i32)]) {
        let read: Vec<Value> = at
            .iter()
            .map(|&(i, k)| {
                let p = self.b.addr(s, i, 1, k);
                self.get(BYTES32, p)
            })
            .collect();
        for (v, &(i, k)) in read.into_iter().zip(at) {
            let q = self.b.addr(d, i, 1, k);
            self.put(v, q);
        }
    }
    fn beyond_a_multiple(&mut self, p: Value, of: i32) -> Value {
        let k = self.b.i64(of as i64 - 1);
        self.b.bin(BinOp::And, p, k)
    }
    fn more_than(&mut self, n: Value, k: i32, more: Block, out: Block) {
        let k = self.b.i64(k as i64);
        let c = self.b.cmp(Cc::Ugt, n, k);
        self.b.br(c, more, &[], out, &[]);
        self.b.switch_to(more);
    }
    fn in_fours(&mut self, line: i32, start: Value, room: Value, rest: Block, on: BinOp, f: &mut dyn FnMut(&mut Self, &[(Value, i32)])) {
        let body = self.b.block();
        let (turn, least) = (self.b.i64(4 * line as i64), self.b.i64(5 * line as i64));
        let last = if on == BinOp::Sub { turn } else { self.b.bin(BinOp::Sub, room, turn) };
        let c = self.b.cmp(Cc::Uge, room, least);
        self.b.br(c, body, &[start], rest, &[start]);
        self.b.switch_to(body);
        let i = self.b.f.add_param(body, Type::I64);
        f(self, &[0, 1, 2, 3].map(|k| (i, if on == BinOp::Sub { 32 - line * (k + 1) } else { line * k })));
        let next = self.b.bin(on, i, turn);
        let c = self.b.cmp(if on == BinOp::Sub { Cc::Uge } else { Cc::Ule }, next, last);
        self.b.br(c, body, &[next], rest, &[next]);
    }
    fn up_to(&mut self, d: Value, line: i32, limit: Value, f: &mut dyn FnMut(&mut Self, &[(Value, i32)], i32)) {
        let (more, rest, body, out) = (self.b.block(), self.b.block(), self.b.block(), self.b.block());
        self.more_than(limit, line, more, out);
        let (half, whole) = (self.b.i64(32), self.b.i64(line as i64));
        let place = self.b.cast(CastOp::PtrToInt, Type::I64, d);
        let over = self.beyond_a_multiple(place, line);
        let start = self.b.bin(BinOp::Sub, whole, over);
        self.in_fours(line, start, limit, rest, BinOp::Add, &mut |e, at| f(e, at, line));
        self.b.switch_to(rest);
        let first = self.b.f.add_param(rest, Type::I64);
        let c = self.b.cmp(Cc::Ult, first, limit);
        self.b.br(c, body, &[first], out, &[]);
        self.b.switch_to(body);
        let i = self.b.f.add_param(body, Type::I64);
        let above = self.b.bin(BinOp::Add, i, half);
        let above = self.b.bin(BinOp::UMin, above, limit);
        f(self, &[(i, 0), (above, 0)], 32);
        let step = self.b.i64(64);
        let next = self.b.bin(BinOp::Add, i, step);
        let c = self.b.cmp(Cc::Ult, next, limit);
        self.b.br(c, body, &[next], out, &[]);
        self.b.switch_to(out);
    }

    fn set_bytes(&mut self, d: Value, c: Value, n: Value) -> Inst {
        let done = self.b.block();
        let large = (self.short != Some(n)).then(|| self.b.block());
        let v = self.b.ins(Inst::Splat(BYTES32, c));
        let part_of = |e: &mut Self, ty: Type| {
            let lanes = e.b.cast(CastOp::Bitcast, ty.vec(32 / ty.bytes()), v);
            e.b.ins(Inst::Extract(lanes, 0))
        };
        if M::MASKS {
            self.in_few_steps(8, n, large, done, &[], &mut |e, ty, at| {
                let part = if ty == Type::I8 { c } else { part_of(e, ty) };
                e.places(d, at).into_iter().for_each(|p| e.put(part, p));
                vec![]
            });
        } else {
            self.below_32(n, large, done, &mut |e, ty| {
                let part = if ty == BYTES16 {
                    e.b.ins(Inst::Splat(BYTES16, c))
                } else {
                    part_of(e, ty)
                };
                let dt = e.at(d, n, ty.bytes() as i32);
                e.put(part, d);
                e.put(part, dt);
            });
            let one = self.b.block();
            let zero = self.b.i64(0);
            let k = self.b.cmp(Cc::Ne, n, zero);
            self.b.br(k, one, &[], done, &[]);
            self.b.switch_to(one);
            self.put(c, d);
            self.b.jump(done, &[]);
        }
        let Some(large) = large else {
            self.b.switch_to(done);
            return Inst::Nop;
        };
        self.b.switch_to(large);
        self.left_whole(M::FILLS, n, Inst::MemSet(d, c, n, 0), done);
        if M::MASKS {
            self.up_to_128(n, done, &mut |e, at| e.places(d, at).into_iter().for_each(|p| e.put(v, p)));
        }
        let dt = self.at(d, n, 32);
        if M::FILLS != Some(TWO) {
            let back = self.b.i64(32);
            let limit = self.b.bin(BinOp::Sub, n, back);
            self.up_to(d, 32, limit, &mut |e, at, _| {
                for &(i, k) in at {
                    let q = e.b.addr(d, i, 1, k);
                    e.put(v, q);
                }
            });
        }
        self.put(v, d);
        self.put(v, dt);
        self.b.jump(done, &[]);
        self.b.switch_to(done);
        Inst::Nop
    }

    fn equal_bytes(&mut self, p: Value, q: Value, n: Value) -> Inst {
        let done = self.b.block();
        let r = self.b.f.add_param(done, Type::B1);
        let large = (self.short != Some(n)).then(|| self.b.block());
        let (zero, yes, no) = (self.b.i64(0), self.b.iconst(Type::B1, 1), self.b.iconst(Type::B1, 0));
        if M::MASKS {
            if let Some(large) = large {
                let short = self.b.block();
                self.at_least(n, 32, large, short);
                self.b.switch_to(short);
            }
            self.with_whole_vectors(p, q, n, done, yes, &mut |e, differ| {
                let same = e.b.cmp(Cc::Eq, differ, zero);
                e.b.br(same, done, &[yes], done, &[no]);
            });
            self.in_few_steps(8, n, None, done, &[yes], &mut |e, ty, at| {
                let (a, c) = (e.read_places(ty, p, at), e.read_places(ty, q, at));
                let differ: Vec<Value> = a.into_iter().zip(c).map(|(a, c)| e.b.bin(BinOp::Xor, a, c)).collect();
                let any = differ.into_iter().reduce(|x, y| e.b.bin(BinOp::Or, x, y)).unwrap();
                let none = e.b.iconst(ty, 0);
                vec![e.b.cmp(Cc::Eq, any, none)]
            });
        } else {
            self.below_32(n, large, done, &mut |e, ty| {
                let w = ty.bytes() as i32;
                let (pt, qt) = (e.at(p, n, w), e.at(q, n, w));
                let (a, c) = (e.get(ty, p), e.get(ty, pt));
                let (x, y) = (e.get(ty, q), e.get(ty, qt));
                let (x, y) = (e.b.bin(BinOp::Xor, a, x), e.b.bin(BinOp::Xor, c, y));
                let both = e.b.bin(BinOp::Or, x, y);
                let k = if ty == BYTES16 && !M::MASKS {
                    e.all_zero(both)
                } else if ty == BYTES16 {
                    let zeros = e.b.vconst(BYTES16, &[0; 16]);
                    let m = e.b.cmp(Cc::Eq, both, zeros);
                    let m = e.b.un(UnOp::MoveMask, m);
                    let full = e.b.iconst(Type::I32, 0xffff);
                    e.b.cmp(Cc::Eq, m, full)
                } else {
                    let zero = e.b.iconst(ty, 0);
                    e.b.cmp(Cc::Eq, both, zero)
                };
                e.b.jump(done, &[k]);
            });
            let one = self.b.block();
            let c = self.b.cmp(Cc::Ne, n, zero);
            self.b.br(c, one, &[], done, &[yes]);
            self.b.switch_to(one);
            let (a, c) = (self.get(Type::I8, p), self.get(Type::I8, q));
            let k = self.b.cmp(Cc::Eq, a, c);
            self.b.jump(done, &[k]);
        }

        let Some(large) = large else {
            self.b.switch_to(done);
            return self.copy(r);
        };
        self.b.switch_to(large);
        let last = self.b.i64(32);
        let last = self.b.bin(BinOp::Sub, n, last);
        self.scan(p, q, last, &mut |e, _, _| e.b.jump(done, &[no]));
        self.b.jump(done, &[yes]);
        self.b.switch_to(done);
        self.copy(r)
    }

    fn with_whole_vectors(&mut self, p: Value, q: Value, n: Value, done: Block, none: Value, f: &mut dyn FnMut(&mut Self, Value)) {
        let [some, near_the_end, in_page] = std::array::from_fn(|_| self.b.block());
        let zero = self.b.i64(0);
        let c = self.b.cmp(Cc::Ne, n, zero);
        self.b.br(c, some, &[], done, &[none]);
        self.b.switch_to(some);
        let within = self.b.i64(PAGE - 1);
        let [x, y] = [p, q].map(|p| {
            let p = self.b.cast(CastOp::PtrToInt, Type::I64, p);
            self.b.bin(BinOp::And, p, within)
        });
        let furthest = self.b.bin(BinOp::UMax, x, y);
        let last = self.b.i64(PAGE - 32);
        let c = self.b.cmp(Cc::Ugt, furthest, last);
        self.b.br(c, near_the_end, &[], in_page, &[]);
        self.b.f.blocks[near_the_end].cold = true;
        self.b.switch_to(in_page);
        let [a, c] = [p, q].map(|p| self.b.ins(Inst::Load(BYTES32, p, 0, Mem::align(1).with(Mem::IN_PAGE))));
        let m = self.b.cmp(Cc::Eq, a, c);
        let m = self.b.un(UnOp::MoveMask, m);
        let m = self.b.un(UnOp::Not, m);
        let m = self.b.cast(CastOp::Zext, Type::I64, m);
        let one = self.b.i64(1);
        let bits = self.b.bin(BinOp::Shl, one, n);
        let bits = self.b.bin(BinOp::Sub, bits, one);
        let m = self.b.bin(BinOp::And, m, bits);
        f(self, m);
        self.b.switch_to(near_the_end);
    }

    fn scan(&mut self, p: Value, q: Value, last: Value, differ: &mut dyn FnMut(&mut Self, Value, Value)) {
        let (top, next, found, end) = (self.b.block(), self.b.block(), self.b.block(), self.b.block());
        let zero = self.b.i64(0);
        self.b.jump(top, &[zero]);
        self.b.switch_to(top);
        let i = self.b.f.add_param(top, Type::I64);
        let (pi, qi) = (self.b.addr(p, i, 1, 0), self.b.addr(q, i, 1, 0));
        let (a, c) = (self.get(BYTES32, pi), self.get(BYTES32, qi));
        let full = self.b.iconst(Type::I32, -1);
        let (m, same) = self.same_bytes(a, c, full);
        self.b.br(same, next, &[], found, &[]);
        self.b.switch_to(found);
        let m = self.other_bytes(m);
        differ(self, i, m);
        self.b.switch_to(next);
        let step = self.b.i64(32);
        let i = self.b.bin(BinOp::Add, i, step);
        let more = self.b.cmp(Cc::Ult, i, last);
        let repeat = self.b.block();
        self.b.br(more, top, &[i], repeat, &[]);
        self.b.switch_to(repeat);
        let (pi, qi) = (self.b.addr(p, last, 1, 0), self.b.addr(q, last, 1, 0));
        let (a, c) = (self.get(BYTES32, pi), self.get(BYTES32, qi));
        let (m, same) = self.same_bytes(a, c, full);
        let found = self.b.block();
        self.b.br(same, end, &[], found, &[]);
        self.b.switch_to(found);
        let m = self.other_bytes(m);
        differ(self, last, m);
        self.b.switch_to(end);
    }
    fn same_bytes(&mut self, a: Value, c: Value, full: Value) -> (Value, Value) {
        if !M::MASKS {
            let d = self.b.bin(BinOp::Xor, a, c);
            return (d, self.all_zero(d));
        }
        let m = self.b.cmp(Cc::Eq, a, c);
        let m = self.b.un(UnOp::MoveMask, m);
        (m, self.b.cmp(Cc::Eq, m, full))
    }
    fn other_bytes(&mut self, m: Value) -> Value {
        if M::MASKS { self.b.un(UnOp::Not, m) } else { m }
    }
    fn all_zero(&mut self, v: Value) -> Value {
        let bytes = self.ty(v).bytes();
        let words = self.b.cast(CastOp::Bitcast, Type::I64.vec(bytes / 8), v);
        let any = self.b.ins(Inst::Reduce(RedOp::Or, words));
        let zero = self.b.i64(0);
        self.b.cmp(Cc::Eq, any, zero)
    }

    fn compare_bytes(&mut self, p: Value, q: Value, n: Value) -> Inst {
        let done = self.b.block();
        let r = self.b.f.add_param(done, Type::I32);
        let (large, small) = (self.b.block(), self.b.block());
        let equal = self.b.iconst(Type::I32, 0);
        let top = if M::MASKS { done } else { self.b.block() };
        let (zero, eight) = (self.b.i64(0), self.b.i64(8));
        self.at_least(n, 32, large, small);
        self.b.switch_to(large);
        let last = self.b.i64(32);
        let last = self.b.bin(BinOp::Sub, n, last);
        self.scan(p, q, last, &mut |e, i, m| {
            if !M::MASKS {
                return e.b.jump(top, &[i]);
            }
            let k = e.b.un(UnOp::Ctz, m);
            let k = e.b.cast(CastOp::Zext, Type::I64, k);
            let k = e.b.bin(BinOp::Add, i, k);
            let (pk, qk) = (e.b.addr(p, k, 1, 0), e.b.addr(q, k, 1, 0));
            let v = e.byte_order(pk, qk);
            e.b.jump(done, &[v]);
        });
        self.b.jump(done, &[equal]);

        self.b.switch_to(small);
        if M::MASKS {
            self.with_whole_vectors(p, q, n, done, equal, &mut |e, m| {
                let differ = e.b.block();
                let c = e.b.cmp(Cc::Eq, m, zero);
                e.b.br(c, done, &[equal], differ, &[]);
                e.b.switch_to(differ);
                let k = e.b.un(UnOp::Ctz, m);
                let (pk, qk) = (e.b.addr(p, k, 1, 0), e.b.addr(q, k, 1, 0));
                let v = e.byte_order(pk, qk);
                e.b.jump(done, &[v]);
            });
        }
        let (words, few, halves, bytes, some) = (self.b.block(), self.b.block(), self.b.block(), self.b.block(), self.b.block());
        self.at_least(n, 8, words, few);
        self.b.switch_to(words);
        if M::MASKS {
            self.order_of_words(p, q, n, equal, done);
        } else {
            self.b.jump(top, &[zero]);
            self.b.switch_to(top);
            let i = self.b.f.add_param(top, Type::I64);
            let (pi, qi) = (self.b.addr(p, i, 1, 0), self.b.addr(q, i, 1, 0));
            let (a, c) = (self.get(Type::I64, pi), self.get(Type::I64, qi));
            let same = self.b.cmp(Cc::Eq, a, c);
            let (found, next) = (self.b.block(), self.b.block());
            self.b.br(same, next, &[], found, &[]);
            self.b.switch_to(next);
            let last = self.b.bin(BinOp::Sub, n, eight);
            let at_end = self.b.cmp(Cc::Eq, i, last);
            let i = self.b.bin(BinOp::Add, i, eight);
            let i = self.b.bin(BinOp::UMin, i, last);
            self.b.br(at_end, done, &[equal], top, &[i]);
            self.b.switch_to(found);
            let (a, c) = (self.b.un(UnOp::Bswap, a), self.b.un(UnOp::Bswap, c));
            let v = self.word_order(a, c);
            self.b.jump(done, &[v]);
        }

        self.b.switch_to(few);
        self.at_least(n, 4, halves, bytes);
        self.b.switch_to(halves);
        let (a, c) = (self.first_and_last(p, n), self.first_and_last(q, n));
        let v = self.word_order(a, c);
        let same = self.b.cmp(Cc::Eq, a, c);
        let v = self.b.ins(Inst::Select(same, equal, v));
        self.b.jump(done, &[v]);
        self.b.switch_to(bytes);
        let c = self.b.cmp(Cc::Ne, n, zero);
        self.b.br(c, some, &[], done, &[equal]);
        self.b.switch_to(some);
        let (a, c) = (self.up_to_three(p, n), self.up_to_three(q, n));
        let v = self.b.bin(BinOp::Sub, a, c);
        self.b.jump(done, &[v]);
        self.b.switch_to(done);
        self.copy(r)
    }
    fn order_of_words(&mut self, p: Value, q: Value, n: Value, equal: Value, done: Block) {
        let one = self.b.i64(1);
        let half_way = self.b.bin(BinOp::LShr, n, one);
        let [first, others @ ..] = self.four_words(n, half_way);
        let (a, c) = (self.read_places(Type::I64, p, &[first])[0], self.read_places(Type::I64, q, &[first])[0]);
        let same = self.b.cmp(Cc::Eq, a, c);
        let (found, next) = (self.b.block(), self.b.block());
        self.b.br(same, next, &[], found, &[]);
        self.b.switch_to(found);
        let (a, c) = (self.b.un(UnOp::Bswap, a), self.b.un(UnOp::Bswap, c));
        let v = self.word_order(a, c);
        self.b.jump(done, &[v]);
        self.b.switch_to(next);
        let (a, c) = (self.read_places(Type::I64, p, &others), self.read_places(Type::I64, q, &others));
        let (x, y) = a.into_iter().zip(c).rev().reduce(|(x, y), (a, c)| {
            let same = self.b.cmp(Cc::Eq, a, c);
            (self.b.ins(Inst::Select(same, x, a)), self.b.ins(Inst::Select(same, y, c)))
        }).unwrap();
        let same = self.b.cmp(Cc::Eq, x, y);
        let (x, y) = (self.b.un(UnOp::Bswap, x), self.b.un(UnOp::Bswap, y));
        let v = self.word_order(x, y);
        let v = self.b.ins(Inst::Select(same, equal, v));
        self.b.jump(done, &[v]);
    }
    fn word_order(&mut self, a: Value, c: Value) -> Value {
        let below = self.b.cmp(Cc::Ult, a, c);
        let (neg, pos) = (self.b.iconst(Type::I32, -1), self.b.iconst(Type::I32, 1));
        self.b.ins(Inst::Select(below, neg, pos))
    }
    fn first_and_last(&mut self, p: Value, n: Value) -> Value {
        let last = self.at(p, n, 4);
        let [high, low] = [p, last].map(|p| {
            let v = self.get(Type::I32, p);
            let v = self.b.un(UnOp::Bswap, v);
            self.b.cast(CastOp::Zext, Type::I64, v)
        });
        let half = self.b.i64(32);
        let high = self.b.bin(BinOp::Shl, high, half);
        self.b.bin(BinOp::Or, high, low)
    }
    fn up_to_three(&mut self, p: Value, n: Value) -> Value {
        let one = self.b.i64(1);
        let middle = self.b.bin(BinOp::LShr, n, one);
        let (middle, last) = (self.b.addr(p, middle, 1, 0), self.at(p, n, 1));
        let [first, middle, last] = [p, middle, last].map(|p| {
            let v = self.get(Type::I8, p);
            self.b.cast(CastOp::Zext, Type::I32, v)
        });
        let (far, near) = (self.b.iconst(Type::I32, 16), self.b.iconst(Type::I32, 8));
        let (first, middle) = (self.b.bin(BinOp::Shl, first, far), self.b.bin(BinOp::Shl, middle, near));
        let v = self.b.bin(BinOp::Or, first, middle);
        self.b.bin(BinOp::Or, v, last)
    }
    fn byte_order(&mut self, p: Value, q: Value) -> Value {
        let (a, c) = (self.get(Type::I8, p), self.get(Type::I8, q));
        let (a, c) = (self.b.cast(CastOp::Zext, Type::I32, a), self.b.cast(CastOp::Zext, Type::I32, c));
        self.b.bin(BinOp::Sub, a, c)
    }
}
