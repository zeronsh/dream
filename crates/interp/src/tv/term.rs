use super::mem::Objects;
use crate::pure::eval;
use crate::sem::{self, mask, sx};
use crate::val::{Val, Words};
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::*;

pub type T = u32;
pub const MEM: Type = Type(15);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Eff {
    Call(FuncId, bool),
    CallPtr(SigId),
    Syscall,
    Atomic(Inst),
    VolatileLoad(Type),
    VolatileStore,
    Opaque(Inst),
    Masked(Inst),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Claim {
    Class { domain: u32, class: u32, depth: u32 },
    Owned { domain: u32, class: u32 },
    Mapped { domain: u32, class: u32, depth: u32 },
    Flag(u16),
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
pub struct Access {
    pub align_log2: u8,
    pub write: bool,
    pub made: bool,
    pub in_page: bool,
    pub claims: u32,
}
impl Access {
    pub fn new(align_log2: u8, write: bool, made: bool) -> Access {
        Access { align_log2, write, made, in_page: false, claims: 0 }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    Const(Words),
    Param(u32),
    Mu(u32, u32),
    Slot(u32),
    Global(GlobalId),
    Func(FuncId),
    Thread,
    Lin(u64),
    Pure(Inst),
    Valid { size: u64, access: Access },
    ValidLen { access: Access },
    Defined,
    Load,
    MemInit,
    Store,
    Fill,
    Partway(u32),
    Copy(bool),
    MuMem(u32, u32),
    Effect(Eff),
    EffMem,
    Concat,
    MemFn(bool),
    EffResult(u32),
    EffError(u32),
    EffFailed,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Node {
    pub op: Op,
    pub ty: Type,
    pub args: Box<[T]>,
    pub coefs: Box<[u64]>,
}

#[derive(Default)]
pub struct Terms {
    pub nodes: Vec<Node>,
    index: FxHashMap<Node, T>,
    pub sigs: Vec<u64>,
    pub masks: Function,
    pub pointers: FxHashSet<T>,
    pub objects: Objects,
    pub loads: FxHashMap<(T, T, Type), T>,
    pub steps: u64,
    pub divisions: FxHashSet<(T, u64, bool)>,
    pub soft: FxHashSet<T>,
    bounds: Vec<u64>,
    converted: FxHashMap<(CastOp, Type, T), T>,
    pub doubts: FxHashMap<T, bool>,
    opens: FxHashMap<T, bool>,
    pub unwritten: FxHashSet<T>,
    pub limited: FxHashSet<T>,
    lowered: FxHashMap<(T, u32, u32), T>,
    pub claims: Vec<Vec<Claim>>,
}

const V: [Value; 3] = [Value(0), Value(1), Value(2)];

pub fn plain(ty: Type) -> Type {
    if ty.is_ptr() { Type::I64 } else { ty }
}
fn all_ones(ty: Type) -> u64 {
    mask(ty.scalar_bits())
}

pub fn bit(t: T) -> u64 {
    1 << (t.wrapping_mul(0x9e37_79b1) >> 26)
}

impl Terms {
    pub fn intern(&mut self, op: Op, ty: Type, args: &[T]) -> T {
        self.node(Node { op, ty, args: args.into(), coefs: Box::new([]) })
    }
    fn node(&mut self, n: Node) -> T {
        if let Some(&t) = self.index.get(&n) {
            return t;
        }
        let t = self.nodes.len() as T;
        self.sigs.push(n.args.iter().fold(bit(t), |s, a| s | self.sigs[*a as usize]));
        self.nodes.push(n.clone());
        self.bounds.push(self.find_bound(t));
        if let Op::Pure(Inst::Bin(BinOp::UMin | BinOp::UMax, ..)) = n.op {
            self.limited.insert(n.args[0]);
        }
        self.index.insert(n, t);
        t
    }
    pub fn op(&self, t: T) -> Op {
        self.nodes[t as usize].op
    }
    pub fn ty(&self, t: T) -> Type {
        self.nodes[t as usize].ty
    }
    pub fn args(&self, t: T) -> &[T] {
        &self.nodes[t as usize].args
    }
    pub fn arg(&self, t: T, k: usize) -> T {
        self.nodes[t as usize].args[k]
    }
    pub fn constant(&mut self, ty: Type, w: Words) -> T {
        self.intern(Op::Const(w), plain(ty), &[])
    }
    pub fn int(&mut self, ty: Type, v: u64) -> T {
        self.constant(ty, Val::new(ty, v & all_ones(plain(ty))).w)
    }
    pub fn bool(&mut self, v: bool) -> T {
        self.int(Type::B1, v as u64)
    }
    pub fn as_const(&self, t: T) -> Option<Val> {
        let n = &self.nodes[t as usize];
        if let Op::Const(w) = n.op { Some(Val { w, ..Val::new(n.ty, 0) }) } else { None }
    }
    pub fn as_int(&self, t: T) -> Option<u64> {
        self.as_const(t).filter(|v| !v.ty.is_vector()).map(|v| v.w[0])
    }
    fn is_int(&self, t: T, v: u64) -> bool {
        self.as_int(t) == Some(v)
    }

    fn linear(ty: Type) -> bool {
        ty.is_int() && !ty.is_vector() && ty != Type::B1
    }
    pub fn split(&self, t: T) -> (u64, Vec<(T, u64)>) {
        let n = &self.nodes[t as usize];
        match n.op {
            Op::Lin(c) => (c, n.args.iter().copied().zip(n.coefs.iter().copied()).collect()),
            Op::Const(w) => (w[0], vec![]),
            _ => (0, vec![(t, 1)]),
        }
    }
    pub fn lin(&mut self, ty: Type, c: u64, parts: impl IntoIterator<Item = (T, u64)>) -> T {
        let m = all_ones(ty);
        let mut c = c;
        let mut list: Vec<(T, u64)> = vec![];
        for (t, k) in parts {
            let (c1, inner) = self.split(t);
            c = c.wrapping_add(c1.wrapping_mul(k));
            list.extend(inner.into_iter().map(|(x, j)| (x, j.wrapping_mul(k) & m)));
        }
        for i in 0..list.len() {
            let (t, k) = list[i];
            let Op::Pure(Inst::Bin(BinOp::LShr | BinOp::AShr, ..)) = self.op(t) else { continue };
            let Some(s) = self.as_int(self.arg(t, 1)) else { continue };
            if k & mask(s as u32) == 0 {
                let x = self.arg(t, 0);
                let low = self.int(ty, mask(s as u32));
                let low = self.binary(BinOp::And, ty, x, low);
                list[i] = (low, (k >> s).wrapping_neg() & m);
                let (c1, inner) = self.split(x);
                c = c.wrapping_add(c1.wrapping_mul(k >> s));
                list.extend(inner.into_iter().map(|(y, j)| (y, j.wrapping_mul(k >> s) & m)));
                return self.lin(ty, c, list);
            }
        }
        list.sort();
        let mut out: Vec<(T, u64)> = vec![];
        for (t, k) in list {
            match out.last_mut() {
                Some(l) if l.0 == t => l.1 = l.1.wrapping_add(k) & m,
                _ => out.push((t, k)),
            }
        }
        out.retain(|p| p.1 != 0);
        c &= m;
        if let Some(list) = self.merge_bitwise(ty, &out) {
            return self.lin(ty, c, list);
        }
        if out.is_empty() {
            return self.int(ty, c);
        }
        if c == 0 && out.len() == 1 && out[0].1 == 1 {
            return out[0].0;
        }
        let (args, coefs): (Vec<T>, Vec<u64>) = out.into_iter().unzip();
        self.node(Node { op: Op::Lin(c), ty, args: args.into(), coefs: coefs.into() })
    }
    fn merge_bitwise(&mut self, ty: Type, parts: &[(T, u64)]) -> Option<Vec<(T, u64)>> {
        let m = all_ones(ty);
        let known: Vec<(usize, BinOp, [T; 2], u64)> = parts
            .iter()
            .enumerate()
            .filter_map(|(i, (t, k))| match self.op(*t) {
                Op::Pure(Inst::Bin(o @ (BinOp::And | BinOp::Or | BinOp::Xor), ..)) => {
                    let (a, b) = (self.arg(*t, 0), self.arg(*t, 1));
                    Some((i, o, [a.min(b), a.max(b)], *k))
                }
                _ => None,
            })
            .collect();
        for (n, x) in known.iter().enumerate() {
            let group: Vec<_> = known[n..].iter().filter(|y| y.2 == x.2).collect();
            if group.len() < 2 {
                continue;
            }
            let of = |o: BinOp| group.iter().filter(|y| y.1 == o).fold(0u64, |s, y| s.wrapping_add(y.3));
            let (and, or, xor) = (of(BinOp::And), of(BinOp::Or), of(BinOp::Xor));
            let both = or.wrapping_add(xor) & m;
            let common = and.wrapping_sub(or).wrapping_sub(xor.wrapping_mul(2)) & m;
            let mut list: Vec<(T, u64)> = parts.iter().enumerate().filter(|(i, _)| group.iter().all(|y| y.0 != *i)).map(|(_, p)| *p).collect();
            let [a, b] = x.2;
            if common == both.wrapping_neg() & m {
                list.push((self.binary(BinOp::Or, ty, a, b), both));
            } else if common == both.wrapping_mul(2).wrapping_neg() & m {
                list.push((self.binary(BinOp::Xor, ty, a, b), both));
            } else {
                list.extend([(a, both), (b, both), (self.binary(BinOp::And, ty, a, b), common)]);
            }
            return Some(list);
        }
        None
    }
    pub fn add(&mut self, a: T, c: u64) -> T {
        let ty = self.ty(a);
        self.lin(ty, c, [(a, 1)])
    }
    pub fn not(&mut self, c: T) -> T {
        self.pure(Inst::Un(UnOp::Not, V[0]), Type::B1, &[c])
    }
    pub fn and(&mut self, a: T, b: T) -> T {
        self.pure(Inst::Bin(BinOp::And, V[0], V[1]), Type::B1, &[a, b])
    }
    pub fn eq(&mut self, a: T, b: T) -> T {
        self.pure(Inst::Cmp(Cc::Eq, V[0], V[1]), Type::B1, &[a, b])
    }
    pub fn ult(&mut self, a: T, b: T) -> T {
        self.pure(Inst::Cmp(Cc::Ult, V[0], V[1]), Type::B1, &[a, b])
    }
    pub fn gamma(&mut self, c: T, a: T, b: T) -> T {
        let ty = self.ty(a);
        self.pure(Inst::Select(V[0], V[1], V[2]), ty, &[c, a, b])
    }
    pub fn as_gamma(&self, t: T) -> Option<(T, T, T)> {
        let n = &self.nodes[t as usize];
        match n.op {
            Op::Pure(Inst::Select(..)) if self.ty(n.args[0]) == Type::B1 => Some((n.args[0], n.args[1], n.args[2])),
            _ => None,
        }
    }
    pub fn as_not(&self, t: T) -> Option<T> {
        match self.op(t) {
            Op::Pure(Inst::Un(UnOp::Not, _)) if self.ty(t) == Type::B1 => Some(self.arg(t, 0)),
            _ => None,
        }
    }

    pub fn from_inst(&mut self, f: &Function, op: &Inst, ty: Type, result: u32, args: &[T]) -> T {
        use Inst::*;
        let ty = plain(ty);
        let op = match *op {
            Iconst(_, c) => return self.int(ty, c as u64),
            Fconst(_, c) => return self.int(ty, c),
            Vconst(_, c) => {
                let v = Val::from_bytes(ty, &f.consts[c]);
                return self.constant(ty, v.w);
            }
            FuncAddr(g) => return self.intern(Op::Func(g), Type::I64, &[]),
            Addr { scale, disp, .. } => {
                let mut parts = vec![(args[0], 1)];
                if args.len() > 1 {
                    parts.push((args[1], scale as u64));
                }
                return self.lin(Type::I64, disp as i64 as u64, parts);
            }
            Bin(o, ..) => Bin(o, V[0], V[1]),
            Un(o, _) => Un(o, V[0]),
            Cast(CastOp::PtrToInt | CastOp::IntToPtr, ..) => return args[0],
            Cast(o, _, _) => Cast(o, ty, V[0]),
            Cmp(o, ..) => Cmp(o, V[0], V[1]),
            Fcmp(o, ..) => Fcmp(o, V[0], V[1]),
            Select(..) => Select(V[0], V[1], V[2]),
            Fma(..) => Fma(V[0], V[1], V[2]),
            Ovf(o, ..) | Ck(o, ..) if result == 0 => Bin(o.wrapping(), V[0], V[1]),
            Ovf(o, ..) | Ck(o, ..) => Ovf(o, V[0], V[1]),
            MulWide(..) if result == 0 => Bin(BinOp::Mul, V[0], V[1]),
            MulWide(s, ..) => Bin(if s { BinOp::SMulHi } else { BinOp::UMulHi }, V[0], V[1]),
            Splat(..) => Splat(ty, V[0]),
            Extract(_, l) => Extract(V[0], l),
            Insert(_, _, l) => Insert(V[0], V[1], l),
            Shuffle(_, _, c) => {
                let bytes = &f.consts[c];
                let k = self.masks.consts.iter().position(|b| b == bytes).unwrap_or_else(|| {
                    self.masks.consts.push(bytes.clone());
                    self.masks.consts.len() - 1
                });
                Shuffle(V[0], V[1], ConstId(k as u32))
            }
            ShuffleBytes(..) => ShuffleBytes(V[0], V[1]),
            Reduce(o, _) => Reduce(o, V[0]),
            Digest(o, ..) => Digest(o, V[0], V[1]),
            Sha(o, ..) => Sha(o, V[0], V[1], V[2]),
            _ => unreachable!("{op:?} is not pure"),
        };
        self.pure(op, ty, args)
    }

    fn keep(&mut self, op: Inst, ty: Type, args: &[T]) -> T {
        self.intern(Op::Pure(op), ty, args)
    }
    pub fn bin(&mut self, o: BinOp, ty: Type, a: T, b: T) -> T {
        self.pure(Inst::Bin(o, V[0], V[1]), ty, &[a, b])
    }
    pub fn carry(&mut self, subtracts: bool, a: T, b: T, c: T) -> (T, T) {
        let (o, k) = if subtracts { (BinOp::Sub, CkOp::USub) } else { (BinOp::Add, CkOp::UAdd) };
        let c = self.cast(CastOp::Zext, Type::I64, c);
        let part = self.bin(o, Type::I64, a, b);
        let once = self.pure(Inst::Ovf(k, V[0], V[1]), Type::B1, &[a, b]);
        let whole = self.bin(o, Type::I64, part, c);
        let again = self.pure(Inst::Ovf(k, V[0], V[1]), Type::B1, &[part, c]);
        (whole, self.bin(BinOp::Or, Type::B1, once, again))
    }
    pub fn cast(&mut self, o: CastOp, ty: Type, a: T) -> T {
        self.pure(Inst::Cast(o, ty, V[0]), ty, &[a])
    }

    pub fn evaluate(&self, op: &Inst, ty: Type, vals: &[Val]) -> Option<Val> {
        if matches!(op, Inst::Nop) {
            return None;
        }
        let second = matches!(op, Inst::Ovf(..));
        let run = if second { self.ty_of_first(vals) } else { ty };
        let (a, b) = eval(&self.masks, op, run, |v| vals[v.0 as usize]).ok()?;
        let r = if second { b } else { a };
        if r.is_undef() { None } else { Some(r) }
    }
    fn ty_of_first(&self, vals: &[Val]) -> Type {
        vals[0].ty
    }

    pub fn pure(&mut self, op: Inst, ty: Type, args: &[T]) -> T {
        use Inst::*;
        if ty != MEM && args.iter().all(|a| matches!(self.op(*a), Op::Const(_))) {
            let vals: Vec<Val> = args.iter().map(|a| self.as_const(*a).unwrap()).collect();
            if let Some(v) = self.evaluate(&op, ty, &vals).filter(|v| !Self::opens_nan(&op, ty, v)) {
                return self.constant(ty, v.w);
            }
        }
        if ty != MEM && matches!(op, Bin(..) | Un(..) | Cmp(..) | Fcmp(..) | Ovf(..)) && args.iter().any(|a| self.is_wholly_open(*a)) {
            let computed = self.keep(op, ty, args);
            return self.keep(Nop, ty, &[computed]);
        }
        let (a, b) = (args[0], args.get(1).copied().unwrap_or(0));
        if let Some(t) = self.vector(&op, ty, args) {
            return t;
        }
        match op {
            Bin(o, ..) => self.binary(o, ty, a, b),
            Un(o, _) => self.unary(o, ty, a),
            Cast(o, ..) => self.convert(o, ty, a),
            Cmp(cc, ..) if !self.ty(a).is_vector() => self.compare(cc, a, b),
            Fcmp(cc, ..) if self.is_open_nan(a) || self.is_open_nan(b) => self.bool(matches!(cc, Fcc::Ne | Fcc::Uno)),
            Fcmp(cc, ..) => {
                let scalar = !self.ty(a).is_vector();
                match cc {
                    Fcc::Gt => self.pure(Fcmp(Fcc::Lt, V[0], V[1]), ty, &[b, a]),
                    Fcc::Ge => self.pure(Fcmp(Fcc::Le, V[0], V[1]), ty, &[b, a]),
                    Fcc::Ne if scalar => {
                        let e = self.pure(Fcmp(Fcc::Eq, V[0], V[1]), ty, &[a, b]);
                        self.not(e)
                    }
                    Fcc::Ord if scalar => {
                        let e = self.pure(Fcmp(Fcc::Uno, V[0], V[1]), ty, &[a, b]);
                        self.not(e)
                    }
                    Fcc::Eq | Fcc::Ne | Fcc::Ord | Fcc::Uno => self.keep(op, ty, &[a.min(b), a.max(b)]),
                    _ => self.keep(op, ty, &[a, b]),
                }
            }
            Select(..) => self.choose(ty, a, b, args[2]),
            Fma(..) => self.keep(op, ty, &[a.min(b), a.max(b), args[2]]),
            Ovf(o, ..) if matches!(o, CkOp::SAdd | CkOp::UAdd | CkOp::SMul | CkOp::UMul) => {
                if self.is_int(a, 0) || self.is_int(b, 0) {
                    return self.bool(false);
                }
                let (known, x) = if self.as_int(a).is_some() { (self.as_int(a), b) } else { (self.as_int(b), a) };
                if let (CkOp::UAdd, Some(k)) = (o, known) {
                    let of = self.ty(x);
                    let last = self.int(of, !k & all_ones(of));
                    return self.compare(Cc::Ult, last, x);
                }
                if let (CkOp::UMul, Some(k), false) = (o, known, self.ty(x).is_vector()) {
                    let of = self.ty(x);
                    if k.is_power_of_two() {
                        let (up, none) = (self.int(of, (of.scalar_bits() - k.trailing_zeros()) as u64), self.int(of, 0));
                        let high = self.bin(BinOp::LShr, of, x, up);
                        return if k == 1 { self.bool(false) } else { self.compare(Cc::Ne, high, none) };
                    }
                    let last = self.int(of, all_ones(of) / k);
                    return self.compare(Cc::Ult, last, x);
                }
                self.keep(op, ty, &[a.min(b), a.max(b)])
            }
            Ovf(CkOp::USub, ..) if !self.ty(a).is_vector() => self.compare(Cc::Ult, a, b),
            Ovf(..) if self.is_int(b, 0) => self.bool(false),
            _ => self.keep(op, ty, args),
        }
    }

    fn is_wholly_open(&mut self, t: T) -> bool {
        if self.op(t) != Op::Concat {
            return self.is_open(t);
        }
        (0..self.args(t).len()).all(|k| self.is_open(self.arg(t, k)))
    }
    pub fn is_open(&mut self, t: T) -> bool {
        if matches!(self.op(t), Op::Const(_) | Op::Param(_)) {
            return false;
        }
        if let Some(o) = self.opens.get(&t) {
            return *o;
        }
        let args = self.args(t).to_vec();
        let open = match self.op(t) {
            Op::Load => self.uninitialized(t),
            Op::Mu(..) => self.unwritten.contains(&t),
            Op::MemFn(_) => self.reads_unwritten(&args),
            Op::Pure(Inst::Nop) if args.len() == 1 => true,
            Op::Pure(_) | Op::Lin(_) | Op::Concat => args.into_iter().any(|a| self.is_open(a)),
            _ => false,
        };
        self.opens.insert(t, open);
        open
    }
    fn reads_unwritten(&mut self, args: &[T]) -> bool {
        const MOST: u64 = 256;
        let n = self.as_int(args[3]).unwrap_or(0).min(MOST);
        args[1..3].iter().any(|p| {
            (0..n as u32).any(|k| {
                let byte = self.byte_of(args[0], *p, k);
                self.is_open(byte)
            })
        })
    }
    pub fn open(&mut self, symbol: T) -> bool {
        self.opens.clear();
        self.unwritten.insert(symbol)
    }
    fn computes_float(op: &Inst) -> bool {
        use BinOp::*;
        matches!(op, Inst::Bin(FAdd | FSub | FMul | FDiv, ..) | Inst::Un(UnOp::FSqrt | UnOp::FFloor | UnOp::FCeil | UnOp::FTrunc | UnOp::FRound, _) | Inst::Fma(..) | Inst::Cast(CastOp::FpExt | CastOp::FpTrunc, ..) | Inst::Reduce(..))
    }
    fn opens_nan(op: &Inst, ty: Type, v: &Val) -> bool {
        ty.scalar().is_float() && Self::computes_float(op) && (0..ty.lanes()).any(|k| crate::sem::is_nan(ty.scalar(), v.lane(k)))
    }
    fn is_open_nan(&self, t: T) -> bool {
        let Op::Pure(op) = self.op(t) else { return false };
        Self::computes_float(&op) && !self.ty(t).is_vector() && self.args(t).iter().all(|a| matches!(self.op(*a), Op::Const(_)))
    }

    pub fn concat(&mut self, ty: Type, lanes: Vec<T>) -> T {
        if let Some(words) = lanes.iter().map(|l| self.as_int(*l)).collect::<Option<Vec<u64>>>() {
            let v = Val::build(ty, |i| (words[i as usize], 0));
            return self.constant(ty, v.w);
        }
        let whole = |t: &Self, k: usize| match t.op(lanes[k]) {
            Op::Pure(Inst::Extract(_, l)) if l as usize == k => Some(t.arg(lanes[k], 0)),
            _ => None,
        };
        if let Some(v) = whole(self, 0).filter(|v| self.ty(*v) == ty) {
            if (1..lanes.len()).all(|k| whole(self, k) == Some(v)) {
                return v;
            }
        }
        self.intern(Op::Concat, ty, &lanes)
    }
    pub fn lane(&mut self, v: T, k: u32) -> T {
        let ty = self.ty(v);
        if let Some(c) = self.as_const(v) {
            return self.constant(ty.scalar(), Val::new(ty.scalar(), c.lane(k)).w);
        }
        match self.op(v) {
            Op::Concat => self.arg(v, k as usize),
            _ => self.keep(Inst::Extract(V[0], k as u8), ty.scalar(), &[v]),
        }
    }
    fn vector(&mut self, op: &Inst, ty: Type, args: &[T]) -> Option<T> {
        use Inst::*;
        let from = self.ty(args[0]);
        if !ty.is_vector() && !from.is_vector() {
            return None;
        }
        let one = ty.scalar();
        let n = ty.lanes();
        let lanes = |t: &mut Self, v: T| (0..t.ty(v).lanes()).map(|k| t.lane(v, k)).collect::<Vec<T>>();
        let list = match *op {
            Extract(_, l) => return Some(self.lane(args[0], l as u32)),
            Reduce(o, _) => {
                let mut v = lanes(self, args[0]);
                while v.len() > 1 {
                    let high = v.split_off(v.len() / 2);
                    v = v.iter().zip(high).map(|(a, b)| self.bin(o.bin(), one, *a, b)).collect();
                }
                return v.pop();
            }
            Un(UnOp::MoveMask, _) => {
                let v = lanes(self, args[0]);
                let zero = self.int(from.scalar(), 0);
                let bits: Vec<(T, u64)> = v
                    .into_iter()
                    .enumerate()
                    .map(|(k, x)| {
                        let sign = self.compare(Cc::Slt, x, zero);
                        (self.cast(CastOp::Zext, ty, sign), 1 << k)
                    })
                    .collect();
                return Some(self.lin(ty, 0, bits));
            }
            Splat(..) => vec![args[0]; n as usize],
            Insert(_, _, l) => {
                let mut v = lanes(self, args[0]);
                v[l as usize] = args[1];
                v
            }
            Shuffle(_, _, c) => {
                let mut v = lanes(self, args[0]);
                v.extend(lanes(self, args[1]));
                self.masks.consts[c].iter().map(|k| v[*k as usize]).collect()
            }
            Cast(CastOp::Bitcast, ..) if one == Type::B1 || from.scalar() == Type::B1 => return None,
            Cast(CastOp::Bitcast, ..) => (0..n).map(|k| self.slice(args[0], k * one.bytes(), one)).collect(),
            Cmp(cc, ..) => (0..n)
                .map(|k| {
                    let (a, b) = (self.lane(args[0], k), self.lane(args[1], k));
                    let c = self.compare(cc, a, b);
                    self.cast(CastOp::Sext, one, c)
                })
                .collect(),
            Fcmp(..) => (0..n)
                .map(|k| {
                    let (a, b) = (self.lane(args[0], k), self.lane(args[1], k));
                    let c = self.pure(*op, Type::B1, &[a, b]);
                    self.cast(CastOp::Sext, one, c)
                })
                .collect(),
            Select(..) => (0..n)
                .map(|k| {
                    let c = if from.is_vector() {
                        let m = self.lane(args[0], k);
                        let z = self.int(from.scalar(), 0);
                        self.compare(Cc::Ne, m, z)
                    } else {
                        args[0]
                    };
                    let (a, b) = (self.lane(args[1], k), self.lane(args[2], k));
                    self.choose(one, c, a, b)
                })
                .collect(),
            Bin(..) | Un(..) | Fma(..) | Cast(..) => (0..n)
                .map(|k| {
                    let v: Vec<T> = args.iter().map(|a| self.lane(*a, k)).collect();
                    let op = if let Cast(o, ..) = *op { Cast(o, one, V[0]) } else { *op };
                    self.pure(op, one, &v)
                })
                .collect(),
            _ => return None,
        };
        Some(self.concat(ty, list))
    }

    fn is_mask(&self, t: T) -> bool {
        let ones = all_ones(self.ty(t));
        match self.op(t) {
            Op::Const(w) => w[0] == 0 || w[0] == ones,
            Op::Pure(Inst::Cast(CastOp::Sext, ..)) => self.ty(self.arg(t, 0)) == Type::B1 || self.is_mask(self.arg(t, 0)),
            Op::Pure(Inst::Cast(CastOp::Trunc, ..)) => self.is_mask(self.arg(t, 0)),
            Op::Pure(Inst::Bin(BinOp::And | BinOp::Or | BinOp::Xor, ..)) => self.args(t).iter().all(|a| self.is_mask(*a)),
            Op::Pure(Inst::Select(..)) => self.is_mask(self.arg(t, 1)) && self.is_mask(self.arg(t, 2)),
            Op::Lin(c) => c == ones && self.args(t).len() == 1 && self.nodes[t as usize].coefs[0] == ones && self.is_mask(self.arg(t, 0)),
            _ => false,
        }
    }
    pub fn whole_lanes(&mut self, v: T) -> T {
        let ty = self.ty(v).scalar();
        let mut all = self.bool(true);
        if ty == Type::B1 {
            return all;
        }
        let (none, ones) = (self.int(ty, 0), self.int(ty, u64::MAX));
        let mut seen = vec![];
        for k in 0..self.ty(v).lanes() {
            let l = self.lane(v, k);
            if self.is_mask(l) || seen.contains(&l) {
                continue;
            }
            seen.push(l);
            let (p, q) = (self.eq(l, none), self.eq(l, ones));
            let one = self.bin(BinOp::Or, Type::B1, p, q);
            all = self.and(all, one);
        }
        all
    }

    pub fn divides(&mut self, a: T, b: T, signed: bool) -> T {
        let ty = self.ty(b).scalar();
        let (none, ones, least) = (self.int(ty, 0), self.int(ty, u64::MAX), self.int(ty, 1 << (ty.scalar_bits() - 1)));
        let mut all = self.bool(true);
        let mut seen = vec![];
        for k in 0..self.ty(b).lanes() {
            let (x, y) = (self.lane(a, k), self.lane(b, k));
            if seen.contains(&(x, y)) {
                continue;
            }
            seen.push((x, y));
            let zero = self.eq(y, none);
            let some = self.not(zero);
            all = self.and(all, some);
            if signed {
                let (p, q) = (self.eq(x, least), self.eq(y, ones));
                let both = self.and(p, q);
                let fits = self.not(both);
                all = self.and(all, fits);
            }
        }
        all
    }

    fn binary(&mut self, o: BinOp, ty: Type, a: T, b: T) -> T {
        use BinOp::*;
        let ones = all_ones(ty);
        let bits = ty.scalar_bits();
        if Self::linear(ty) {
            match o {
                Add => return self.lin(ty, 0, [(a, 1), (b, 1)]),
                Sub => return self.lin(ty, 0, [(a, 1), (b, ones)]),
                Mul => {
                    if let Some(k) = self.as_int(b) {
                        return self.lin(ty, 0, [(a, k)]);
                    }
                    if let Some(k) = self.as_int(a) {
                        return self.lin(ty, 0, [(b, k)]);
                    }
                }
                Shl => {
                    if let Some(k) = self.as_int(b) {
                        return self.lin(ty, 0, [(a, 1 << (k & (bits as u64 - 1)))]);
                    }
                }
                _ => {}
            }
        }
        let last = |t: T| (matches!(self.op(t), Op::Const(_)), t);
        let (a, b) = if o.commutative() && last(a) > last(b) { (b, a) } else { (a, b) };
        if ty.is_vector() || ty.is_float() {
            return self.keep(Inst::Bin(o, V[0], V[1]), ty, &[a, b]);
        }
        let k = self.as_int(b);
        match (o, k) {
            (And, Some(0)) | (Mul, Some(0)) | (UMin, Some(0)) => return b,
            (And, Some(k)) if k == ones => return a,
            (Or | Xor | UMax | UAddSat | USubSat | SAddSat | SSubSat, Some(0)) => return a,
            (Or, Some(k)) if k == ones => return b,
            (UMulHi | SMulHi, Some(0)) => return b,
            (And, Some(k)) if Self::linear(ty) && !k & ones & ((!k & ones) + 1) == 0 && bits > 8 => {
                let m = self.int(ty, !k & ones);
                let low = self.binary(And, ty, a, m);
                return self.lin(ty, 0, [(a, 1), (low, ones)]);
            }
            (And, Some(k)) if k & (k + 1) == 0 && self.bound(a) <= k => return a,
            (UMin, Some(k)) if self.bound(a) <= k => return a,
            (UMax, Some(k)) if self.bound(a) <= k => return b,
            (And, Some(k)) => {
                if let Op::Pure(Inst::Bin(And, ..)) = self.op(a) {
                    let (x, c) = (self.arg(a, 0), self.arg(a, 1));
                    if let Some(j) = self.as_int(c) {
                        let c = self.int(ty, j & k);
                        return self.binary(And, ty, x, c);
                    }
                }
                if let (Op::Pure(Inst::Bin(Rotl, ..)), false) = (self.op(a), bits < 8) {
                    let (x, by) = (self.arg(a, 0), self.as_int(self.arg(a, 1)).map(|by| by % bits as u64));
                    if let Some(by) = by.filter(|by| k >> by == 0) {
                        let right = self.int(ty, bits as u64 - by);
                        let part = self.binary(LShr, ty, x, right);
                        return self.binary(And, ty, part, b);
                    }
                    if let Some(by) = by.filter(|by| k & mask(*by as u32) == 0) {
                        let left = self.int(ty, by);
                        let part = self.binary(Shl, ty, x, left);
                        return self.binary(And, ty, part, b);
                    }
                }
                let x = self.low(a, bits - (k << (64 - bits)).leading_zeros(), 4);
                if x != a {
                    return self.binary(And, ty, x, b);
                }
            }
            (Xor, Some(k)) if ty == Type::B1 && k == 1 => return self.not(a),
            (Xor, Some(k)) if k == ones => return self.lin(ty, ones, [(a, ones)]),
            (Shl | LShr | AShr | Rotl | Rotr, Some(k)) => {
                let k = k & (bits as u64 - 1);
                if k == 0 {
                    return a;
                }
                let (o, k) = if o == Rotr { (Rotl, bits as u64 - k) } else { (o, k) };
                if matches!(o, LShr | AShr) {
                    if let Some(t) = self.unmagic(o, ty, a, k as u32) {
                        return t;
                    }
                }
                if o == LShr && self.bound(a) >> k == 0 {
                    return self.int(ty, 0);
                }
                if o == LShr {
                    let (c, parts) = self.split(a);
                    let low = mask(k as u32);
                    let (high, rest): (Vec<_>, Vec<_>) = parts.into_iter().partition(|p| p.1 & low == 0);
                    let below = self.lin(ty, c & low, rest.iter().copied());
                    if !high.is_empty() && self.bound(below) <= low {
                        let up = self.lin(ty, c >> k, high.into_iter().map(|(t, j)| (t, j >> k)));
                        let m = self.int(ty, ones >> k);
                        return self.binary(And, ty, up, m);
                    }
                }
                let c = self.int(ty, k);
                return self.keep(Inst::Bin(o, V[0], V[1]), ty, &[a, c]);
            }
            (Shl | LShr | AShr | Rotl | Rotr, None) if bits >= 8 => {
                let n = self.count(b, ty);
                if n != b {
                    return self.binary(o, ty, a, n);
                }
            }
            (UDiv | URem | SDiv | SRem, Some(k)) if k != 0 => return self.divide(o, ty, a, k),
            _ => {}
        }
        match o {
            UMulHi | SMulHi if k.is_some() => {
                let t = self.keep(Inst::Bin(o, V[0], V[1]), ty, &[a, b]);
                return self.unmagic(if o == UMulHi { LShr } else { AShr }, ty, t, 0).unwrap_or(t);
            }
            And | Or | UMin | UMax | SMin | SMax if a == b => return a,
            Xor if a == b => return self.int(ty, 0),
            AndNot => {
                let n = self.pure(Inst::Un(UnOp::Not, V[0]), ty, &[b]);
                return self.binary(And, ty, a, n);
            }
            And if ty == Type::B1 && (self.as_not(a) == Some(b) || self.as_not(b) == Some(a)) => return self.bool(false),
            Or if ty == Type::B1 && (self.as_not(a) == Some(b) || self.as_not(b) == Some(a)) => return self.bool(true),
            _ => {}
        }
        self.keep(Inst::Bin(o, V[0], V[1]), ty, &[a, b])
    }

    pub fn bound(&self, t: T) -> u64 {
        self.bounds[t as usize]
    }
    fn find_bound(&self, t: T) -> u64 {
        let ty = self.ty(t);
        let top = all_ones(ty);
        let n = &self.nodes[t as usize];
        let arg = |k: usize| self.bound(n.args[k]);
        let constant = |k: usize| self.as_int(n.args[k]);
        match n.op {
            _ if ty.is_vector() => top,
            Op::Const(w) => w[0],
            Op::Pure(Inst::Cast(CastOp::Zext, ..)) => arg(0),
            Op::Pure(Inst::Bin(BinOp::And, ..)) => arg(0).min(arg(1)),
            Op::Pure(Inst::Bin(BinOp::UMin, ..)) => arg(0).min(arg(1)),
            Op::Pure(Inst::Bin(BinOp::UMax, ..)) => arg(0).max(arg(1)),
            Op::Pure(Inst::Bin(BinOp::USubSat, ..)) => arg(0),
            Op::Pure(Inst::Bin(BinOp::UDiv, ..)) => constant(1).filter(|k| *k > 0).map_or(arg(0), |k| arg(0) / k),
            Op::Pure(Inst::Bin(BinOp::LShr, ..)) => constant(1).map_or(arg(0), |k| arg(0) >> (k & 63)),
            Op::Pure(Inst::Un(UnOp::Popcnt | UnOp::Clz | UnOp::Ctz, _)) => ty.scalar_bits() as u64 & top,
            Op::Pure(Inst::Select(..)) => arg(1).max(arg(2)),
            Op::Lin(c) => {
                let mut sum = c as u128;
                for (a, k) in n.args.iter().zip(&n.coefs) {
                    let q = Op::Pure(Inst::Bin(BinOp::UDiv, V[0], V[1]));
                    let rest = n.args.iter().zip(&n.coefs).find(|(q0, m)| self.op(**q0) == q && self.arg(**q0, 0) == *a && self.as_int(self.arg(**q0, 1)).is_some_and(|d| **m == d.wrapping_neg() & top));
                    match rest {
                        Some((_, m)) if n.args.len() == 2 && c == 0 && *k == 1 => return self.bound(*a).min((m.wrapping_neg() & top) - 1),
                        _ => sum += self.bound(*a) as u128 * *k as u128,
                    }
                    if sum > top as u128 {
                        return top;
                    }
                }
                sum as u64
            }
            _ => top,
        }
    }

    fn divide(&mut self, o: BinOp, ty: Type, a: T, d: u64) -> T {
        use BinOp::*;
        let ones = all_ones(ty);
        let bits = ty.scalar_bits();
        if o == URem && d.is_power_of_two() {
            let m = self.int(ty, d - 1);
            return self.binary(And, ty, a, m);
        }
        if matches!(o, URem | SRem) {
            let q = self.divide(if o == URem { UDiv } else { SDiv }, ty, a, d);
            return self.lin(ty, 0, [(a, 1), (q, d.wrapping_neg())]);
        }
        let quotient = |t: &mut Self, o: BinOp, a: T, d: u64| {
            let new = t.divisions.insert((a, d, o == SDiv));
            for z in 1..=if new && o == UDiv { d.trailing_zeros() } else { 0 } {
                let k = t.int(ty, z as u64);
                let a = t.binary(LShr, ty, a, k);
                t.divisions.insert((a, d >> z, false));
            }
            let d = t.int(ty, d);
            t.keep(Inst::Bin(o, V[0], V[1]), ty, &[a, d])
        };
        let at_least = |t: &mut Self, a: T, d: u64| {
            let d = t.int(ty, d);
            let less = t.ult(a, d);
            let c = t.not(less);
            t.cast(CastOp::Zext, ty, c)
        };
        if o == UDiv {
            if d.is_power_of_two() {
                let k = self.int(ty, d.trailing_zeros() as u64);
                return self.binary(LShr, ty, a, k);
            }
            if let Op::Pure(Inst::Bin(inner @ (UDiv | LShr), ..)) = self.op(a) {
                if let Some(c) = self.as_int(self.arg(a, 1)).filter(|c| inner == LShr || *c != 0) {
                    let x = self.arg(a, 0);
                    let c = if inner == LShr { 1u128 << c } else { c as u128 };
                    let p = c * d as u128;
                    return if p > ones as u128 { self.int(ty, 0) } else { self.divide(UDiv, ty, x, p as u64) };
                }
            }
            let top = self.bound(a);
            if d > top {
                return self.int(ty, 0);
            }
            if d > top / 2 {
                return at_least(self, a, d);
            }
            return quotient(self, UDiv, a, d);
        }
        let s = sx(d, bits);
        let abs = s.unsigned_abs() & ones;
        if s == -1 {
            return self.lin(ty, 0, [(a, ones)]);
        }
        if s == 1 {
            return a;
        }
        if s < 0 && abs == d {
            let d = self.int(ty, d);
            let c = self.eq(a, d);
            return self.cast(CastOp::Zext, ty, c);
        }
        let q = if abs.is_power_of_two() {
            let k = abs.trailing_zeros() as u64;
            let (w, r, k) = (self.int(ty, bits as u64 - 1), self.int(ty, bits as u64 - k), self.int(ty, k));
            let sign = self.binary(AShr, ty, a, w);
            let bias = self.binary(LShr, ty, sign, r);
            let sum = self.lin(ty, 0, [(a, 1), (bias, 1)]);
            self.binary(AShr, ty, sum, k)
        } else {
            quotient(self, SDiv, a, abs)
        };
        if s < 0 { self.lin(ty, 0, [(q, ones)]) } else { q }
    }

    fn unmagic(&mut self, o: BinOp, ty: Type, a: T, k: u32) -> Option<T> {
        use BinOp::*;
        if ty != Type::I64 || self.divisions.is_empty() {
            return None;
        }
        let high = if o == LShr { UMulHi } else { SMulHi };
        let mut factors = vec![];
        for t in self.args(a).iter().copied().chain([a]) {
            if self.op(t) == Op::Pure(Inst::Bin(high, V[0], V[1])) {
                factors.extend(self.as_int(self.arg(t, 1)).map(|m| (t, self.arg(t, 0), m)));
            }
        }
        let mut hints: Vec<(T, u64, bool)> = self.divisions.iter().copied().filter(|h| h.1 != 0 && h.2 == (o == AShr)).collect();
        hints.sort();
        for (x, d, signed) in hints {
            let narrow = self.ty(x);
            let wide = if narrow == Type::I64 { x } else { self.cast(if signed { CastOp::Sext } else { CastOp::Zext }, Type::I64, x) };
            let most = if signed { 1u128 << (narrow.scalar_bits() - 1) } else { self.bound(x) as u128 };
            let mut ways: Vec<(u128, u32)> = vec![];
            let base = (1u128 << k) / d as u128;
            for m in [base, base + 1] {
                if k > 0 && m > 0 && m * most <= (u64::MAX >> signed as u32) as u128 {
                    let p = self.lin(ty, 0, [(wide, m as u64)]);
                    if p == a {
                        ways.push((m, k));
                    }
                }
            }
            for (h, y, m) in &factors {
                if *y != wide {
                    continue;
                }
                if signed {
                    let whole = self.lin(ty, 0, [(*h, 1), (wide, 1)]);
                    if *h == a && m >> 63 == 0 || whole == a && m >> 63 == 1 {
                        ways.push((*m as u128, 64 + k));
                    }
                } else {
                    if *h == a {
                        ways.push((*m as u128, 64 + k));
                    }
                    let gap = self.lin(ty, 0, [(wide, 1), (*h, u64::MAX)]);
                    let one = self.int(ty, 1);
                    let half = self.keep(Inst::Bin(LShr, V[0], V[1]), ty, &[gap, one]);
                    let mean = self.lin(ty, 0, [(half, 1), (*h, 1)]);
                    if mean == a && k < 60 {
                        ways.push(((1u128 << 64) + *m as u128, 65 + k));
                    }
                }
            }
            for (m, k) in ways {
                let (one, product) = (1u128.checked_shl(k), m.checked_mul(d as u128));
                let (Some(one), Some(product)) = (one, product) else { continue };
                let Some(excess) = product.checked_sub(one) else { continue };
                let Some(error) = excess.checked_mul(most) else { continue };
                if signed && excess > 0 && error <= one {
                    let q = self.divide(SDiv, narrow, x, d);
                    let q = self.cast(CastOp::Sext, ty, q);
                    let n = self.int(ty, 63);
                    let sign = self.keep(Inst::Bin(LShr, V[0], V[1]), ty, &[wide, n]);
                    return Some(self.lin(ty, 0, [(q, 1), (sign, u64::MAX)]));
                }
                if !signed && error < one {
                    let q = self.divide(UDiv, narrow, x, d);
                    return Some(self.cast(CastOp::Zext, ty, q));
                }
            }
        }
        None
    }

    fn unary(&mut self, o: UnOp, ty: Type, a: T) -> T {
        if Self::linear(ty) && o == UnOp::Neg {
            return self.lin(ty, 0, [(a, all_ones(ty))]);
        }
        if Self::linear(ty) && o == UnOp::Not {
            return self.lin(ty, all_ones(ty), [(a, all_ones(ty))]);
        }
        let own = Op::Pure(Inst::Un(o, V[0]));
        if matches!(o, UnOp::Not | UnOp::Bswap | UnOp::Bitrev | UnOp::FNeg) && self.op(a) == own {
            return self.arg(a, 0);
        }
        if ty == Type::B1 && o == UnOp::Neg {
            return a;
        }
        if let (UnOp::Clz | UnOp::Popcnt, Op::Pure(Inst::Cast(CastOp::Zext, ..))) = (o, self.op(a)) {
            let x = self.arg(a, 0);
            let narrow = self.ty(x);
            if narrow.is_int() && narrow != Type::B1 && !narrow.is_vector() {
                let count = self.unary(o, narrow, x);
                let count = self.convert(CastOp::Zext, ty, count);
                let above = if o == UnOp::Clz { ty.scalar_bits() - narrow.scalar_bits() } else { 0 };
                return self.lin(ty, above as u64, [(count, 1)]);
            }
        }
        self.keep(Inst::Un(o, V[0]), ty, &[a])
    }

    fn convert(&mut self, o: CastOp, ty: Type, a: T) -> T {
        if let Some(t) = self.converted.get(&(o, ty, a)) {
            return *t;
        }
        let t = self.simplified_cast(o, ty, a);
        self.converted.insert((o, ty, a), t);
        t
    }
    fn simplified_cast(&mut self, o: CastOp, ty: Type, a: T) -> T {
        let from = self.ty(a);
        if from == ty && matches!(o, CastOp::Bitcast) {
            return a;
        }
        if o == CastOp::Trunc && ty != Type::B1 && !ty.is_vector() {
            let (x, k) = match self.op(a) {
                Op::Pure(Inst::Bin(BinOp::LShr, ..)) => (self.arg(a, 0), self.as_int(self.arg(a, 1)).unwrap_or(1)),
                _ => (a, 0),
            };
            if self.op(x) == Op::Load && k % 8 == 0 && k as u32 / 8 + ty.bytes() <= from.bytes() {
                let (m, p) = (self.arg(x, 0), self.arg(x, 1));
                let p = self.add(p, k / 8);
                return self.load(m, p, ty);
            }
        }
        if o == CastOp::Sext && !ty.is_vector() && self.bound(a) <= all_ones(from) >> 1 {
            return self.cast(CastOp::Zext, ty, a);
        }
        let n = self.nodes[a as usize].clone();
        if !ty.is_vector() && from.is_int() && from != Type::I64 {
            match o {
                CastOp::UiToFp | CastOp::SiToFp => {
                    let x = self.cast(if o == CastOp::UiToFp { CastOp::Zext } else { CastOp::Sext }, Type::I64, a);
                    return self.cast(CastOp::SiToFp, ty, x);
                }
                _ => {}
            }
        }
        if !ty.is_vector() {
            match (o, n.op) {
                (CastOp::Trunc, Op::Lin(c)) if ty != Type::B1 => {
                    let parts: Vec<_> = n.args.iter().map(|x| self.cast(CastOp::Trunc, ty, *x)).zip(n.coefs.iter().copied()).collect();
                    return self.lin(ty, c, parts);
                }
                (CastOp::Trunc, Op::Pure(Inst::Cast(i @ (CastOp::Zext | CastOp::Sext | CastOp::Trunc), ..))) => {
                    let x = n.args[0];
                    let (xb, tb) = (self.ty(x).scalar_bits(), ty.scalar_bits());
                    return if i == CastOp::Trunc || xb > tb {
                        self.cast(CastOp::Trunc, ty, x)
                    } else if xb == tb {
                        x
                    } else {
                        self.cast(i, ty, x)
                    };
                }
                (CastOp::Trunc, Op::Pure(Inst::Bin(BinOp::Mul, ..))) if ty != Type::B1 => {
                    let is_short = |x: &T| self.bound(*x) <= all_ones(ty) || matches!(self.op(*x), Op::Pure(Inst::Cast(CastOp::Sext, ..))) && self.ty(self.arg(*x, 0)).scalar_bits() <= ty.scalar_bits();
                    if n.args.iter().all(is_short) {
                        let (x, y) = (self.cast(CastOp::Trunc, ty, n.args[0]), self.cast(CastOp::Trunc, ty, n.args[1]));
                        return self.bin(BinOp::Mul, ty, x, y);
                    }
                }
                (CastOp::Trunc, Op::Pure(Inst::Bin(BinOp::And, ..))) => {
                    if let Some(k) = self.as_int(n.args[1]) {
                        if k & all_ones(ty) == all_ones(ty) {
                            return self.cast(CastOp::Trunc, ty, n.args[0]);
                        }
                        if ty != Type::B1 {
                            let (x, k) = (self.cast(CastOp::Trunc, ty, n.args[0]), self.int(ty, k & all_ones(ty)));
                            return self.bin(BinOp::And, ty, x, k);
                        }
                    }
                }
                (CastOp::Zext, Op::Pure(Inst::Bin(BinOp::And, ..))) if from != Type::B1 => {
                    if let Some(k) = self.as_int(n.args[1]) {
                        let (x, k) = (self.widened(ty, n.args[0], 4), self.int(ty, k));
                        return self.bin(BinOp::And, ty, x, k);
                    }
                }
                (CastOp::Zext, Op::Pure(Inst::Cast(CastOp::Zext, ..))) | (CastOp::Sext, Op::Pure(Inst::Cast(CastOp::Zext | CastOp::Sext, ..))) => {
                    let Op::Pure(Inst::Cast(i, ..)) = n.op else { unreachable!() };
                    return self.cast(i, ty, n.args[0]);
                }
                (CastOp::Zext, Op::Pure(Inst::Cast(CastOp::Trunc, ..))) if self.ty(n.args[0]) == ty => {
                    let m = self.int(ty, all_ones(from));
                    return self.bin(BinOp::And, ty, n.args[0], m);
                }
                (CastOp::Bitcast, Op::Pure(Inst::Cast(CastOp::Bitcast, ..))) => return self.cast(CastOp::Bitcast, ty, n.args[0]),
                (CastOp::Bitcast, _) if from.is_vector() && from.scalar() != Type::B1 => return self.slice(a, 0, ty),
                _ => {}
            }
        } else if let (CastOp::Bitcast, Op::Pure(Inst::Cast(CastOp::Bitcast, ..))) = (o, n.op) {
            return self.cast(CastOp::Bitcast, ty, n.args[0]);
        }
        self.keep(Inst::Cast(o, ty, V[0]), ty, &[a])
    }

    fn low(&mut self, t: T, need: u32, depth: u32) -> T {
        let ty = self.ty(t);
        let bits = ty.scalar_bits();
        if need >= bits || ty.is_vector() {
            return t;
        }
        if let Some(&known) = self.lowered.get(&(t, need, depth)) {
            return known;
        }
        let r = self.lowered_anew(t, need, depth);
        self.lowered.insert((t, need, depth), r);
        r
    }
    fn lowered_anew(&mut self, t: T, need: u32, depth: u32) -> T {
        let ty = self.ty(t);
        let n = self.nodes[t as usize].clone();
        match n.op {
            Op::Load => {
                let least = Type::int_of_bytes(need.div_ceil(8).next_power_of_two());
                if least == ty {
                    return t;
                }
                let part = self.cast(CastOp::Trunc, least, t);
                self.cast(CastOp::Zext, ty, part)
            }
            Op::Pure(Inst::Cast(CastOp::Zext | CastOp::Sext, ..)) if self.ty(n.args[0]).scalar_bits() >= need && self.ty(n.args[0]) != Type::B1 => {
                let x = self.low(n.args[0], need, depth);
                self.cast(CastOp::Zext, ty, x)
            }
            Op::Lin(c) if depth > 0 => {
                let parts: Vec<_> = n.args.iter().zip(&n.coefs).map(|(x, k)| (self.low(*x, need, depth - 1), *k)).collect();
                self.lin(ty, c, parts)
            }
            Op::Pure(Inst::Bin(o @ (BinOp::And | BinOp::Or | BinOp::Xor), ..)) if depth > 0 => {
                let (x, y) = (self.low(n.args[0], need, depth - 1), self.low(n.args[1], need, depth - 1));
                self.bin(o, ty, x, y)
            }
            _ => t,
        }
    }
    fn widened(&mut self, ty: Type, t: T, depth: u32) -> T {
        let n = self.nodes[t as usize].clone();
        let from = self.ty(t);
        match n.op {
            Op::Pure(Inst::Cast(CastOp::Trunc, ..)) => {
                let x = n.args[0];
                let o = if self.ty(x).scalar_bits() < ty.scalar_bits() { CastOp::Zext } else { CastOp::Trunc };
                if self.ty(x) == ty { x } else { self.cast(o, ty, x) }
            }
            Op::Lin(c) if depth > 0 => {
                let same = |k: u64| sx(k, from.scalar_bits()) as u64 & all_ones(ty);
                let parts: Vec<_> = n.args.iter().zip(&n.coefs).map(|(x, k)| (self.widened(ty, *x, depth - 1), same(*k))).collect();
                self.lin(ty, same(c), parts)
            }
            Op::Pure(Inst::Bin(o @ (BinOp::And | BinOp::Or | BinOp::Xor), ..)) if depth > 0 => {
                let (x, y) = (self.widened(ty, n.args[0], depth - 1), self.widened(ty, n.args[1], depth - 1));
                self.bin(o, ty, x, y)
            }
            _ => self.cast(CastOp::Zext, ty, t),
        }
    }
    fn upper_half(&mut self, t: T) -> Option<(T, T)> {
        use Op::Pure;
        if self.ty(t) == Type::I64 && self.op(t) == Pure(Inst::Bin(BinOp::UMulHi, V[0], V[1])) {
            return Some((self.arg(t, 0), self.arg(t, 1)));
        }
        let t = if matches!(self.op(t), Pure(Inst::Cast(CastOp::Trunc, Type::I32, _))) { self.arg(t, 0) } else { t };
        if self.op(t) != Pure(Inst::Bin(BinOp::LShr, V[0], V[1])) || !self.is_int(self.arg(t, 1), 32) {
            return None;
        }
        let p = self.arg(t, 0);
        if self.op(p) != Pure(Inst::Bin(BinOp::Mul, V[0], V[1])) {
            return None;
        }
        let (x, y) = (self.arg(p, 0), self.arg(p, 1));
        if self.bound(x).max(self.bound(y)) > all_ones(Type::I32) {
            return None;
        }
        Some((self.cast(CastOp::Trunc, Type::I32, x), self.cast(CastOp::Trunc, Type::I32, y)))
    }

    fn compare(&mut self, cc: Cc, a: T, b: T) -> T {
        let ty = self.ty(a);
        let cmp = |c: Cc| Inst::Cmp(c, V[0], V[1]);
        match cc {
            Cc::Ne => {
                let e = self.pure(cmp(Cc::Eq), Type::B1, &[a, b]);
                return self.not(e);
            }
            Cc::Ugt => return self.pure(cmp(Cc::Ult), Type::B1, &[b, a]),
            Cc::Sgt => return self.pure(cmp(Cc::Slt), Type::B1, &[b, a]),
            Cc::Ule | Cc::Uge | Cc::Sle | Cc::Sge => {
                let (x, y) = if matches!(cc, Cc::Ule | Cc::Sle) { (b, a) } else { (a, b) };
                let e = self.pure(cmp(if matches!(cc, Cc::Ule | Cc::Uge) { Cc::Ult } else { Cc::Slt }), Type::B1, &[x, y]);
                return self.not(e);
            }
            _ => {}
        }
        if a == b {
            return self.bool(cc == Cc::Eq);
        }
        if cc == Cc::Ult && !ty.is_vector() {
            let least = matches!(self.op(b), Op::Pure(Inst::Bin(BinOp::UMin, ..))) && self.args(b).contains(&a);
            let most = matches!(self.op(a), Op::Pure(Inst::Bin(BinOp::UMax, ..))) && self.args(a).contains(&b);
            if least || most {
                return self.bool(false);
            }
        }
        let bits = ty.scalar_bits();
        if cc == Cc::Eq {
            if ty == Type::B1 {
                for (x, y) in [(a, b), (b, a)] {
                    match self.as_int(y) {
                        Some(1) => return x,
                        Some(0) => return self.not(x),
                        _ => {}
                    }
                }
                return self.keep(cmp(Cc::Eq), Type::B1, &[a.min(b), a.max(b)]);
            }
            let d = self.lin(ty, 0, [(a, 1), (b, mask(bits))]);
            if let Some(v) = self.as_int(d) {
                return self.bool(v == 0);
            }
            let (_, parts) = self.split(d);
            let flip = sx(parts[0].1, bits) < 0;
            let d = if flip { self.lin(ty, 0, [(d, mask(bits))]) } else { d };
            if let Op::Pure(Inst::Cast(CastOp::Zext | CastOp::Sext, ..)) = self.op(d) {
                let x = self.arg(d, 0);
                let z = self.int(self.ty(x), 0);
                return self.compare(Cc::Eq, x, z);
            }
            if ty != Type::I64 && !ty.is_vector() && matches!(self.op(d), Op::Pure(Inst::Bin(BinOp::And, ..))) && self.as_int(self.arg(d, 1)).is_some() {
                let (d, z) = (self.cast(CastOp::Zext, Type::I64, d), self.int(Type::I64, 0));
                return self.compare(Cc::Eq, d, z);
            }
            if let Op::Pure(Inst::Bin(BinOp::USubSat, ..)) = self.op(d) {
                let under = self.compare(Cc::Ult, self.arg(d, 1), self.arg(d, 0));
                return self.not(under);
            }
            if let Some((a, b)) = self.upper_half(d) {
                let over = self.pure(Inst::Ovf(CkOp::UMul, V[0], V[1]), Type::B1, &[a, b]);
                return self.not(over);
            }
            let z = self.int(ty, 0);
            return self.keep(cmp(Cc::Eq), Type::B1, &[d, z]);
        }
        if cc == Cc::Ult {
            if self.is_int(b, 0) || self.is_int(a, mask(bits)) {
                return self.bool(false);
            }
            if self.is_int(b, 1) {
                let z = self.int(ty, 0);
                return self.compare(Cc::Eq, a, z);
            }
        }
        if cc == Cc::Slt && (self.is_int(b, 1 << (bits - 1)) || self.is_int(a, mask(bits) >> 1)) {
            return self.bool(false);
        }
        if let (Some(k), None) = (self.as_int(a), self.as_int(b)) {
            let k = self.int(ty, k.wrapping_add(1));
            let below = self.compare(cc, b, k);
            return self.not(below);
        }
        if let (Cc::Ult, None) = (cc, self.as_int(b)) {
            let more = self.lin(ty, 0, [(b, 1), (a, mask(bits))]);
            if let Some(k) = self.as_int(more) {
                let last = self.int(ty, k.wrapping_neg() & mask(bits));
                return self.compare(Cc::Ult, a, last);
            }
        }
        if let (Cc::Ult, Some(k)) = (cc, self.as_int(b)) {
            if self.bound(a) < k {
                return self.bool(true);
            }
        }
        self.keep(cmp(cc), Type::B1, &[a, b])
    }

    pub fn below(&mut self, a: T, k: u64) -> Option<T> {
        use BinOp::*;
        let ty = self.ty(a);
        if ty.is_vector() {
            return None;
        }
        if k == 0 {
            return Some(self.bool(false));
        }
        let top = all_ones(ty);
        let under = |s: &mut Self, x: T, k: u64| {
            s.below(x, k).unwrap_or_else(|| {
                let k = s.int(ty, k);
                s.compare(Cc::Ult, x, k)
            })
        };
        match self.op(a) {
            Op::Lin(c) if c != 0 => {
                let less = self.int(ty, c.wrapping_neg() & top);
                let x = self.lin(ty, 0, [(a, 1), (less, 1)]);
                if self.bound(x) as u128 + c as u128 > top as u128 {
                    return None;
                }
                Some(if c >= k { self.bool(false) } else { under(self, x, k - c) })
            }
            Op::Pure(Inst::Bin(o @ (UMin | UMax | USubSat), ..)) => {
                let (x, y) = (self.arg(a, 0), self.arg(a, 1));
                match (o, self.as_int(x), self.as_int(y)) {
                    (UMin, _, Some(m)) => Some(if m < k { self.bool(true) } else { under(self, x, k) }),
                    (UMax, _, Some(m)) => Some(if m >= k { self.bool(false) } else { under(self, x, k) }),
                    (USubSat, _, Some(m)) => Some(if m > top - k { self.bool(true) } else { under(self, x, k + m) }),
                    (USubSat, Some(m), _) if m >= k => {
                        let t = under(self, y, m - k + 1);
                        Some(self.not(t))
                    }
                    _ => None,
                }
            }
            Op::Pure(Inst::Un(UnOp::Clz, _)) => {
                let x = self.arg(a, 0);
                let bits = self.ty(x).scalar_bits() as u64;
                if self.ty(x) != ty || k > bits {
                    return None;
                }
                let t = under(self, x, 1 << (bits - k));
                Some(self.not(t))
            }
            _ => None,
        }
    }

    fn choose(&mut self, ty: Type, c: T, a: T, b: T) -> T {
        if a == b {
            return a;
        }
        if self.ty(c) == Type::B1 {
            if let Some(k) = self.as_int(c) {
                return if k == 1 { a } else { b };
            }
            if let Some(n) = self.as_not(c) {
                return self.choose(ty, n, b, a);
            }
            let a = match self.as_gamma(a) {
                Some((d, x, _)) if d == c => x,
                _ => a,
            };
            let b = match self.as_gamma(b) {
                Some((d, _, y)) if d == c => y,
                _ => b,
            };
            if a == b {
                return a;
            }
            if ty == Type::B1 {
                match (self.as_int(a), self.as_int(b)) {
                    (Some(1), Some(0)) => return c,
                    (Some(0), Some(1)) => return self.not(c),
                    (_, Some(0)) => return self.and(c, a),
                    (Some(1), _) => return self.bin(BinOp::Or, ty, c, b),
                    (Some(0), _) => {
                        let n = self.not(c);
                        return self.and(n, b);
                    }
                    (_, Some(1)) => {
                        let n = self.not(c);
                        return self.bin(BinOp::Or, ty, n, a);
                    }
                    _ => {}
                }
            }
            if let Some(m) = self.extreme(ty, c, a, b) {
                return m;
            }
            return self.intern(Op::Pure(Inst::Select(V[0], V[1], V[2])), ty, &[c, a, b]);
        }
        self.keep(Inst::Select(V[0], V[1], V[2]), ty, &[c, a, b])
    }

    fn extreme(&mut self, ty: Type, c: T, a: T, b: T) -> Option<T> {
        use BinOp::*;
        let Op::Pure(Inst::Cmp(cc, ..)) = self.op(c) else { return None };
        let (x, y) = (self.arg(c, 0), self.arg(c, 1));
        if self.ty(x) != ty || !Self::linear(ty) {
            return None;
        }
        let top = all_ones(ty);
        let (x, y, low, high) = match cc {
            Cc::Ult => (x, y, UMin, UMax),
            Cc::Slt => (x, y, SMin, SMax),
            Cc::Eq if self.is_int(y, 0) => (x, self.int(ty, 1), UMin, UMax),
            _ => return None,
        };
        if (a, b) == (x, y) {
            return Some(self.binary(low, ty, x, y));
        }
        if (a, b) == (y, x) {
            return Some(self.binary(high, ty, x, y));
        }
        if let (Some(k), true) = (self.as_int(y), low == UMin) {
            let under = self.int(ty, k.wrapping_sub(1));
            if k != 0 && (a, b) == (x, under) {
                return Some(self.binary(UMin, ty, x, under));
            }
            if k != 0 && (a, b) == (under, x) {
                return Some(self.binary(UMax, ty, x, under));
            }
            let left = self.lin(ty, 0, [(under, 1), (x, top)]);
            if k != 0 && a == left && self.is_int(b, 0) {
                return Some(self.binary(USubSat, ty, under, x));
            }
        }
        if low == UMin && self.is_int(a, 0) && b == self.lin(ty, 0, [(x, 1), (y, top)]) {
            return Some(self.binary(USubSat, ty, x, y));
        }
        None
    }

    fn count(&mut self, t: T, ty: Type) -> T {
        let need = ty.scalar_bits() as u64 - 1;
        let mut x = t;
        loop {
            x = match self.op(x) {
                Op::Pure(Inst::Bin(BinOp::And, ..)) if self.as_int(self.arg(x, 1)).is_some_and(|k| k & need == need) => self.arg(x, 0),
                Op::Pure(Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc, ..)) if self.ty(self.arg(x, 0)).scalar_bits() >= 8 && self.ty(x).scalar_bits() >= 8 => self.arg(x, 0),
                Op::Load if self.ty(x).scalar_bits() > 8 => self.cast(CastOp::Trunc, Type::I8, x),
                _ => break,
            };
        }
        let (from, to) = (self.ty(x).scalar_bits(), ty.scalar_bits());
        if from == to { x } else { self.cast(if from < to { CastOp::Zext } else { CastOp::Trunc }, ty, x) }
    }

    pub fn rebuild(&mut self, t: T, args: &[T]) -> T {
        let n = self.nodes[t as usize].clone();
        match n.op {
            Op::Pure(i) => self.pure(i, n.ty, args),
            Op::Lin(c) => self.lin(n.ty, c, args.iter().copied().zip(n.coefs.iter().copied())),
            Op::Load => {
                let r = self.load(args[0], args[1], n.ty);
                if self.pointers.contains(&t) {
                    self.pointers.insert(r);
                }
                r
            }
            Op::Valid { size, access } => self.valid(args[0], size, access),
            Op::Concat => self.concat(n.ty, args.to_vec()),
            Op::Defined => self.defined(args[0]),
            Op::MemFn(equal) => self.compare_memory(equal, args[0], args[1], args[2], args[3]),
            op => {
                let r = self.intern(op, n.ty, args);
                if self.pointers.contains(&t) {
                    self.pointers.insert(r);
                }
                r
            }
        }
    }

    pub fn value(&self, t: T, leaf: &mut dyn FnMut(T) -> Val, memo: &mut FxHashMap<T, Option<Val>>) -> Option<Val> {
        if let Some(v) = memo.get(&t) {
            return *v;
        }
        let n = &self.nodes[t as usize];
        let v = match n.op {
            Op::Const(w) => Some(Val { w, ..Val::new(n.ty, 0) }),
            Op::Lin(c) => {
                let mut s = c;
                for (a, k) in n.args.iter().zip(&n.coefs) {
                    s = s.wrapping_add(self.value(*a, leaf, memo)?.w[0].wrapping_mul(*k));
                }
                Some(Val::new(n.ty, s & all_ones(n.ty)))
            }
            Op::Concat => {
                let mut bytes = vec![];
                for a in &n.args {
                    let v = self.value(*a, leaf, memo)?;
                    bytes.extend_from_slice(&v.to_bytes()[..v.ty.bytes() as usize]);
                }
                Some(Val::from_bytes(n.ty, &bytes))
            }
            Op::Pure(i) => {
                let vals: Option<Vec<Val>> = n.args.iter().map(|a| self.value(*a, leaf, memo)).collect();
                vals.and_then(|v| self.evaluate(&i, n.ty, &v))
            }
            _ => Some(leaf(t)),
        };
        memo.insert(t, v);
        v
    }
    pub fn show(&self, t: T, depth: u32) -> String {
        self.describe(t, depth, &mut 200)
    }
    fn describe(&self, t: T, depth: u32, room: &mut u32) -> String {
        let n = &self.nodes[t as usize];
        if let Op::Const(w) = n.op {
            return if n.ty.is_vector() { format!("{:?}{w:x?}", n.ty) } else { format!("{}", sem::sx(w[0], n.ty.scalar_bits().max(2))) };
        }
        if depth == 0 || *room == 0 {
            return format!("t{t}");
        }
        *room -= 1;
        let args: Vec<String> = n.args.iter().map(|a| self.describe(*a, depth - 1, room)).collect();
        match n.op {
            Op::Lin(c) => {
                let mut s: Vec<String> = args.iter().zip(&n.coefs).map(|(a, k)| if *k == 1 { a.clone() } else { format!("{}*{a}", sx(*k, n.ty.scalar_bits())) }).collect();
                if c != 0 {
                    s.push(sx(c, n.ty.scalar_bits()).to_string());
                }
                format!("({})", s.join(" + "))
            }
            Op::Pure(i) => format!("{}({})", format!("{i:?}").split(['(', ' ']).next().unwrap(), args.join(", ")) + &detail(&i),
            op => format!("{op:?}[{}]", args.join(", ")),
        }
    }
}

fn detail(i: &Inst) -> String {
    match i {
        Inst::Bin(o, ..) => format!(":{o}"),
        Inst::Un(o, _) => format!(":{o}"),
        Inst::Cast(o, t, _) => format!(":{o}.{t}"),
        Inst::Cmp(c, ..) => format!(":{c}"),
        Inst::Fcmp(c, ..) => format!(":{c}"),
        Inst::Ovf(c, ..) => format!(":{c}"),
        _ => String::new(),
    }
}
