use crate::flow::{self, End, Flow, Kind, probe_loop};
use crate::state::*;
use crate::{Stop, Target};
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::*;
use dream_x64::abi::{self, CALLEE_SAVED, Place, Reg, RegSet};
use dream_x64::decode::{Address, Arg, Decoded, decode};
use dream_x64::obj::{Reloc, RelocKind, RelocTarget, THREAD_SLOT};
use dream_x64::Cond;

pub type Res<T> = Result<T, Stop>;

pub fn bad<T>(s: impl Into<String>) -> Res<T> {
    Err(Stop::Bad(s.into()))
}
pub fn unsupported<T>(s: impl Into<String>) -> Res<T> {
    Err(Stop::Unsupported(s.into()))
}

#[derive(Clone, Debug)]
enum Exit {
    None,
    Goto(u32),
    Br(Value, u32, u32),
    Switch(Value, Vec<u32>, u32),
    Ret(Vec<Value>),
    Fail(Vec<Value>),
    Invoke(Callee, Vec<Value>, u32, u32),
    Tail(Callee, Vec<Value>),
    Trap(TrapCode),
    Unreachable,
}

#[derive(Clone, Copy, Debug)]
pub enum Ea {
    Cell(Frame),
    At(Value, i32),
    Rodata(u32),
    Thread,
}

type Key = (u32, Loc, u8, u8);
type Narrow = FxHashMap<(u32, Loc, u8), u8>;
type Types = FxHashMap<Key, Type>;

const TYPING_ROUNDS: usize = 12;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Access {
    pub at: u32,
    pub write: bool,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Mark {
    pub ty: Type,
    pub order: Option<Order>,
}
pub type Marks = FxHashMap<Access, Mark>;
pub struct Lifted {
    pub f: Function,
    pub accesses: Vec<(Access, u32)>,
    pub guessed: bool,
}

struct Phi {
    key: Key,
    param: Value,
}

const TAKES_STACK: [u8; 8] = [0x48, 0x89, 0x66, 0xf8, 0x48, 0x8d, 0x66, 0xf8];

pub struct Lifter<'a> {
    pub t: &'a Target<'a>,
    pub f: Function,
    pub s: State,
    pub cur: Block,
    pub at: u32,
    flow: &'a Flow,
    relocs: FxHashMap<u32, Reloc>,
    outs: Vec<Option<State>>,
    leads: Vec<Vec<Value>>,
    exits: Vec<Exit>,
    phis: Vec<Phi>,
    by_key: FxHashMap<Key, Value>,
    narrow: &'a Narrow,
    narrower: Narrow,
    types: &'a Types,
    wishes: Types,
    key_of: FxHashMap<Value, Key>,
    marks: &'a Marks,
    pub accesses: Vec<(Access, u32)>,
    guessed: bool,
    pub mixed: bool,
    pub lanes_of: FxHashMap<Value, Value>,
    undefined: FxHashMap<Value, String>,
    partly: FxHashSet<Value>,
    saved: [Value; 32],
    arrived: [Type; 16],
    restored: Vec<(Value, Reg, u32)>,
    frames: Vec<(u32, u8, Frame)>,
    room: i64,
    incoming: i64,
    aligned_at: Option<(i64, i64)>,
    strays: bool,
    leaving: Vec<(Slot, i64)>,
    deepest: i64,
    pub written: RegSet,
    called: FxHashSet<FuncId>,
    indirect: bool,
    asks_system: bool,
    sites: &'a Sites,
    args: Vec<Vec<(u32, Value)>>,
}

const LOWER_HALF: Type = Type::I8.vec(16);

#[derive(Clone, PartialEq)]
pub struct Sites {
    pub kept: bool,
    pub garbage: Option<u8>,
    pub indirect: Vec<(u32, SigId)>,
    pub guessed: bool,
    pub syscalls: Vec<usize>,
    pub syscalls_at: Vec<u32>,
}
impl Sites {
    fn pick<X: Copy + PartialEq>(at: u32, all: &[X], places: &[u32]) -> Option<X> {
        let first = *all.first()?;
        if all.iter().all(|x| *x == first) {
            return Some(first);
        }
        places.iter().position(|p| *p == at).and_then(|k| all.get(k).copied())
    }
    pub fn guesses(&self) -> bool {
        self.guessed || self.syscalls.iter().any(|n| *n != self.syscalls[0])
    }
    pub fn signature(&self, at: u32) -> Option<SigId> {
        self.indirect.iter().find(|s| s.0 == at).map(|s| s.1)
    }
    pub fn syscall(&self, at: u32) -> Option<usize> {
        Sites::pick(at, &self.syscalls, &self.syscalls_at)
    }
}

fn exchanged(next: &[Decoded]) -> Option<(Reg, Reg, u8)> {
    use dream_x64::decode::Op;
    use dream_x64::vop::{VPXOR, VPXORQ, VXORPD, VXORPS};
    let xor = |d: &Decoded| match (d.op, d.args()) {
        (Op::Vec(VPXOR | VPXORQ | VXORPS | VXORPD), &[(Arg::R(to), n), (Arg::R(x), _), (Arg::R(y), _)]) if d.how == dream_x64::Masking::NONE => Some((to, n, [x, y])),
        _ => None,
    };
    let [first, second, third, ..] = next else { return None };
    let ((a, n, from), (b, m, both), last) = (xor(first)?, xor(second)?, xor(third)?);
    let pair = |l: [Reg; 2]| l == [a, b] || l == [b, a];
    (a != b && n == m && pair(from) && pair(both) && last.0 == a && last.1 == n && pair(last.2)).then_some((a, b, n))
}

fn places(sig: &Sig, given: &[u8]) -> Vec<Place> {
    let by_order = abi::args(sig.conv, &sig.params).places;
    by_order.into_iter().enumerate().map(|(k, at)| given.get(k).filter(|r| **r != FuncDecl::BY_ORDER).map_or(at, |r| Place::Reg(Reg(*r)))).collect()
}

pub fn strays(f: &Function) -> bool {
    let outside = |mut p: Value, off: i32, bytes: u64| {
        let mut at = off as i64;
        loop {
            match f.def_inst(p) {
                Some(Inst::Addr { base, index, scale, disp }) if index.is_none() || f.as_iconst(index).is_some() => {
                    at = at.wrapping_add(disp as i64).wrapping_add(if index.is_none() { 0 } else { f.as_iconst(index).unwrap().wrapping_mul(scale as i64) });
                    p = base;
                }
                Some(Inst::SlotAddr(s, o)) => {
                    at = at.wrapping_add(o as i64);
                    return at < 0 || bytes > (f.slots[s].size as i64 - at).max(0) as u64;
                }
                _ => return false,
            }
        }
    };
    let known = |n: Value| f.as_iconst(n).map(|n| n as u64).filter(|n| *n > 0);
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| match f.insts[*i].op {
        Inst::Load(ty, p, o, _) | Inst::MaskLoad(ty, _, p, o, _) => outside(p, o, ty.bytes() as u64),
        Inst::Store(v, p, o, _) | Inst::MaskStore(v, _, p, o, _) => outside(p, o, f.ty(v).bytes() as u64),
        Inst::MemCopy(p, q, n, _) | Inst::MemMove(p, q, n, _) | Inst::MemEq(p, q, n) | Inst::MemCmp(p, q, n) => known(n).is_some_and(|n| outside(p, 0, n) || outside(q, 0, n)),
        Inst::MemSet(p, _, n, _) => known(n).is_some_and(|n| outside(p, 0, n)),
        _ => false,
    })
}

fn leaving(f: &Function) -> Vec<(Slot, i64)> {
    let start = |mut p: Value| {
        let mut at = 0;
        loop {
            match f.def_inst(p)? {
                Inst::Addr { base, disp, .. } => {
                    at += disp as i64;
                    p = base;
                }
                Inst::SlotAddr(s, o) => return Some((s, at + o as i64)).filter(|(s, at)| *at < 0 || *at >= f.slots[*s].size as i64),
                _ => return None,
            }
        }
    };
    f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(f.insts[**i].op, Inst::Addr { .. })).filter_map(|i| start(f.insts[*i].first)).collect()
}

pub fn lift(t: &Target, flow: &Flow, sites: &Sites, marks: &Marks) -> Res<Lifted> {
    let mut narrow: Narrow = FxHashMap::default();
    let mut types: Types = FxHashMap::default();
    for round in 0..60 {
        let mut l = Lifter::new(t, flow, sites, &narrow, &types, marks);
        l.run()?;
        let (more, wishes) = (std::mem::take(&mut l.narrower), std::mem::take(&mut l.wishes));
        let wishes = if round < TYPING_ROUNDS { wishes } else { FxHashMap::default() };
        if more.is_empty() && wishes.is_empty() {
            let accesses = std::mem::take(&mut l.accesses);
            let guessed = l.guessed;
            return Ok(Lifted { f: l.finish()?, accesses, guessed });
        }
        narrow.extend(more);
        types.extend(wishes);
    }
    unsupported("the defined parts of registers do not settle")
}

impl<'a> Lifter<'a> {
    fn new(t: &'a Target<'a>, flow: &'a Flow, sites: &'a Sites, narrow: &'a Narrow, types: &'a Types, marks: &'a Marks) -> Lifter<'a> {
        let mut f = Function { sig: t.f.sig.clone(), attrs: t.f.attrs, slots: t.f.slots.clone(), ..Function::default() };
        for p in &mut f.sig.params {
            *p = Param { flags: p.flags & Param::CTX, deref: if p.has(Param::CTX) { p.deref } else { 0 }, ..Param::new(p.ty) };
        }
        for _ in 0..=flow.nodes.len() {
            f.add_block();
        }
        Lifter {
            t,
            f,
            s: State::unknown(0),
            cur: Function::ENTRY,
            at: 0,
            flow,
            relocs: flow::relocs(t.code),
            outs: vec![None; flow.nodes.len() + 1],
            leads: vec![vec![]; flow.nodes.len() + 1],
            exits: vec![Exit::None; flow.nodes.len() + 1],
            phis: vec![],
            by_key: FxHashMap::default(),
            narrow,
            narrower: FxHashMap::default(),
            types,
            wishes: FxHashMap::default(),
            key_of: FxHashMap::default(),
            marks,
            accesses: vec![],
            guessed: false,
            mixed: false,
            lanes_of: FxHashMap::default(),
            undefined: FxHashMap::default(),
            partly: FxHashSet::default(),
            saved: [Value::NONE; 32],
            restored: vec![],
            frames: vec![],
            room: 0,
            incoming: abi::room_for_args(t.f.sig.conv, &t.f.sig.params, t.before_avx) as i64,
            aligned_at: None,
            arrived: [Type::I64; 16],
            strays: strays(t.f),
            leaving: leaving(t.f),
            deepest: 0,
            written: RegSet::default(),
            called: FxHashSet::default(),
            indirect: false,
            asks_system: false,
            sites,
            args: vec![],
        }
    }

    fn run(&mut self) -> Res<()> {
        if self.f.attrs.own_stack && !self.t.code.bytes.starts_with(&TAKES_STACK) {
            return bad("the function does not change to its own stack");
        }
        self.entry();
        for &n in &self.flow.order {
            self.node(n)?;
        }
        self.fill()
    }

    fn check_slots(&self) -> Res<()> {
        let mut spans = vec![];
        for (s, at) in self.t.code.slots.iter().enumerate() {
            let Some((at, _)) = at else { continue };
            let Some(d) = self.t.f.slots.raw.get(s) else { return bad("a frame place for a slot that does not exist") };
            let known = self.aligned_at.map_or(16, |a| a.1);
            let moves = ((1i64 << d.align_log2) - known).max(0);
            spans.push((*at as i64, *at as i64 + d.size as i64 + moves, s));
        }
        spans.sort();
        match spans.windows(2).find(|w| w[0].1 > w[1].0) {
            Some(w) => bad(format!("slots s{} and s{} overlap in the frame", w[0].2, w[1].2)),
            None => Ok(()),
        }
    }

    fn entry(&mut self) {
        self.s.origin = None;
        self.s.flags = Flags::all(Flag::Undef);
        self.s.gprs.fill(vec![(Piece::Undef, 8)]);
        self.s.vecs.fill(vec![(Piece::Undef, 64)]);
        self.s.masks.fill(vec![(Piece::Undef, 8)]);
        for r in CALLEE_SAVED.iter() {
            let v = self.undefined(Type::I64, format!("the caller's {r:?}"));
            self.saved[r.0 as usize] = v;
            self.s.gprs[r.0 as usize] = vec![(Piece::Val(v), 8)];
        }
        for r in abi::also_saved(self.t.f.sig.conv).iter() {
            let ty = if r.is_vec() { LOWER_HALF } else { Type::I64 };
            let v = self.undefined(ty, format!("the caller's {r:?}"));
            self.saved[r.0 as usize] = v;
            self.define(Place::Reg(r), ty, v, 0);
        }
        let top = Frame { aligned: false, off: 0 };
        self.s.gprs[4] = vec![(Piece::Frame(top), 8)];
        self.s.put(top, &[(Piece::Return, 8)]);
        let sig = &self.t.f.sig;
        for (p, place) in sig.params.iter().zip(places(sig, &self.t.m.decls[self.t.id].given)) {
            let v = self.f.add_param(Function::ENTRY, p.ty);
            self.define(place, p.ty, v, 8);
            if let Place::Reg(r) = place
                && CALLEE_SAVED.has(r)
            {
                self.saved[r.0 as usize] = v;
                self.arrived[r.0 as usize] = p.ty;
            }
        }
        self.outs[0] = Some(self.s.clone());
        self.exits[0] = Exit::Goto(1);
    }

    fn define(&mut self, place: Place, ty: Type, v: Value, stack: i64) {
        let n = ty.bytes() as u8;
        let p = if ty == Type::B1 { Piece::Bool(v) } else { Piece::Val(v) };
        let whole = |n: u8, all: u8| if n < all { vec![(p, n), (Piece::Undef, all - n)] } else { vec![(p, n)] };
        match place {
            Place::Reg(r) if r.is_vec() => self.s.vecs[r.enc() as usize] = whole(n, 64),
            Place::Reg(r) => self.s.gprs[r.0 as usize] = whole(n, 8),
            Place::Stack(o) => self.s.put(Frame { aligned: false, off: stack + o as i64 }, &whole(n, if n > 8 { 32 } else { 8 })),
        }
    }

    pub fn ins(&mut self, op: Inst) -> Value {
        self.ins2(op).0
    }
    pub fn ins2(&mut self, op: Inst) -> (Value, Value) {
        let tys = self.f.result_types(&op).unwrap();
        let i = self.f.make_inst(op, tys.as_slice(), Span::NONE);
        self.f.blocks[self.cur].insts.push(i);
        let v = self.f.insts[i].first;
        (v, Value(v.0.wrapping_add(1)))
    }
    pub fn int(&mut self, ty: Type, v: u64) -> Value {
        let b = ty.scalar_bits();
        self.ins(Inst::Iconst(ty, if b == 1 {
            (v & 1) as i64
        } else if b == 64 { v as i64 } else { (v << (64 - b)) as i64 >> (64 - b) }))
    }
    pub fn bin(&mut self, o: BinOp, a: Value, b: Value) -> Value {
        self.ins(Inst::Bin(o, a, b))
    }
    pub fn cast(&mut self, o: CastOp, ty: Type, a: Value) -> Value {
        self.ins(Inst::Cast(o, ty, a))
    }
    pub fn cmp(&mut self, c: Cc, a: Value, b: Value) -> Value {
        self.ins(Inst::Cmp(c, a, b))
    }
    fn undefined(&mut self, ty: Type, what: String) -> Value {
        let v = if ty.is_vector() {
            let c = self.f.consts.push(vec![0; ty.bytes() as usize].into());
            self.ins(Inst::Vconst(ty, c))
        } else if ty.is_float() {
            self.ins(Inst::Fconst(ty, 0))
        } else if ty.is_ptr() {
            let z = self.ins(Inst::Iconst(Type::I64, 0));
            self.undefined.insert(z, what.clone());
            self.ins(Inst::Cast(CastOp::IntToPtr, ty, z))
        } else {
            self.ins(Inst::Iconst(ty, 0))
        };
        self.undefined.insert(v, what);
        v
    }

    fn param(&mut self, b: u32, l: Loc, off: u8, n: u8) -> Value {
        let key = (b, l, off, n);
        if let Some(v) = self.by_key.get(&key) {
            return *v;
        }
        let ty = match (l, n) {
            (Loc::Flag(_), _) => Type::B1,
            (_, 16) => Type::I64.vec(2),
            (_, 32) => Type::I64.vec(4),
            (_, 64) => Type::I64.vec(8),
            _ => Type::int_of_bytes(n as u32),
        };
        let ty = self.types.get(&key).copied().unwrap_or(ty);
        let param = self.f.add_param(Block(b), ty);
        self.by_key.insert(key, param);
        self.key_of.insert(param, key);
        self.phis.push(Phi { key, param });
        param
    }

    fn wish(&mut self, v: Value, ty: Type) {
        let Some(key) = self.key_of.get(&v) else { return };
        if !matches!(key.1, Loc::Flag(_)) && !self.types.contains_key(key) {
            self.wishes.entry(*key).or_insert(ty);
        }
    }
    fn incoming(&self, v: Value) -> (Piece, Type) {
        let ty = self.f.ty(v);
        (if ty == Type::B1 { Piece::Bool(v) } else { Piece::Val(v) }, ty)
    }

    fn is_of_the_caller(&self, v: Value) -> bool {
        self.saved.contains(&v) && self.undefined.contains_key(&v)
    }

    fn is_a_lane_of_the_caller(&self, v: Value, kept: &Kept, edges: &FxHashMap<Value, Vec<Value>>) -> bool {
        let of_an_instruction = kept.insts.iter().all(|i| {
            let op = &self.f.insts[*i].op;
            let mut uses = false;
            self.f.operands(op, |x| uses |= x == v);
            !uses || matches!(op, Inst::Insert(to, x, _) if *x == v && *to != v)
        });
        let leaves = |l: &[Value]| l.contains(&v);
        let of_an_exit = self.exits.iter().any(|e| match e {
            Exit::Br(c, ..) | Exit::Switch(c, ..) => *c == v,
            Exit::Ret(l) | Exit::Fail(l) => leaves(l),
            Exit::Invoke(c, l, ..) | Exit::Tail(c, l) => matches!(c, Callee::Indirect(x, _) if *x == v) || leaves(l),
            _ => false,
        });
        let goes_on = kept.params.iter().any(|p| edges.get(p).is_some_and(|from| from.contains(&v)));
        self.is_of_the_caller(v) && of_an_instruction && !of_an_exit && !goes_on
    }

    fn settle(&mut self, parts: Parts) -> Parts {
        let mut out = vec![];
        let parts = joined(parts);
        let is_one = parts.len() == 1;
        for (p, n) in parts {
            if matches!(p, Piece::Slice(v, _) if self.is_of_the_caller(v)) || !is_one && matches!(p, Piece::Val(v) if self.is_of_the_caller(v)) {
                out.push((Piece::Undef, n));
                continue;
            }
            let Piece::Live(b, l, o) = p else {
                out.push((p, n));
                continue;
            };
            let mut at = 0;
            while at < n {
                let (home, inner) = match l {
                    Loc::Frame(f) => (Loc::Frame(f.plus((o + at) as i64)), 0),
                    _ => (l, o + at),
                };
                let mut k = 1 << (n - at).ilog2();
                while inner % k != 0 {
                    k /= 2;
                }
                match self.narrow.get(&(b, home, inner)).copied() {
                    Some(0) => out.push((Piece::Undef, k)),
                    Some(d) if d < k => {
                        let v = self.param(b, home, inner, d);
                        out.push((self.incoming(v).0, d));
                        out.push((Piece::Undef, k - d));
                    }
                    _ => {
                        let v = self.param(b, home, inner, k);
                        out.push((self.incoming(v).0, k));
                    }
                }
                at += k;
            }
        }
        joined(out)
    }

    pub fn resolved(&mut self, parts: Parts) -> Parts {
        self.settle(parts)
    }
    pub fn syscall_arity(&self, at: u32) -> Option<usize> {
        self.sites.syscall(at)
    }

    pub fn describe(&self, what: &str) -> String {
        let text = dream_x64::decode::decode(&self.t.code.bytes, self.at).map(|d| d.to_string()).unwrap_or_default();
        format!("{what} at {:#x} `{text}`", self.at)
    }

    pub fn as_ty(&mut self, v: Value, ty: Type) -> Value {
        let from = self.f.ty(v);
        if from == ty {
            return v;
        }
        if !ty.is_int() || ty.is_vector() {
            self.wish(v, ty);
        }
        if from.is_vector() && from.scalar() == Type::B1 {
            let x = self.cast(CastOp::Zext, Type::I8.vec(from.lanes()), v);
            return self.as_ty(x, ty);
        }
        if ty.is_vector() && ty.scalar() == Type::B1 {
            let x = self.as_ty(v, Type::I8.vec(ty.lanes()));
            let most = self.ins(Inst::Reduce(RedOp::UMax, x));
            let two = self.int(Type::I8, 2);
            let fits = self.cmp(Cc::Ult, most, two);
            self.ins2(Inst::Assume(fits));
            return self.cast(CastOp::Trunc, ty, x);
        }
        if from == Type::B1 || ty == Type::B1 {
            let v = if from == Type::B1 { self.cast(CastOp::Zext, Type::I8, v) } else { v };
            let v = self.as_ty(v, Type::I8);
            return if ty == Type::B1 { self.cast(CastOp::Trunc, ty, v) } else { self.as_ty(v, ty) };
        }
        if let Some(Inst::Cast(CastOp::Bitcast | CastOp::PtrToInt | CastOp::IntToPtr, _, x)) = self.f.def_inst(v) {
            if self.f.ty(x) == ty {
                return x;
            }
        }
        if from.is_ptr() {
            let i = self.cast(CastOp::PtrToInt, Type::I64, v);
            return self.as_ty(i, ty);
        }
        if ty.is_ptr() {
            let i = self.as_ty(v, Type::I64);
            return self.cast(CastOp::IntToPtr, ty, i);
        }
        self.cast(CastOp::Bitcast, ty, v)
    }

    fn scalar_piece(&mut self, p: Piece, n: u8) -> Res<Value> {
        let ty = Type::int_of_bytes(n as u32);
        Ok(match p {
            Piece::Val(v) => self.as_ty(v, ty),
            Piece::Bool(b) => self.cast(CastOp::Zext, Type::I8, b),
            Piece::Const(c) => self.int(ty, c),
            Piece::Zero => self.int(ty, 0),
            Piece::Sign(v) => {
                let from = self.f.ty(v);
                let k = self.int(from, from.scalar_bits() as u64 - 1);
                let s = self.bin(BinOp::AShr, v, k);
                match from.bytes().cmp(&(n as u32)) {
                    std::cmp::Ordering::Equal => s,
                    std::cmp::Ordering::Less => self.cast(CastOp::Sext, ty, s),
                    std::cmp::Ordering::Greater => self.cast(CastOp::Trunc, ty, s),
                }
            }
            Piece::Slice(v, o) => {
                let from = self.f.ty(v);
                if from.is_vector() {
                    if o % n != 0 {
                        let mut parts = vec![];
                        for k in 0..n {
                            let b = self.scalar_piece(Piece::Slice(v, o + k), 1)?;
                            parts.push((Piece::Val(b), 1));
                        }
                        return self.scalar(&parts, n);
                    }
                    let w = self.as_ty(v, ty.vec(from.bytes() / n as u32));
                    return Ok(self.ins(Inst::Extract(w, o / n)));
                }
                let wide = Type::int_of_bytes(from.bytes());
                let mut x = self.as_ty(v, wide);
                if o > 0 {
                    let k = self.int(wide, 8 * o as u64);
                    x = self.bin(BinOp::LShr, x, k);
                }
                if wide == ty { x } else { self.cast(CastOp::Trunc, ty, x) }
            }
            Piece::Undef => {
                let what = self.describe("an undefined value is used");
                self.undefined(ty, what)
            }
            Piece::Frame(f) if n == 8 => {
                let p = self.slot_address(f)?;
                self.as_ty(p, ty)
            }
            Piece::Frame(_) => return unsupported(self.describe("part of a frame address")),
            Piece::Return => return bad(self.describe("the return address is used as a value")),
            Piece::Live(..) => unreachable!(),
        })
    }

    pub fn computes_with_garbage(&self) -> bool {
        self.sites.garbage.is_some()
    }
    fn filled(&self, parts: Parts, whole: bool) -> Parts {
        let Some(byte) = self.sites.garbage.filter(|_| whole || parts.iter().any(|p| p.0 != Piece::Undef)) else { return parts };
        let mut out = vec![];
        for (p, mut n) in parts {
            if p != Piece::Undef {
                out.push((p, n));
                continue;
            }
            while n > 0 {
                let k = n.min(8);
                out.push((cut(Piece::Const(u64::from_le_bytes([byte; 8])), 8, 0, k), k));
                n -= k;
            }
        }
        joined(out)
    }
    pub fn scalar(&mut self, parts: &[(Piece, u8)], n: u8) -> Res<Value> {
        let ty = Type::int_of_bytes(n as u32);
        let parts = self.settle(parts.to_vec());
        let parts = self.filled(parts, false);
        if let [(p, _)] = parts[..] {
            return self.scalar_piece(p, n);
        }
        if parts.iter().any(|p| p.0 == Piece::Undef) {
            let v = self.scalar_piece(Piece::Undef, n)?;
            self.partly.insert(v);
            return Ok(v);
        }
        if let [(Piece::Bool(b), 1), rest @ ..] = &parts[..] {
            if rest.iter().all(|p| p.0 == Piece::Zero) {
                return Ok(self.cast(CastOp::Zext, ty, *b));
            }
        }
        let mut all = None;
        let mut at = 0;
        for (p, len) in parts {
            if !matches!(p, Piece::Zero | Piece::Const(0)) {
                let mut from = at;
                let mut left = len;
                while left > 0 {
                    let k = 1u8 << left.ilog2();
                    let v = self.scalar_piece(cut(p, len, from - at, k), k)?;
                    let mut v = if k < n { self.cast(CastOp::Zext, ty, v) } else { v };
                    if from > 0 {
                        let by = self.int(ty, 8 * from as u64);
                        v = self.bin(BinOp::Shl, v, by);
                    }
                    all = Some(all.map_or(v, |a| self.ins(Inst::Bin(BinOp::Or, a, v))));
                    from += k;
                    left -= k;
                }
            }
            at += len;
        }
        Ok(all.unwrap_or_else(|| self.int(ty, 0)))
    }

    pub fn typed(&mut self, parts: &[(Piece, u8)], ty: Type) -> Res<Value> {
        let n = ty.bytes() as u8;
        let parts = self.settle(part(parts, 0, n));
        let parts = self.filled(parts, false);
        debug_assert_eq!(parts.iter().map(|p| p.1).sum::<u8>(), n);
        if ty == Type::B1 {
            if let [(Piece::Bool(v), _)] = parts[..] {
                return Ok(v);
            }
            let v = self.scalar(&parts, 1)?;
            let two = self.int(Type::I8, 2);
            let fits = self.cmp(Cc::Ult, v, two);
            self.ins2(Inst::Assume(fits));
            return Ok(self.cast(CastOp::Trunc, ty, v));
        }
        if let [(Piece::Val(v), _)] = parts[..] {
            return Ok(self.as_ty(v, ty));
        }
        if ty.is_ptr() {
            if let [(Piece::Frame(f), _)] = parts[..] {
                return self.slot_address(f);
            }
        }
        let known: Option<Vec<u8>> = parts
            .iter()
            .map(|(p, k)| match p {
                Piece::Const(c) => Some(c.to_le_bytes()[..*k as usize].to_vec()),
                Piece::Zero => Some(vec![0; *k as usize]),
                _ => None,
            })
            .collect::<Option<Vec<Vec<u8>>>>()
            .map(|v| v.concat());
        if let Some(bytes) = known {
            if ty.is_vector() {
                let c = self.f.consts.push(bytes.into());
                return Ok(self.ins(Inst::Vconst(ty, c)));
            }
            let w = bytes.iter().rev().fold(0, |w, b| w << 8 | *b as u64);
            if ty.is_float() {
                return Ok(self.ins(Inst::Fconst(ty, w)));
            }
            let v = self.int(Type::int_of_bytes(n as u32), w);
            return Ok(self.as_ty(v, ty));
        }
        if n <= 8 {
            let v = self.scalar(&parts, n)?;
            return Ok(self.as_ty(v, ty));
        }
        if parts.iter().any(|p| p.0 == Piece::Undef) {
            let what = self.describe("an undefined value is used");
            let v = self.undefined(ty, what);
            if parts.iter().any(|p| p.0 != Piece::Undef) {
                self.partly.insert(v);
            }
            return Ok(v);
        }
        let wide = Type::I64.vec(n as u32 / 8);
        if let [(Piece::Val(a), low @ (16 | 32)), (rest, high)] = parts[..]
            && low == high
        {
            let half = Type::I64.vec(low as u32 / 8);
            let a = self.as_ty(a, half);
            let b = self.typed(&[(rest, high)], half)?;
            let mask = self.f.consts.push((0..n / 8).collect::<Vec<u8>>().into());
            let v = self.ins(Inst::Shuffle(a, b, mask));
            return Ok(self.as_ty(v, ty));
        }
        let mut e = 8u8;
        let mut at = 0;
        for (_, k) in &parts {
            at += k;
            while at % e != 0 {
                e /= 2;
            }
        }
        let one = Type::int_of_bytes(e as u32);
        let lanes = one.vec(n as u32 / e as u32);
        let mut base = vec![];
        let mut set = vec![];
        for k in 0..n / e {
            match part(&parts, k * e, e)[..] {
                [(Piece::Const(c), _)] => base.extend_from_slice(&c.to_le_bytes()[..e as usize]),
                [(Piece::Zero, _)] => base.extend(vec![0; e as usize]),
                [(p, _)] => {
                    base.extend(vec![0; e as usize]);
                    set.push((k, p));
                }
                _ => unreachable!(),
            }
        }
        let c = self.f.consts.push(base.into());
        let mut v = self.ins(Inst::Vconst(lanes, c));
        for (k, p) in set {
            let x = self.scalar_piece(p, e)?;
            v = self.ins(Inst::Insert(v, x, k));
        }
        debug_assert_eq!(wide.bytes(), lanes.bytes());
        Ok(self.as_ty(v, ty))
    }

    pub fn word(&mut self, parts: &[(Piece, u8)]) -> Res<Value> {
        let parts = self.settle(parts.to_vec());
        match parts[..] {
            [(Piece::Val(v), 8)] if self.f.ty(v).is_ptr() || self.f.ty(v) == Type::I64 => Ok(v),
            [(Piece::Frame(f), 8)] => self.slot_address(f),
            _ => self.scalar(&parts, 8),
        }
    }

    pub fn in_slot(&self, f: Frame) -> bool {
        self.slot_near(f).is_some_and(|(s, at)| f.off < at + self.t.f.slots[s].size as i64)
    }
    pub fn slot_near(&self, f: Frame) -> Option<(Slot, i64)> {
        let find = |end: i64| {
            self.t.code.slots.iter().enumerate().find_map(|(s, at)| {
                let at = (*at)?.0 as i64;
                let d = self.t.f.slots.raw[s];
                (f.off >= at && f.off < at + d.size as i64 + end).then_some((Slot(s as u32), at))
            })
        };
        if f.aligned != self.aligned_at.is_some() {
            return None;
        }
        find(0).or_else(|| find(1))
    }
    fn slot_offset(&self, f: Frame) -> Res<(Slot, i64)> {
        let Some((s, at)) = self.slot_near(f) else { return unsupported(self.describe("the address of a frame cell that is not a slot")) };
        let sp = self.sp()?;
        if sp.aligned == f.aligned && at < sp.off {
            return bad(self.describe("a slot below the stack pointer"));
        }
        let end = at + self.t.f.slots[s].size as i64;
        if f.aligned && end > self.room || !f.aligned && end > 0 && at < 8 {
            return bad(self.describe("a slot above its frame"));
        }
        let log2 = self.t.f.slots[s].align_log2;
        let known = self.aligned_at.map_or(16, |a| a.1);
        if 1 << log2 > known {
            return unsupported(self.describe("an address in a slot that is aligned at run time"));
        }
        let bias = if f.aligned { 0 } else { 8 };
        if (at - bias) % (1 << log2) != 0 {
            return bad(format!("slot s{} is not aligned to {} bytes", s.0, 1 << log2));
        }
        Ok((s, f.off - at))
    }
    pub fn slot_address(&mut self, f: Frame) -> Res<Value> {
        let (s, o) = self.slot_offset(f)?;
        self.guessed |= self.leaving.iter().any(|(x, at)| *x != s && self.t.code.slots[x.0 as usize].is_some_and(|a| a.0 as i64 + at == f.off));
        Ok(self.ins(Inst::SlotAddr(s, o as i32)))
    }

    fn address_as_value(&mut self, f: Frame) -> Res<Piece> {
        let v = self.slot_address(f)?;
        Ok(Piece::Val(self.as_ty(v, Type::I64)))
    }
    fn part_of_an_address(&mut self, at: Frame, n: i64) -> Res<()> {
        let Some((start, f)) = self.s.address_around(at, n) else { return Ok(()) };
        if self.slot_near(f).is_some() {
            let v = self.address_as_value(f)?;
            self.s.put(start, &[(v, 8)]);
        }
        Ok(())
    }

    fn indexed_slot(&mut self, f: Frame, disp: i64) -> Res<Value> {
        if self.slot_near(f).is_some() {
            return self.slot_address(f);
        }
        let near = [32, 16, 8, 4, 2, 1].map(|k| f.plus(k)).into_iter().chain([f.plus(-disp)]);
        let Some(g) = near.into_iter().find(|g| self.slot_near(*g).is_some_and(|(_, at)| at == g.off)) else { return self.slot_address(f) };
        let p = self.slot_address(g)?;
        Ok(self.ins(Inst::Addr { base: p, index: Value::NONE, scale: 1, disp: (f.off - g.off) as i32 }))
    }

    pub fn sp(&self) -> Res<Frame> {
        match self.s.gprs[4][..] {
            [(Piece::Frame(f), 8)] => Ok(f),
            _ => bad(self.describe("the stack pointer is lost")),
        }
    }
    fn move_sp(&mut self, to: Frame) -> Res<()> {
        let from = self.sp()?;
        if from.aligned && !to.aligned {
            self.s.cells.retain(|(a, _), _| !*a);
            let (entry, _) = self.aligned_at.unwrap();
            if to.off > entry {
                self.s.forget(Frame { aligned: false, off: entry }, to.off - entry);
            }
        } else if to.off > from.off {
            self.s.forget(from, to.off - from.off);
        }
        if !to.aligned && to.off > 0 || to.aligned && to.off > self.room {
            return bad(self.describe("the stack pointer rises above the frame"));
        }
        let extra = self.aligned_at.filter(|_| to.aligned).map_or(0, |(entry, k)| -entry + k - 8);
        self.deepest = self.deepest.max(extra - to.off);
        self.s.gprs[4] = vec![(Piece::Frame(to), 8)];
        Ok(())
    }
    pub fn realign(&mut self, k: i64) -> Res<()> {
        let sp = self.sp()?;
        if sp.aligned || self.aligned_at.is_some_and(|a| a != (sp.off, k)) {
            return unsupported(self.describe("the stack is realigned twice"));
        }
        let base = match self.s.gprs[5][..] {
            [(Piece::Frame(f), 8)] => f.off,
            _ => return unsupported(self.describe("the stack is realigned without a frame pointer")),
        };
        self.room = base - sp.off;
        self.aligned_at = Some((sp.off, k));
        self.s.gprs[4] = vec![(Piece::Frame(Frame { aligned: true, off: 0 }), 8)];
        self.deepest = self.deepest.max(-sp.off + k - 8);
        Ok(())
    }

    pub fn probe_page(&mut self, d: &Decoded) -> Res<bool> {
        let (Arg::M(m), Arg::R(Reg::RSP)) = (d.arg(0), d.arg(1)) else { return Ok(false) };
        let sp = self.sp()?;
        if m.base != Some(Reg::RSP) || sp.aligned || self.reloc_at(m.at).is_some() || m.index.is_some() {
            return Ok(false);
        }
        self.touch(sp.off + m.disp as i64)?;
        Ok(true)
    }
    pub fn probe_pages(&mut self, d: &Decoded) -> Res<()> {
        let reserve = decode(&self.t.code.bytes, d.at).map_err(Stop::Bad)?;
        let Some(p) = probe_loop(&self.t.code.bytes, &reserve).filter(|_| reserve.len != d.len) else { return Ok(()) };
        let sp = self.sp()?;
        if sp.aligned {
            return unsupported(self.describe("a stack probe below a realigned frame"));
        }
        self.touch(sp.off + p.lowest)
    }
    fn touch(&mut self, at: i64) -> Res<()> {
        if at + 4 > 8 + self.incoming {
            return bad(self.describe("an access to the caller's frame"));
        }
        self.deepest = self.deepest.max(-at);
        self.s.flags = Flags::all(Flag::Unknown);
        Ok(())
    }

    fn check_cell(&self, f: Frame, n: i64, write: bool) -> Res<()> {
        match self.within_frame(f, n, write) {
            Err(Stop::Bad(_)) if self.strays => unsupported(self.describe("an access outside of its slot, which must never run")),
            r => r,
        }
    }
    fn within_frame(&self, f: Frame, n: i64, write: bool) -> Res<()> {
        let sp = self.sp()?;
        let low = match (sp.aligned, f.aligned) {
            (true, false) => self.aligned_at.unwrap().0,
            (false, true) => return bad(self.describe("an access to a frame that is gone")),
            _ => sp.off,
        };
        if f.off < low {
            return bad(self.describe("an access below the stack pointer"));
        }
        if f.aligned && f.off + n > self.room {
            return bad(self.describe("an access above the realigned frame"));
        }
        if !f.aligned && f.off < 8 && f.off + n > 0 && write {
            return bad(self.describe("the return address is overwritten"));
        }
        if !f.aligned && f.off + n > 8 + self.incoming {
            return bad(self.describe("an access to the caller's frame"));
        }
        Ok(())
    }

    pub fn frame_parts(&mut self, f: Frame, n: u8) -> Res<Parts> {
        self.check_cell(f, n as i64, false)?;
        self.part_of_an_address(f, n as i64)?;
        let parts = self.s.cell(f, n as i64);
        if !self.strays || !self.computes_with_garbage() {
            return Ok(parts);
        }
        let parts = self.settle(parts).into_iter().map(|(p, n)| (if p == Piece::Return { Piece::Undef } else { p }, n)).collect();
        Ok(self.filled(parts, true))
    }

    pub fn write_gpr(&mut self, r: Reg, parts: Parts) -> Res<()> {
        let n: u8 = parts.iter().map(|p| p.1).sum();
        if r == Reg::RSP {
            return match parts[..] {
                [(Piece::Frame(f), 8)] => self.move_sp(f),
                _ => bad(self.describe("the stack pointer gets an unknown value")),
            };
        }
        self.written.add(r);
        let old = &self.s.gprs[r.0 as usize];
        let mut parts = parts;
        match n {
            8 => {}
            4 => parts.push((Piece::Zero, 4)),
            _ => parts.extend(part(old, n, 8 - n)),
        }
        self.s.gprs[r.0 as usize] = joined(parts);
        Ok(())
    }
    pub fn write_vec(&mut self, r: Reg, mut parts: Parts) {
        let n: u8 = parts.iter().map(|p| p.1).sum();
        self.written.add(r);
        if n < 64 {
            parts.push((Piece::Zero, 64 - n));
        }
        self.s.vecs[r.enc() as usize] = joined(parts);
    }
    pub fn reg_parts(&self, r: Reg, n: u8) -> Parts {
        let whole = if r.is_vec() {
            &self.s.vecs[r.enc() as usize]
        } else if r.is_mask() {
            &self.s.masks[r.enc() as usize]
        } else {
            &self.s.gprs[r.0 as usize]
        };
        part(whole, 0, n)
    }

    pub fn reloc_target(&self, r: Reloc) -> Res<(Sym, i64)> {
        match r.target {
            RelocTarget::Sym(s) => Ok((s, r.addend)),
            _ => unsupported(self.describe("a relocation")),
        }
    }
    pub fn symbol(&mut self, s: Sym, add: i64) -> Res<Value> {
        match s {
            Sym::Global(g) if self.t.m.globals.get(g).is_some() && i32::try_from(add).is_ok() => Ok(self.ins(Inst::GlobalAddr(g, add as i32))),
            Sym::Func(f) if add == 0 => Ok(self.ins(Inst::FuncAddr(f))),
            _ => bad(self.describe("a symbol that does not exist")),
        }
    }
    pub fn reloc_at(&self, at: u32) -> Option<Reloc> {
        self.relocs.get(&at).copied()
    }

    pub fn is_pointer(&self, v: Value) -> bool {
        self.f.ty(v).is_ptr()
    }

    pub fn ea(&mut self, d: &Decoded, m: Address) -> Res<Ea> {
        if m.fs {
            return if (m.disp == 0 || m.disp == THREAD_SLOT) && m.base.is_none() && m.index.is_none() { Ok(Ea::Thread) } else { unsupported(self.describe("a segment")) };
        }
        let mut disp = m.disp as i64;
        let mut base: Option<Value> = None;
        if let Some(r) = self.reloc_at(m.at) {
            let add = match r.kind {
                RelocKind::Pc32 if m.rip => r.addend + d.end() as i64 - m.at as i64,
                RelocKind::Abs32 if !m.rip => r.addend,
                _ => return bad(self.describe("a relocation of the wrong kind")),
            };
            match r.target {
                RelocTarget::Rodata(o) if m.base.is_none() && m.index.is_none() => {
                    let Ok(at) = u32::try_from(o as i64 + add) else { return bad(self.describe("a constant outside the constants")) };
                    return Ok(Ea::Rodata(at));
                }
                RelocTarget::Sym(s) => {
                    base = Some(self.symbol(s, 0)?);
                    disp = add;
                }
                _ => return unsupported(self.describe("an indexed constant")),
            }
        } else if m.rip {
            return unsupported(self.describe("a code address"));
        }
        let mut index: Option<(Value, u32)> = None;
        if let Some(r) = m.base {
            let p = self.reg_parts(r, 8);
            if let [(Piece::Frame(f), 8)] = p[..] {
                let f = f.plus(disp);
                if m.index.is_none() && base.is_none() {
                    return Ok(Ea::Cell(f));
                }
                self.guessed |= self.t.code.slots.iter().flatten().count() > 1;
                base = Some(self.indexed_slot(f, disp)?);
                disp = 0;
            } else {
                let v = self.word(&p)?;
                match base {
                    None => base = Some(v),
                    Some(_) => index = Some((v, 1)),
                }
            }
        }
        if let Some((r, s)) = m.index {
            let p = self.reg_parts(r, 8);
            let v = self.word(&p)?;
            if let Some((other, 1)) = index {
                let b = base.unwrap();
                let other = self.as_ty(other, Type::I64);
                base = Some(self.ins(Inst::Addr { base: b, index: other, scale: 1, disp: 0 }));
            }
            index = Some((v, s as u32));
        }
        if let (Some(b), Some((i, 1))) = (base, index) {
            if self.is_pointer(i) && !self.is_pointer(b) {
                (base, index) = (Some(i), Some((b, 1)));
            }
        }
        let p = match (base, index) {
            (Some(b), None) => self.as_ty(b, Type::PTR),
            (None, None) => {
                let c = self.int(Type::I64, disp as u64);
                disp = 0;
                self.as_ty(c, Type::PTR)
            }
            (Some(b), Some((i, scale))) => {
                let b = self.as_ty(b, Type::PTR);
                let i = self.as_ty(i, Type::I64);
                self.ins(Inst::Addr { base: b, index: i, scale, disp: 0 })
            }
            (None, Some((i, scale))) => {
                let k = self.int(Type::I64, scale as u64);
                let i = self.as_ty(i, Type::I64);
                let x = self.bin(BinOp::Mul, i, k);
                self.as_ty(x, Type::PTR)
            }
        };
        let Ok(disp) = i32::try_from(disp) else { return unsupported(self.describe("a displacement of more than 32 bits")) };
        Ok(Ea::At(p, disp))
    }

    pub fn load_parts(&mut self, ea: Ea, n: u8, align: u8) -> Res<Parts> {
        let ty = match n {
            16 => Type::I64.vec(2),
            32 => Type::I64.vec(4),
            64 => Type::I64.vec(8),
            _ => Type::int_of_bytes(n as u32),
        };
        let (p, o) = match ea {
            Ea::Thread if n == 8 => return Ok(vec![(Piece::Val(self.ins(Inst::ThreadPtr)), 8)]),
            Ea::Thread => return unsupported(self.describe("part of the thread pointer")),
            Ea::Rodata(o) => {
                let code = self.t.code;
                if code.rodata_relocs.iter().any(|r| (r.offset as u64) < o as u64 + n as u64 && (o as u64) < r.offset as u64 + 8) {
                    return unsupported(self.describe("an address in the constants"));
                }
                let Some(b) = code.rodata.get(o as usize..o as usize + n as usize) else { return bad(self.describe("a constant outside the constants")) };
                if align > 1 && (o % align as u32 != 0 || code.rodata_align < align as u32) {
                    return bad(self.describe("a constant that is not aligned"));
                }
                return Ok(joined(b.chunks(8).map(|c| (Piece::Const(c.iter().rev().fold(0, |v, b| v << 8 | *b as u64)), c.len() as u8)).collect()));
            }
            Ea::Cell(f) => {
                if !self.in_slot(f) {
                    let bias = if f.aligned { 0 } else { 8 };
                    if align > 1 && (f.off - bias) % align as i64 != 0 {
                        return bad(self.describe("a frame cell that is not aligned"));
                    }
                    return self.frame_parts(f, n);
                }
                (self.slot_address(f)?, 0)
            }
            Ea::At(p, o) => (p, o),
        };
        let access = Access { at: self.at, write: false };
        self.accesses.push((access, n as u32));
        let v = match self.marks.get(&access) {
            None => {
                let compares = |op: &Inst| match op {
                    Inst::Load(ty, _, _, m) => m.reads_beyond_in_page() && ty.bytes() == n as u32,
                    Inst::MemEq(..) | Inst::MemCmp(..) => n == 32,
                    _ => false,
                };
                let beyond = align <= 1 && self.t.f.insts.iter().any(|i| compares(&i.op));
                let mem = if beyond { Mem::align(1).with(Mem::IN_PAGE) } else { Mem::align(align as u32).with(Mem::AHEAD) };
                self.ins(Inst::Load(ty, p, o, mem))
            }
            Some(Mark { ty, order: None }) => self.ins(Inst::Load(*ty, p, o, Mem::align(align as u32).with(Mem::VOLATILE))),
            Some(Mark { ty, order: Some(order) }) => {
                let p = self.moved(p, o);
                self.ins(Inst::AtomicLoad(*ty, p, *order))
            }
        };
        Ok(vec![(self.incoming(v).0, n)])
    }

    pub fn moved(&mut self, p: Value, disp: i32) -> Value {
        if disp == 0 { p } else { self.ins(Inst::Addr { base: p, index: Value::NONE, scale: 1, disp }) }
    }

    pub fn store_parts(&mut self, ea: Ea, parts: &[(Piece, u8)], align: u8) -> Res<()> {
        let n: u8 = parts.iter().map(|p| p.1).sum();
        let (p, o) = match ea {
            Ea::Thread | Ea::Rodata(_) => return bad(self.describe("a store to constant memory")),
            Ea::Cell(f) => {
                if !self.in_slot(f) {
                    let bias = if f.aligned { 0 } else { 8 };
                    if align > 1 && (f.off - bias) % align as i64 != 0 {
                        return bad(self.describe("a frame cell that is not aligned"));
                    }
                    self.check_cell(f, n as i64, true)?;
                    self.s.put(f, parts);
                    return Ok(());
                }
                (self.slot_address(f)?, 0)
            }
            Ea::At(p, o) => (p, o),
        };
        let parts = self.settle(parts.to_vec());
        let access = Access { at: self.at, write: true };
        self.accesses.push((access, n as u32));
        if let Some(m) = self.marks.get(&access).copied() {
            let v = self.typed(&parts, m.ty)?;
            match m.order {
                None => self.ins2(Inst::Store(v, p, o, Mem::align(align as u32).with(Mem::VOLATILE))),
                Some(order) => {
                    let p = self.moved(p, o);
                    self.ins2(Inst::AtomicStore(v, p, order))
                }
            };
            return Ok(());
        }
        let ty = match n {
            16 => Type::I64.vec(2),
            32 => Type::I64.vec(4),
            64 => Type::I64.vec(8),
            _ => Type::int_of_bytes(n as u32),
        };
        let v = match parts[..] {
            [(Piece::Val(v), _)] => v,
            [(Piece::Frame(f), _)] => self.slot_address(f)?,
            _ => self.typed(&parts, ty)?,
        };
        self.ins2(Inst::Store(v, p, o, Mem::align(align as u32)));
        Ok(())
    }

    pub fn flag(&mut self, k: usize) -> Res<Value> {
        if let (Some((a, b)), Z) = (self.s.flags.compared, k) {
            return Ok(self.cmp(Cc::Eq, a, b));
        }
        if let Some((a, b)) = self.s.flags.floats {
            if k == Z || k == C {
                let o = self.ins(Inst::Fcmp(if k == Z { Fcc::Eq } else { Fcc::Lt }, a, b));
                let u = self.ins(Inst::Fcmp(Fcc::Uno, a, b));
                return Ok(self.bin(BinOp::Or, o, u));
            }
        }
        Ok(match self.s.flags.each[k] {
            Flag::Undef => {
                let what = self.describe("an undefined flag is used");
                self.undefined(Type::B1, what)
            }
            Flag::Unknown => return unsupported(self.describe("a flag that is not modelled")),
            Flag::Const(c) => self.int(Type::B1, c as u64),
            Flag::Live(b) => {
                if self.narrow.contains_key(&(b, Loc::Flag(k as u8), 0)) {
                    let what = self.describe("an undefined flag is used");
                    return Ok(self.undefined(Type::B1, what));
                }
                self.param(b, Loc::Flag(k as u8), 0, 1)
            }
            Flag::Val(v) => v,
            Flag::Zero(v) => {
                let z = self.int(self.f.ty(v), 0);
                self.cmp(Cc::Eq, v, z)
            }
            Flag::Negative(v) => {
                let z = self.int(self.f.ty(v), 0);
                self.cmp(Cc::Slt, v, z)
            }
            Flag::Below(a, b) => self.cmp(Cc::Ult, a, b),
            Flag::SubOverflow(a, b) => self.ins2(Inst::Ovf(CkOp::SSub, a, b)).1,
            Flag::AddCarry(a, b) => self.ins2(Inst::Ovf(CkOp::UAdd, a, b)).1,
            Flag::AddOverflow(a, b) => self.ins2(Inst::Ovf(CkOp::SAdd, a, b)).1,
            Flag::MulOverflow(a, b) => self.ins2(Inst::Ovf(CkOp::SMul, a, b)).1,
            Flag::Float(c, a, b) => self.ins(Inst::Fcmp(c, a, b)),
        })
    }

    fn holds(&mut self, k: Cond) -> Res<Result<bool, Value>> {
        let known = |s: &Self, k: usize| if let (Flag::Const(c), None) = (s.s.flags.each[k], s.s.flags.floats) { Some(c) } else { None };
        let simple = [(Cond::O, O), (Cond::B, C), (Cond::E, Z), (Cond::S, S), (Cond::P, P)];
        for (c, flag) in simple {
            if let Some(v) = known(self, flag) {
                if k == c || k == c.negate() {
                    return Ok(Ok(v == (k == c)));
                }
            }
        }
        if let Some((a, b)) = self.s.flags.compared {
            let cc = match k {
                Cond::E => Cc::Eq,
                Cond::Ne => Cc::Ne,
                Cond::B => Cc::Ult,
                Cond::Ae => Cc::Uge,
                Cond::Be => Cc::Ule,
                Cond::A => Cc::Ugt,
                Cond::L => Cc::Slt,
                Cond::Ge => Cc::Sge,
                Cond::Le => Cc::Sle,
                Cond::G => Cc::Sgt,
                _ => {
                    let v = self.flag(if matches!(k, Cond::O | Cond::No) { O } else if matches!(k, Cond::S | Cond::Ns) { S } else { P })?;
                    return Ok(Err(if k as u8 & 1 == 0 { v } else { self.not(v) }));
                }
            };
            return Ok(Err(self.cmp(cc, a, b)));
        }
        if let Some((a, b)) = self.s.flags.floats {
            let direct = match k {
                Cond::A => Some(Fcc::Gt),
                Cond::Ae => Some(Fcc::Ge),
                Cond::P => Some(Fcc::Uno),
                Cond::Np => Some(Fcc::Ord),
                _ => None,
            };
            if let Some(c) = direct {
                return Ok(Err(self.ins(Inst::Fcmp(c, a, b))));
            }
        }
        let v = match Cond::ALL[k as usize & !1] {
            Cond::O => self.flag(O)?,
            Cond::B => self.flag(C)?,
            Cond::E => self.flag(Z)?,
            Cond::Be => {
                let (c, z) = (self.flag(C)?, self.flag(Z)?);
                self.bin(BinOp::Or, c, z)
            }
            Cond::S => self.flag(S)?,
            Cond::P => self.flag(P)?,
            Cond::L => {
                let (s, o) = (self.flag(S)?, self.flag(O)?);
                self.bin(BinOp::Xor, s, o)
            }
            _ => {
                let (s, o, z) = (self.flag(S)?, self.flag(O)?, self.flag(Z)?);
                let l = self.bin(BinOp::Xor, s, o);
                self.bin(BinOp::Or, l, z)
            }
        };
        Ok(Err(if k as u8 & 1 == 0 { v } else { self.not(v) }))
    }
    pub fn cond(&mut self, k: Cond) -> Res<Value> {
        Ok(match self.holds(k)? {
            Ok(c) => self.int(Type::B1, c as u64),
            Err(v) => v,
        })
    }
    pub fn not(&mut self, v: Value) -> Value {
        let one = self.int(Type::B1, 1);
        self.bin(BinOp::Xor, v, one)
    }

    fn enter(&mut self, n: u32) -> Res<()> {
        let node = &self.flow.nodes[n as usize];
        let b = n + 1;
        self.cur = Block(b);
        let preds: Vec<u32> = if n == 0 { [0].into_iter().chain(node.preds.iter().map(|p| p + 1)).collect() } else { node.preds.iter().map(|p| p + 1).collect() };
        if let (Kind::Own(..), Some(failed)) = (node.kind, node.after_call) {
            return self.after_call(preds[0], failed);
        }
        if let [p] = preds[..] {
            if let Some(s) = &self.outs[p as usize] {
                self.s = s.clone();
                return Ok(());
            }
        }
        let mut s = State::unknown(b);
        let piece = &self.flow.pieces[&node.at];
        if matches!(piece.end, End::Trap(_)) && piece.insts.len() == 1 {
            self.s = s;
            return Ok(());
        }
        for r in [4u8, 5] {
            let mut found: Option<Frame> = None;
            let mut mixed = false;
            for p in &preds {
                let Some(o) = &self.outs[*p as usize] else {
                    mixed |= r == 5 && self.aligned_at.is_none();
                    continue;
                };
                match o.gprs[r as usize][..] {
                    [(Piece::Frame(f), 8)] if found.is_none_or(|g| g == f) => found = Some(f),
                    _ => mixed = true,
                }
            }
            if r == 4 && (mixed || found.is_none()) {
                return bad(format!("the stack depth at {:#x} depends on the path", node.at));
            }
            if let Some(f) = found.filter(|_| !mixed) {
                s.gprs[r as usize] = vec![(Piece::Frame(f), 8)];
                self.frames.push((b, r, f));
            }
        }
        self.s = s;
        Ok(())
    }

    fn call_shape(&mut self, d: &Decoded) -> Res<(Callee, Sig)> {
        let c = match d.arg(0) {
            Arg::Code(_) => {
                let Some(r) = self.reloc_at(d.imm_at) else { return unsupported(self.describe("a call inside the function")) };
                let (s, add) = self.reloc_target(r)?;
                let Sym::Func(f) = s else { return bad(self.describe("a call of a global")) };
                if r.kind != RelocKind::Pc32 || add != -4 {
                    return bad(self.describe("a call into the middle of a function"));
                }
                self.called.insert(f);
                Callee::Func(f)
            }
            a => {
                let Some(s) = self.sites.signature(d.at) else { return unsupported(self.describe("an indirect call of unknown signature")) };
                if self.t.m.sigs[s].conv == Conv::System { self.asks_system = true } else { self.indirect = true }
                let p = match a {
                    Arg::R(r) => {
                        let p = self.reg_parts(r, 8);
                        self.word(&p)?
                    }
                    Arg::M(m) => {
                        let ea = self.ea(d, m)?;
                        let p = self.load_parts(ea, 8, 1)?;
                        self.word(&p)?
                    }
                    _ => unreachable!(),
                };
                Callee::Indirect(self.as_ty(p, Type::PTR), s)
            }
        };
        let sig = self.t.m.callee_sig(c).clone();
        Ok((c, sig))
    }
    fn call_args(&mut self, c: Callee, sig: &Sig, stack: Frame) -> Res<Vec<Value>> {
        let mut out = vec![];
        let m = self.t.m;
        let given: &[u8] = if let Callee::Func(f) = c { &m.decls[f].given } else { &[] };
        for (p, place) in sig.params.iter().zip(places(sig, given)) {
            let n = p.ty.bytes() as u8;
            let parts = match place {
                Place::Reg(r) => self.reg_parts(r, n),
                Place::Stack(o) => {
                    let at = stack.plus(o as i64);
                    if at.aligned || at.off >= 8 || stack.off <= 0 {
                        self.s.cell(at, n as i64)
                    } else {
                        return bad(self.describe("an argument lies outside the frame"));
                    }
                }
            };
            out.push(self.typed(&parts, p.ty)?);
        }
        Ok(out)
    }
    fn lost(&self, c: Callee) -> RegSet {
        match c {
            Callee::Func(f) => (self.t.clobbers)(f),
            Callee::Indirect(_, s) => abi::clobbers(self.t.m.sigs[s].conv),
        }
    }
    fn returned(&mut self, c: Callee, place: Place, ty: Type, v: Value) {
        let Place::Reg(r) = place else { unreachable!() };
        if self.sites.kept && !self.lost(c).has(r) {
            return;
        }
        let n = ty.bytes() as u8;
        let all = if r.is_vec() { 64 } else { 8 };
        let above = part(&self.reg_parts(r, all), n, all - n);
        self.define(place, ty, v, 0);
        let mut whole = part(&self.reg_parts(r, all), 0, n);
        whole.extend(above);
        if r.is_vec() { self.s.vecs[r.enc() as usize] = whole } else { self.s.gprs[r.0 as usize] = whole }
    }
    fn clobbered(&mut self, c: Callee, sig: &Sig, stack: Frame) -> Res<()> {
        for r in self.lost(c).iter() {
            self.written.add(r);
            if r.is_vec() {
                self.s.vecs[r.enc() as usize] = vec![(Piece::Undef, 64)];
            } else if r.is_mask() {
                self.s.masks[r.enc() as usize] = vec![(Piece::Undef, 8)];
            } else {
                self.s.gprs[r.0 as usize] = vec![(Piece::Undef, 8)];
            }
        }
        self.s.flags = Flags::all(Flag::Undef);
        let n = abi::room_for_args(sig.conv, &sig.params, self.t.before_avx) as i64;
        if n > 0 {
            self.s.forget(stack, n);
        }
        Ok(())
    }
    fn check_call(&mut self) -> Res<Frame> {
        let sp = self.sp()?;
        let bias = if sp.aligned { 0 } else { 8 };
        if (sp.off - bias) % 16 != 0 {
            return bad(self.describe("the stack is not aligned for a call"));
        }
        Ok(sp)
    }
    pub fn call(&mut self, d: &Decoded) -> Res<()> {
        if let (Arg::Code(to), None) = (d.arg(0), self.reloc_at(d.imm_at)) {
            return self.helper(to as u32);
        }
        let sp = self.check_call()?;
        let (c, sig) = self.call_shape(d)?;
        let args = self.call_args(c, &sig, sp)?;
        let l = self.f.vals.extend(args);
        let i = self.f.make_inst(Inst::Call(c, l), &sig.rets, Span::NONE);
        self.f.blocks[self.cur].insts.push(i);
        let results: Vec<Value> = self.f.insts[i].results().collect();
        self.clobbered(c, &sig, sp)?;
        for ((ty, v), place) in sig.rets.iter().zip(results).zip(abi::rets(sig.conv, &sig.rets).places) {
            self.returned(c, place, *ty, v);
        }
        Ok(())
    }
    fn helper(&mut self, to: u32) -> Res<()> {
        let rest = self.t.code.bytes.get(to as usize..).unwrap_or(&[]);
        let Some(k) = self.t.helpers.iter().position(|h| !h.is_empty() && rest.starts_with(h)) else { return unsupported(self.describe("a call inside the function")) };
        let sp = self.sp()?;
        self.deepest = self.deepest.max(8 - sp.off);
        let mut read = |r: Reg| -> Res<Value> {
            let p = self.reg_parts(r, 8);
            self.word(&p)
        };
        let (d, n) = (read(Reg::RDI)?, read(Reg::RCX)?);
        let s = if k == 1 { Value::NONE } else { read(Reg::RSI)? };
        let (d, n) = (self.as_ty(d, Type::PTR), self.as_ty(n, Type::I64));
        let s = if k == 1 { s } else { self.as_ty(s, Type::PTR) };
        let result = match k {
            0 => {
                self.ins2(Inst::MemMove(d, s, n, 0));
                None
            }
            1 => {
                let p = self.reg_parts(Reg::RAX, 1);
                let b = self.scalar(&p, 1)?;
                self.ins2(Inst::MemSet(d, b, n, 0));
                None
            }
            2 => Some(vec![(Piece::Bool(self.ins(Inst::MemEq(d, s, n))), 1), (Piece::Undef, 7)]),
            _ => Some(vec![(Piece::Val(self.ins(Inst::MemCmp(d, s, n))), 4), (Piece::Undef, 4)]),
        };
        for r in [Reg::RAX, Reg::RCX, Reg::RDX, Reg::RSI, Reg::RDI] {
            self.write_gpr(r, vec![(Piece::Undef, 8)])?;
        }
        for r in [14, 15] {
            self.write_vec(Reg::v(r), vec![(Piece::Undef, 32)]);
        }
        self.s.flags = Flags::all(Flag::Undef);
        result.map_or(Ok(()), |p| self.write_gpr(Reg::RAX, p))
    }
    fn after_call(&mut self, p: u32, failed: bool) -> Res<()> {
        self.s = self.outs[p as usize].clone().unwrap();
        let Exit::Invoke(c, ..) = self.exits[p as usize].clone() else { unreachable!() };
        let sig = self.t.m.callee_sig(c).clone();
        let sp = self.sp()?;
        self.clobbered(c, &sig, sp)?;
        let tys = if failed { sig.errs.clone().unwrap() } else { sig.rets.clone() };
        for (ty, place) in tys.iter().zip(abi::rets(sig.conv, &tys).places) {
            let v = self.f.add_param(self.cur, *ty);
            self.leads[self.cur.0 as usize].push(v);
            self.returned(c, place, *ty, v);
        }
        self.s.flags = Flags::all(Flag::Undef).with_carry(Flag::Const(failed));
        Ok(())
    }

    fn leave(&mut self) -> Res<()> {
        let restored = if self.f.attrs.own_stack { matches!(self.s.gprs[4][..], [(Piece::Return, 8)]) } else { self.sp()? == Frame { aligned: false, off: 0 } };
        if !restored {
            return bad(self.describe("the stack pointer is not restored"));
        }
        for r in abi::also_saved(self.f.sig.conv).iter() {
            let ty = if r.is_vec() { LOWER_HALF } else { Type::I64 };
            let p = self.reg_parts(r, ty.bytes() as u8);
            if let [(Piece::Frame(_), _)] = p[..] {
                return bad(format!("{r:?} is not restored at {:#x}", self.at));
            }
            let v = self.typed(&p, ty)?;
            self.restored.push((v, r, self.at));
        }
        for r in CALLEE_SAVED.minus(abi::clobbers(self.f.sig.conv)).iter() {
            let p = self.reg_parts(r, 8);
            if let [(Piece::Frame(_), _)] = p[..] {
                return bad(format!("{r:?} is not restored at {:#x}", self.at));
            }
            let v = match self.arrived[r.0 as usize] {
                Type::I64 => self.word(&p)?,
                ty => {
                    let p = self.reg_parts(r, ty.bytes() as u8);
                    self.typed(&p, if ty == Type::B1 { Type::I8 } else { ty })?
                }
            };
            self.restored.push((v, r, self.at));
        }
        Ok(())
    }

    fn stub(&mut self) -> u32 {
        let b = self.f.add_block();
        self.outs.push(None);
        self.leads.push(vec![]);
        self.exits.push(Exit::None);
        b.0
    }
    fn results(&mut self, tys: &[Type]) -> Res<Vec<Value>> {
        let mut out = vec![];
        for (ty, place) in tys.iter().zip(abi::rets(self.f.sig.conv, tys).places) {
            let Place::Reg(r) = place else { unreachable!() };
            let p = self.reg_parts(r, ty.bytes() as u8);
            out.push(self.typed(&p, *ty)?);
        }
        Ok(out)
    }

    fn node(&mut self, n: u32) -> Res<()> {
        self.enter(n)?;
        let node = &self.flow.nodes[n as usize];
        let piece = &self.flow.pieces[&node.at];
        let b = self.cur.0 as usize;
        let (last, body) = piece.insts.split_last().unwrap();
        let mut k = 0;
        while let Some(d) = body.get(k) {
            self.at = d.at;
            if self.f.attrs.own_stack && (d.at as usize) < TAKES_STACK.len() {
                k += 1;
                continue;
            }
            if let Some((a, b, n)) = exchanged(&body[k..]) {
                let (x, y) = (self.reg_parts(a, n), self.reg_parts(b, n));
                self.write_vec(a, y);
                self.write_vec(b, x);
                k += 3;
            } else {
                self.step(d)?;
                k += 1;
            }
        }
        self.at = last.at;
        let to = |k: usize| node.succs[k] + 1;
        let exit = match &piece.end {
            End::Jump(_) => Exit::Goto(to(0)),
            End::Cond(..) if node.succs.len() == 1 => Exit::Goto(to(0)),
            End::Cond(c, ..) => Exit::Br(self.cond(*c)?, to(0), to(1)),
            End::Table(_) => {
                let Arg::M(m) = last.arg(0) else { unreachable!() };
                let p = self.reg_parts(m.index.unwrap().0, 8);
                let v = self.word(&p)?;
                let v = self.as_ty(v, Type::I64);
                let other = self.stub();
                self.exits[other as usize] = Exit::Unreachable;
                Exit::Switch(v, node.succs.iter().map(|s| s + 1).collect(), other)
            }
            End::Trap(c) => c.map_or(Exit::Unreachable, Exit::Trap),
            End::Call(_) => {
                let sp = self.check_call()?;
                let (c, sig) = self.call_shape(last)?;
                let args = self.call_args(c, &sig, sp)?;
                Exit::Invoke(c, args, to(0), to(1))
            }
            End::Tail => {
                let (c, sig) = self.call_shape(last)?;
                self.leave()?;
                let own = abi::room_for_args(self.f.sig.conv, &self.f.sig.params, self.t.before_avx);
                if abi::args(sig.conv, &sig.params).stack > own {
                    return bad(self.describe("a tail call needs more argument space than the caller got"));
                }
                let args = self.call_args(c, &sig, Frame { aligned: false, off: 8 })?;
                for r in self.lost(c).iter() {
                    self.written.add(r);
                }
                Exit::Tail(c, args)
            }
            End::Ret => {
                self.leave()?;
                let sig = self.f.sig.clone();
                match sig.errs {
                    None => Exit::Ret(self.results(&sig.rets)?),
                    Some(errs) => match self.holds(Cond::B)? {
                        Ok(true) => Exit::Fail(self.results(&errs)?),
                        Ok(false) => Exit::Ret(self.results(&sig.rets)?),
                        Err(v) => {
                            let from = self.cur;
                            let (bad, good) = (self.stub(), self.stub());
                            self.cur = Block(bad);
                            self.exits[bad as usize] = Exit::Fail(self.results(&errs)?);
                            self.cur = Block(good);
                            self.exits[good as usize] = Exit::Ret(self.results(&sig.rets)?);
                            self.cur = from;
                            Exit::Br(v, bad, good)
                        }
                    },
                }
            }
        };
        self.exits[b] = exit;
        self.outs[b] = Some(self.s.clone());
        Ok(())
    }

    fn preds(&self, b: u32) -> Vec<u32> {
        let n = &self.flow.nodes[b as usize - 1];
        let mut p: Vec<u32> = n.preds.iter().map(|p| p + 1).collect();
        if b == 1 {
            p.push(0);
        }
        p.sort();
        p.dedup();
        p
    }

    fn fill(&mut self) -> Res<()> {
        for (b, r, f) in self.frames.clone() {
            for p in self.preds(b) {
                let o = self.outs[p as usize].as_ref().unwrap();
                if o.gprs[r as usize][..] != [(Piece::Frame(f), 8)] {
                    return bad(format!("{:?} at {:#x} depends on the path", Reg(r), self.flow.nodes[b as usize - 1].at));
                }
            }
        }
        let mut k = 0;
        while k < self.phis.len() {
            let (b, loc, off, n) = self.phis[k].key;
            let mut list = vec![];
            for p in self.preds(b) {
                self.s = self.outs[p as usize].clone().unwrap();
                self.cur = Block(p);
                self.at = self.flow.nodes[b as usize - 1].at;
                let v = if let Loc::Flag(i) = loc {
                    let undefined = match self.s.flags.each[i as usize] {
                        Flag::Undef => self.s.flags.compared.is_none(),
                        Flag::Live(q) => self.narrow.contains_key(&(q, loc, 0)),
                        _ => false,
                    };
                    if undefined {
                        self.narrower.insert((b, loc, 0), 0);
                    }
                    self.flag(i as usize)?
                } else {
                    if let (Loc::Gpr(r), true) = (loc, n < 8)
                        && let [(Piece::Frame(f), 8)] = self.s.gprs[r as usize][..]
                        && self.slot_near(f).is_some()
                    {
                        self.s.gprs[r as usize] = vec![(self.address_as_value(f)?, 8)];
                    }
                    if let Loc::Frame(f) = loc {
                        self.part_of_an_address(f, n as i64)?;
                    }
                    let parts = match loc {
                        Loc::Gpr(r) => part(&self.s.gprs[r as usize], off, n),
                        Loc::Vec(r) => part(&self.s.vecs[r as usize], off, n),
                        Loc::Mask(r) => part(&self.s.masks[r as usize], off, n),
                        Loc::Frame(f) => self.s.cell(f, n as i64),
                        Loc::Flag(_) => unreachable!(),
                    };
                    let parts = self.settle(parts);
                    let mut good = 0;
                    for (p, len) in &parts {
                        if *p == Piece::Undef {
                            break;
                        }
                        good += len;
                    }
                    if good < n {
                        let good = if good == 0 { 0 } else { 1 << good.ilog2() };
                        let e = self.narrower.entry((b, loc, off)).or_insert(good);
                        *e = good.min(*e);
                    }
                    if let (Loc::Frame(Frame { aligned: false, off: 0 }), [(Piece::Return, 8)]) = (loc, &parts[..]) {
                        return unsupported("the return address is merged");
                    }
                    let param = self.phis[k].param;
                    match parts[..] {
                        [(Piece::Val(v), _)] if !self.f.ty(v).is_int() || self.f.ty(v).is_vector() => self.wish(param, self.f.ty(v)),
                        [(Piece::Bool(_), 1)] => self.wish(param, Type::B1),
                        [(Piece::Zero | Piece::Const(0 | 1), 1)] => {}
                        [(_, 1)] => {
                            let key = self.phis[k].key;
                            if self.types.get(&key) == Some(&Type::B1) || self.wishes.get(&key) == Some(&Type::B1) {
                                self.wishes.insert(key, Type::I8);
                            }
                        }
                        _ => {}
                    }
                    let ty = self.f.ty(param);
                    self.typed(&parts, ty)?
                };
                list.push((p, v));
            }
            self.args.push(list);
            k += 1;
            if self.phis.len() > 60_000 {
                return unsupported("too many values live across blocks");
            }
        }
        Ok(())
    }
}

struct Kept {
    params: FxHashSet<Value>,
    insts: FxHashSet<InstId>,
}

impl Lifter<'_> {
    fn finish(mut self) -> Res<Function> {
        let same = self.merge_phis();
        let find = |v: Value| find(&same, v);
        let incoming: FxHashMap<Value, usize> = self.phis.iter().enumerate().map(|(k, p)| (p.param, k)).collect();
        for (v, r, at) in &self.restored {
            if !self.always(find(*v), self.bare(self.saved[r.0 as usize]), &incoming) {
                let what = format!("{r:?} is not restored at {at:#x}");
                return if self.strays { unsupported(what) } else { bad(what) };
            }
        }
        self.check_slots()?;
        self.check_facts()?;
        let edges: FxHashMap<Value, Vec<Value>> = self.phis.iter().zip(&self.args).map(|(p, a)| (p.param, a.iter().map(|x| find(x.1)).collect())).collect();
        for i in 0..self.f.insts.len() {
            self.f.map_operands(InstId(i as u32), find);
        }
        for e in &mut self.exits {
            match e {
                Exit::Br(v, ..) | Exit::Switch(v, ..) => *v = find(*v),
                Exit::Ret(l) | Exit::Fail(l) => l.iter_mut().for_each(|v| *v = find(*v)),
                Exit::Invoke(c, l, ..) | Exit::Tail(c, l) => {
                    if let Callee::Indirect(v, _) = c {
                        *v = find(*v);
                    }
                    l.iter_mut().for_each(|v| *v = find(*v));
                }
                _ => {}
            }
        }
        let kept = self.live(&edges);
        let used = |v: &Value| match self.f.values[*v].def {
            Def::Inst(i, _) => kept.insts.contains(&i),
            Def::Param(..) => false,
        };
        if let Some((v, why)) = self.undefined.iter().filter(|(v, _)| used(v)).min_by_key(|(v, _)| (self.partly.contains(v), v.0)) {
            return Err(match (self.mixed, self.partly.contains(v) || self.strays || self.is_a_lane_of_the_caller(*v, &kept, &edges)) {
                (true, _) => Stop::Unsupported(format!("{why}, or one whose bits are only partly defined")),
                (false, true) => Stop::PartlyDefined(why.clone()),
                (false, false) => Stop::Bad(why.clone()),
            });
        }
        self.assemble(&kept, find)
    }

    fn bare(&self, v: Value) -> Value {
        match self.f.def_inst(v) {
            Some(Inst::Cast(CastOp::PtrToInt | CastOp::IntToPtr | CastOp::Bitcast, _, x)) => self.bare(x),
            Some(Inst::Cast(CastOp::Zext, Type::I8, x) | Inst::Cast(CastOp::Trunc, Type::B1, x)) if matches!((self.f.ty(x), self.f.ty(v)), (Type::B1, Type::I8) | (Type::I8, Type::B1)) => self.bare(x),
            _ => v,
        }
    }

    fn always(&self, v: Value, origin: Value, incoming: &FxHashMap<Value, usize>) -> bool {
        let mut seen: FxHashSet<Value> = FxHashSet::default();
        let mut work = vec![v];
        while let Some(v) = work.pop() {
            let v = self.bare(v);
            if v == origin || !seen.insert(v) {
                continue;
            }
            match incoming.get(&v) {
                Some(k) => work.extend(self.args[*k].iter().map(|a| a.1)),
                None => return false,
            }
        }
        true
    }

    fn merge_phis(&self) -> FxHashMap<Value, Value> {
        let mut same: FxHashMap<Value, Value> = FxHashMap::default();
        loop {
            let before = same.len();
            for (p, a) in self.phis.iter().zip(&self.args) {
                if same.contains_key(&p.param) {
                    continue;
                }
                let mut only = None;
                let mut one = true;
                for (_, v) in a {
                    let v = find(&same, *v);
                    if v != p.param && only != Some(v) {
                        one &= only.is_none();
                        only = Some(v);
                    }
                }
                if let (true, Some(v)) = (one, only) {
                    if self.f.ty(v) == self.f.ty(p.param) {
                        same.insert(p.param, v);
                    }
                }
            }
            if same.len() == before {
                return same;
            }
        }
    }

    fn check_facts(&self) -> Res<()> {
        let c = self.t.code;
        if self.deepest + 8 > c.frame_size as i64 {
            return bad(format!("the frame uses {} bytes, more than the {} it reports", self.deepest + 8, c.frame_size));
        }
        let hidden = self.written.inter(abi::clobbers(self.f.sig.conv)).minus(RegSet::from_bits(c.clobbers));
        if let Some(r) = hidden.iter().next() {
            return bad(format!("{r:?} is changed but not listed as clobbered"));
        }
        if let Some(f) = self.called.iter().find(|f| !c.callees.contains(f)) {
            return bad(format!("the callee @{} is not listed", self.t.m.decls[*f].name));
        }
        if self.indirect && !c.has_indirect_calls {
            return bad("the indirect calls are not reported");
        }
        if self.asks_system && !c.asks_system {
            return bad("the calls of the system's functions are not reported");
        }
        Ok(())
    }

    fn live(&self, edges: &FxHashMap<Value, Vec<Value>>) -> Kept {
        let f = &self.f;
        let mut kept = Kept { params: FxHashSet::default(), insts: FxHashSet::default() };
        let mut work = vec![];
        for b in f.blocks.iter() {
            for i in &b.insts {
                let op = &f.insts[*i].op;
                if !op.is_pure() && !matches!(op, Inst::Nop) {
                    kept.insts.insert(*i);
                    f.operands(op, |v| work.push(v));
                }
            }
        }
        for e in &self.exits {
            match e {
                Exit::Br(v, ..) | Exit::Switch(v, ..) => work.push(*v),
                Exit::Ret(l) | Exit::Fail(l) => work.extend(l),
                Exit::Invoke(c, l, ..) | Exit::Tail(c, l) => {
                    work.extend(l);
                    if let Callee::Indirect(v, _) = c {
                        work.push(*v);
                    }
                }
                _ => {}
            }
        }
        while let Some(v) = work.pop() {
            match f.values[v].def {
                Def::Inst(i, _) => {
                    if kept.insts.insert(i) {
                        f.operands(&f.insts[i].op, |v| work.push(v));
                    }
                }
                Def::Param(..) => {
                    if let Some(a) = edges.get(&v) {
                        if kept.params.insert(v) {
                            work.extend(a);
                        }
                    }
                }
            }
        }
        kept
    }

    fn assemble(mut self, kept: &Kept, find: impl Fn(Value) -> Value) -> Res<Function> {
        let n = self.f.blocks.len();
        let mut params: Vec<Vec<usize>> = vec![vec![]; n];
        for (k, p) in self.phis.iter().enumerate() {
            if kept.params.contains(&p.param) {
                params[p.key.0 as usize].push(k);
            }
        }
        for b in 0..n {
            let id = Block(b as u32);
            self.f.blocks[id].insts.retain(|i| kept.insts.contains(i));
            if b == 0 {
                continue;
            }
            let list: Vec<Value> = self.leads[b].iter().copied().chain(params[b].iter().map(|k| self.phis[*k].param)).collect();
            for (k, v) in list.iter().enumerate() {
                self.f.values[*v].def = Def::Param(id, k as u32);
            }
            self.f.blocks[id].params = list;
        }
        for b in 0..n {
            let from = b as u32;
            let args = |to: u32| -> Vec<Value> {
                params[to as usize]
                    .iter()
                    .map(|k| {
                        let (_, v) = self.args[*k].iter().find(|(p, _)| *p == from).unwrap();
                        find(*v)
                    })
                    .collect()
            };
            let f = &mut self.f;
            let target = |f: &mut Function, to: u32| {
                let args = f.vals.extend(args(to));
                dream_ir::Target { block: Block(to), args }
            };
            let term = match &self.exits[b] {
                Exit::None | Exit::Unreachable => Term::Unreachable,
                Exit::Goto(t) => Term::Jump(target(f, *t)),
                Exit::Br(v, t, e) => Term::Br { cond: *v, then: target(f, *t), els: target(f, *e), hint: Hint::None },
                Exit::Switch(v, l, d) => {
                    let cases: Vec<(i64, dream_ir::Target)> = l.iter().enumerate().map(|(k, t)| (k as i64, target(f, *t))).collect();
                    let default = target(f, *d);
                    Term::Switch { val: *v, cases: f.cases.extend(cases), default }
                }
                Exit::Ret(l) => Term::Ret(f.vals.extend(l.iter().copied())),
                Exit::Fail(l) => Term::Fail(f.vals.extend(l.iter().copied())),
                Exit::Invoke(c, l, ok, err) => {
                    let args = f.vals.extend(l.iter().copied());
                    Term::Invoke { callee: *c, args, ok: target(f, *ok), err: target(f, *err) }
                }
                Exit::Tail(c, l) => Term::TailCall(*c, f.vals.extend(l.iter().copied())),
                Exit::Trap(c) => Term::Trap(*c),
            };
            f.blocks[Block(from)].term = term;
        }
        Ok(self.f)
    }
}

fn find(same: &FxHashMap<Value, Value>, mut v: Value) -> Value {
    while let Some(w) = same.get(&v) {
        v = *w;
    }
    v
}
