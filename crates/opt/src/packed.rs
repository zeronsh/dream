use dream_base::{IndexVec, List, Pool, Span};
use dream_ir::*;

pub fn pack(f: &Function) -> Box<[u8]> {
    let is_numbered = are_numbered(f).is_some();
    let mut w = Writer { out: Vec::with_capacity(64 + f.insts.len() * 10 + f.values.len()), value: 0, list: 0 };
    f.sig.put(&mut w);
    f.attrs.put(&mut w);
    is_numbered.put(&mut w);
    let mut span = Span::NONE;
    w.len(f.blocks.len());
    if is_numbered {
        for b in f.blocks.iter() {
            w.len(b.params.len());
            w.len(b.insts.len());
            w.value += b.params.len() as u32;
            for i in &b.insts {
                let node = &f.insts[*i];
                node.op.put(&mut w);
                w.small(node.count);
                w.value += node.count;
                w.span(&mut span, f.spans[*i]);
            }
            b.ends(&mut w, &mut span);
        }
    } else {
        for b in f.blocks.iter() {
            b.params.put(&mut w);
            b.insts.put(&mut w);
            b.ends(&mut w, &mut span);
        }
        w.len(f.insts.len());
        for (node, at) in f.insts.iter().zip(f.spans.iter()) {
            node.op.put(&mut w);
            node.first.put(&mut w);
            w.small(node.count);
            w.span(&mut span, *at);
        }
        w.len(f.values.len());
        f.values.iter().for_each(|v| v.def.put(&mut w));
    }
    w.out.extend(f.values.iter().map(|v| v.ty.0));
    w.len(f.vals.raw.len());
    w.value = 0;
    for v in &f.vals.raw {
        v.put(&mut w);
        w.value = v.0;
    }
    f.cases.raw.put(&mut w);
    f.consts.raw.put(&mut w);
    f.slots.raw.put(&mut w);
    f.alias.raw.put(&mut w);
    debug_assert!(unpack(&w.out) == *f, "a packed function is the same when it is unpacked");
    Box::from(&w.out[..])
}

pub fn unpack(from: &[u8]) -> Function {
    let r = &mut Reader { from, at: 0, value: 0, list: 0 };
    let mut f = Function { sig: Sig::take(r), attrs: FuncAttrs::take(r), ..Function::default() };
    let is_numbered = bool::take(r);
    let mut span = Span::NONE;
    let count = r.len();
    f.blocks = IndexVec::with_capacity(count);
    let mut defs = vec![];
    if is_numbered {
        for b in 0..count as u32 {
            let (params, insts) = (r.len() as u32, r.len());
            let mut block = BlockData { params: (r.value..r.value + params).map(Value).collect(), insts: Vec::with_capacity(insts), ..BlockData::default() };
            r.value += params;
            defs.extend((0..params).map(|k| Def::Param(Block(b), k)));
            for _ in 0..insts {
                let op = Inst::take(r);
                let count = r.small();
                let first = if count == 0 { Value::NONE } else { Value(r.value) };
                r.value += count;
                let id = f.insts.push(InstNode { op, first, count });
                f.spans.push(r.span(&mut span));
                defs.extend((0..count).map(|k| Def::Inst(id, k)));
                block.insts.push(id);
            }
            block.take_ends(r, &mut span);
            f.blocks.push(block);
        }
    } else {
        for _ in 0..count {
            let mut block = BlockData { params: Vec::take(r), insts: Vec::take(r), ..BlockData::default() };
            block.take_ends(r, &mut span);
            f.blocks.push(block);
        }
        for _ in 0..r.len() {
            let (op, first, count) = (Inst::take(r), Value::take(r), r.small());
            f.insts.push(InstNode { op, first, count });
            f.spans.push(r.span(&mut span));
        }
        defs = (0..r.len()).map(|_| Def::take(r)).collect();
    }
    f.values.raw = defs.iter().map(|def| ValueData { ty: Type(r.byte()), def: *def }).collect();
    let vals = r.len();
    f.vals = Pool { raw: Vec::with_capacity(vals) };
    r.value = 0;
    for _ in 0..vals {
        let v = Value::take(r);
        r.value = v.0;
        f.vals.raw.push(v);
    }
    f.cases.raw = Vec::take(r);
    f.consts.raw = Vec::take(r);
    f.slots.raw = Vec::take(r);
    f.alias.raw = Vec::take(r);
    f
}

fn are_numbered(f: &Function) -> Option<()> {
    let (mut value, mut inst) = (0, 0);
    for (b, block) in f.blocks.iter_enumerated() {
        for (k, p) in block.params.iter().enumerate() {
            if p.0 != value || f.values.get(*p)?.def != Def::Param(b, k as u32) {
                return None;
            }
            value += 1;
        }
        for i in &block.insts {
            let node = f.insts.get(*i)?;
            if i.0 != inst || node.first != (if node.count == 0 { Value::NONE } else { Value(value) }) {
                return None;
            }
            for k in 0..node.count {
                if f.values.get(Value(value))?.def != Def::Inst(*i, k) {
                    return None;
                }
                value += 1;
            }
            inst += 1;
        }
    }
    (inst as usize == f.insts.len() && value as usize == f.values.len()).then_some(())
}

struct Writer {
    out: Vec<u8>,
    value: u32,
    list: u32,
}
impl Writer {
    #[inline]
    fn small(&mut self, mut n: u32) {
        while n >= 0x80 {
            self.out.push(n as u8 | 0x80);
            n >>= 7;
        }
        self.out.push(n as u8);
    }
    fn large(&mut self, mut n: u64) {
        while n >= 0x80 {
            self.out.push(n as u8 | 0x80);
            n >>= 7;
        }
        self.out.push(n as u8);
    }
    fn len(&mut self, n: usize) {
        self.large(n as u64);
    }
    #[inline]
    fn signed(&mut self, n: i32) {
        self.small((n << 1 ^ n >> 31) as u32);
    }
    fn span(&mut self, last: &mut Span, s: Span) {
        self.signed(s.lo.wrapping_sub(last.lo) as i32);
        self.signed(s.hi.wrapping_sub(s.lo) as i32);
        *last = s;
    }
}

struct Reader<'a> {
    from: &'a [u8],
    at: usize,
    value: u32,
    list: u32,
}
impl Reader<'_> {
    #[inline]
    fn byte(&mut self) -> u8 {
        self.at += 1;
        self.from[self.at - 1]
    }
    #[inline]
    fn small(&mut self) -> u32 {
        self.large() as u32
    }
    #[inline]
    fn large(&mut self) -> u64 {
        let (mut n, mut shift) = (0, 0);
        loop {
            let b = self.byte();
            n |= (b as u64 & 0x7f) << shift;
            if b < 0x80 {
                return n;
            }
            shift += 7;
        }
    }
    fn len(&mut self) -> usize {
        self.large() as usize
    }
    #[inline]
    fn signed(&mut self) -> i32 {
        let n = self.small();
        (n >> 1) as i32 ^ -((n & 1) as i32)
    }
    fn span(&mut self, last: &mut Span) -> Span {
        let lo = last.lo.wrapping_add(self.signed() as u32);
        *last = Span { lo, hi: lo.wrapping_add(self.signed() as u32) };
        *last
    }
}

trait Packed: Sized {
    fn put(&self, w: &mut Writer);
    fn take(r: &mut Reader) -> Self;
}

trait Ends {
    fn ends(&self, w: &mut Writer, span: &mut Span);
    fn take_ends(&mut self, r: &mut Reader, span: &mut Span);
}
impl Ends for BlockData {
    fn ends(&self, w: &mut Writer, span: &mut Span) {
        self.term.put(w);
        w.span(span, self.term_span);
        self.cold.put(w);
    }
    fn take_ends(&mut self, r: &mut Reader, span: &mut Span) {
        self.term = Term::take(r);
        self.term_span = r.span(span);
        self.cold = bool::take(r);
    }
}

impl Packed for Value {
    #[inline]
    fn put(&self, w: &mut Writer) {
        w.signed(w.value.wrapping_sub(self.0) as i32);
    }
    #[inline]
    fn take(r: &mut Reader) -> Value {
        Value(r.value.wrapping_sub(r.signed() as u32))
    }
}
impl<T> Packed for List<T> {
    fn put(&self, w: &mut Writer) {
        w.small(self.len);
        w.signed(self.start.wrapping_sub(w.list) as i32);
        w.list = self.start.wrapping_add(self.len);
    }
    fn take(r: &mut Reader) -> List<T> {
        let len = r.small();
        let start = r.list.wrapping_add(r.signed() as u32);
        r.list = start.wrapping_add(len);
        List::new(start, len)
    }
}
impl<T: Packed> Packed for Vec<T> {
    fn put(&self, w: &mut Writer) {
        w.len(self.len());
        self.iter().for_each(|x| x.put(w));
    }
    fn take(r: &mut Reader) -> Vec<T> {
        (0..r.len()).map(|_| T::take(r)).collect()
    }
}
impl Packed for Box<[u8]> {
    fn put(&self, w: &mut Writer) {
        w.len(self.len());
        w.out.extend_from_slice(self);
    }
    fn take(r: &mut Reader) -> Box<[u8]> {
        let n = r.len();
        r.at += n;
        r.from[r.at - n..r.at].into()
    }
}
impl<T: Packed> Packed for Option<T> {
    fn put(&self, w: &mut Writer) {
        self.is_some().put(w);
        self.iter().for_each(|x| x.put(w));
    }
    fn take(r: &mut Reader) -> Option<T> {
        bool::take(r).then(|| T::take(r))
    }
}
impl<A: Packed, B: Packed> Packed for (A, B) {
    fn put(&self, w: &mut Writer) {
        self.0.put(w);
        self.1.put(w);
    }
    fn take(r: &mut Reader) -> (A, B) {
        (A::take(r), B::take(r))
    }
}
impl Packed for &'static [i64] {
    fn put(&self, w: &mut Writer) {
        w.len(self.len());
        self.iter().for_each(|x| x.put(w));
    }
    fn take(r: &mut Reader) -> &'static [i64] {
        match Vec::take(r) {
            all if all.is_empty() => &[],
            all => all.leak(),
        }
    }
}

macro_rules! numbers {
    ($($t:ty: |$n:ident| $to:expr, |$m:ident| $back:expr;)*) => {
        $(impl Packed for $t {
            #[inline]
            fn put(&self, w: &mut Writer) {
                let $n = *self;
                w.large($to);
            }
            #[inline]
            fn take(r: &mut Reader) -> $t {
                let $m = r.large();
                $back
            }
        })*
    };
}
numbers! {
    bool: |x| x as u64, |n| n != 0;
    u8: |x| x as u64, |n| n as u8;
    u32: |x| x as u64, |n| n as u32;
    u64: |x| x, |n| n;
    i32: |x| (x << 1 ^ x >> 31) as u32 as u64, |n| (n as u32 >> 1) as i32 ^ -((n & 1) as i32);
    i64: |x| (x << 1 ^ x >> 63) as u64, |n| (n >> 1) as i64 ^ -((n & 1) as i64);
    Type: |x| x.0 as u64, |n| Type(n as u8);
    ConstId: |x| x.0 as u64, |n| ConstId(n as u32);
    GlobalId: |x| x.0 as u64, |n| GlobalId(n as u32);
    FuncId: |x| x.0 as u64, |n| FuncId(n as u32);
    SigId: |x| x.0 as u64, |n| SigId(n as u32);
    Slot: |x| x.0 as u64, |n| Slot(n as u32);
    Block: |x| x.0 as u64, |n| Block(n as u32);
    InstId: |x| x.0 as u64, |n| InstId(n as u32);
    AliasId: |x| x.0.wrapping_add(1) as u64, |n| AliasId((n as u32).wrapping_sub(1));
}

macro_rules! kinds {
    ($($t:ident)*) => {
        $(impl Packed for $t {
            #[inline]
            fn put(&self, w: &mut Writer) {
                w.out.push(*self as u8);
            }
            #[inline]
            fn take(r: &mut Reader) -> $t {
                $t::ALL[r.byte() as usize]
            }
        })*
    };
}
kinds! { Conv BinOp UnOp CastOp Cc Fcc CkOp RedOp DigestOp ShaOp RmwOp Order TrapCode Hint BlockOp PrivilegedOp }

macro_rules! fields {
    ($($t:ident { $($f:ident),* })*) => {
        $(impl Packed for $t {
            fn put(&self, w: &mut Writer) {
                let $t { $($f),* } = *self;
                $($f.put(w);)*
            }
            fn take(r: &mut Reader) -> $t {
                $(let $f = Packed::take(r);)*
                $t { $($f),* }
            }
        })*
    };
}
fields! {
    Mem { align_log2, flags, alias }
    Target { block, args }
    Param { ty, flags, align_log2, deref }
    SlotData { size, align_log2 }
    AliasClass { domain, class, depth, parent, owned }
    FuncAttrs { inline, pure_, cold, task_entry, own_stack, newer, scalar, export, narrow, grows, block, laws }
    Laws { hold, defined_alike, identity, name, undoes }
}
impl Packed for Sig {
    fn put(&self, w: &mut Writer) {
        let Sig { params, rets, errs, conv } = self;
        params.put(w);
        rets.put(w);
        errs.put(w);
        conv.put(w);
    }
    fn take(r: &mut Reader) -> Sig {
        Sig { params: Packed::take(r), rets: Packed::take(r), errs: Packed::take(r), conv: Packed::take(r) }
    }
}

macro_rules! cases {
    ($($t:ident { $($n:literal $v:ident $(($($a:ident)*))? $({$($f:ident)*})?)* })*) => {
        $(impl Packed for $t {
            fn put(&self, w: &mut Writer) {
                match *self {
                    $($t::$v $(($($a),*))? $({$($f),*})? => {
                        w.out.push($n);
                        $($($a.put(w);)*)?
                        $($($f.put(w);)*)?
                    })*
                }
            }
            fn take(r: &mut Reader) -> $t {
                match r.byte() {
                    $($n => {
                        $($(let $a = Packed::take(r);)*)?
                        $($(let $f = Packed::take(r);)*)?
                        $t::$v $(($($a),*))? $({$($f),*})?
                    })*
                    n => unreachable!("{} is no {}", n, stringify!($t)),
                }
            }
        })*
    };
}
cases! {
    Inline { 0 Auto 1 Always 2 Never }
    Def { 0 Inst(i k) 1 Param(b k) }
    Callee { 0 Func(f) 1 Indirect(v s) }
    Term {
        0 None 1 Jump(t) 2 Br { cond then els hint } 3 Switch { val cases default } 4 Ret(l) 5 Fail(l)
        6 Invoke { callee args ok err } 7 TailCall(c l) 8 Trap(c) 9 Unreachable
    }
    Inst {
        0 Iconst(t n) 1 Fconst(t n) 2 Vconst(t c) 3 GlobalAddr(g o) 4 FuncAddr(f) 5 SlotAddr(s o) 6 ThreadPtr
        7 Bin(o a b) 8 Un(o a) 9 Cast(o t a) 10 Cmp(c a b) 11 Fcmp(c a b) 12 Select(c a b) 13 Fma(a b c)
        14 Ck(o a b) 15 Ovf(o a b) 16 MulWide(s a b) 17 Check(c t) 18 Assume(c) 19 Valid(p n k)
        20 Addr { base index scale disp } 21 Load(t p o m) 22 Store(p v o m) 23 MaskLoad(t k p o m) 24 MaskStore(k p v o m)
        25 MemCopy(a b n k) 26 MemMove(a b n k) 27 MemSet(a b n k) 28 MemEq(a b n) 29 MemCmp(a b n)
        30 Call(c l) 31 Splat(t a) 32 Extract(a k) 33 Insert(a b k) 34 Shuffle(a b c) 35 ShuffleBytes(a b)
        36 Reduce(o a) 37 Digest(o a b) 38 Sha(o a b c)
        39 AtomicLoad(t p o) 40 AtomicStore(p v o) 41 AtomicRmw(o p v k) 42 CmpXchg(p a b o) 43 Fence(o)
        44 Syscall(l) 45 Prefetch(p) 46 CycleCount 47 BlackBox(a) 48 SwitchStack { save to arg block } 49 Nop 50 Pause 51 Carry(s a b c) 52 Privileged(o n a b)
    }
}
