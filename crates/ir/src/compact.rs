use crate::describe::{AsTheyAre, Names};
use crate::*;
use dream_base::compact::{Compact, Reader, Writer};
use dream_base::{IndexVec, Pool, Span};
use dream_base::{compact_cases, compact_fields, compact_kinds, compact_numbers};

pub fn pack(f: &Function) -> Box<[u8]> {
    let packed = pack_as(f, &f.sig, &f.attrs, &mut AsTheyAre).expect("every name stays as it is");
    debug_assert!(unpack(&packed) == *f, "a packed function is the same when it is unpacked");
    packed
}

const SAME_PLACE: u8 = 1 << 6;
const UNUSUAL: u8 = 1 << 7;
const COLD: u8 = 1 << 7;

fn usual_results(op: &Inst) -> u32 {
    use Inst::*;
    !matches!(op, Check(..) | Assume(..) | Valid(..) | Store(..) | MaskStore(..) | MemCopy(..) | MemMove(..) | MemSet(..) | AtomicStore(..) | Fence(..) | Prefetch(..) | Pause | SwitchStack { .. } | Nop) as u32
}

struct Places<'a, N> {
    last: Span,
    names: &'a mut N,
}
impl<N: Names> Places<'_, N> {
    fn put(&mut self, w: &mut Writer, head: usize, span: Span) -> Option<()> {
        let span = self.names.span(span)?;
        if span == self.last { w.mark(head, SAME_PLACE) } else { w.span(&mut self.last, span) }
        Some(())
    }
}
fn take_place(r: &mut Reader, last: &mut Span, marks: u8) -> Span {
    if marks & SAME_PLACE == 0 { r.span(last) } else { *last }
}

pub fn pack_as(f: &Function, sig: &Sig, attrs: &FuncAttrs, names: &mut impl Names) -> Option<Box<[u8]>> {
    let is_numbered = are_numbered(f).is_some();
    let mut w = Writer { out: Vec::with_capacity(64 + f.insts.len() * 8), ..Writer::default() };
    sig.put(&mut w);
    attrs.put(&mut w);
    is_numbered.put(&mut w);
    let mut places = Places { last: Span::NONE, names };
    w.len(f.blocks.len());
    if is_numbered {
        for (id, b) in f.blocks.iter_enumerated() {
            w.len(b.params.len());
            w.len(b.insts.len());
            w.value += b.params.len() as u32;
            for i in &b.insts {
                put_inst(&f.insts[*i], f.spans[*i], true, &mut w, &mut places)?;
            }
            b.put_end(id, &mut w, &mut places)?;
        }
    } else {
        let mut next = 0u32;
        for (id, b) in f.blocks.iter_enumerated() {
            w.len(b.params.len());
            for p in &b.params {
                p.put(&mut w);
                w.value = p.0.wrapping_add(1);
            }
            w.len(b.insts.len());
            for i in &b.insts {
                w.signed(i.0.wrapping_sub(next) as i32);
                next = i.0.wrapping_add(1);
            }
            b.put_end(id, &mut w, &mut places)?;
        }
        w.len(f.insts.len());
        w.value = 0;
        for (node, at) in f.insts.iter().zip(f.spans.iter()) {
            put_inst(node, *at, false, &mut w, &mut places)?;
        }
        w.len(f.values.len());
        let expected = definitions(f, f.values.len());
        let others = || f.values.iter().zip(&expected).enumerate().filter(|(_, (v, e))| v.def != **e);
        w.len(others().count());
        others().for_each(|(i, (v, _))| {
            w.len(i);
            v.def.put(&mut w);
        });
    }
    put_types(f, &mut w);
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
    Some(w.done().into_boxed_slice())
}

fn put_inst(node: &InstNode, at: Span, is_numbered: bool, w: &mut Writer, places: &mut Places<impl Names>) -> Option<()> {
    let InstNode { mut op, first, count } = *node;
    places.names.inst(&mut op)?;
    let head = w.out.len();
    op.put(w);
    let has_first = count != 0 || first != Value::NONE;
    if count != usual_results(&op) || has_first != (count != 0) {
        w.mark(head, UNUSUAL);
        w.large((count as u64) << 1 | has_first as u64);
    }
    if !is_numbered && has_first {
        first.put(w);
        w.value = first.0;
    }
    w.value = w.value.wrapping_add(count);
    places.put(w, head, at)
}
fn take_inst(r: &mut Reader, is_numbered: bool, last: &mut Span) -> (InstNode, Span) {
    let marks = r.marks();
    let op = Inst::take(r);
    let (count, has_first) = if marks & UNUSUAL == 0 {
        let usual = usual_results(&op);
        (usual, usual != 0)
    } else {
        let head = r.large();
        ((head >> 1) as u32, head & 1 != 0)
    };
    let first = match (has_first, is_numbered) {
        (false, _) => Value::NONE,
        (true, true) => Value(r.value),
        (true, false) => {
            let first = Value::take(r);
            r.value = first.0;
            first
        }
    };
    r.value = r.value.wrapping_add(count);
    (InstNode { op, first, count }, take_place(r, last, marks))
}

fn definitions(f: &Function, values: usize) -> Vec<Def> {
    let mut all = vec![Def::Param(Block(0), 0); values];
    let mut define = |v: u32, def: Def| all.get_mut(v as usize).into_iter().for_each(|d| *d = def);
    for (id, node) in f.insts.iter_enumerated() {
        (0..node.count).for_each(|k| define(node.first.0.wrapping_add(k), Def::Inst(id, k)));
    }
    for (b, block) in f.blocks.iter_enumerated() {
        block.params.iter().zip(0..).for_each(|(p, k)| define(p.0, Def::Param(b, k)));
    }
    all
}

struct Guess {
    of_params: Type,
    of_calls: Type,
}
impl Guess {
    fn new() -> Guess {
        Guess { of_params: Type::I64, of_calls: Type::I64 }
    }
    #[inline]
    fn of(&mut self, insts: &IndexVec<InstId, InstNode>, def: Def, before: &[ValueData]) -> Type {
        use Inst::*;
        let like = |v: Value| before.get(v.0 as usize).map_or(Type::I64, |v| v.ty);
        let Def::Inst(id, k) = def else { return self.of_params };
        match insts.get(id).map_or(Nop, |node| node.op) {
            Iconst(t, _) | Fconst(t, _) | Vconst(t, _) | Cast(_, t, _) | Load(t, ..) | MaskLoad(t, ..) | Splat(t, _) | AtomicLoad(t, ..) => t,
            GlobalAddr(..) | FuncAddr(_) | SlotAddr(..) | ThreadPtr => Type::PTR,
            Cmp(..) | Fcmp(..) | MemEq(..) => Type::B1,
            Ovf(..) if k != 0 => Type::B1,
            Bin(_, a, _) | Un(_, a) | Ck(_, a, _) | Ovf(_, a, _) | Select(_, a, _) | Fma(a, ..) | MulWide(_, a, _) | Carry(_, a, ..) | Insert(a, ..) | Shuffle(a, ..) | ShuffleBytes(a, _) | Digest(_, a, _) | Sha(_, a, ..) | AtomicRmw(_, _, a, _) | CmpXchg(_, a, ..) | BlackBox(a) | Addr { base: a, .. } => like(a),
            _ => self.of_calls,
        }
    }
    #[inline]
    fn was(&mut self, def: Def, ty: Type) {
        *if let Def::Param(..) = def { &mut self.of_params } else { &mut self.of_calls } = ty;
    }
}
fn put_types(f: &Function, w: &mut Writer) {
    let mut guess = Guess::new();
    let mut others: Vec<(u32, Type)> = vec![];
    for (i, v) in f.values.raw.iter().enumerate() {
        if guess.of(&f.insts, v.def, &f.values.raw[..i]) != v.ty {
            guess.was(v.def, v.ty);
            others.push((i as u32, v.ty));
        }
    }
    w.len(others.len());
    let mut next = 0;
    for (i, ty) in others {
        w.small(i - next);
        w.out.push(ty.0);
        next = i + 1;
    }
}
fn take_types(r: &mut Reader, insts: &IndexVec<InstId, InstNode>, defs: Vec<Def>) -> Vec<ValueData> {
    let mut left = r.len();
    let mut other = |r: &mut Reader, next: u32| {
        left = left.checked_sub(1)?;
        Some(next + r.small())
    };
    let mut guess = Guess::new();
    let mut next = other(r, 0);
    let mut all: Vec<ValueData> = Vec::with_capacity(defs.len());
    for (i, def) in (0..).zip(defs) {
        let mut ty = guess.of(insts, def, &all);
        if next == Some(i) {
            ty = Type(r.byte());
            guess.was(def, ty);
            next = other(r, i + 1);
        }
        all.push(ValueData { ty, def });
    }
    all
}

pub fn unpack(from: &[u8]) -> Function {
    let r = &mut Reader::new(from);
    let mut f = Function { sig: Sig::take(r), attrs: FuncAttrs::take(r), ..Function::default() };
    let is_numbered = bool::take(r);
    let mut last = Span::NONE;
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
                let (node, at) = take_inst(r, true, &mut last);
                let id = f.insts.push(node);
                f.spans.push(at);
                defs.extend((0..node.count).map(|k| Def::Inst(id, k)));
                block.insts.push(id);
            }
            block.take_end(b, r, &mut last);
            f.blocks.push(block);
        }
    } else {
        let mut next = 0u32;
        for b in 0..count as u32 {
            let params = r.len();
            let one = |_| {
                let p = Value::take(r);
                r.value = p.0.wrapping_add(1);
                p
            };
            let params = (0..params).map(one).collect();
            let insts = r.len();
            let one = |_| {
                let i = next.wrapping_add(r.signed() as u32);
                next = i.wrapping_add(1);
                InstId(i)
            };
            let insts = (0..insts).map(one).collect();
            let mut block = BlockData { params, insts, ..BlockData::default() };
            block.take_end(b, r, &mut last);
            f.blocks.push(block);
        }
        let insts = r.len();
        r.value = 0;
        for _ in 0..insts {
            let (node, at) = take_inst(r, false, &mut last);
            f.insts.push(node);
            f.spans.push(at);
        }
        defs = definitions(&f, r.len());
        for _ in 0..r.len() {
            let i = r.len();
            defs[i] = Def::take(r);
        }
    }
    f.values.raw = take_types(r, &f.insts, defs);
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

pub(crate) fn are_numbered(f: &Function) -> Option<()> {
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

impl BlockData {
    fn put_end(&self, id: Block, w: &mut Writer, places: &mut Places<impl Names>) -> Option<()> {
        w.block = id.0;
        let mut term = self.term;
        places.names.term(&mut term)?;
        let head = w.out.len();
        term.put(w);
        if self.cold {
            w.mark(head, COLD);
        }
        places.put(w, head, self.term_span)
    }
    fn take_end(&mut self, id: u32, r: &mut Reader, last: &mut Span) {
        r.block = id;
        let marks = r.marks();
        self.term = Term::take(r);
        self.cold = marks & COLD != 0;
        self.term_span = take_place(r, last, marks);
    }
}

impl Compact for Value {
    #[inline]
    fn put(&self, w: &mut Writer) {
        w.signed(w.value.wrapping_sub(self.0) as i32);
    }
    #[inline]
    fn take(r: &mut Reader) -> Value {
        Value(r.value.wrapping_sub(r.signed() as u32))
    }
}
impl Compact for Block {
    #[inline]
    fn put(&self, w: &mut Writer) {
        w.signed(self.0.wrapping_sub(w.block) as i32);
    }
    #[inline]
    fn take(r: &mut Reader) -> Block {
        Block(r.block.wrapping_add(r.signed() as u32))
    }
}
compact_numbers! {
    Type: |x| x.0 as u64, |n| Type(n as u8);
    ConstId: |x| x.0 as u64, |n| ConstId(n as u32);
    GlobalId: |x| x.0 as u64, |n| GlobalId(n as u32);
    FuncId: |x| x.0 as u64, |n| FuncId(n as u32);
    SigId: |x| x.0 as u64, |n| SigId(n as u32);
    Slot: |x| x.0 as u64, |n| Slot(n as u32);
    InstId: |x| x.0 as u64, |n| InstId(n as u32);
    AliasId: |x| x.0.wrapping_add(1) as u64, |n| AliasId((n as u32).wrapping_sub(1));
}

compact_kinds! { Conv BinOp UnOp CastOp Cc Fcc CkOp RedOp DigestOp ShaOp RmwOp Order TrapCode Hint BlockOp PrivilegedOp }

compact_fields! {
    Mem { align_log2, flags, alias }
    Target { block, args }
    Param { ty, flags, align_log2, deref, floats }
    SlotData { size, align_log2, lent }
    AliasClass { domain, class, depth, parent, owned, mapped }
    FuncAttrs { inline, insists, pure_, cold, task_entry, own_stack, newer, scalar, small, export, narrow, near, is_told_apart, grows, align_log2, block, laws }
    Laws { hold, defined_alike, identity, name, undoes }
}
impl Compact for Sig {
    fn put(&self, w: &mut Writer) {
        let Sig { params, rets, errs, conv } = self;
        params.put(w);
        rets.put(w);
        errs.put(w);
        conv.put(w);
    }
    fn take(r: &mut Reader) -> Sig {
        Sig { params: Compact::take(r), rets: Compact::take(r), errs: Compact::take(r), conv: Compact::take(r) }
    }
}

compact_cases! {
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
