use crate::body::*;
use crate::intrinsic::Intrinsic;
use crate::own::OwnBody;
use crate::program::{Bound, Capture, DefId, TraitRef};
use crate::ty::{FnKind, Mode, Origin, Ty, Tys};
use dream_base::compact::{Compact, Listed, Reader, Writer};
use dream_base::image::Zone;
use dream_base::hash::FxHasher;
use dream_base::{Opened, Span, compact_cases, compact_fields, compact_numbers};
use std::hash::{Hash, Hasher};

#[derive(Clone, Default)]
pub struct Bodies {
    starts: Vec<u32>,
    bytes: Vec<u8>,
    content: usize,
}

fn hash_of(content: &impl Hash) -> usize {
    let mut hasher = FxHasher::default();
    content.hash(&mut hasher);
    hasher.finish() as usize
}

static OPENED: Opened<Body> = Opened::new();

impl Bodies {
    pub fn pack(bodies: &[Option<OwnBody>]) -> Bodies {
        let mut w = Writer::default();
        let mut starts = Vec::with_capacity(bodies.len() + 1);
        starts.push(0);
        for b in bodies {
            if let Some(b) = b {
                pack_code(b, &mut w);
                put_facts(&b.facts, &mut w);
            }
            starts.push(u32::try_from(w.out.len()).expect("the bodies of std take less than 4 GiB"));
        }
        let bytes = w.done();
        let content = hash_of(&(&starts, &bytes));
        Bodies { starts, bytes, content }
    }
    pub fn len(&self) -> usize {
        self.starts.len().saturating_sub(1)
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    #[inline]
    pub fn has(&self, d: DefId) -> bool {
        let d = d.0 as usize;
        d < self.len() && self.starts[d] != self.starts[d + 1]
    }
    pub fn get(&self, d: DefId) -> Option<&'static Body> {
        if !self.has(d) {
            return None;
        }
        let i = d.0 as usize;
        Some(OPENED.get(self.content, self.len(), i, || {
            let r = &mut Reader::new(&self.bytes[self.starts[i] as usize..]);
            let code = unpack_code(r);
            Body { facts: take_facts(r), ..code }
        }))
    }
}

macro_rules! each_part {
    ($do:ident) => {
        $do! { locals pats exprs stmts expr_lists pat_lists args arms field_inits field_pats interp params requires ensures raw_requires raw_ensures result_local value closures asks sinks needs_at copies stops_a_test }
    };
}

pub(crate) fn pack_code(b: &Body, w: &mut Writer) {
    (w.value, w.list, w.place) = (0, 0, Span::NONE);
    macro_rules! put_all {
        ($($part:ident)*) => {{
            let Body { $($part,)* facts: _ } = b;
            $($part.put(w);)*
        }};
    }
    each_part!(put_all);
}

pub(crate) fn unpack_code(r: &mut Reader) -> Body {
    macro_rules! take_all {
        ($($part:ident)*) => {{
            $(let $part = Compact::take(r);)*
            Body { $($part,)* facts: vec![] }
        }};
    }
    each_part!(take_all)
}

fn put_facts(facts: &[u8], w: &mut Writer) {
    w.len(facts.len());
    for same in facts.chunk_by(|a, b| a == b) {
        w.out.push(same[0]);
        w.len(same.len());
    }
}
fn take_facts(r: &mut Reader) -> Vec<u8> {
    let mut facts = Vec::with_capacity(r.len());
    while facts.len() < facts.capacity() {
        let fact = r.byte();
        facts.resize(facts.len() + r.len(), fact);
    }
    facts
}

impl Compact for ExprId {
    #[inline]
    fn put(&self, w: &mut Writer) {
        if self.is_none() {
            return w.small(0);
        }
        let back = w.value.wrapping_sub(self.0) as i32 as i64;
        w.large((back << 1 ^ back >> 63) as u64 + 1);
    }
    #[inline]
    fn take(r: &mut Reader) -> ExprId {
        match r.large() {
            0 => ExprId::NONE,
            n => ExprId(r.value.wrapping_sub(((n - 1 >> 1) as i64 ^ -((n - 1 & 1) as i64)) as u32)),
        }
    }
}
impl Listed for Ty {
    fn put_list(list: &[Ty], w: &mut Writer) {
        w.len(list.len());
        if !list.is_empty() {
            w.large((list.as_ptr() as u64).wrapping_sub(Zone::Library.start() as u64) / align_of::<Ty>() as u64);
        }
    }
    fn take_list(r: &mut Reader) -> Tys {
        match r.len() {
            0 => &[],
            n => unsafe { std::slice::from_raw_parts((Zone::Library.start() as *const Ty).wrapping_add(r.large() as usize), n) },
        }
    }
}

compact_numbers! {
    Ty: |x| x.0 as u64, |n| Ty(n as u32);
    DefId: |x| x.0.wrapping_add(1) as u64, |n| DefId((n as u32).wrapping_sub(1));
    PatId: |x| x.0.wrapping_add(1) as u64, |n| PatId((n as u32).wrapping_sub(1));
    LocalId: |x| x.0.wrapping_add(1) as u64, |n| LocalId((n as u32).wrapping_sub(1));
    LoopId: |x| x.0.wrapping_add(1) as u64, |n| LoopId((n as u32).wrapping_sub(1));
    ClosureId: |x| x.0 as u64, |n| ClosureId(n as u32);
    LocalIdOpt: |x| x.0.0.wrapping_add(1) as u64, |n| LocalIdOpt(LocalId((n as u32).wrapping_sub(1)));
    Intrinsic: |x| x as u64, |n| Intrinsic::ALL[n as usize];
}
impl Compact for ExprIdOpt {
    fn put(&self, w: &mut Writer) {
        self.0.put(w);
    }
    fn take(r: &mut Reader) -> ExprIdOpt {
        ExprIdOpt(Compact::take(r))
    }
}
compact_fields! {
    Expr { kind, ty, span }
    Pat { kind, ty, span }
    Stmt { kind, span }
    Arg { mode, value }
    Arm { pat, guard, body }
    FieldInit { field, mode, value }
    ClosureParam { mode, local, pat }
    Capture { ghost, local, mode, ty }
    Origin { into, from }
    Ask { bound, at, cut }
    Bound { ty, trait_ }
    TraitRef { def, args }
    SinkAt { into, at, lends }
    CopyAt { local, from, at, has_name, uses_at, uses }
}
impl Compact for Local {
    fn put(&self, w: &mut Writer) {
        let Local { name, ty, mutable, kind, span } = self;
        name.put(w);
        ty.put(w);
        mutable.put(w);
        kind.put(w);
        span.put(w);
    }
    fn take(r: &mut Reader) -> Local {
        Local { name: Compact::take(r), ty: Compact::take(r), mutable: Compact::take(r), kind: Compact::take(r), span: Compact::take(r) }
    }
}
impl Compact for Closure {
    fn put(&self, w: &mut Writer) {
        let Closure { kind, moves, params, captures, copies, body, ret, needs, given, fails, from } = self;
        kind.put(w);
        moves.put(w);
        params.put(w);
        captures.put(w);
        copies.put(w);
        body.put(w);
        ret.put(w);
        needs.put(w);
        given.put(w);
        fails.put(w);
        from.put(w);
    }
    fn take(r: &mut Reader) -> Closure {
        Closure { kind: Compact::take(r), moves: Compact::take(r), params: Compact::take(r), captures: Compact::take(r), copies: Compact::take(r), body: Compact::take(r), ret: Compact::take(r), needs: Compact::take(r), given: Compact::take(r), fails: Compact::take(r), from: Compact::take(r) }
    }
}

compact_cases! {
    Mode { 0 Read 1 Mut 2 Move }
    FnKind { 0 Many 1 Once 2 Owned 3 Address 4 Single }
    LocalKind { 0 Param(m) 1 Var 2 Borrow 3 MutBorrow 4 Result 5 Quant }
    Overflow { 0 Trap 1 Wrap 2 Saturate }
    BinOp { 0 Add 1 Sub 2 Mul 3 Div 4 Rem 5 Shl 6 Shr 7 And 8 Or 9 Xor 10 Eq 11 Ne 12 Lt 13 Le 14 Gt 15 Ge }
    LogicOp { 0 And 1 Or 2 Implies }
    UnOp { 0 Neg 1 Not 2 BitNot }
    Coercion { 0 ArrayToSlice 1 VecToSlice 2 StringToStr 3 ToView 4 StrToString 5 SliceToVec 6 NeverToAny 7 Subset 8 Closure 9 Reveal 10 ToGhost 11 FromGhost 12 Behind 13 Boxed 14 ToMut 15 Through }
    Callee { 0 Fn { def args } 1 Trait { method self_ty args } 2 Service { service method args } 3 Value(e) }
    ErrorMap { 0 Same 1 Widen 2 From { def args } }
    IterSource { 0 Range 1 Slice 2 Array 3 Generator 4 Next { method args } }
    InterpPart { 0 Lit(s) 1 Expr { value spec method } }
    StmtKind {
        0 Let { pat init els mode } 1 Expr(e) 2 Ghost(e) 3 Provide { service handler value } 4 Defer(e) 5 Assert { cond by } 6 Assume(e) 7 Expect(e)
    }
    PatKind {
        0 Error 1 Wild 2 Bind { local sub } 3 Lit(e) 4 Range { lo hi inclusive } 5 Variant { variant fields } 6 Struct { fields } 7 Tuple(l)
        8 ErrorCase { ty pat } 9 Seq { before rest has_rest after } 10 IterSeq { items next } 11 Or(l)
    }
    ExprKind {
        0 Error 1 Int(n) 2 Float(n) 3 Bool(b) 4 Char(c) 5 Str(s) 6 Bytes(s) 7 Local(l) 8 Const(d a) 9 ConstParam(t) 10 FnItem(d a) 11 Interp { parts scratch }
        12 Unary(o v e) 13 Binary(o v a b) 14 Logic(o a b) 15 Cast(e) 16 Coerce(c e) 17 Is(e mode p) 18 Field(e i) 19 Len(e) 20 Index(a b) 21 Slice { base lo hi inclusive }
        22 Adt { variant fields base } 23 Tuple(l) 24 Array(l) 25 Repeat(e t) 26 VecLit(l) 27 VecRepeat(a b) 28 Range { lo hi inclusive }
        29 Call { callee args fails jumps } 30 Intrinsic { op targs args } 31 Block { stmts tail } 32 If { cond then els } 33 Match { scrut mode arms }
        34 Loop { id invariants decreases body } 35 While { id cond invariants decreases body } 36 For { id pat iter source mode invariants body }
        37 Break { id value } 38 Continue { id } 39 Return(e) 40 Fail { value set } 41 Yield(e) 42 Propagate { call map } 43 PropagateOption(e) 44 PropagateResult { value map }
        45 ToResult(e) 46 Catch { value arms } 47 CatchResult { value arms } 48 ElseFail { value block } 49 ElseOption { value block } 50 ElseResult { value block }
        51 Closure(c) 52 Assign { place value } 53 AssignOp { op ov place value } 54 Comptime(e) 55 Quant { forall var lo hi body } 56 Old(e) 57 Wide(s)
    }
}
