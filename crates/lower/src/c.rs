use crate::call::Operand;
use crate::cx::{Cx, InstKey, Part};
use crate::fx::*;
use crate::layout::*;
use crate::ssa::*;
use dream_base::{Diag, FxHashSet, Symbol};
use dream_ir::foreign::{Agreement, Piece as Word, Refusal, Shape, Way, agree};
use dream_ir::{BinOp, CURRENT_WORD, Callee, CastOp, Cc, Conv, Global, Hint, Inst, Mem, Order, Param, STACK_WORD, Sig, Sym, Type, Value};
use dream_obj::{Arch, CELLS_OF_JAVA, Form, Os, OWN_VARIABLES, OwnPlace, SELECTORS, SELECTOR_PREFIX, THREAD_SIZES, THREAD_START, Target};
use dream_thir::order;
use dream_thir::*;
use std::sync::{Mutex, OnceLock};

const WORD: u64 = 8;
const EACH_IN_ENV: u64 = 64;
const AREA_WORD: i32 = 235;
const BEGUN: &str = "c.begun";

const GIVEN_UP: i64 = -1;
const ENTERED: usize = 7;
const STATUS: usize = 8;
const CHANGED: i64 = 0;
const LOOKED_AT: i64 = 1;
const TAKEN: i64 = 2;
const MADE: i64 = 3;
const NOTHING: i64 = 4;

const DEEP: u32 = 3;
const TOO_DEEP: u64 = u64::MAX;

#[derive(Clone, Copy, Default)]
struct Lent {
    pointers: u64,
    deeper: u64,
}
impl Lent {
    fn add(&mut self, cell: usize, depth: u32, is_result: bool) {
        match depth {
            0 => {}
            1 if cell < 64 => self.pointers |= 1 << cell,
            2 if cell < 63 && !is_result => (self.pointers, self.deeper) = (self.pointers | 1 << cell, self.deeper | 1 << cell),
            _ => self.deeper = TOO_DEEP,
        }
    }
}
const IN_BLOCK: u32 = 1 << 7;
const CLOSURE_IN_BLOCK: u32 = 48;

fn refused_by_a_host(name: &str, manner: Manner) -> Option<String> {
    const OF_SYSTEMS: [&str; 6] = ["", "c", "m", "pthread", "dl", "System"];
    let (symbol, library) = name.split_once('@').unwrap_or((name, ""));
    if OF_SYSTEMS.contains(&library.trim_end_matches('?')) {
        return Some(format!("`{symbol}` is from the C library of a system, which WebAssembly runs without: `foreign \"./module.js\"` names a module of the host"));
    }
    (manner == Manner::Variadic).then(|| format!("`{symbol}` takes `...`, which a function of a host cannot: give it a slice"))
}

#[derive(Clone, Copy, PartialEq)]
enum Manner {
    Plain,
    Variadic,
    Waits,
}

pub fn conv_of(t: Target) -> Conv {
    match (t.arch, t.os) {
        (Arch::X64, Os::Windows) => Conv::Win64,
        (Arch::X64, _) => Conv::SysV,
        (Arch::Wasm32, _) => Conv::Wasm,
        (Arch::A64, os) if os.is_apple() => Conv::Apple,
        (Arch::A64, _) => Conv::Aapcs,
        (Arch::Rv64, _) => Conv::Lp64d,
    }
}

pub fn kept(sig: Sig) -> &'static Sig {
    static ALL: OnceLock<Mutex<FxHashSet<&'static Sig>>> = OnceLock::new();
    let mut all = ALL.get_or_init(Default::default).lock().unwrap();
    if let Some(s) = all.get(&sig) {
        return s;
    }
    let s: &'static Sig = Box::leak(Box::new(sig));
    all.insert(s);
    s
}

fn collect(l: Lay, at: u64, out: &mut Vec<(u32, Type)>) {
    match &l.kind {
        Kind::Struct(fields) => fields.iter().for_each(|f| collect(f.lay, at + f.off as u64, out)),
        Kind::Array { elem, count } => (0..*count).for_each(|k| collect(elem, at + k * elem.size, out)),
        _ => out.extend(l.comps.iter().map(|c| (at as u32 + c.off, if c.ty == Type::B1 { Type::I8 } else { c.ty }))),
    }
}

fn fields_of_c(cx: &Cx, l: Lay) -> usize {
    match &l.kind {
        Kind::Struct(fields) => match l.ty.as_adt().map(|(d, _)| &cx.p.adts[&d]).filter(|a| a.bits.is_some()) {
            Some(adt) => {
                let at = |name: &str| adt.variants[0].fields.iter().position(|f| f.name.as_str() == name);
                let in_c = |(name, bits): (&str, Option<(&str, u32)>)| bits.map_or_else(|| at(name).map_or(0, |i| fields_of_c(cx, fields[i].lay)), |b| (b.1 > 0) as usize);
                adt.fields_of_c().map(in_c).sum()
            }
            None => fields.iter().map(|f| fields_of_c(cx, f.lay)).sum(),
        },
        Kind::Array { elem, count } => *count as usize * fields_of_c(cx, elem),
        _ => l.comps.len(),
    }
}

fn has_gaps(l: Lay) -> bool {
    match &l.kind {
        Kind::Struct(fields) => {
            let mut all = vec![];
            collect(l, 0, &mut all);
            all.sort_unstable_by_key(|s| s.0);
            let end = all.iter().try_fold(0, |end, s| (s.0 <= end).then_some(end.max(s.0 + s.1.bytes())));
            end != Some(l.size as u32) || fields.iter().any(|f| has_gaps(f.lay))
        }
        Kind::Array { elem, .. } => has_gaps(elem),
        _ => false,
    }
}

fn stays_whole(cx: &Cx, l: Lay) -> bool {
    match &l.kind {
        _ if l.ty.as_adt().is_some_and(|(d, _)| cx.p.adts[&d].c == Some(CKind::Union)) => true,
        _ if l.ty.as_adt().is_some_and(|(d, _)| cx.p.lang.items.get(&dream_base::sym::C_FUNCTION) == Some(&d)) => true,
        Kind::Struct(fields) => fields.iter().any(|f| stays_whole(cx, f.lay)),
        Kind::Array { elem, .. } => stays_whole(cx, elem),
        _ => l.comps.iter().any(|c| c.ty.is_ptr()),
    }
}

fn is_small(ty: Type) -> bool {
    matches!(ty, Type::B1 | Type::I8 | Type::I16)
}

fn is_record(cx: &Cx, l: Lay) -> bool {
    l.ty.as_adt().is_some_and(|(d, _)| matches!(cx.p.adts[&d].c, Some(CKind::Struct | CKind::Packed | CKind::Union)))
}
fn is_disputed(cx: &Cx, l: Lay) -> bool {
    if !(17..=32).contains(&l.size) || !is_record(cx, l) {
        return false;
    }
    let mut scalars = vec![];
    collect(l, 0, &mut scalars);
    let is_union = l.ty.as_adt().is_some_and(|(d, _)| cx.p.adts[&d].c == Some(CKind::Union));
    is_union && scalars.iter().any(|&(at, ty)| at == 0 && ty.bytes() == 16) || l.fields().iter().any(|f| f.lay.size == l.size && is_disputed(cx, f.lay))
}
fn is_packed_in_two_ways(cx: &Cx, l: Lay) -> bool {
    let is_packed = l.ty.as_adt().is_some_and(|(d, _)| cx.p.adts[&d].c == Some(CKind::Packed));
    is_record(cx, l) && l.fields().iter().any(|f| is_packed && f.lay.align >= 16 || is_packed_in_two_ways(cx, f.lay))
}
fn shape(cx: &Cx, l: Lay) -> Option<Shape> {
    if is_record(cx, l) {
        let mut scalars = vec![];
        collect(l, 0, &mut scalars);
        let fields = fields_of_c(cx, l);
        let is_packed = l.ty.as_adt().is_some_and(|(d, _)| cx.p.adts[&d].c == Some(CKind::Packed));
        let align_of_parts = if is_packed { 1 } else { l.fields().iter().map(|f| f.lay.align).max().unwrap_or(1) };
        return Some(Shape { size: l.size as u32, align: l.align, align_of_parts, is_record: true, has_gaps: has_gaps(l), stays_whole: stays_whole(cx, l), narrow: None, scalars, fields });
    }
    match l.comps[..] {
        [c] if l.ssa => Some(Shape::scalar(c.ty)),
        [at, len] if has_length(cx, l.ty) => Some(Shape { size: l.size as u32, align: l.align, align_of_parts: l.align, is_record: false, has_gaps: false, stays_whole: false, narrow: None, scalars: vec![(at.off, at.ty), (len.off, len.ty)], fields: 2 }),
        _ => None,
    }
}
fn has_length(cx: &Cx, t: Ty) -> bool {
    cx.opts.target.is_wasm() && matches!(t.kind(), TyKind::Slice(_) | TyKind::Str)
}
fn is_handed_over(cx: &Cx, t: Ty) -> bool {
    has_length(cx, t) || cx.opts.target.is_wasm() && matches!(t.kind(), TyKind::Adt(d, _) if d == cx.lang.string || d == cx.lang.vec)
}
fn number_for_page(t: Ty) -> i64 {
    match t.kind() {
        TyKind::Int(IntTy::I8) => 2,
        TyKind::Int(IntTy::U16) => 3,
        TyKind::Int(IntTy::I16) => 4,
        TyKind::Int(IntTy::U32 | IntTy::Usize) => 5,
        TyKind::Int(IntTy::I32 | IntTy::Isize) => 6,
        TyKind::Int(IntTy::U64) => 7,
        TyKind::Int(IntTy::I64) => 8,
        TyKind::Float(FloatTy::F32) => 9,
        TyKind::Float(FloatTy::F64) => 10,
        _ => 1,
    }
}
fn agreed(cx: &Cx, args: &[Lay], fixed: Option<usize>, result: Lay) -> Result<Agreement, (Lay, &'static str)> {
    let mut shapes = vec![];
    for l in args.iter().chain((!result.zero()).then_some(&result)) {
        shapes.push(shape(cx, l).ok_or((*l, "C has no such type"))?);
    }
    let conv = conv_of(cx.opts.target);
    if conv == Conv::SysV
        && let Some(l) = args.iter().chain([&result]).find(|l| is_disputed(cx, l))
    {
        return Err((*l, "gcc and clang do not pass such a union in the same way; pass a pointer to it"));
    }
    if conv == Conv::Win64
        && let Some(l) = args.iter().chain([&result]).find(|l| is_packed_in_two_ways(cx, l))
    {
        return Err((*l, "the compilers of C for Windows do not agree on where the parts of such a packed record lie"));
    }
    let (given, returned) = shapes.split_at(args.len());
    let is_wide = |s: &&Shape| agree(conv, std::slice::from_ref(*s), None, None).is_ok_and(|a| a.sig.has_wider(16));
    if cx.opts.before_avx
        && let Some(n) = shapes.iter().position(|s| is_wide(&s))
    {
        return Err((args.get(n).copied().unwrap_or(result), "C passes a vector of more than 16 bytes in registers that x86-64-v2 does not have; pass a pointer to it"));
    }
    agree(conv, given, fixed, returned.first()).map_err(|why| {
        let which = (0..args.len()).find(|n| agree(conv, &given[..=*n], fixed, returned.first()).is_err()).map_or(result, |n| args[n]);
        let why = match why {
            Refusal::TooLarge => "it is larger than 1024 bytes; pass a pointer to it",
            Refusal::VectorOnStack => "a vector of more than 16 bytes is only passed in registers, and all of them are taken",
            Refusal::AlignedRecord => "its alignment is larger than that of the places C passes such values in; pass a pointer to it",
        };
        (which, why)
    })
}
fn pointers_within(cx: &Cx, ty: Ty, most: u32) -> u32 {
    let deepest = |tys: &mut dyn Iterator<Item = Ty>| tys.map(|t| pointers_within(cx, t, most)).max().unwrap_or(0);
    let next = |t: Ty| if most == 0 { 1 } else { 1 + pointers_within(cx, t, most - 1) };
    match ty.kind() {
        TyKind::Ptr(t) | TyKind::MutRef(t) | TyKind::View(t) | TyKind::Slice(t) => next(t),
        TyKind::Str => 1,
        TyKind::Array(t, _) => pointers_within(cx, t, most),
        TyKind::Tuple(tys) => deepest(&mut tys.iter().copied()),
        TyKind::Adt(d, _) if cx.p.unit_of_c_text(d).is_some() => 1,
        TyKind::Adt(d, _) if cx.p.lang.items.get(&dream_base::sym::C_FUNCTION) == Some(&d) || cx.p.adts[&d].c == Some(CKind::Opaque) => 0,
        TyKind::Adt(_, args) => match &cx.layout(ty).kind {
            Kind::Struct(fields) => deepest(&mut fields.iter().map(|f| f.lay.ty)),
            _ => deepest(&mut args.iter().copied()),
        },
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) => 0,
        _ => DEEP,
    }
}
fn refusal(cx: &Cx, l: Lay, why: &str) -> String {
    format!("a value of type `{}` cannot be passed to C or returned from it: {why}", cx.p.ty_str(l.ty))
}

pub struct Called {
    pub names: Vec<Symbol>,
    pub fails: Vec<Ty>,
    pub params: Vec<(Mode, Ty)>,
    pub ret: Ty,
    pub user: Option<usize>,
    pub by_address: u64,
    is_wasm: bool,
    leaves: bool,
}

#[derive(Clone, Copy)]
struct Seat {
    param: usize,
    mode: Mode,
    kind: i64,
    at: Value,
    of: Ty,
    home: Value,
    is_long: bool,
}
#[derive(Clone, Copy)]
struct Made {
    home: Value,
    value: Addr,
    kind: i64,
}
#[derive(Clone, Copy, PartialEq)]
enum Passed {
    Value,
    Address(Ty),
    Listed(Ty),
    Kept(DefId, Ty),
}
#[derive(Clone, Copy, PartialEq)]
enum Handed {
    Value,
    Listed,
    Kept(DefId, Ty),
}

fn in_order_of_registers(target: Target, sig: &Sig) -> Option<(Vec<usize>, Sig)> {
    const PASSED: u8 = Param::ON_STACK | Param::RESULT_ADDRESS | Param::VECTOR_COUNT;
    let is_float = |t: Type| matches!(t, Type::F32 | Type::F64);
    let word = |t: Type| if matches!(t, Type::PTR | Type::I32) { Type::I64 } else { t };
    let ints = sig.params.iter().filter(|p| word(p.ty) == Type::I64).count();
    let in_registers = target.os == Os::Windows || ints <= if target.arch == Arch::X64 { 6 } else { 8 } && sig.params.len() - ints <= 8;
    if !in_registers || sig.params.iter().any(|p| p.flags & PASSED != 0 || p.align_log2 == Param::EVEN_REGISTER || !is_float(p.ty) && word(p.ty) != Type::I64) {
        return None;
    }
    let mut order: Vec<usize> = (0..sig.params.len()).collect();
    if target.os != Os::Windows {
        order.sort_by_key(|i| is_float(sig.params[*i].ty));
    }
    let rets = match &sig.rets[..] {
        [] => vec![Type::I64],
        all => all.iter().map(|t| if matches!(*t, Type::I8 | Type::I16) { Type::I64 } else { word(*t) }).collect(),
    };
    let params = order.iter().map(|i| Param::new(word(sig.params[*i].ty))).collect();
    Some((order, Sig { params, rets, ..sig.clone() }))
}

pub fn attaching(sig: &Sig) -> Sig {
    let mut sig = sig.clone();
    sig.params.push(Param::new(Type::PTR));
    sig
}

pub fn called(cx: &Cx, k: InstKey) -> Called {
    let is_wasm = cx.opts.target.is_wasm();
    match k.part {
        Part::Called | Part::Rescued => {
            let sig = cx.p.sig(k.def);
            let leaves = !is_wasm && cx.p.export(k.def).is_some();
            let fails = if leaves { crate::abi::fn_errors(cx, k.def, k.args) } else { vec![] };
            Called { names: sig.params.iter().map(|p| p.name).collect(), fails, leaves, params: sig.params.iter().map(|p| (p.mode, cx.mono(p.ty, k.args))).collect(), ret: cx.mono(sig.ret, k.args), user: None, by_address: if let Some(CFn::Called { by_address, .. }) = sig.c { by_address } else { 0 }, is_wasm }
        }
        Part::Served { user, by_address } => {
            let TyKind::Fn(f) = k.args[1].kind() else { unreachable!("a callback has the type of a function") };
            Called { names: vec![], fails: vec![], leaves: false, params: f.params.to_vec(), ret: f.ret, user: Some((user & !IN_BLOCK) as usize), by_address: by_address as u64, is_wasm }
        }
        _ => unreachable!("only a function that C calls has a C convention"),
    }
}
impl Called {
    fn lays(&self, cx: &Cx) -> Vec<Lay> {
        let pointer = cx.layout(Ty::ptr(Ty::U8));
        let mut lays: Vec<Lay> = vec![];
        for (i, (_, t)) in self.params.iter().enumerate() {
            match self.passed(cx, i) {
                Passed::Value => lays.push(cx.layout(*t)),
                Passed::Address(_) | Passed::Kept(..) => lays.push(pointer),
                Passed::Listed(_) => lays.extend([pointer, cx.layout(Ty::USIZE)]),
            }
        }
        if let Some(at) = self.user {
            lays.insert(at.min(lays.len()), pointer);
        }
        lays.extend(std::iter::repeat_n(pointer, self.filled(cx)));
        lays
    }
    fn passed(&self, cx: &Cx, i: usize) -> Passed {
        let t = self.params[i].1;
        if let Some((d, t)) = cx.p.kept(t) {
            return Passed::Kept(d, t);
        }
        match t.kind() {
            TyKind::Slice(of) if self.leaves => Passed::Listed(of),
            TyKind::Str if self.leaves => Passed::Listed(Ty::U8),
            _ => self.behind(i).map_or(Passed::Value, Passed::Address),
        }
    }
    fn handed(&self, cx: &Cx) -> Handed {
        match self.ret.kind() {
            _ if let Some((d, t)) = cx.p.kept(self.ret) => Handed::Kept(d, t),
            TyKind::Slice(_) | TyKind::Str if self.leaves => Handed::Listed,
            TyKind::Adt(d, _) if self.leaves && (d == cx.lang.string || d == cx.lang.vec) => Handed::Listed,
            _ => Handed::Value,
        }
    }
    fn entries(&self, cx: &Cx) -> usize {
        (0..self.params.len()).filter(|i| matches!(self.passed(cx, *i), Passed::Kept(..))).count() + matches!(self.handed(cx), Handed::Kept(..)) as usize
    }
    fn places_beside(&self, cx: &Cx) -> (Vec<u64>, u64) {
        let (guard, entered) = (cx.layout(Ty::adt(cx.lang.host_guard, &[])), cx.layout(Ty::adt(cx.lang.host_entered, &[])));
        let mut at = guard.size + entered.size * self.entries(cx) as u64;
        let place = |l: &Lay| {
            let here = at.next_multiple_of(l.align as u64);
            at = here + l.size;
            here
        };
        (self.lays(cx).iter().map(place).collect(), at)
    }
    fn is_told_by_status(&self) -> bool {
        !self.fails.is_empty()
    }
    fn filled(&self, cx: &Cx) -> usize {
        (self.is_told_by_status() && !cx.layout(self.ret).zero()) as usize + (self.handed(cx) == Handed::Listed) as usize
    }
    fn answer(&self, cx: &Cx) -> Ty {
        match self.handed(cx) {
            _ if self.is_told_by_status() => Ty::I32,
            Handed::Value => self.ret,
            Handed::Listed | Handed::Kept(..) => Ty::ptr(Ty::U8),
        }
    }
    fn behind(&self, i: usize) -> Option<Ty> {
        let (mode, t) = self.params[i];
        match t.kind() {
            TyKind::View(inner) => Some(inner),
            TyKind::Slice(_) if self.is_wasm => None,
            _ => (mode == Mode::Mut || i < 64 && self.by_address >> i & 1 != 0).then_some(t),
        }
    }
    fn agreement(&self, cx: &Cx) -> Result<Agreement, (Lay, &'static str)> {
        agreed(cx, &self.lays(cx), None, cx.layout(if is_handed_over(cx, self.ret) { Ty::UNIT } else { self.answer(cx) }))
    }
    pub fn sig(&self, cx: &Cx, def: DefId) -> Sig {
        self.agreement(cx).map_or_else(
            |(l, why)| {
                cx.error("E0718", cx.p.defs.get(def).map_or(dream_base::Span::NONE, |d| d.span), refusal(cx, l, why));
                Sig { conv: conv_of(cx.opts.target), ..Sig::default() }
            },
            |a| a.sig,
        )
    }
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    fn agreement(&mut self, args: &[Lay], fixed: Option<usize>, result: Lay) -> Option<Agreement> {
        match agreed(self.cx, args, fixed, result) {
            Ok(a) => Some(a),
            Err((l, why)) => {
                self.errors += 1;
                self.cx.error("E0718", self.b.span, refusal(self.cx, l, why));
                self.b.trap(dream_ir::TrapCode::Unreachable);
                None
            }
        }
    }

    fn has_no_c(&mut self) -> bool {
        let is_bare = self.cx.opts.target.is_bare();
        if is_bare {
            let what = "a program without a system has no libraries of C, and nobody who would call it as C does";
            self.refuse_foreign("E0907", self.b.span, what.into(), Some("`asm fn` holds instructions of the processor, `foreign let` a variable of the program; both stay"));
        }
        is_bare
    }
    pub fn entry_of_c(&mut self, f: ExprId, l: Lay) -> Place {
        if self.has_no_c() {
            return Place::Val(Vals::dead(1));
        }
        let ExprKind::FnItem(def, args) = self.kind(f) else {
            self.unsupported("the address of this function");
            return Place::Val(Vals::dead(1));
        };
        let at = if let Some((symbol, _)) = self.cx.p.sig(def).place.as_deref().copied() {
            let Place::Val(at) = self.place_of_import(symbol) else { return Place::Val(Vals::dead(1)) };
            at[0]
        } else {
            let args = self.mono_list(args);
            let (f, _) = self.cx.inst(InstKey { def, part: Part::Called, args });
            self.b.ins(Inst::FuncAddr(f))
        };
        let is_pointer = matches!(l.ty.kind(), TyKind::Ptr(_));
        Place::Val(Vals::of(&[if is_pointer { at } else { self.b.number_of(at) }]))
    }
    pub fn entry_of_closure(&mut self, f: ExprId, user: ExprId) -> Place {
        if self.has_no_c() {
            return Place::Val(Vals::dead(1));
        }
        let sig = self.cx.p.sig(self.frames[self.fr].def);
        let of = match self.body().exprs[f].ty.kind() {
            TyKind::Param(i, _) => match sig.generics.params[i as usize].kind {
                GenericKind::Implicit(b) => b,
                _ => Ty::ERROR,
            },
            _ => Ty::ERROR,
        };
        let (ExprKind::Int(user), TyKind::Fn(_)) = (self.kind(user), of.kind()) else {
            self.unsupported("the address of this callback");
            return Place::Val(Vals::dead(1));
        };
        if user >> 40 != 0 {
            self.unsupported("a `view` beyond the first 32 parameters of a callback");
            return Place::Val(Vals::dead(1));
        }
        let l = self.lay_of(f);
        let of = self.mono(of);
        let key = InstKey { def: DefId::NONE, part: Part::Served { user: user as u32 & 0xff, by_address: (user >> 8) as u32 }, args: intern_tys(&[l.ty, of]) };
        if let Err((l, _)) = called(self.cx, key).agreement(self.cx) {
            self.errors += 1;
            let what = if self.cx.opts.target.is_wasm() { "numbers, `bool`, `str`, slices of numbers and pointers, and return a number, `bool`, a pointer, `String` or a `Vec` of numbers" } else { "numbers, `bool`, pointers, `CStr` and what is declared with `foreign struct`, and return one of these" };
            let why = format!("a callback of `{}` has the type `{}`, which only Dream has: a callback can take {what}", self.cx.p.defs[self.frames[self.fr].def].name, self.cx.p.ty_str(l.ty));
            self.cx.error_once(Diag::error("E0718", self.b.span, why));
            self.b.trap(dream_ir::TrapCode::Unreachable);
            return Place::Val(Vals::dead(1));
        }
        let (f, _) = self.cx.inst(key);
        Place::Val(Vals::of(&[self.b.ins(Inst::FuncAddr(f))]))
    }

    pub fn called_from_c(&mut self, key: InstKey) {
        if self.cx.opts.target.is_bare() {
            self.b.span = self.cx.p.defs[key.def].span;
            self.has_no_c();
            return;
        }
        let c = called(self.cx, key);
        let lays = c.lays(self.cx);
        let owner = if key.def.is_some() { key.def } else { self.cx.lang.attach };
        self.bare_frame(owner);
        let Ok(a) = c.agreement(self.cx) else { return self.b.unreachable() };
        if key.part == Part::Rescued {
            let with = self.b.param(0);
            let places = c.places_beside(self.cx).0.into_iter().map(|at| Place::Mem(Addr::ptr(with).add(at as u32))).collect();
            return self.runs_for_c(key, &c, &a, places, None, Some(with));
        }
        let given: Vec<Value> = (0..a.sig.params.len()).map(|i| self.b.param(i)).collect();
        if !self.cx.opts.target.is_wasm() {
            if self.cx.p.is_called_by_the_system(key.def) && self.cx.p.is_std(key.def) {
                self.returns_unless_begun();
            }
            self.find_thread(key, &given, &a.sig.rets);
        }
        let kept = matches!(a.result, Way::Address).then(|| given[0]);
        let mut at = kept.is_some() as usize;
        let mut places = vec![];
        for (l, way) in lays.iter().zip(&a.args) {
            places.push(match way {
                Way::Address => {
                    at += 1;
                    self.taken(Addr::ptr(given[at - 1]), l, None)
                }
                Way::Pieces(pieces) => {
                    at += pieces.len();
                    self.from_words(l, pieces, &given[at - pieces.len()..at], None)
                }
            });
        }
        if self.cx.rescues() && key.part == Part::Called && c.is_told_by_status() {
            let (offsets, size) = c.places_beside(self.cx);
            let with = self.b.slot(size, 16);
            for ((at, p), l) in offsets.into_iter().zip(places).zip(&lays) {
                self.put(Addr::slot(with).add(at as u32), p, l);
            }
            let (run, _) = self.cx.inst(InstKey { part: Part::Rescued, ..key });
            let run = self.b.ins(Inst::FuncAddr(run));
            let with = self.b.slot_addr(with, 0);
            let given = [self.b.number_of(run), self.b.number_of(with)];
            let status = self.ask_host(self.cx.lang.host_rescue, &[], &given, Ty::I32);
            let number = self.lay(Ty::I32);
            let status = self.read(status, number)[0];
            return self.b.ret(&[status]);
        }
        let is_apart = self.cx.rescues() && !(key.def.is_some() && self.cx.p.is_std(key.def));
        let before = is_apart.then(|| self.number_of_host(self.cx.lang.host_shut, &[], &[]));
        self.runs_for_c(key, &c, &a, places, kept, before)
    }
    fn runs_for_c(&mut self, key: InstKey, c: &Called, a: &Agreement, mut places: Vec<Place>, kept: Option<Value>, beside: Option<Value>) {
        let ret = self.cx.layout(c.ret);
        let with = beside.filter(|_| key.part == Part::Rescued);
        let user = c.user.map(|at| places.remove(at.min(places.len() - 1)));
        let pointer = self.cx.layout(Ty::ptr(Ty::U8));
        let mut places = places.into_iter();
        let mut ops: Vec<Operand> = vec![];
        let mut seats = vec![];
        for (i, (mode, t)) in c.params.iter().enumerate() {
            let p = places.next().unwrap();
            let lay = self.lay(*t);
            let place = match c.passed(self.cx, i) {
                Passed::Value => p,
                Passed::Address(inner) => {
                    let at = self.read(p, pointer)[0];
                    let inner = self.lay(inner);
                    match *mode != Mode::Mut {
                        true if inner.ssa => Place::Val(self.load_all(Addr::ptr(at), inner)),
                        true => Place::Val(Vals::of(&[at])),
                        false => Place::Mem(Addr::ptr(at)),
                    }
                }
                Passed::Listed(of) => {
                    let at = self.read(p, pointer)[0];
                    let len = self.read(places.next().unwrap(), self.cx.layout(Ty::USIZE))[0];
                    {
                        let name = (*t == Ty::STR).then(|| self.name_for_host(c, i, key.def));
                        self.given_with_length(at, len, of, name)
                    }
                }
                Passed::Kept(d, of) => {
                    let at = self.read(p, pointer)[0];
                    seats.push(Seat { param: i, mode: *mode, kind: self.kind_of_seat(d), at: self.b.number_of(at), of, home: Value::NONE, is_long: false });
                    p
                }
            };
            ops.push(Operand { place, lay, mode: *mode });
        }
        let filled: Vec<Value> = places.map(|p| self.read(p, pointer)[0]).collect();
        let depth = self.scopes.len();
        let dst_of_result = kept.map(Addr::ptr);
        let gone = self.enter_seats(c, key, &mut seats, &mut ops, with);
        let made = match c.handed(self.cx) {
            Handed::Kept(d, t) => {
                let made = self.begin_home(d, t);
                let nothing = self.b.size(0);
                self.has_entered(with, seats.len(), [nothing, made.home], MADE);
                Some(made)
            }
            _ => None,
        };
        let owner = seats.iter().find(|s| s.mode != Mode::Read).map(|s| s.home).or(made.map(|m| m.home));
        if user.is_none() {
            for n in self.cx.needs(key.def, key.args) {
                let is_alloc = matches!(n.kind(), TyKind::Service(d, _) if d == self.cx.lang.alloc);
                match owner {
                    Some(home) if is_alloc => {
                        let (service, record) = self.cx.heap_record();
                        let home = self.b.pointer_at(home);
                        self.frames[self.fr].env = self.env_push(self.frames[self.fr].env, service, record, Some(Addr::ptr(home)));
                    }
                    _ if is_alloc && c.is_wasm => self.region_of_call(n),
                    _ => self.root_handler(n),
                }
            }
        }
        let dst_of_result = match made {
            Some(m) => (!ret.ssa).then_some(m.value),
            None if c.is_told_by_status() && !ret.ssa && !ret.zero() => Some(self.temp(ret)),
            None => dst_of_result,
        };
        let errs = if user.is_none() && c.is_wasm { crate::abi::fn_errors(self.cx, key.def, key.args) } else { c.fails.clone() };
        let errs = Ty::error_set(&errs);
        let el = self.lay(errs);
        let caught = (errs != Ty::error_set(&[])).then(|| {
            let dst = self.error_dst(el, None);
            let join = self.b.join(Self::merge_args(el));
            self.b.set_cold(join);
            (join, dst, self.b.join(a.sig.rets.len()))
        });
        let r = match user {
            None => {
                if let Some((join, dst, _)) = caught {
                    self.push_scope(Scope::Catch { join, set: errs, lay: el, dst, next: 0 });
                    let scope = self.scopes.len() - 1;
                    let r = self.call_def(key.def, key.args, ops, ret, dst_of_result, scope);
                    self.scopes.pop();
                    r
                } else {
                    self.call_def(key.def, key.args, ops, ret, dst_of_result, 0)
                }
            }
            Some(user) => {
                let l = self.lay(key.args[0]);
                let pointer = self.cx.layout(Ty::ptr(Ty::U8));
                let mut env = self.read(user, pointer)[0];
                if matches!(key.part, Part::Served { user, .. } if user & IN_BLOCK != 0) {
                    env = self.load(Addr::ptr(env).add(CLOSURE_IN_BLOCK), self.b.pointer());
                }
                self.call_value(None, Place::Mem(Addr::ptr(env)), l, ops, ret, dst_of_result, 0)
            }
        };
        if self.b.dead() && caught.is_none() {
            return self.forget_scopes(depth);
        }
        let mut out = vec![];
        let is_plain = made.is_none() && c.handed(self.cx) == Handed::Value && !c.is_told_by_status();
        match (&a.result, kept) {
            _ if self.b.dead() => {}
            _ if !is_plain => out = self.answered(c, r, ret, made, owner, &filled),
            _ if is_handed_over(self.cx, c.ret) => self.hand_over(r, ret),
            (_, Some(to)) => {
                self.put(Addr::ptr(to), r, ret);
                out.extend(a.sig.rets.first().map(|_| to));
            }
            (Way::Pieces(pieces), _) if !ret.zero() => self.words(ret, r, pieces, &mut out),
            _ => {}
        }
        if let Some((join, dst, after)) = caught {
            self.b.goto(after, &out);
            let v = self.b.seal(join);
            if !self.b.dead() && c.is_told_by_status() {
                let code = self.code_of_error(dst.map_or(Place::Val(v), Place::Mem), el);
                if let Some(m) = made {
                    self.ask_host(self.cx.lang.host_end, &[], &[m.home], Ty::UNIT);
                }
                self.b.goto(after, &[code]);
            } else if !self.b.dead() {
                let lang = self.cx.lang;
                self.report_error_by([lang.page_told_display, lang.page_told_debug, lang.page_told_name], dst.map_or(Place::Val(v), Place::Mem), el);
                let nothing: Vec<Value> = a.sig.rets.iter().map(|t| if t.is_gpr() { self.b.iconst(*t, 0) } else { self.b.fconst(*t, 0) }).collect();
                self.b.goto(after, &nothing);
            }
            out = self.b.seal(after).to_vec();
        }
        if self.b.dead() {
            return self.forget_scopes(depth);
        }
        self.close_scopes(depth);
        self.leave_seats(&seats);
        if let Some(gone) = gone {
            self.b.goto(gone, &[]);
            self.b.seal(gone);
            out = if c.is_told_by_status() { vec![self.b.iconst(Type::I32, 0)] } else { vec![] };
        }
        if let Some(with) = with {
            let status = self.b.cast(CastOp::Sext, Type::I64, out[0]);
            let at = self.in_guard(STATUS);
            self.b.store(status, with, at, Mem::natural(Type::I64));
            return self.b.ret(&[]);
        }
        if let Some(before) = beside {
            self.ask_host(self.cx.lang.host_open, &[], &[before], Ty::UNIT);
        }
        self.b.ret(&out);
    }
    fn in_guard(&self, field: usize) -> i32 {
        self.cx.layout(Ty::adt(self.cx.lang.host_guard, &[])).fields()[field].off as i32
    }
    fn has_entered(&mut self, with: Option<Value>, nth: usize, [place, home]: [Value; 2], how: i64) {
        let Some(with) = with else { return };
        let (guard, entered) = (self.cx.layout(Ty::adt(self.cx.lang.host_guard, &[])), self.cx.layout(Ty::adt(self.cx.lang.host_entered, &[])));
        let how = self.b.size(how);
        for (value, f) in [place, home, how].into_iter().zip(entered.fields()) {
            let at = guard.size + entered.size * nth as u64 + f.off as u64;
            self.b.store(value, with, at as i32, Mem::natural(self.b.word()));
        }
        let count = self.b.size(nth as i64 + 1);
        let at = self.in_guard(ENTERED);
        self.b.store(count, with, at, Mem::natural(self.b.word()));
    }
    fn ask_host(&mut self, def: DefId, targs: &[Ty], given: &[Value], ret: Ty) -> Place {
        let sig = self.cx.p.sig(def);
        let mut given = given.iter();
        let ops = sig.params.iter().map(|p| {
            let lay = self.cx.layout(p.ty);
            Operand { place: Place::Val(lay.comps.iter().map(|_| *given.next().unwrap()).collect()), lay, mode: Mode::Read }
        });
        let ops = ops.collect();
        let ret = self.lay(ret);
        self.call_def(def, intern_tys(targs), ops, ret, None, 0)
    }
    fn number_of_host(&mut self, def: DefId, targs: &[Ty], given: &[Value]) -> Value {
        let r = self.ask_host(def, targs, given, Ty::USIZE);
        let word = self.lay(Ty::USIZE);
        self.read(r, word)[0]
    }
    fn kind_of_seat(&mut self, d: DefId) -> i64 {
        let path = self.cx.p.path(d);
        let sum = path.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
        ((sum ^ sum >> 32) & 0x7fff_ffff).max(1) as i64
    }
    fn name_for_host(&mut self, c: &Called, i: usize, def: DefId) -> Vals {
        self.str_value(&format!("{}` of `{}", c.names[i], self.cx.p.defs[def].name))
    }
    fn given_with_length(&mut self, at: Value, len: Value, of: Ty, text: Option<Vals>) -> Place {
        let (at, lang) = (self.b.number_of(at), self.cx.lang);
        match text {
            Some(name) => {
                self.ask_host(lang.host_given_text, &[], &[at, len, name[0], name[1]], Ty::STR)
            }
            None => self.ask_host(lang.host_given, &[of], &[at, len], Ty::slice(of)),
        }
    }
    fn enter_seats(&mut self, c: &Called, key: InstKey, seats: &mut [Seat], ops: &mut [Operand], with: Option<Value>) -> Option<JoinId> {
        let lang = self.cx.lang;
        let mut gone = None;
        seats.sort_by_key(|s| (s.mode == Mode::Read, s.param));
        for (nth, s) in seats.iter_mut().enumerate() {
            let kind = self.b.i64(s.kind);
            let name = self.name_for_host(c, s.param, key.def);
            s.home = match s.mode {
                Mode::Mut => self.number_of_host(lang.host_change, &[], &[s.at, kind, name[0], name[1]]),
                Mode::Read => {
                    s.is_long = !self.cx.p.sig(key.def).needs.is_empty();
                    let look = if s.is_long { lang.host_look_long } else { lang.host_look };
                    self.number_of_host(look, &[], &[s.at, kind, name[0], name[1]])
                }
                Mode::Move => {
                    let may_be_null = c.ret == Ty::UNIT;
                    let truth = self.b.iconst(Type::B1, may_be_null as i64);
                    let home = self.number_of_host(lang.host_take, &[], &[s.at, kind, name[0], name[1], truth]);
                    if may_be_null {
                        let (end, begin) = (self.b.join(0), self.b.join(0));
                        let word = self.b.word();
                        let nothing = self.b.iconst(word, 0);
                        let is_null = self.b.cmp(Cc::Eq, home, nothing);
                        self.b.branch(is_null, end, begin, Hint::Unlikely);
                        self.b.seal(begin);
                        gone = Some(end);
                    }
                    home
                }
            };
            match s.mode {
                Mode::Read if !s.is_long => self.has_entered(with, nth, [s.at, s.home], NOTHING),
                Mode::Read => self.has_entered(with, nth, [s.at, s.home], LOOKED_AT),
                Mode::Mut => self.has_entered(with, nth, [s.at, s.home], CHANGED),
                Mode::Move => self.has_entered(with, nth, [s.at, s.home], TAKEN),
            }
            let (at, value) = self.value_in(s.home, s.of);
            let is_loaded = s.mode == Mode::Read && value.ssa;
            ops[s.param].place = match ops[s.param].lay.ty.kind() {
                _ if is_loaded => Place::Val(self.load_all(at, value)),
                TyKind::View(_) => Place::Val(Vals::of(&[self.pointer(at)])),
                _ => Place::Mem(at),
            };
        }
        gone
    }
    fn value_in(&mut self, home: Value, of: Ty) -> (Addr, Lay) {
        let held = self.lay(Ty::adt(self.cx.lang.held, &[of]));
        let field = &held.fields()[1];
        let home = self.b.pointer_at(home);
        (Addr::ptr(home).add(field.off), field.lay)
    }
    fn leave_seats(&mut self, seats: &[Seat]) {
        let lang = self.cx.lang;
        for s in seats {
            let kind = self.b.i64(s.kind);
            match s.mode {
                Mode::Mut => _ = self.ask_host(lang.host_changed, &[], &[s.at, kind], Ty::UNIT),
                Mode::Move => _ = self.ask_host(lang.host_ended, &[], &[s.at, s.home], Ty::UNIT),
                Mode::Read if s.is_long => _ = self.ask_host(lang.host_looked_long, &[], &[s.at], Ty::UNIT),
                Mode::Read => {}
            }
        }
    }
    fn begin_home(&mut self, d: DefId, of: Ty) -> Made {
        let home = self.number_of_host(self.cx.lang.host_begin, &[of], &[]);
        let (value, _) = self.value_in(home, of);
        Made { home, value, kind: self.kind_of_seat(d) }
    }
    fn answered(&mut self, c: &Called, r: Place, ret: Lay, made: Option<Made>, owner: Option<Value>, filled: &[Value]) -> Vec<Value> {
        let lang = self.cx.lang;
        let answer = match (made, c.handed(self.cx)) {
            (Some(m), _) => {
                if ret.ssa {
                    self.put(m.value, r, ret);
                }
                let kind = self.b.i64(m.kind);
                let seat = self.number_of_host(lang.host_keep, &[], &[m.home, kind]);
                vec![self.b.pointer_at(seat)]
            }
            (None, Handed::Listed) => {
                let (r, l) = match ret.ty.kind() {
                    TyKind::Adt(d, args) => {
                        let is_text = d == lang.string;
                        let (def, targs, of) = if is_text { (lang.host_keep_text, vec![], Ty::U8) } else { (lang.host_keep_list, vec![args[0]], args[0]) };
                        let word = self.lay(Ty::USIZE);
                        let home = Operand { place: Place::Val(Vals::of(&[owner.unwrap()])), lay: word, mode: Mode::Read };
                        let l = self.lay(Ty::slice(of));
                        (self.call_def(def, intern_tys(&targs), vec![home, Operand { place: r, lay: ret, mode: Mode::Move }], l, None, 0), l)
                    }
                    _ => (r, ret),
                };
                let (at, len, _) = self.elements(r, l);
                self.b.store(len, *filled.last().unwrap(), 0, Mem::natural(self.b.word()));
                vec![at]
            }
            (None, _) if ret.zero() => vec![],
            (None, _) => {
                self.put(Addr::ptr(filled[0]), r, ret);
                vec![]
            }
        };
        if !c.is_told_by_status() {
            return answer;
        }
        if let [at] = answer[..] {
            self.b.store(at, filled[0], 0, Mem::natural(Type::PTR));
        }
        vec![self.b.iconst(Type::I32, 0)]
    }
    fn code_of_error(&mut self, p: Place, l: Lay) -> Value {
        let TyKind::ErrorSet(ts) = l.ty.kind() else { unreachable!() };
        let codes = crate::codes::of_errors(self.cx.p);
        let end = self.b.join(1);
        let joins: Vec<(u32, JoinId)> = (0..ts.len() as u32).map(|i| (i, self.b.join(0))).collect();
        self.switch_variant(p, l, &joins, None);
        for (i, j) in joins {
            self.b.seal(j);
            if self.b.dead() {
                continue;
            }
            let (q, ql) = self.variant_field(p, l, i, 0);
            match codes.iter().find(|c| c.ty == ql.ty).map(|c| &c.how) {
                Some(crate::codes::How::Numbered { first, variants }) if *variants > 0 => {
                    let each: Vec<(u32, JoinId)> = (0..*variants).map(|i| (i, self.b.join(0))).collect();
                    self.switch_variant(q, ql, &each, None);
                    for (i, j) in each {
                        self.b.seal(j);
                        if !self.b.dead() {
                            let code = self.b.iconst(Type::I32, first + i as i64);
                            self.b.goto(end, &[code]);
                        }
                    }
                }
                Some(crate::codes::How::Numbered { first, .. }) => {
                    let code = self.b.iconst(Type::I32, *first);
                    self.b.goto(end, &[code]);
                }
                _ => {
                    let v = self.read(q, ql)[0];
                    let code = self.widened(ql, v);
                    let code = if self.b.ty(code) == Type::I64 { self.b.cast(CastOp::Trunc, Type::I32, code) } else { code };
                    let (nothing, given_up) = (self.b.iconst(Type::I32, 0), self.b.iconst(Type::I32, GIVEN_UP));
                    let says_success = self.b.cmp(Cc::Eq, code, nothing);
                    let code = self.b.select(says_success, given_up, code);
                    self.b.goto(end, &[code]);
                }
            }
        }
        self.b.seal(end)[0]
    }
    fn region_of_call(&mut self, service: Ty) {
        let region = self.cx.lang.c_region;
        let arena = self.cx.p.sig(region).ret;
        let env = self.frames[self.fr].env;
        let record = self.cx.handler_type(service, arena, &|n| self.env_type(n));
        let l = self.lay(arena);
        let addr = self.make_record(service, record, |s, at| {
            let r = s.call_def(region, &[], vec![], l, at.filter(|_| !l.ssa), 0);
            if let Some(at) = at {
                s.put(at, r, l);
            }
        });
        self.frames[self.fr].env = self.env_push(env, service, record, addr);
    }
    fn hand_over(&mut self, p: Place, l: Lay) {
        let (p, l, is_text) = match l.ty.kind() {
            TyKind::Adt(d, _) if d == self.cx.lang.string => {
                let (p, l) = self.field(p, l, 0);
                (p, l, true)
            }
            t => (p, l, t == TyKind::Str),
        };
        let (at, len, of) = self.elements(p, l);
        let kind = self.b.iconst(Type::I32, if is_text { 0 } else { number_for_page(of.ty) });
        let bytes = self.b.iconst(self.b.ty(len), of.size as i64);
        let len = if is_text || number_for_page(of.ty) != 1 { len } else { self.b.bin(BinOp::Mul, len, bytes) };
        let params = [self.b.ty(at), self.b.ty(len), Type::I32].map(Param::new).to_vec();
        let sig = kept(Sig { conv: conv_of(self.cx.opts.target), params, ..Sig::default() });
        self.call_c_here(None, Symbol::intern("give@dream"), sig, &[at, len, kind]);
    }
    fn place_of_begun(&mut self) -> Value {
        let begun = self.cx.global(Global { name: BEGUN.into(), data: vec![0; 8], align_log2: 3, writable: true, ..Global::default() });
        self.b.ins(Inst::GlobalAddr(begun, 0))
    }
    fn returns_unless_begun(&mut self) {
        let place = self.place_of_begun();
        let begun = self.b.ins(Inst::AtomicLoad(Type::I64, place, Order::Acquire));
        let none = self.b.i64(0);
        let has_begun = self.b.cmp(Cc::Ne, begun, none);
        let (goes_on, returns) = (self.b.join(0), self.b.join(0));
        self.b.branch(has_begun, goes_on, returns, Hint::None);
        self.b.seal(returns);
        self.b.ret(&[]);
        self.b.seal(goes_on);
    }
    fn is_unknown_thread(&mut self) -> Value {
        let block = self.b.ins(Inst::ThreadPtr);
        let block = match self.cx.opts.target.os {
            Os::Windows => self.b.load(Type::I64, block, 0, Mem::natural(Type::I64)),
            _ => self.b.cast(CastOp::PtrToInt, Type::I64, block),
        };
        let none = self.b.i64(0);
        self.b.cmp(Cc::Eq, block, none)
    }
    fn has_begun(&mut self) {
        if self.cx.opts.target.os.has_elf_programs() {
            let (begun, one) = (self.place_of_begun(), self.b.i64(1));
            self.b.emit(Inst::AtomicStore(one, begun, Order::SeqCst));
        }
    }
    pub fn tells_ready(&mut self) {
        self.bare_frame(self.cx.lang.attach);
        let (known, unknown) = (self.b.join(0), self.b.join(0));
        self.b.set_cold(unknown);
        let is_unknown = self.is_unknown_thread();
        let is_unknown = self.b.ins(Inst::BlackBox(is_unknown));
        self.b.branch(is_unknown, unknown, known, Hint::Unlikely);
        self.b.seal(unknown);
        self.has_begun();
        let truth = self.lay(Ty::BOOL);
        let is_ready = self.call_def(if self.cx.rescues() { self.cx.lang.host_ready } else { self.cx.lang.ready }, &[], vec![], truth, None, 0);
        let is_ready = self.read(is_ready, truth)[0];
        let is_ready = self.widened(truth, is_ready);
        self.b.ret(&[is_ready]);
        self.b.seal(known);
        let yes = self.b.iconst(Type::I32, 1);
        self.b.ret(&[yes]);
    }
    fn find_thread(&mut self, key: InstKey, given: &[Value], rets: &[Type]) {
        let (known, unknown) = (self.b.join(0), self.b.join(0));
        self.b.set_cold(unknown);
        let is_unknown = self.is_unknown_thread();
        self.b.branch(is_unknown, unknown, known, Hint::Unlikely);
        self.b.seal(unknown);
        let sig = kept(self.abi.sig.clone());
        let part = Part::Attaches(self.cx.p.is_called_by_the_system(key.def), sig);
        let (first, _) = self.cx.inst(InstKey { def: DefId::NONE, part, args: &[] });
        let (again, _) = self.cx.inst(key);
        let again = self.b.ins(Inst::FuncAddr(again));
        let given: Vec<Value> = given.iter().copied().chain([again]).collect();
        let r = self.b.call(Callee::Func(first), &given, rets);
        self.b.ret(&r);
        self.b.seal(known);
    }
    pub fn attaches(&mut self, for_this_call: bool) {
        let mut given: Vec<Value> = (0..self.abi.sig.params.len()).map(|i| self.b.param(i)).collect();
        let again = given.pop().unwrap();
        let rets = self.abi.sig.rets.clone();
        let mut sig = self.abi.sig.clone();
        sig.params.pop();
        self.sigs.push(sig);
        let again = Callee::Indirect(again, dream_ir::SigId(self.sigs.len() as u32 - 1));
        let (unit, truth) = (self.lay(Ty::UNIT), self.lay(Ty::BOOL));
        self.has_begun();
        let for_this_call = self.b.iconst(Type::B1, for_this_call as i64);
        let for_this_call = Operand { place: Place::Val(Vals::of(&[for_this_call])), lay: truth, mode: Mode::Read };
        let is_short = self.call_def(if self.cx.rescues() { self.cx.lang.host_attach } else { self.cx.lang.attach }, &[], vec![for_this_call], truth, None, 0);
        let is_short = self.read(is_short, truth)[0];
        let (short, lasting) = (self.b.join(0), self.b.join(0));
        self.b.set_cold(short);
        self.b.branch(is_short, short, lasting, Hint::Unlikely);
        self.b.seal(lasting);
        let r = self.b.call(again, &given, &rets);
        self.b.ret(&r);
        self.b.seal(short);
        let r = self.b.call(again, &given, &rets);
        self.call_def(self.cx.lang.detach, &[], vec![], unit, None, 0);
        self.b.ret(&r);
    }

    fn widened(&mut self, l: Lay, v: Value) -> Value {
        let ty = l.comps[0].ty;
        let signed = crate::intrin::signed(self.number_in(l));
        match ty {
            Type::B1 => self.b.cast(CastOp::Zext, Type::I32, v),
            _ if is_small(ty) => self.b.cast(if signed { CastOp::Sext } else { CastOp::Zext }, Type::I32, v),
            _ => v,
        }
    }
    pub fn narrowed(&mut self, l: Lay, v: Value) -> Value {
        match l.comps[0].ty {
            Type::B1 => {
                let byte = if self.b.ty(v) == Type::I8 { v } else { self.b.cast(CastOp::Trunc, Type::I8, v) };
                let zero = self.b.iconst(Type::I8, 0);
                self.b.cmp(Cc::Ne, byte, zero)
            }
            Type::F32 if self.b.ty(v) == Type::I64 => {
                let bits = self.b.cast(CastOp::Trunc, Type::I32, v);
                self.b.cast(CastOp::Bitcast, Type::F32, bits)
            }
            Type::F64 if self.b.ty(v) == Type::I64 => self.b.cast(CastOp::Bitcast, Type::F64, v),
            ty if is_small(ty) && ty != self.b.ty(v) => self.b.cast(CastOp::Trunc, ty, v),
            _ => v,
        }
    }
    fn number_in(&self, l: Lay) -> Ty {
        match &l.kind {
            Kind::Struct(fields) => fields.iter().find(|f| !f.lay.zero()).map_or(l.ty, |f| self.number_in(f.lay)),
            _ => l.ty,
        }
    }
    fn padded(&mut self, l: Lay) -> Addr {
        self.placed(l, WORD as u32)
    }
    fn placed(&mut self, l: Lay, align: u32) -> Addr {
        let size = l.size.next_multiple_of(WORD).max(WORD);
        Addr::slot(self.b.slot(size, l.align.max(align)))
    }
    fn lent_to_c(&mut self, l: Lay) -> Addr {
        self.placed(l, if self.cx.opts.target.os == Os::Windows { 16 } else { WORD as u32 })
    }
    fn words(&mut self, l: Lay, p: Place, pieces: &[Word], out: &mut Vec<Value>) {
        if has_length(self.cx, l.ty) {
            return out.extend(self.read(p, l).iter());
        }
        if !is_record(self.cx, l) && pieces.len() == 1 {
            let v = self.read(p, l)[0];
            let ty = self.b.ty(v);
            let v = match pieces.first() {
                Some(p) if p.ty == ty => v,
                Some(p) if p.ty == Type::I64 && ty == Type::F32 => {
                    let bits = self.b.cast(CastOp::Bitcast, Type::I32, v);
                    self.b.cast(CastOp::Zext, Type::I64, bits)
                }
                Some(p) if p.ty.is_gpr() && !ty.is_gpr() => self.b.cast(CastOp::Bitcast, p.ty, v),
                Some(p) if p.ty == Type::I8 => self.b.cast(CastOp::Zext, Type::I8, v),
                _ => self.widened(l, v),
            };
            out.push(v);
            return;
        }
        let at = self.padded(l);
        self.put(at, p, l);
        let base = self.pointer(at);
        for w in pieces {
            let v = self.b.load(w.ty, base, w.at as i32, Mem::align(1));
            out.push(if w.carried == w.ty { v } else { self.b.cast(CastOp::Zext, w.carried, v) });
        }
    }
    fn from_words(&mut self, l: Lay, pieces: &[Word], v: &[Value], dst: Option<Addr>) -> Place {
        if l.zero() {
            return Self::unit();
        }
        if has_length(self.cx, l.ty) {
            return Place::Val(Vals::of(v));
        }
        if !is_record(self.cx, l) && pieces.len() == 1 {
            let v = self.narrowed(l, v[0]);
            return Place::Val(Vals::of(&[v]));
        }
        let at = self.padded(l);
        let base = self.pointer(at);
        for (w, v) in pieces.iter().zip(v) {
            let v = if w.carried == w.ty { *v } else { self.b.cast(CastOp::Trunc, w.ty, *v) };
            self.b.store(v, base, w.at as i32, Mem::align(1));
        }
        self.taken(at, l, dst)
    }
    fn taken(&mut self, at: Addr, l: Lay, dst: Option<Addr>) -> Place {
        if l.ssa {
            return Place::Val(self.load_all(at, l));
        }
        let Some(d) = dst else { return Place::Mem(at) };
        self.copy(d, at, l, false);
        Place::Mem(d)
    }

    pub fn given(&mut self, e: ExprId, out: &mut Vec<(Place, Lay)>) {
        let parts = match self.kind(e) {
            ExprKind::Tuple(l) => l,
            _ => {
                let (p, l) = self.operand(e);
                let p = self.settle(p, l);
                if self.b.dead() {
                    return;
                }
                let (Kind::Struct(fields), TyKind::Tuple(_)) = (&l.kind, l.ty.kind()) else {
                    return self.unsupported("what a C function takes, as something else than a tuple,");
                };
                for k in 0..fields.len() as u32 {
                    out.push(self.field(p.clone(), l, k));
                }
                return;
            }
        };
        let parts: Vec<ExprId> = self.body().expr_lists[parts].to_vec();
        order::list(&parts, &mut |_, _, a| {
            let a = self.with_its_length(a);
            let l = self.lay_of(a);
            let p = self.eval(a, None);
            let p = self.settle(p, l);
            let p = if l.ssa && !self.b.dead() { Place::Val(self.read(p, l)) } else { p };
            out.push((p, l));
        });
    }

    fn with_its_length(&self, a: ExprId) -> ExprId {
        let inner = |e: ExprId, wanted: Intrinsic| match self.kind(e) {
            ExprKind::Intrinsic { op, args, .. } if op == wanted && self.cx.opts.target.is_wasm() => self.body().expr_lists[args].first().copied(),
            _ => None,
        };
        let Some(sequence) = inner(a, Intrinsic::SlicePtr) else { return a };
        inner(sequence, Intrinsic::StrBytes).unwrap_or(sequence)
    }

    pub fn call_foreign(&mut self, op: Intrinsic, args: &[ExprId], l: Lay, dst: Option<Addr>) -> Place {
        let ExprKind::Str(name) = self.kind(args[0]) else {
            self.unsupported("a C function whose name is not written out");
            return self.dead_place(l);
        };
        let manner = match op {
            Intrinsic::ForeignVariadic => Manner::Variadic,
            Intrinsic::ForeignWaits => Manner::Waits,
            _ => Manner::Plain,
        };
        if self.cx.opts.target.is_wasm() && let Some(why) = refused_by_a_host(name.as_str(), manner) {
            self.cx.error("E0900", self.b.span, why);
            self.b.trap(dream_ir::TrapCode::Unreachable);
            return self.dead_place(l);
        }
        self.call_c_with(None, name, &args[1..], manner, l, dst)
    }
    pub fn call_c_pointer(&mut self, args: &[ExprId], l: Lay, dst: Option<Addr>) -> Place {
        let f = self.scalar(args[0]);
        self.call_c_with(Some(f), dream_base::sym::EMPTY, &args[1..], Manner::Plain, l, dst)
    }
    fn call_c_with(&mut self, pointer: Option<Value>, name: Symbol, args: &[ExprId], manner: Manner, l: Lay, dst: Option<Addr>) -> Place {
        if self.has_no_c() {
            return self.dead_place(l);
        }
        let variadic = manner == Manner::Variadic;
        let mut given = vec![];
        self.given(args[0], &mut given);
        given.retain(|g| !g.1.zero());
        let fixed = variadic.then_some(given.len());
        if variadic {
            self.given(args[1], &mut given);
        }
        if self.b.dead() {
            return self.dead_place(l);
        }
        given.retain(|g| !g.1.zero());
        for (i, (p, l)) in given.iter_mut().enumerate() {
            if let TyKind::Slice(of) = l.ty.kind()
                && !self.cx.opts.target.is_wasm()
                && fixed.is_none_or(|n| i < n)
            {
                let first = self.read(p.clone(), l)[0];
                (*p, *l) = (Place::Val(Vals::of(&[first])), self.lay(Ty::ptr(of)));
            }
            if let Place::Mem(at) = *p
                && l.ty.as_adt().is_some_and(|(d, _)| self.cx.p.adts[&d].c == Some(CKind::Opaque))
            {
                (*p, *l) = (Place::Val(Vals::of(&[self.pointer(at)])), self.lay(Ty::ptr(l.ty)));
            }
        }
        if let Some(n) = fixed {
            for (p, l) in given.iter_mut().skip(n) {
                self.promote(p, l);
            }
        }
        let lays: Vec<Lay> = given.iter().map(|g| g.1).collect();
        let Some(a) = self.agreement(&lays, fixed, l) else { return self.dead_place(l) };
        let mut v = vec![];
        let returned = matches!(a.result, Way::Address).then(|| {
            let at = self.lent_to_c(l);
            v.push(self.pointer(at));
            at
        });
        let mut lent = Lent::default();
        let within = |cx: &Cx, l: Lay, passes_alone: bool| match pointers_within(cx, l.ty, DEEP) {
            0 => 0,
            n if passes_alone => n,
            _ => DEEP,
        };
        for ((p, l), way) in given.into_iter().zip(&a.args) {
            lent.add(v.len(), within(self.cx, l, !is_record(self.cx, l)), false);
            match way {
                Way::Pieces(pieces) => self.words(l, p, pieces, &mut v),
                Way::Address => {
                    let at = self.lent_to_c(l);
                    self.put(at, p, l);
                    v.push(self.pointer(at));
                }
            }
        }
        if a.sig.params.last().is_some_and(|p| p.has(Param::VECTOR_COUNT)) {
            v.push(self.b.iconst(Type::I32, a.vector_registers() as i64));
        }
        lent.add(v.len(), within(self.cx, l, !is_record(self.cx, l)), true);
        let r = self.call_c_on_stack(pointer, name, kept(a.sig.clone()), &v, manner, lent);
        match (&a.result, returned) {
            (_, Some(at)) => self.taken(at, l, dst),
            (Way::Pieces(pieces), _) => self.from_words(l, pieces, &r, dst),
            (Way::Address, None) => unreachable!("a result in memory has a place"),
        }
    }
    fn call_c_here(&mut self, pointer: Option<Value>, name: Symbol, sig: &'static Sig, v: &[Value]) -> Vals {
        let callee = match pointer {
            Some(f) => {
                self.sigs.push(sig.clone());
                Callee::Indirect(f, dream_ir::SigId(self.sigs.len() as u32 - 1))
            }
            None => Callee::Func(self.cx.inst(InstKey { def: DefId::NONE, part: Part::Import(name, sig), args: &[] }).0),
        };
        self.b.call(callee, v, &sig.rets)
    }
    fn runs_before_the_thread_is_known(&self) -> bool {
        let attach = self.cx.lang.attach;
        attach.is_some() && [0, self.fr].iter().any(|i| self.cx.p.module_of(self.frames[*i].def) == self.cx.p.module_of(attach))
    }
    fn call_c_on_stack(&mut self, pointer: Option<Value>, name: Symbol, sig: &'static Sig, v: &[Value], manner: Manner, lent: Lent) -> Vals {
        if manner == Manner::Waits && self.cx.opts.target.is_wasm() {
            return self.wait_for_page(name, sig, v);
        }
        let way = if manner == Manner::Waits { self.cx.lang.beside } else { self.cx.lang.through };
        if way.is_none() || self.cx.opts.target.form == Form::Static || name.as_str().ends_with('@') || self.runs_before_the_thread_is_known() {
            return self.call_c_here(pointer, name, sig, v);
        }
        if manner != Manner::Waits && (self.cx.opts.small || self.cx.p.defs[self.cx.p.module_of(self.frames[self.fr].def)].small) {
            return self.call_by_shim(pointer, name, sig, v);
        }
        self.call_c_from_any_stack(pointer, name, sig, v, manner, lent)
    }
    fn call_by_shim(&mut self, pointer: Option<Value>, name: Symbol, sig: &'static Sig, v: &[Value]) -> Vals {
        let (name, sig, given, rets) = match in_order_of_registers(self.cx.opts.target, sig) {
            None => (name, sig, v.iter().chain(&pointer).copied().collect(), None),
            Some((order, wide)) => {
                let f = pointer.unwrap_or_else(|| {
                    let (f, _) = self.cx.inst(InstKey { def: DefId::NONE, part: Part::Import(name, sig), args: &[] });
                    self.b.ins(Inst::FuncAddr(f))
                });
                let given: Vec<Value> = order.iter().map(|i| self.as_word(v[*i])).chain([f]).collect();
                (dream_base::sym::EMPTY, kept(wide), given, Some(&sig.rets))
            }
        };
        let (shim, _) = self.cx.inst(InstKey { def: DefId::NONE, part: Part::Through(name, sig), args: &[] });
        let r = self.b.call(Callee::Func(shim), &given, &sig.rets);
        match rets {
            None => r,
            Some(rets) => Vals::of(&rets.iter().zip(r.iter()).map(|(ty, v)| self.of_word(*ty, *v)).collect::<Vec<_>>()),
        }
    }
    fn as_word(&mut self, v: Value) -> Value {
        match self.b.f.ty(v) {
            Type::PTR => self.b.cast(CastOp::PtrToInt, Type::I64, v),
            Type::I32 if self.cx.opts.target.arch == Arch::Rv64 => self.b.cast(CastOp::Sext, Type::I64, v),
            Type::I32 => self.b.cast(CastOp::Zext, Type::I64, v),
            _ => v,
        }
    }
    fn of_word(&mut self, ty: Type, v: Value) -> Value {
        match ty {
            Type::PTR => self.b.cast(CastOp::IntToPtr, ty, v),
            Type::I8 | Type::I16 | Type::I32 => self.b.cast(CastOp::Trunc, ty, v),
            _ => v,
        }
    }
    pub fn call_through(&mut self, name: Symbol, sig: &'static Sig) {
        let given: Vec<Value> = (0..sig.params.len()).map(|k| self.b.param(k)).collect();
        let pointer = (name == dream_base::sym::EMPTY).then(|| self.b.param(given.len()));
        let r = self.call_c_from_any_stack(pointer, name, sig, &given, Manner::Plain, Lent::default());
        self.b.ret(&r);
    }
    fn call_c_from_any_stack(&mut self, pointer: Option<Value>, name: Symbol, sig: &'static Sig, v: &[Value], manner: Manner, lent: Lent) -> Vals {
        let way = if manner == Manner::Waits { self.cx.lang.beside } else { self.cx.lang.through };
        let (here, away, after) = (self.b.join(0), self.b.join(0), self.b.join(sig.rets.len()));
        self.b.set_cold(away);
        let block = self.b.ins(Inst::ThreadPtr);
        let current = self.b.load(Type::I64, block, 8 * CURRENT_WORD, Mem::natural(Type::I64));
        let owner = if manner == Manner::Waits { self.b.i64(0) } else { self.b.load(Type::I64, block, 8 * STACK_WORD, Mem::natural(Type::I64)) };
        let is_away = self.b.cmp(Cc::Ne, current, owner);
        self.b.branch(is_away, away, here, Hint::Unlikely);
        self.b.seal(away);
        let first = pointer.is_some() as usize;
        let align = sig.params.iter().map(|p| p.ty.bytes()).chain(sig.rets.iter().map(|t| t.bytes())).max().unwrap_or(8).max(8);
        let slot = self.b.slot(EACH_IN_ENV * (first + v.len() + sig.rets.len()).max(1) as u64, align);
        let at = |k: usize| Addr::slot(slot).add(EACH_IN_ENV as u32 * k as u32);
        for (k, v) in pointer.iter().chain(v).enumerate() {
            self.store(at(k), *v);
        }
        let env = self.pointer(at(0));
        let env = self.b.cast(CastOp::PtrToInt, Type::I64, env);
        let word = self.lay(Ty::USIZE);
        let given = |v: Value| Operand { place: Place::Val(Vals::of(&[v])), lay: word, mode: Mode::Read };
        let changes_itself = manner != Manner::Waits && self.cx.opts.target.os != Os::Windows;
        let part = if changes_itself { Part::AwayOnStack(name, sig) } else { Part::Away(name, sig) };
        let (thunk, thunk_sig) = self.cx.inst(InstKey { def: DefId::NONE, part, args: &[] });
        if changes_itself {
            let top = self.call_def(self.cx.lang.free_stack, &[], vec![given(owner)], word, None, 0);
            let top = self.read(top, word)[0];
            self.b.store(current, block, 8 * STACK_WORD, Mem::natural(Type::I64));
            self.b.call(Callee::Func(thunk), &[env, top], &thunk_sig.sig.rets);
            self.b.store(owner, block, 8 * STACK_WORD, Mem::natural(Type::I64));
        } else {
            let code = self.b.ins(Inst::FuncAddr(thunk));
            let code = self.b.cast(CastOp::PtrToInt, Type::I64, code);
            let answer = self.lay(if manner == Manner::Waits { Ty::BOOL } else { Ty::UNIT });
            let mut args = vec![given(code), given(env)];
            if manner == Manner::Waits {
                args.extend([lent.pointers, lent.deeper].map(|word| given(self.b.i64(word as i64))));
            }
            let done = self.call_def(way, &[], args, answer, None, 0);
            if manner == Manner::Waits {
                let done = self.read(done, answer)[0];
                let results = self.b.join(0);
                self.b.branch(done, results, here, Hint::Likely);
                self.b.seal(results);
            }
        }
        let results: Vec<Value> = sig.rets.iter().enumerate().map(|(k, ty)| self.load(at(first + v.len() + k), *ty)).collect();
        self.b.goto(after, &results);
        self.b.seal(here);
        let r = self.call_c_here(pointer, name, sig, v);
        self.b.goto(after, &r);
        self.b.seal(after)
    }
    fn wait_for_page(&mut self, name: Symbol, sig: &'static Sig, v: &[Value]) -> Vals {
        let (host_ticket, wait) = (self.cx.lang.host_ticket, self.cx.lang.wait_for_ticket);
        if host_ticket.is_none() || wait.is_none() {
            self.unsupported("a function of the page that waits");
            return sig.rets.iter().map(|t| self.zero_of(*t)).collect();
        }
        let (number, answer) = (self.lay(Ty::U32), self.lay(Ty::I32));
        let ticket = self.call_def(host_ticket, &[], vec![], number, None, 0);
        let ticket = self.read(ticket, number)[0];
        let mut begins = Sig { rets: vec![], ..sig.clone() };
        begins.params.insert(0, Param::new(Type::I32));
        let given: Vec<Value> = std::iter::once(ticket).chain(v.iter().copied()).collect();
        self.call_c_here(None, name, kept(begins), &given);
        let has_thrown = self.cx.lang.has_thrown;
        let tells = self.body().exprs.iter().any(|x| matches!(x.kind, ExprKind::Call { callee: dream_thir::Callee::Fn { def, .. }, .. } if def == has_thrown));
        let stays = self.b.iconst(Type::B1, !tells as i64);
        let waits = [(ticket, number), (stays, self.lay(Ty::BOOL))].map(|(v, lay)| Operand { place: Place::Val(Vals::of(&[v])), lay, mode: Mode::Read });
        self.call_def(wait, &[], waits.into(), answer, None, 0);
        let wide = sig.rets.first() == Some(&Type::I64);
        let (function, ty) = if wide { ("answer_wide@dream", Type::I64) } else { ("answer@dream", Type::F64) };
        let takes = Sig { conv: sig.conv, params: vec![Param::new(Type::I32)], rets: vec![ty], ..Sig::default() };
        let given = self.call_c_here(None, Symbol::intern(function), kept(takes), &[ticket])[0];
        let taken = match sig.rets.first() {
            None => return Vals::of(&[]),
            Some(&t) if t == ty => given,
            Some(&Type::F32) => self.b.cast(CastOp::FpTrunc, Type::F32, given),
            Some(&t) => {
                let whole = self.b.cast(CastOp::FpToSi, Type::I64, given);
                self.b.cast(CastOp::Trunc, t, whole)
            }
        };
        Vals::of(&[taken])
    }
    pub fn call_away(&mut self, name: Symbol, sig: &'static Sig) {
        let env = self.b.param(0);
        let env = Addr::ptr(self.b.cast(CastOp::IntToPtr, Type::PTR, env));
        let at = |k: usize| env.add(EACH_IN_ENV as u32 * k as u32);
        let pointer = (name == dream_base::sym::EMPTY).then(|| self.load(at(0), Type::PTR));
        let first = pointer.is_some() as usize;
        let given: Vec<Value> = sig.params.iter().enumerate().map(|(k, p)| self.load(at(first + k), p.ty)).collect();
        let r = self.call_c_here(pointer, name, sig, &given);
        for (k, v) in r.iter().enumerate() {
            self.store(at(first + given.len() + k), *v);
        }
        let zero = self.b.i64(0);
        self.b.ret(&[zero]);
    }
    fn promote(&mut self, p: &mut Place, l: &mut Lay) {
        if l.ty == Ty::F32 {
            let v = self.read(*p, l)[0];
            let v = self.b.cast(CastOp::FpExt, Type::F64, v);
            (*p, *l) = (Place::Val(Vals::of(&[v])), self.lay(Ty::F64));
        }
    }

    pub fn own_place(&mut self, args: &[ExprId], l: Lay) -> Place {
        let ExprKind::Str(words) = self.kind(args[0]) else {
            self.unsupported("an own variable whose name is not written out");
            return self.dead_place(l);
        };
        let def = self.frames[self.fr].def;
        let path = self.cx.p.path(def);
        let pointer = |v| Place::Val(Vals::of(&[v]));
        if self.cx.is_child {
            let sig = Sig { rets: [self.cx.pointer()].into_iter().collect(), ..Sig::default() };
            let name = Symbol::intern(&format!("{path}@{OWN_VARIABLES}"));
            let r = self.call_c_here(None, name, kept(sig), &[]);
            return pointer(r[0]);
        }
        let TyKind::Ptr(ty) = l.ty.kind() else { unreachable!("an own variable is a place") };
        let value = self.lay(ty);
        let words: Vec<&str> = words.as_str().split('|').collect();
        let [is_pub, symbol, of_thread, weak, align, section] = words[..] else { unreachable!("the parser writes six words") };
        let of_thread = !of_thread.is_empty();
        let is_seen = !is_pub.is_empty() && self.cx.opts.target.form == Form::Library;
        let problem = if is_seen && of_thread {
            Some(("C cannot see a variable of a thread of Dream".to_string(), Some("write a `pub foreign fn` that gives its value or its address")))
        } else if of_thread && self.cx.opts.target.is_bare() {
            Some(("a program without a system has no threads, so no variable of a thread".to_string(), Some("leave out `@thread`")))
        } else if !section.is_empty() && !is_seen {
            Some(("only a variable that a library shows to C can stand in a section of its own".to_string(), Some("write `pub foreign let` and build a static library")))
        } else if value.zero() {
            Some((format!("`{}` takes no memory, so it has no address", self.cx.p.ty_str(ty)), None))
        } else {
            None
        };
        if let Some((what, advice)) = problem {
            self.refuse_foreign("E0909", self.cx.p.defs[def].span, what, advice);
            return self.dead_place(l);
        }
        let Some(first) = crate::consts::global_of(self.cx, (def, &[], args[1].0), ty, self.b.span) else {
            self.errors += 1;
            self.b.trap(dream_ir::TrapCode::Unreachable);
            return self.dead_place(l);
        };
        let mut g = self.cx.t.globals.lock().unwrap().list[first.0 as usize].clone();
        if of_thread && !g.relocs.is_empty() {
            self.refuse_foreign("E0909", self.cx.p.defs[def].span, "the first value of a variable of a thread cannot hold an address".into(), Some("begin with `None` or 0 and fill it at the first use"));
            return self.dead_place(l);
        }
        if g.relocs.is_empty() && g.data.iter().all(|b| *b == 0) {
            g.zeroed += g.data.len() as u64;
            g.data.clear();
        }
        g.align_log2 = g.align_log2.max(align.parse::<u32>().map_or(0, |a| a.trailing_zeros() as u8));
        g.writable = true;
        g.name = OwnPlace { symbol: if is_seen { symbol } else { "" }, section, is_weak: !weak.is_empty(), of_thread }.name(&path);
        let g = self.cx.global(g);
        if is_seen {
            let cell = self.cx.global(Global { name: format!("place.{path}"), data: vec![0; 8], align_log2: 3, writable: true, relocs: vec![(0, Sym::Global(g), 0)], ..Global::default() });
            let cell = self.b.ins(Inst::GlobalAddr(cell, 0));
            let p = self.b.load(Type::PTR, cell, 0, Mem::natural(Type::PTR));
            return pointer(p);
        }
        let p = self.b.ins(Inst::GlobalAddr(g, 0));
        if !of_thread || self.cx.opts.target.is_wasm() {
            return pointer(p);
        }
        let block = self.b.ins(Inst::ThreadPtr);
        let away = self.b.load(Type::I64, block, 8 * AREA_WORD, Mem::natural(Type::I64));
        let p = self.b.cast(CastOp::PtrToInt, Type::I64, p);
        let p = self.b.bin(BinOp::Add, p, away);
        let p = self.b.cast(CastOp::IntToPtr, Type::PTR, p);
        pointer(p)
    }
    pub fn own_places_of_threads(&mut self) -> Place {
        let start = self.cx.global(Global { name: THREAD_START.into(), writable: true, ..Global::default() });
        let sizes = self.cx.global(Global { name: THREAD_SIZES.into(), data: vec![0; 16], align_log2: 3, writable: true, ..Global::default() });
        let places = [start, sizes].map(|g| self.b.ins(Inst::GlobalAddr(g, 0)));
        Place::Val(Vals::of(&places))
    }
    pub fn place_of_c(&mut self, args: &[ExprId], l: Lay) -> Place {
        let ExprKind::Str(name) = self.kind(args[0]) else {
            self.unsupported("a C variable whose name is not written out");
            return self.dead_place(l);
        };
        if let Some((selector, SELECTORS)) = name.as_str().split_once('@') {
            if !self.cx.opts.target.os.is_apple() {
                self.cx.error_of_a_program("E0900", self.b.span, "only macOS has the runtime of Objective-C".to_string());
            }
            let g = self.cx.global(Global { name: format!("{SELECTOR_PREFIX}{selector}"), data: vec![0; 8], align_log2: 3, writable: true, ..Global::default() });
            return Place::Val(Vals::of(&[self.b.ins(Inst::GlobalAddr(g, 0))]));
        }
        if let Some((cell, CELLS_OF_JAVA)) = name.as_str().split_once('@') {
            if self.cx.opts.target.os != Os::Android {
                self.cx.error_of_a_program("E0900", self.b.span, "only Android has the runtime of Java".to_string());
            }
            let g = self.cx.global(Global { name: format!("java.{cell}"), data: vec![0; 8], align_log2: 3, writable: true, ..Global::default() });
            return Place::Val(Vals::of(&[self.b.ins(Inst::GlobalAddr(g, 0))]));
        }
        self.place_of_import(name)
    }
    fn place_of_import(&mut self, name: Symbol) -> Place {
        if self.has_no_c() {
            return Place::Val(Vals::dead(1));
        }
        let sig = Sig { conv: conv_of(self.cx.opts.target), ..Sig::default() };
        let (f, _) = self.cx.inst(InstKey { def: DefId::NONE, part: Part::Import(name, kept(sig)), args: &[] });
        if self.cx.opts.target.os == Os::Windows {
            return Place::Val(Vals::of(&[self.b.ins(Inst::FuncAddr(f))]));
        }
        let g = self.cx.global(Global { name: format!("place.{name}"), data: vec![0; 8], align_log2: 3, writable: true, relocs: vec![(0, Sym::Func(f), 0)], ..Global::default() });
        let p = self.b.ins(Inst::GlobalAddr(g, 0));
        Place::Val(Vals::of(&[self.b.load(Type::PTR, p, 0, Mem::natural(Type::PTR))]))
    }
}
