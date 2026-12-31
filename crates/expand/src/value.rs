use crate::compile::Func;
use crate::declared::ItemInfo;
use crate::iter::IterState;
use crate::world::{ItemRef, ModId};
use dream_ast::{Token, TokenKind, VariantShape};
use dream_base::{FxHashMap, Span, Symbol};
use dream_parse::word;
use std::cell::{Cell, OnceCell, RefCell};
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum IntTy {
    Lit,
    I8,
    I16,
    I32,
    I64,
    Isize,
    U8,
    U16,
    U32,
    U64,
    Usize,
}
impl IntTy {
    pub fn named(s: &str) -> Option<IntTy> {
        Some(match s {
            "i8" => IntTy::I8,
            "i16" => IntTy::I16,
            "i32" => IntTy::I32,
            "i64" => IntTy::I64,
            "isize" => IntTy::Isize,
            "u8" => IntTy::U8,
            "u16" => IntTy::U16,
            "u32" => IntTy::U32,
            "u64" => IntTy::U64,
            "usize" => IntTy::Usize,
            _ => return None,
        })
    }
    pub fn name(self) -> &'static str {
        match self {
            IntTy::Lit | IntTy::I64 => "i64",
            IntTy::I8 => "i8",
            IntTy::I16 => "i16",
            IntTy::I32 => "i32",
            IntTy::Isize => "isize",
            IntTy::U8 => "u8",
            IntTy::U16 => "u16",
            IntTy::U32 => "u32",
            IntTy::U64 => "u64",
            IntTy::Usize => "usize",
        }
    }
    pub fn symbol(self) -> Symbol {
        use dream_base::sym;
        match self {
            IntTy::Lit | IntTy::I64 => sym::I64,
            IntTy::I8 => sym::I8,
            IntTy::I16 => sym::I16,
            IntTy::I32 => sym::I32,
            IntTy::Isize => sym::ISIZE,
            IntTy::U8 => sym::U8,
            IntTy::U16 => sym::U16,
            IntTy::U32 => sym::U32,
            IntTy::U64 => sym::U64,
            IntTy::Usize => sym::USIZE,
        }
    }
    pub fn bits(self) -> u32 {
        match self {
            IntTy::I8 | IntTy::U8 => 8,
            IntTy::I16 | IntTy::U16 => 16,
            IntTy::I32 | IntTy::U32 => 32,
            IntTy::Isize | IntTy::Usize => dream_base::word::bits(),
            IntTy::Lit | IntTy::I64 | IntTy::U64 => 64,
        }
    }
    pub fn signed(self) -> bool {
        matches!(self, IntTy::Lit | IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::Isize)
    }
    pub fn min(self) -> i128 {
        if self.signed() { -(1i128 << (self.bits() - 1)) } else { 0 }
    }
    pub fn max(self) -> i128 {
        if self.signed() { (1i128 << (self.bits() - 1)) - 1 } else { (1i128 << self.bits()) - 1 }
    }
    pub fn holds(self, v: i128) -> bool {
        v >= self.min() && v <= self.max()
    }
    pub fn truncate(self, v: i128) -> i128 {
        let m = v & ((1i128 << self.bits()) - 1);
        if self.signed() && m > self.max() { m - (1i128 << self.bits()) } else { m }
    }
}

const GIVEN: [IntTy; 10] = [IntTy::I8, IntTy::I16, IntTy::I32, IntTy::I64, IntTy::Isize, IntTy::U8, IntTy::U16, IntTy::U32, IntTy::U64, IntTy::Usize];
const HELD_BY_ALL: std::ops::RangeInclusive<i128> = 0..=i8::MAX as i128;

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct IntTys(u16);
impl IntTys {
    pub const NONE: IntTys = IntTys(0);
    pub fn has(self, t: IntTy) -> bool {
        self.0 >> t as u16 & 1 != 0
    }
    pub fn and(self, other: IntTys) -> IntTys {
        IntTys(self.0 | other.0)
    }
    pub fn which(mut is_one: impl FnMut(IntTy) -> bool) -> IntTys {
        IntTys(GIVEN.iter().filter(|t| is_one(**t)).fold(0, |all, t| all | 1 << *t as u16))
    }
    pub fn too_small(v: i128) -> IntTys {
        if HELD_BY_ALL.contains(&v) { IntTys::NONE } else { IntTys::which(|t| !t.holds(v)) }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Int {
    pub bits: i64,
    pub ty: IntTy,
    pub differs_in: IntTys,
}
impl PartialEq for Int {
    fn eq(&self, other: &Int) -> bool {
        self.bits == other.bits && self.ty == other.ty
    }
}
impl Eq for Int {}
impl Int {
    #[inline]
    pub fn wide(self) -> i128 {
        if self.ty.signed() { self.bits as i128 } else { self.bits as u64 as i128 }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FloatTy {
    Lit,
    F16,
    F32,
    F64,
}
impl FloatTy {
    pub fn named(s: &str) -> Option<FloatTy> {
        Some(match s {
            "f16" => FloatTy::F16,
            "f32" => FloatTy::F32,
            "f64" => FloatTy::F64,
            _ => return None,
        })
    }
    pub fn name(self) -> &'static str {
        match self {
            FloatTy::F16 => "f16",
            FloatTy::F32 => "f32",
            _ => "f64",
        }
    }
    pub fn symbol(self) -> Symbol {
        Symbol::intern(self.name())
    }
    pub fn nearest(self, v: f64) -> f64 {
        match self {
            FloatTy::F16 => dream_base::half::nearest(v),
            FloatTy::F32 => v as f32 as f64,
            _ => v,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Float {
    pub v: f64,
    pub ty: FloatTy,
    pub differs_in_f32: bool,
    pub differs_in_f16: bool,
}
impl Float {
    pub fn new(v: f64, ty: FloatTy) -> Float {
        Float { v: ty.nearest(v), ty, differs_in_f32: false, differs_in_f16: false }
    }
    pub fn literal(bits: u64, noted: u32, ty: FloatTy) -> Value {
        let v = f64::from_bits(bits);
        Value::float(
            match ty {
                FloatTy::F16 => dream_base::half::to_f64(dream_base::half::half_of(v, noted)),
                FloatTy::F32 => dream_base::half::single_of(v, noted) as f64,
                _ => v,
            },
            ty,
        )
    }
    pub fn differs_in(self, ty: FloatTy) -> bool {
        ty == FloatTy::F32 && self.differs_in_f32 || ty == FloatTy::F16 && self.differs_in_f16
    }
    pub fn bits(self) -> Value {
        match self.ty {
            FloatTy::F16 => Value::typed(dream_base::half::from_f64(self.v) as i128, IntTy::U16),
            FloatTy::F32 => Value::typed((self.v as f32).to_bits() as i128, IntTy::U32),
            _ => Value::typed(self.v.to_bits() as i128, IntTy::U64),
        }
    }
    pub fn text(self, whole: bool) -> String {
        const MOST_BEFORE_POINT: i32 = 17;
        const MOST_ZEROS_AFTER_POINT: i32 = 4;
        let sign = if self.v.is_sign_negative() { "-" } else { "" };
        if self.v.is_nan() {
            return "nan".into();
        }
        if self.v.is_infinite() {
            return format!("{sign}inf");
        }
        let end = if whole { ".0" } else { "" };
        if self.v == 0.0 {
            return format!("{sign}0{end}");
        }
        let short = Float { v: self.v.abs(), ..self }.scientific();
        let (mantissa, exponent) = short.split_once('e').unwrap();
        let digits = mantissa.replace('.', "");
        let (count, point) = (digits.len() as i32, exponent.parse::<i32>().unwrap() + 1);
        if point > MOST_BEFORE_POINT || point < -MOST_ZEROS_AFTER_POINT {
            format!("{sign}{short}")
        } else if count <= point {
            format!("{sign}{digits}{}{end}", "0".repeat((point - count) as usize))
        } else if point <= 0 {
            format!("{sign}0.{}{digits}", "0".repeat(-point as usize))
        } else {
            format!("{sign}{}.{}", &digits[..point as usize], &digits[point as usize..])
        }
    }
    pub fn scientific(self) -> String {
        if self.ty == FloatTy::F16 {
            return dream_base::half::shortest(dream_base::half::from_f64(self.v));
        }
        let single = self.ty == FloatTy::F32;
        let short = if single { format!("{:e}", self.v as f32) } else { format!("{:e}", self.v) };
        let places = short.split_once('e').map_or(0, |(m, _)| m.bytes().filter(u8::is_ascii_digit).count().saturating_sub(1));
        let even = format!("{:.places$e}", self.v);
        let same = if single { even.parse() == Ok(self.v as f32) } else { even.parse() == Ok(self.v) };
        if same { even } else { short }
    }
}

thread_local!(static COPIED: Cell<i64> = const { Cell::new(0) });

pub fn live_copies() -> i64 {
    COPIED.get()
}

pub trait Weighed {
    fn weight(&self) -> usize;
}
impl Weighed for String {
    fn weight(&self) -> usize {
        self.len()
    }
}
impl<T> Weighed for Vec<T> {
    fn weight(&self) -> usize {
        self.len() * size_of::<T>()
    }
}
impl Weighed for Map {
    fn weight(&self) -> usize {
        self.entries.len() * MAP_ENTRY
    }
}

pub const MAP_ENTRY: usize = 192;

#[derive(Default)]
pub struct Held<T> {
    all: T,
    copied: usize,
}
impl<T> Held<T> {
    pub fn new(all: T) -> Rc<Held<T>> {
        Rc::new(Held { all, copied: 0 })
    }
}
impl<T: Weighed> Held<T> {
    fn copy(all: T) -> Rc<Held<T>> {
        let copied = all.weight();
        COPIED.set(COPIED.get() + copied as i64);
        Rc::new(Held { all, copied })
    }
}
impl<T: Weighed + Clone> Clone for Held<T> {
    fn clone(&self) -> Held<T> {
        let copied = self.all.weight();
        COPIED.set(COPIED.get() + copied as i64);
        Held { all: self.all.clone(), copied }
    }
}
impl<T> Drop for Held<T> {
    fn drop(&mut self) {
        if self.copied > 0 {
            COPIED.set(COPIED.get() - self.copied as i64);
        }
    }
}
impl<T> std::ops::Deref for Held<T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        &self.all
    }
}
impl<T> std::ops::DerefMut for Held<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.all
    }
}

#[derive(Clone)]
pub struct Str {
    pub rc: Rc<Held<String>>,
    pub lo: u32,
    pub hi: u32,
}
impl Str {
    pub fn new(s: impl Into<String>) -> Str {
        let s = s.into();
        Str { lo: 0, hi: s.len() as u32, rc: Held::new(s) }
    }
    #[inline]
    pub fn as_str(&self) -> &str {
        &self.rc[self.lo as usize..self.hi as usize]
    }
    pub fn len(&self) -> usize {
        (self.hi - self.lo) as usize
    }
    pub fn sub(&self, lo: usize, hi: usize) -> Str {
        Str { rc: self.rc.clone(), lo: self.lo + lo as u32, hi: self.lo + hi as u32 }
    }
    pub fn of(&self, part: &str) -> Str {
        let lo = part.as_ptr() as usize - self.as_str().as_ptr() as usize;
        self.sub(lo, lo + part.len())
    }
    pub fn owned(&mut self) -> &mut String {
        if self.lo != 0 || self.hi as usize != self.rc.len() {
            *self = Str { lo: 0, hi: self.hi - self.lo, rc: Held::copy(self.as_str().to_owned()) };
        }
        &mut *Rc::make_mut(&mut self.rc)
    }
    pub fn edit<T>(&mut self, f: impl FnOnce(&mut String) -> T) -> T {
        let r = f(self.owned());
        self.hi = self.rc.len() as u32;
        r
    }
}

#[derive(Clone)]
pub struct List {
    pub rc: Rc<Held<Vec<Value>>>,
    pub lo: u32,
    pub hi: u32,
    pub code: bool,
}
impl List {
    pub fn new(v: Vec<Value>) -> List {
        List { lo: 0, hi: v.len() as u32, rc: Held::new(v), code: false }
    }
    #[inline]
    pub fn items(&self) -> &[Value] {
        &self.rc[self.lo as usize..self.hi as usize]
    }
    pub fn len(&self) -> usize {
        (self.hi - self.lo) as usize
    }
    pub fn sub(&self, lo: usize, hi: usize) -> List {
        List { rc: self.rc.clone(), lo: self.lo + lo as u32, hi: self.lo + hi as u32, code: self.code }
    }
    pub fn owned(&mut self) -> &mut Vec<Value> {
        if self.lo != 0 || self.hi as usize != self.rc.len() {
            *self = List { code: self.code, lo: 0, hi: self.hi - self.lo, rc: Held::copy(self.items().to_vec()) };
        }
        &mut *Rc::make_mut(&mut self.rc)
    }
    pub fn edit<T>(&mut self, f: impl FnOnce(&mut Vec<Value>) -> T) -> T {
        let r = f(self.owned());
        self.hi = self.rc.len() as u32;
        r
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct AdtId(pub u32);
impl AdtId {
    pub const OPTION: AdtId = AdtId(0);
    pub const RESULT: AdtId = AdtId(1);
    pub const ORDERING: AdtId = AdtId(2);
    pub const ERROR: AdtId = AdtId(3);
    pub const TOKEN_KIND: AdtId = AdtId(4);
    pub const TYPE_KIND: AdtId = AdtId(5);
    pub const RANGE: AdtId = AdtId(6);
    pub const ITEM_KIND: AdtId = AdtId(7);
    pub const PASSING: AdtId = AdtId(8);
}

#[derive(Clone)]
pub struct Record {
    pub adt: AdtId,
    pub fields: Vec<Value>,
}
#[derive(Clone)]
pub struct Variant {
    pub adt: AdtId,
    pub name: Symbol,
    pub fields: Option<Rc<Vec<Value>>>,
}

pub const FEW_PIECES: usize = 8;

#[derive(Clone, Copy, Default)]
pub struct Lead {
    pub nl: bool,
    pub ws: bool,
}
#[derive(Clone)]
pub enum Piece {
    Token(Token),
    Quoted(Token),
    Slice(Tokens, Lead),
    Code(Code, Lead),
    Part(Code, Lead),
}

impl Piece {
    pub fn led_by(&self, lead: Lead) -> Piece {
        let Lead { nl, ws } = lead;
        match self {
            Piece::Token(t) => Piece::Token(Token { nl, ws, ..*t }),
            Piece::Quoted(t) => Piece::Quoted(Token { nl, ws, ..*t }),
            Piece::Slice(ts, _) => Piece::Slice(ts.clone(), lead),
            Piece::Code(c, _) => Piece::Code(c.clone(), lead),
            Piece::Part(c, _) => Piece::Part(c.clone(), lead),
        }
    }
    fn own_lead(&self) -> Lead {
        match self {
            Piece::Token(t) => Lead { nl: t.nl, ws: t.ws },
            Piece::Slice(ts, _) => {
                let (at, all) = (ts.lo as usize, &ts.rc.tokens);
                match (all.get(at), at.checked_sub(1).map(|i| all[i].kind)) {
                    (Some(t), Some(before)) if !before.is_open() => Lead { nl: t.nl && !continues(before) && !matches!(before, TokenKind::Comma | TokenKind::Semi), ws: t.ws },
                    _ => Lead { nl: false, ws: true },
                }
            }
            Piece::Part(c, _) => c.rc.first().map_or(Lead::default(), Piece::own_lead),
            Piece::Quoted(_) | Piece::Code(..) => Lead { nl: false, ws: true },
        }
    }
    fn ends_in_a_quote(&self) -> bool {
        match self {
            Piece::Quoted(_) => true,
            Piece::Code(c, _) | Piece::Part(c, _) => c.rc.last().is_some_and(Piece::ends_in_a_quote),
            _ => false,
        }
    }
}

#[derive(Clone, Copy, Default, Debug)]
pub struct Shape {
    pub operator: bool,
    pub sequence: bool,
    pub some: bool,
    partial: bool,
    torn: bool,
    depth: u32,
    last: Option<TokenKind>,
    after_word: bool,
    pub tokens: u32,
}
impl Shape {
    pub fn add(&mut self, t: &Token, next: Option<&Token>) {
        use TokenKind::*;
        let k = t.kind;
        let first = !self.some;
        self.some = true;
        self.tokens = self.tokens.saturating_add(1);
        self.partial |= first && (continues(k) && !matches!(k, Pipe | PipePipe) || matches!(k, Dot | Question | Lt | Gt));
        let after_word = std::mem::replace(&mut self.after_word, k == Ident && opens_a_value(t.sym()));
        if k.is_close() {
            self.torn |= self.depth == 0;
            self.depth = self.depth.saturating_sub(1);
            self.last = Some(k);
            return;
        }
        if self.depth == 0 {
            let member = self.last == Some(Dot);
            self.sequence |= match k {
                Comma | Semi | Colon | FatArrow => true,
                KwLet | KwVar | KwReturn | KwBreak | KwContinue | KwFail | KwYield | KwDefer | KwAssert | KwAssume | KwProvide | KwFn | KwStruct | KwEnum | KwTrait | KwService | KwImpl | KwUse | KwPub | KwConst | KwComptime | KwGhost | KwMacro
                | KwType | At | KwNeeds | KwFails | KwRequires | KwEnsures | KwWhere | KwMut => !member,
                Eq | PlusEq | MinusEq | StarEq | SlashEq | PercentEq | AmpEq | PipeEq | CaretEq | ShlEq | ShrEq | PlusWEq | MinusWEq | StarWEq | PlusSEq | MinusSEq => true,
                KwIf if self.last.is_some_and(ends_a_value) && !after_word => true,
                _ => t.nl && !first && !continues(k) && !self.last.is_some_and(continues),
            };
            self.operator |= match k {
                Lt | Gt => t.ws && next.is_none_or(|n| n.ws),
                Minus | Tilde | KwAs | KwIs | KwCatch | KwElse | KwIf | KwMatch | KwLoop | KwMove => !member,
                Bang => t.ws || !matches!(self.last, Some(Ident)),
                LBrace => self.last == Some(Ident),
                k => continues(k),
            };
        }
        if k.is_open() {
            self.depth += 1;
        }
        self.last = Some(k);
    }
    fn join(&mut self, inner: &Shape, lead: Lead, grouped: bool) {
        if !inner.some {
            return;
        }
        if self.depth == 0 {
            self.sequence |= inner.sequence || lead.nl && self.some && !self.last.is_some_and(continues);
            self.operator |= inner.operator && !grouped;
            self.partial |= inner.partial && !self.some;
        }
        self.some = true;
        self.tokens = self.tokens.saturating_add(inner.tokens);
        self.after_word = inner.after_word && !grouped;
        self.last = Some(if grouped { TokenKind::GroupClose } else { inner.last.unwrap_or(TokenKind::GroupClose) });
    }
    fn is_whole(&self) -> bool {
        self.depth == 0 && !self.torn
    }
    pub fn group(&self) -> bool {
        let is_open_ended = |k| continues(k) || matches!(k, TokenKind::Dot | TokenKind::Minus | TokenKind::Bang | TokenKind::Tilde);
        self.operator && !self.sequence && !self.partial && self.is_whole() && !self.last.is_some_and(is_open_ended)
    }
    fn groups(&self, inner: &Shape, lead: Lead) -> bool {
        inner.group() && (lead.nl || self.after_word || !self.last.is_some_and(ends_a_value))
    }
}
pub fn goes_on(before: &Token) -> bool {
    ends_a_value(before.kind) && !(before.kind == TokenKind::Ident && opens_a_value(before.sym()))
}
fn ends_a_value(k: TokenKind) -> bool {
    use TokenKind::*;
    matches!(k, Ident | Int | Float | Str | StrTail | ByteStr | Char | Byte | KwTrue | KwFalse | RParen | RBracket | GroupClose)
}
fn opens_a_value(s: Symbol) -> bool {
    [word::EXPECT, word::VIEW, word::BY, word::ANY, word::ONCE].contains(&s)
}
fn continues(k: TokenKind) -> bool {
    use TokenKind::*;
    matches!(
        k,
        Plus | Star | Slash | Percent | PlusW | MinusW | StarW | PlusS | MinusS | Shl | Shr | ShlW | ShrW | Amp | Pipe | Caret | AmpAmp | PipePipe | EqEq | Ne | Le | Ge | DotDot | DotDotEq | KwImplies | KwAs | KwIs | KwCatch | KwElse
    )
}

#[derive(Clone, Default)]
pub struct Code {
    pub rc: Rc<Held<Vec<Piece>>>,
    pub shape: Shape,
}
impl Code {
    pub fn new(p: Vec<Piece>) -> Code {
        let mut shape = Shape::default();
        for (i, x) in p.iter().enumerate() {
            shape_of(&mut shape, x, p.get(i + 1));
        }
        Code { rc: Held::new(p), shape }
    }
    pub fn token(t: Token) -> Code {
        Code::new(vec![Piece::Quoted(t)])
    }
    pub fn is_empty(&self) -> bool {
        !self.shape.some
    }
    pub fn push(&mut self, p: Piece) {
        shape_of(&mut self.shape, &p, None);
        Rc::make_mut(&mut self.rc).push(p);
    }
    pub fn is_apart(&self) -> bool {
        self.shape.is_whole() && !matches!(self.rc.first(), Some(Piece::Code(..) | Piece::Part(..)))
    }
    pub fn append(&mut self, more: Code) {
        use TokenKind::*;
        let Some(first) = more.rc.first().filter(|_| !more.is_empty()) else { return };
        if self.is_empty() {
            *self = more;
            return;
        }
        let mut lead = first.own_lead();
        lead.nl &= !(matches!(self.shape.last, Some(KwReturn | KwBreak | KwYield)) && self.rc.last().is_some_and(Piece::ends_in_a_quote));
        if more.rc.len() > FEW_PIECES {
            return self.push(Piece::Part(more, lead));
        }
        for (i, p) in more.rc.iter().enumerate() {
            let p = if i == 0 { p.led_by(lead) } else { p.clone() };
            shape_of(&mut self.shape, &p, more.rc.get(i + 1));
            Rc::make_mut(&mut self.rc).push(p);
        }
    }
}
fn shape_of(shape: &mut Shape, p: &Piece, next: Option<&Piece>) {
    match p {
        Piece::Token(t) | Piece::Quoted(t) => {
            let next = match next {
                Some(Piece::Token(n) | Piece::Quoted(n)) => Some(n),
                _ => None,
            };
            shape.add(t, next)
        }
        Piece::Slice(ts, lead) => {
            let all = shape.tokens.saturating_add(ts.items().len() as u32);
            let items = ts.items();
            let mut i = 0;
            while i < items.len() {
                let t = if i == 0 { Token { nl: lead.nl, ws: lead.ws, ..items[0] } } else { items[i] };
                shape.add(&t, items.get(i + 1));
                let close = if t.kind.is_open() { ts.close_of(i) } else { i };
                i = if close > i && close < items.len() { close } else { i + 1 };
            }
            shape.tokens = all;
        }
        Piece::Code(c, lead) if c.shape.is_whole() => {
            let grouped = shape.groups(&c.shape, *lead);
            shape.join(&c.shape, *lead, grouped);
            shape.tokens = shape.tokens.saturating_add(2);
        }
        Piece::Part(c, lead) if shape.depth == 0 && c.is_apart() => shape.join(&c.shape, *lead, false),
        Piece::Code(c, lead) | Piece::Part(c, lead) => {
            for (i, p) in c.rc.iter().enumerate() {
                let next = c.rc.get(i + 1);
                if i == 0 { shape_of(shape, &p.led_by(*lead), next) } else { shape_of(shape, p, next) }
            }
        }
    }
}

pub struct TokenText {
    pub tokens: Vec<Token>,
    pub end: Span,
    pub is_apart: bool,
    in_order: OnceCell<Vec<u32>>,
    starts: OnceCell<Vec<u32>>,
}
impl TokenText {
    pub fn new(tokens: Vec<Token>, end: Span) -> TokenText {
        TokenText { tokens, end, is_apart: false, in_order: OnceCell::new(), starts: OnceCell::new() }
    }
    pub fn with(&self, tokens: Vec<Token>) -> TokenText {
        TokenText { is_apart: self.is_apart, ..TokenText::new(tokens, self.end) }
    }
    pub fn apart(tokens: Vec<Token>, end: Span) -> TokenText {
        TokenText { is_apart: true, ..TokenText::new(tokens, end) }
    }
    pub fn in_order_until(&self, i: usize) -> usize {
        let ends = self.in_order.get_or_init(|| {
            let mut ends = vec![self.tokens.len() as u32; self.tokens.len()];
            for i in (1..self.tokens.len()).rev() {
                ends[i - 1] = if self.tokens[i - 1].hi <= self.tokens[i].lo { ends[i] } else { i as u32 };
            }
            ends
        });
        ends[i] as usize
    }
    pub fn start(&self, i: usize) -> usize {
        let starts = self.starts.get_or_init(|| {
            let (mut text, mut starts) = (String::new(), Vec::with_capacity(self.tokens.len()));
            let mut at = 0;
            for (i, t) in self.tokens.iter().enumerate() {
                at += (i > 0 && (t.nl || t.ws)) as u32;
                starts.push(at);
                text.clear();
                dream_base::written::write_token(&mut text, t);
                at += text.len() as u32;
            }
            starts
        });
        starts[i] as usize
    }
}
#[derive(Clone)]
pub struct Tokens {
    pub rc: Rc<TokenText>,
    pub lo: u32,
    pub hi: u32,
}
impl Tokens {
    pub fn items(&self) -> &[Token] {
        &self.rc.tokens[self.lo as usize..self.hi as usize]
    }
    pub fn sub(&self, lo: usize, hi: usize) -> Tokens {
        Tokens { rc: self.rc.clone(), lo: self.lo + lo as u32, hi: self.lo + hi as u32 }
    }
    pub fn close_of(&self, i: usize) -> usize {
        self.items()[i].close_index().saturating_sub(self.lo as usize).min(self.items().len())
    }
    pub fn span(&self) -> Span {
        match self.items() {
            [] => self.rc.tokens.get(self.lo as usize).map_or(self.rc.end, |t| Span::new(t.lo, t.lo + 1)),
            [a, .., b] => a.span().to(b.span()),
            [a] => a.span(),
        }
    }
}

#[derive(Clone)]
pub struct Scope {
    pub module: ModId,
    pub generics: Rc<[Symbol]>,
}
pub struct TypeInfo {
    pub name: Symbol,
    pub scope: Scope,
    pub item: Option<ItemRef>,
    pub through: Vec<ItemRef>,
    pub own: Option<Rc<ItemInfo>>,
    pub args: Vec<Value>,
    pub code: Tokens,
    pub span: Span,
}
impl TypeInfo {
    pub fn home(&self) -> ModId {
        self.through.first().copied().or(self.item).map_or(self.scope.module, |r| ModId(r.file))
    }
}
pub struct FieldInfo {
    pub name: Symbol,
    pub index: u32,
    pub ty: Value,
    pub default: Value,
    pub attrs: Value,
    pub span: Span,
}
pub struct VariantInfo {
    pub name: Symbol,
    pub index: u32,
    pub fields: Value,
    pub shape: VariantShape,
    pub attrs: Value,
    pub span: Span,
}
pub struct ParamInfo {
    pub name: Token,
    pub mode: TokenKind,
    pub ty: Value,
    pub default: Value,
}
pub struct AttrInfo {
    pub name: Symbol,
    pub args: Tokens,
    pub span: Span,
}

pub struct Closure {
    pub func: Rc<Func>,
    pub frame: u32,
    pub serial: u64,
    pub captured: Vec<(u32, Value)>,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Key {
    Unit,
    Bool(bool),
    Char(u32),
    Int(i128),
    Str(String),
    List(Vec<Key>),
    Variant(Symbol, Vec<Key>),
}
#[derive(Clone, Default)]
pub struct Map {
    pub index: FxHashMap<Key, u32>,
    pub entries: Vec<Option<(Value, Value)>>,
    pub live: u32,
}

#[derive(Clone, Default)]
pub enum Value {
    #[default]
    Unit,
    Bool(bool),
    Char(u32),
    Int(Int),
    Float(Float),
    Span(Span),
    Str(Str),
    List(List),
    Tuple(Rc<Vec<Value>>),
    Struct(Rc<Record>),
    Enum(Variant),
    Func(Rc<Func>),
    Closure(Rc<Closure>),
    Type(Rc<TypeInfo>),
    Field(Rc<FieldInfo>),
    VariantInfo(Rc<VariantInfo>),
    Attr(Rc<AttrInfo>),
    Item(Rc<ItemInfo>),
    Param(Rc<ParamInfo>),
    Module(ModId),
    Code(Code),
    Tokens(Tokens),
    Token(Rc<Token>),
    Parser(Rc<Tokens>),
    Iter(Rc<RefCell<IterState>>),
    Map(Rc<Held<Map>>),
    Set(Rc<Held<Map>>),
    At(Rc<crate::eval::Place>),
}

impl Value {
    pub fn store(&self) -> (usize, usize) {
        match self {
            Value::Str(s) => (Rc::as_ptr(&s.rc) as usize, s.len() / 16),
            Value::List(l) => (Rc::as_ptr(&l.rc) as usize, l.len()),
            Value::Map(m) | Value::Set(m) => (Rc::as_ptr(m) as usize, m.index.len()),
            _ => (0, 0),
        }
    }
    pub fn weigh_key(&self, nodes: &mut i64, most: i64) -> bool {
        *nodes += 1 + if let Value::Str(s) = self { s.len() as i64 / 4 } else { 0 };
        let parts = match self {
            Value::List(l) => l.items(),
            Value::Tuple(l) => l,
            Value::Struct(r) => &r.fields,
            Value::Enum(e) => e.fields.as_ref().map_or(&[][..], |f| f),
            _ => &[],
        };
        parts.iter().all(|p| *nodes <= most && p.weigh_key(nodes, most))
    }
    pub fn copied(&self) -> usize {
        match self {
            Value::List(l) if Rc::strong_count(&l.rc) > 1 || l.len() != l.rc.len() => l.len(),
            Value::Map(m) if Rc::strong_count(m) > 1 => m.index.len(),
            Value::Tuple(t) if Rc::strong_count(t) > 1 => t.len(),
            Value::Struct(r) if Rc::strong_count(r) > 1 => r.fields.len(),
            _ => 0,
        }
    }
    pub fn int(v: i64) -> Value {
        Value::Int(Int { bits: v, ty: IntTy::Lit, differs_in: IntTys::NONE })
    }
    pub fn usize(v: usize) -> Value {
        Value::Int(Int { bits: v as i64, ty: IntTy::Usize, differs_in: IntTys::NONE })
    }
    pub fn typed(v: i128, ty: IntTy) -> Value {
        Value::Int(Int { bits: v as i64, ty, differs_in: IntTys::NONE })
    }
    pub fn open(v: i128, differs_in: IntTys) -> Value {
        Value::Int(Int { bits: v as i64, ty: IntTy::Lit, differs_in })
    }
    pub fn float(v: f64, ty: FloatTy) -> Value {
        Value::Float(Float::new(v, ty))
    }
    pub fn str(s: impl Into<String>) -> Value {
        Value::Str(Str::new(s))
    }
    pub fn list(v: Vec<Value>) -> Value {
        Value::List(List::new(v))
    }
    pub fn some(v: Value) -> Value {
        Value::Enum(Variant { adt: AdtId::OPTION, name: dream_base::sym::SOME, fields: Some(Rc::new(vec![v])) })
    }
    pub fn none() -> Value {
        Value::Enum(Variant { adt: AdtId::OPTION, name: dream_base::sym::NONE, fields: None })
    }
    pub fn option(v: Option<Value>) -> Value {
        v.map_or_else(Value::none, Value::some)
    }
    pub fn ordering(o: std::cmp::Ordering) -> Value {
        let name = match o {
            std::cmp::Ordering::Less => dream_base::sym::LESS,
            std::cmp::Ordering::Equal => dream_base::sym::EQUAL,
            std::cmp::Ordering::Greater => dream_base::sym::GREATER,
        };
        Value::Enum(Variant { adt: AdtId::ORDERING, name, fields: None })
    }
    pub fn describe(&self) -> &'static str {
        match self {
            Value::Unit => "()",
            Value::Bool(_) => "a bool",
            Value::Char(_) => "a char",
            Value::Int(i) => i.ty.name(),
            Value::Float(f) => f.ty.name(),
            Value::Span(_) => "a Span",
            Value::Str(_) => "a str",
            Value::List(_) => "a list",
            Value::Tuple(_) => "a tuple",
            Value::Struct(_) => "a struct",
            Value::Enum(_) => "an enum",
            Value::Func(_) | Value::Closure(_) => "a function",
            Value::Type(_) => "a Type",
            Value::Field(_) => "a Field",
            Value::VariantInfo(_) => "a Variant",
            Value::Attr(_) => "an Attr",
            Value::Item(_) => "an Item",
            Value::Param(_) => "a Param",
            Value::Module(_) => "a Module",
            Value::Code(_) => "Code",
            Value::Tokens(_) => "Tokens",
            Value::Token(_) => "a Token",
            Value::Parser(_) => "a Parser",
            Value::Iter(_) => "an iterator",
            Value::Map(_) => "a Map",
            Value::Set(_) => "a Set",
            Value::At(_) => "a place",
        }
    }
}

pub fn key_of(v: &Value) -> Option<Key> {
    let all = |vs: &[Value]| vs.iter().map(key_of).collect::<Option<Vec<_>>>();
    Some(match v {
        Value::Unit => Key::Unit,
        Value::Bool(b) => Key::Bool(*b),
        Value::Char(c) => Key::Char(*c),
        Value::Int(i) => Key::Int(i.wide()),
        Value::Str(s) => Key::Str(s.as_str().to_owned()),
        Value::List(l) => Key::List(all(l.items())?),
        Value::Tuple(l) => Key::List(all(l)?),
        Value::Struct(r) => Key::List(all(&r.fields)?),
        Value::Enum(e) => Key::Variant(e.name, e.fields.as_ref().map_or(Some(vec![]), |f| all(f))?),
        _ => return None,
    })
}
impl Map {
    pub fn get(&self, k: &Key) -> Option<&Value> {
        self.index.get(k).and_then(|i| self.entries[*i as usize].as_ref()).map(|e| &e.1)
    }
    pub fn get_mut(&mut self, k: &Key) -> Option<&mut Value> {
        let i = *self.index.get(k)?;
        self.entries[i as usize].as_mut().map(|e| &mut e.1)
    }
    pub fn insert(&mut self, k: Key, key: Value, v: Value) -> Option<Value> {
        if let Some(old) = self.get_mut(&k) {
            return Some(std::mem::replace(old, v));
        }
        self.index.insert(k, self.entries.len() as u32);
        self.entries.push(Some((key, v)));
        self.live += 1;
        None
    }
    pub fn remove(&mut self, k: &Key) -> Option<Value> {
        let i = self.index.remove(k)?;
        self.live -= 1;
        self.entries[i as usize].take().map(|e| e.1)
    }
}
