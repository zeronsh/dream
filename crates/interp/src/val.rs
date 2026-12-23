use crate::sem;
use dream_base::Span;
use dream_ir::{Sig, TrapCode, Type};

pub const MAX_VALUE_BYTES: u32 = Type::MAX_BYTES;
const BYTES: usize = MAX_VALUE_BYTES as usize;
pub const WORDS: usize = BYTES / 8;
pub type Words = [u64; WORDS];

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Val {
    pub ty: Type,
    pub prov: u32,
    pub w: Words,
    pub undef: Words,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Small {
    pub w: u64,
    pub undef: u64,
    pub prov: u32,
    of: u32,
}
impl Small {
    pub const ZERO: Small = Small::new(Type::B1, 0);

    #[inline]
    pub const fn new(ty: Type, w: u64) -> Small {
        Small { w, undef: 0, prov: 0, of: ty.0 as u32 }
    }
    #[inline]
    pub fn known(ty: Type, w: u64, undef: u64) -> Small {
        Small { w: w & !undef, undef, prov: 0, of: ty.0 as u32 }
    }
    #[inline]
    pub fn ty(self) -> Type {
        Type(self.of as u8)
    }
    #[inline]
    pub fn typed(self, ty: Type) -> Small {
        Small { of: ty.0 as u32, ..self }
    }
    #[inline]
    pub fn from_nowhere(self) -> Small {
        Small { prov: 0, ..self }
    }
    #[inline]
    pub fn is_undef(self) -> bool {
        self.undef != 0
    }
    #[inline]
    pub fn moved(self, by: i64) -> Small {
        Small { w: self.w.wrapping_add(by as u64) & sem::mask(self.ty().scalar_bits()), ..self }
    }
    pub fn val(self) -> Val {
        let mut v = Val::new(self.ty(), self.w);
        v.undef[0] = self.undef;
        v.prov = self.prov;
        v
    }
}

pub trait Pointer {
    fn small(&self) -> Small;
}
impl Pointer for Small {
    #[inline]
    fn small(&self) -> Small {
        *self
    }
}
impl Pointer for Val {
    #[inline]
    fn small(&self) -> Small {
        Small { w: self.w[0], undef: self.undef[0], prov: self.prov, of: self.ty.0 as u32 }
    }
}

impl Val {
    pub const fn new(ty: Type, bits: u64) -> Val {
        let mut w = [0; WORDS];
        w[0] = bits;
        Val { ty, prov: 0, w, undef: [0; WORDS] }
    }
    pub fn b1(v: bool) -> Val {
        Val::new(Type::B1, v as u64)
    }
    pub fn i8(v: i8) -> Val {
        Val::new(Type::I8, v as u8 as u64)
    }
    pub fn i16(v: i16) -> Val {
        Val::new(Type::I16, v as u16 as u64)
    }
    pub fn i32(v: i32) -> Val {
        Val::new(Type::I32, v as u32 as u64)
    }
    pub fn i64(v: i64) -> Val {
        Val::new(Type::I64, v as u64)
    }
    pub fn f32(v: f32) -> Val {
        Val::new(Type::F32, v.to_bits() as u64)
    }
    pub fn f64(v: f64) -> Val {
        Val::new(Type::F64, v.to_bits())
    }
    pub fn ptr(v: u64) -> Val {
        Val::new(Type::PTR, v)
    }
    pub fn pointer(narrow: bool, v: u64) -> Val {
        if narrow { Val::new(Type::PTR32, v as u32 as u64) } else { Val::ptr(v) }
    }
    pub fn uninit(ty: Type) -> Val {
        let mut v = Val::new(ty, 0);
        for i in 0..ty.lanes() {
            v.set_lane_undef(i, sem::mask(ty.scalar_bits()));
        }
        v
    }
    pub fn from_bytes(ty: Type, b: &[u8]) -> Val {
        let mut v = Val::new(ty, 0);
        for (i, c) in b[..ty.bytes() as usize].chunks(8).enumerate() {
            let mut x = [0; 8];
            x[..c.len()].copy_from_slice(c);
            v.w[i] = u64::from_le_bytes(x);
        }
        v
    }
    pub fn to_bytes(&self) -> [u8; BYTES] {
        words_to_bytes(&self.w)
    }
    pub fn undef_bytes(&self) -> [u8; BYTES] {
        words_to_bytes(&self.undef)
    }
    #[inline]
    pub fn bits(&self) -> u64 {
        self.w[0]
    }
    pub fn as_i64(&self) -> i64 {
        sem::sx(self.w[0], self.ty.scalar_bits())
    }
    pub fn as_f64(&self) -> f64 {
        if self.ty == Type::F32 { f32::from_bits(self.w[0] as u32) as f64 } else { f64::from_bits(self.w[0]) }
    }
    #[inline]
    pub fn is_undef(&self) -> bool {
        self.undef.iter().fold(0, |all, w| all | w) != 0
    }
    #[inline]
    pub fn lane(&self, i: u32) -> u64 {
        get_lane(&self.w, self.ty, i)
    }
    #[inline]
    pub fn lane_undef(&self, i: u32) -> u64 {
        get_lane(&self.undef, self.ty, i)
    }
    #[inline]
    pub fn set_lane(&mut self, i: u32, v: u64) {
        set_lane(&mut self.w, self.ty, i, v)
    }
    #[inline]
    pub fn set_lane_undef(&mut self, i: u32, v: u64) {
        set_lane(&mut self.undef, self.ty, i, v)
    }
    pub fn build(ty: Type, mut f: impl FnMut(u32) -> (u64, u64)) -> Val {
        let mut r = Val::new(ty, 0);
        for i in 0..ty.lanes() {
            let (v, u) = f(i);
            r.set_lane(i, v & !u);
            if u != 0 {
                r.set_lane_undef(i, u);
            }
        }
        r
    }
}

fn words_to_bytes(w: &Words) -> [u8; BYTES] {
    let mut o = [0; BYTES];
    for (i, x) in w.iter().enumerate() {
        o[i * 8..i * 8 + 8].copy_from_slice(&x.to_le_bytes());
    }
    o
}
#[inline]
pub fn get_lane(w: &[u64], ty: Type, i: u32) -> u64 {
    let sb = ty.scalar_bytes();
    let at = i * sb;
    w[at as usize / 8] >> (at % 8 * 8) & sem::mask(sb * 8)
}
#[inline]
pub fn set_lane(w: &mut [u64], ty: Type, i: u32, v: u64) {
    let sb = ty.scalar_bytes();
    let at = i * sb;
    let x = &mut w[at as usize / 8];
    let sh = at % 8 * 8;
    *x = *x & !(sem::mask(sb * 8) << sh) | v << sh;
}

impl std::fmt::Debug for Val {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let lane = |i: u32| {
            let v = self.lane(i);
            let mut s = match self.ty.scalar() {
                Type::F32 => format!("{:?}", f32::from_bits(v as u32)),
                Type::F64 => format!("{:?}", f64::from_bits(v)),
                Type::PTR | Type::PTR32 => format!("{v:#x}"),
                t => sem::sx(v, if t == Type::B1 { 8 } else { t.scalar_bits() }).to_string(),
            };
            match self.lane_undef(i) {
                0 => {}
                u => s += &format!("?{u:x}"),
            }
            s
        };
        if self.ty.is_vector() {
            write!(f, "{:?}[{}]", self.ty, (0..self.ty.lanes()).map(lane).collect::<Vec<_>>().join(", "))
        } else {
            write!(f, "{:?} {}", self.ty, lane(0))
        }
    }
}

#[derive(Clone, PartialEq, Debug)]
pub enum Outcome {
    Returned(Vec<Val>),
    Failed(Vec<Val>),
    Trapped(TrapCode, Span),
    UndefinedBehaviour(String),
    OutOfFuel,
    OutOfMemory,
    Unsupported(String),
}
impl Outcome {
    pub fn returned(self) -> Option<Vec<Val>> {
        if let Outcome::Returned(v) = self { Some(v) } else { None }
    }
    pub fn is_ub(&self) -> bool {
        matches!(self, Outcome::UndefinedBehaviour(_))
    }
    pub fn is_inconclusive(&self) -> bool {
        matches!(self, Outcome::OutOfFuel | Outcome::OutOfMemory | Outcome::Unsupported(_))
    }
}

#[derive(Clone, PartialEq, Debug)]
pub enum Stop {
    Trap(TrapCode),
    Ub(String),
    Fuel,
    Memory,
    Unsupported(String),
}
pub type Res<T> = Result<T, Stop>;
#[cold]
pub fn ub<T>(msg: impl Into<String>) -> Res<T> {
    Err(Stop::Ub(msg.into()))
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub fuel: u64,
    pub memory: u64,
    pub depth: u32,
    pub stack: u64,
}
impl Default for Limits {
    fn default() -> Self {
        Limits { fuel: 1 << 32, memory: 1 << 30, depth: 1 << 16, stack: 16 << 20 }
    }
}

pub(crate) fn can_be_called_as(callee: &Sig, call: &Sig) -> bool {
    let word = |t: Type| match t {
        Type::PTR => Type::I64,
        Type::PTR32 => Type::I32,
        t => t,
    };
    callee.params.iter().map(|p| word(p.ty)).eq(call.params.iter().map(|p| word(p.ty))) && callee.errs == call.errs && (callee.rets == call.rets || callee.rets.is_empty() && callee.errs.is_none())
}
