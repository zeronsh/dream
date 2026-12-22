use crate::{Conv, Param, Sig, Type};

pub const LARGEST_BY_VALUE: u32 = 1024;
const WORD: u32 = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    pub size: u32,
    pub align: u32,
    pub is_record: bool,
    pub scalars: Vec<(u32, Type)>,
}
impl Shape {
    pub fn scalar(ty: Type) -> Shape {
        Shape { size: ty.bytes(), align: ty.bytes(), is_record: false, scalars: vec![(0, ty)] }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Piece {
    pub at: u32,
    pub bytes: u32,
    pub ty: Type,
}
impl Piece {
    fn whole(at: u32, ty: Type) -> Piece {
        Piece { at, bytes: ty.bytes(), ty }
    }
    fn word(at: u32, bytes: u32) -> Piece {
        let ty = match bytes {
            1 => Type::I8,
            2 => Type::I16,
            3 | 4 => Type::I32,
            _ => Type::I64,
        };
        Piece { at, bytes, ty }
    }
    pub fn is_partial(&self) -> bool {
        self.bytes != self.ty.bytes()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Way {
    Pieces(Vec<Piece>),
    Address,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    TooLarge,
    VectorOnStack,
    AlignedRecord,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Agreement {
    pub sig: Sig,
    pub args: Vec<Way>,
    pub result: Way,
    pub variadic: bool,
}

pub fn agree(conv: Conv, args: &[Shape], fixed: Option<usize>, result: Option<&Shape>) -> Result<Agreement, Refusal> {
    let mut a = Agreement { sig: Sig { conv, ..Sig::default() }, args: vec![], result: Way::Pieces(vec![]), variadic: fixed.is_some() };
    let mut left = match conv {
        Conv::SysV => Registers { ints: 6, vecs: 8 },
        _ => Registers { ints: 8, vecs: 8 },
    };
    if let Some(r) = result {
        a.result = result_way(conv, r)?;
        match &a.result {
            Way::Pieces(p) => a.sig.rets = p.iter().map(|p| p.ty).collect(),
            Way::Address => {
                let on_arm = matches!(conv, Conv::Aapcs | Conv::Apple);
                let flags = Param::NOALIAS | Param::NONNULL | if on_arm { Param::RESULT_ADDRESS } else { 0 };
                a.sig.params.push(Param { flags, deref: r.size, align_log2: r.align.trailing_zeros() as u8, ..Param::new(Type::PTR) });
                if !on_arm {
                    left.ints -= 1;
                    a.sig.rets = vec![Type::PTR];
                }
            }
        }
    }
    for (k, s) in args.iter().enumerate() {
        let is_variable = fixed.is_some_and(|n| k >= n);
        let way = match conv {
            Conv::Win64 => win64_way(s, is_variable),
            Conv::SysV => sysv_way(s)?,
            _ => arm_way(s)?,
        };
        let way = match way {
            Way::Address => {
                a.sig.params.push(Param { flags: Param::NONNULL, ..Param::new(Type::PTR) });
                left.ints = left.ints.saturating_sub(1);
                way
            }
            Way::Pieces(p) => Way::Pieces(place(conv, s, p, is_variable, &mut left, &mut a.sig.params)?),
        };
        a.args.push(way);
    }
    if fixed.is_some() && conv == Conv::SysV {
        a.sig.params.push(Param { flags: Param::VECTOR_COUNT, ..Param::new(Type::I32) });
    }
    Ok(a)
}

impl Agreement {
    pub fn vector_registers(&self) -> u32 {
        self.sig.params.iter().filter(|p| !p.ty.is_gpr() && !p.has(Param::ON_STACK)).count().min(8) as u32
    }
}

struct Registers {
    ints: usize,
    vecs: usize,
}

fn place(conv: Conv, s: &Shape, pieces: Vec<Piece>, is_variable: bool, left: &mut Registers, params: &mut Vec<Param>) -> Result<Vec<Piece>, Refusal> {
    if conv == Conv::Win64 {
        params.extend(pieces.iter().map(|p| Param::new(p.ty)));
        return Ok(pieces);
    }
    let ints = pieces.iter().filter(|p| p.ty.is_gpr()).count();
    let vecs = pieces.len() - ints;
    let in_memory = conv == Conv::Apple && is_variable || conv == Conv::SysV && lives_in_memory(s);
    if !in_memory && ints <= left.ints && vecs <= left.vecs {
        left.ints -= ints;
        left.vecs -= vecs;
        params.extend(pieces.iter().map(|p| Param::new(p.ty)));
        return Ok(pieces);
    }
    if s.size > LARGEST_BY_VALUE {
        return Err(Refusal::TooLarge);
    }
    if pieces.iter().any(|p| p.ty.bytes() > 16) {
        return Err(Refusal::VectorOnStack);
    }
    if s.align > 2 * WORD {
        return Err(Refusal::AlignedRecord);
    }
    if conv != Conv::SysV {
        if ints > 0 {
            left.ints = 0;
        }
        if vecs > 0 {
            left.vecs = 0;
        }
    }
    let packs = conv == Conv::Apple && !is_variable && !s.is_record;
    let pieces = if s.is_record { words(s.size) } else { pieces };
    for (k, p) in pieces.iter().enumerate() {
        let align = if k > 0 || packs { p.ty.bytes() } else { s.align.max(WORD) };
        let align = if s.is_record && k > 0 { WORD } else { align };
        params.push(Param { flags: Param::ON_STACK, align_log2: align.trailing_zeros() as u8, ..Param::new(p.ty) });
    }
    Ok(pieces)
}

fn words(size: u32) -> Vec<Piece> {
    (0..size).step_by(WORD as usize).map(|at| Piece::word(at, (size - at).min(WORD))).collect()
}

fn is_misaligned(s: &Shape) -> bool {
    s.scalars.iter().any(|(at, ty)| at % ty.bytes() != 0)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    Nothing,
    Integer,
    Vector,
    Upper,
}
fn classes(s: &Shape) -> Option<Vec<Class>> {
    if s.size > 32 || is_misaligned(s) {
        return None;
    }
    let mut out = vec![Class::Nothing; s.size.div_ceil(WORD) as usize];
    let mut merge = |k: u32, c: Class| {
        let old = &mut out[k as usize];
        *old = match (*old, c) {
            (Class::Nothing, c) => c,
            (a, b) if a == b => a,
            (Class::Integer, _) | (_, Class::Integer) => Class::Integer,
            _ => Class::Vector,
        };
    };
    for &(at, ty) in &s.scalars {
        if ty.is_gpr() {
            merge(at / WORD, Class::Integer);
            continue;
        }
        merge(at / WORD, Class::Vector);
        (1..ty.bytes().div_ceil(WORD)).for_each(|k| merge(at / WORD + k, Class::Upper));
    }
    for k in 0..out.len() {
        if out[k] == Class::Upper && (k == 0 || !matches!(out[k - 1], Class::Vector | Class::Upper)) {
            out[k] = Class::Vector;
        }
    }
    let one_vector = out[0] == Class::Vector && out[1..].iter().all(|c| *c == Class::Upper);
    (s.size <= 16 || one_vector).then_some(out)
}
fn lives_in_memory(s: &Shape) -> bool {
    s.size > 0 && classes(s).is_none()
}
fn sysv_way(s: &Shape) -> Result<Way, Refusal> {
    if !s.is_record {
        return Ok(Way::Pieces(s.scalars.iter().map(|(at, ty)| Piece::whole(*at, *ty)).collect()));
    }
    if s.size == 0 {
        return Ok(Way::Pieces(vec![]));
    }
    Ok(Way::Pieces(classes(s).map_or_else(|| words(s.size), |c| registers_of(s, &c))))
}
fn registers_of(s: &Shape, classes: &[Class]) -> Vec<Piece> {
    let mut out: Vec<Piece> = vec![];
    for (k, c) in classes.iter().enumerate() {
        let at = k as u32 * WORD;
        let bytes = (s.size - at).min(WORD);
        match c {
            Class::Nothing => {}
            Class::Integer => out.push(Piece::word(at, bytes)),
            Class::Vector => out.push(Piece::whole(at, if bytes == 4 { Type::F32 } else { Type::F64 })),
            Class::Upper => {
                let p = out.last_mut().expect("an upper half follows its vector");
                *p = Piece::whole(p.at, Type::F64.vec((at + WORD - p.at).next_power_of_two() / WORD));
            }
        }
    }
    out
}

fn win64_way(s: &Shape, is_variable: bool) -> Way {
    let ty = s.scalars.first().map_or(Type::I8, |p| p.1);
    if s.size == 0 {
        return Way::Pieces(vec![]);
    }
    if !s.is_record && s.size <= WORD {
        let ty = if is_variable && !ty.is_gpr() { Type::I64 } else { ty };
        return Way::Pieces(vec![Piece::whole(0, ty)]);
    }
    if s.is_record && s.size.is_power_of_two() && s.size <= WORD { Way::Pieces(vec![Piece::word(0, s.size)]) } else { Way::Address }
}

fn equal_floats(s: &Shape) -> Option<Vec<Piece>> {
    let first = s.scalars.first()?.1;
    let alike = !first.is_gpr() && s.scalars.iter().enumerate().all(|(k, (at, ty))| *ty == first && *at == k as u32 * first.bytes());
    (alike && s.scalars.len() <= 4 && s.size == s.scalars.len() as u32 * first.bytes()).then(|| s.scalars.iter().map(|(at, ty)| Piece::whole(*at, *ty)).collect())
}
fn arm_way(s: &Shape) -> Result<Way, Refusal> {
    if let Some(p) = equal_floats(s) {
        return if p[0].ty.bytes() > 16 { Err(Refusal::VectorOnStack) } else { Ok(Way::Pieces(p)) };
    }
    if !s.is_record {
        return Ok(Way::Pieces(vec![Piece::whole(0, s.scalars[0].1)]));
    }
    if s.size > 16 {
        return Ok(Way::Address);
    }
    if s.align > WORD { Err(Refusal::AlignedRecord) } else { Ok(Way::Pieces(words(s.size))) }
}

fn result_way(conv: Conv, s: &Shape) -> Result<Way, Refusal> {
    Ok(match conv {
        Conv::Win64 if !s.is_record => Way::Pieces(vec![Piece::whole(0, s.scalars[0].1)]),
        Conv::Win64 => win64_way(s, false),
        Conv::SysV if s.is_record && lives_in_memory(s) => Way::Address,
        Conv::SysV => sysv_way(s)?,
        _ => arm_way(s)?,
    })
}
