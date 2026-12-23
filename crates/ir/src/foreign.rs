use crate::{Conv, Param, Sig, Type};

pub const LARGEST_BY_VALUE: u32 = 1024;
const WORD: u32 = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    pub size: u32,
    pub align: u32,
    pub is_record: bool,
    pub has_gaps: bool,
    pub narrow: Option<Type>,
    pub scalars: Vec<(u32, Type)>,
}
impl Shape {
    pub fn scalar(ty: Type) -> Shape {
        let wide = if ty.is_gpr() && ty.bytes() < 4 { Type::I32 } else { ty };
        Shape { size: wide.bytes(), align: wide.bytes(), is_record: false, has_gaps: false, narrow: (wide != ty).then_some(if ty == Type::B1 { Type::I8 } else { ty }), scalars: vec![(0, wide)] }
    }
    fn natural_align(&self) -> u32 {
        self.scalars.iter().map(|s| s.1.bytes()).max().unwrap_or(1)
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
    if conv == Conv::Wasm {
        return Ok(wasm(args, fixed, result));
    }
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
            _ => arm_way(s),
        };
        let way = match way {
            Way::Address => {
                let on_stack = conv == Conv::Apple && is_variable || conv != Conv::Win64 && left.ints == 0;
                let (flags, align_log2) = if on_stack { (Param::NONNULL | Param::ON_STACK, 3) } else { (Param::NONNULL, 0) };
                a.sig.params.push(Param { flags, align_log2, ..Param::new(Type::PTR) });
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

fn wasm(args: &[Shape], fixed: Option<usize>, result: Option<&Shape>) -> Agreement {
    let way = |s: &Shape| match (&s.scalars[..], s.is_record) {
        _ if s.size == 0 => Way::Pieces(vec![]),
        (all, false) => Way::Pieces(all.iter().map(|(at, ty)| Piece::whole(*at, *ty)).collect()),
        ([(at, ty)], true) if ty.bytes() == s.size => Way::Pieces(vec![Piece::whole(*at, *ty)]),
        _ => Way::Address,
    };
    let mut a = Agreement { sig: Sig { conv: Conv::Wasm, ..Sig::default() }, args: vec![], result: result.map_or(Way::Pieces(vec![]), way), variadic: fixed.is_some() };
    match (&a.result, result) {
        (Way::Address, Some(r)) => a.sig.params.push(Param { flags: Param::NOALIAS | Param::NONNULL, deref: r.size, align_log2: r.align.trailing_zeros() as u8, ..Param::new(Type::PTR32) }),
        (Way::Pieces(p), _) => a.sig.rets = p.iter().map(|p| p.ty).collect(),
        _ => {}
    }
    for (k, s) in args.iter().enumerate() {
        let way = way(s);
        if fixed.is_none_or(|n| k < n) {
            match &way {
                Way::Address => a.sig.params.push(Param { flags: Param::NONNULL, ..Param::new(Type::PTR32) }),
                Way::Pieces(p) => a.sig.params.extend(p.iter().map(|p| Param::new(p.ty))),
            }
        }
        a.args.push(way);
    }
    if fixed.is_some() {
        a.sig.params.push(Param::new(Type::PTR32));
    }
    a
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
    if conv == Conv::Aapcs && is_pair(s, ints) && left.ints % 2 == 1 {
        left.ints -= 1;
    }
    let in_memory = conv == Conv::Apple && is_variable || conv == Conv::SysV && lives_in_memory(s);
    if !in_memory && ints <= left.ints && vecs <= left.vecs {
        left.ints -= ints;
        left.vecs -= vecs;
        let first = params.len();
        params.extend(pieces.iter().map(|p| Param::new(p.ty)));
        if conv == Conv::Aapcs && is_pair(s, ints) {
            params[first].align_log2 = Param::EVEN_REGISTER;
        }
        return Ok(pieces);
    }
    if s.size > LARGEST_BY_VALUE {
        return Err(Refusal::TooLarge);
    }
    if pieces.iter().any(|p| p.ty.bytes() > 16) {
        return Err(Refusal::VectorOnStack);
    }
    if s.align > 2 * WORD && (conv == Conv::SysV || is_variable) {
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
    let packs = conv == Conv::Apple && !is_variable && (!s.is_record || ints == 0);
    let pieces = match s.narrow {
        Some(ty) if packs => vec![Piece::whole(0, ty)],
        _ if !s.is_record || packs => pieces,
        _ if conv == Conv::Apple => words(s.size).into_iter().map(|p| Piece { ty: Type::I64, ..p }).collect(),
        _ => words(s.size),
    };
    let own = if conv == Conv::Aapcs { s.align.min(s.natural_align()) } else { s.align };
    for (k, p) in pieces.iter().enumerate() {
        if packs {
            params.push(Param { flags: Param::ON_STACK, align_log2: p.ty.bytes().trailing_zeros() as u8, ..Param::new(p.ty) });
            continue;
        }
        let align = if k > 0 { p.ty.bytes() } else { own.max(WORD) };
        let align = if s.is_record && k > 0 { WORD } else { align };
        params.push(Param { flags: Param::ON_STACK, align_log2: align.trailing_zeros() as u8, ..Param::new(p.ty) });
    }
    Ok(pieces)
}

fn is_pair(s: &Shape, ints: usize) -> bool {
    s.is_record && ints == 2 && s.natural_align() == 2 * WORD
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
    let is_like_it = |ty: Type| ty == first || ty.is_vector() && first.is_vector() && ty.bytes() == first.bytes();
    if s.has_gaps || first.is_gpr() || first.bytes() > 2 * WORD || !s.scalars.iter().all(|x| is_like_it(x.1)) {
        return None;
    }
    let mut places: Vec<u32> = s.scalars.iter().map(|x| x.0).collect();
    places.sort_unstable();
    places.dedup();
    let fill = places.len() <= 4 && s.size == places.len() as u32 * first.bytes() && places.iter().enumerate().all(|(k, at)| *at == k as u32 * first.bytes());
    fill.then(|| places.into_iter().map(|at| Piece::whole(at, first)).collect())
}
fn arm_way(s: &Shape) -> Way {
    if let Some(p) = equal_floats(s) {
        return Way::Pieces(p);
    }
    if s.size > 2 * WORD {
        return Way::Address;
    }
    if s.is_record { Way::Pieces(words(s.size)) } else { Way::Pieces(vec![Piece::whole(0, s.scalars[0].1)]) }
}

fn result_way(conv: Conv, s: &Shape) -> Result<Way, Refusal> {
    Ok(match conv {
        Conv::Win64 if !s.is_record => Way::Pieces(vec![Piece::whole(0, s.scalars[0].1)]),
        Conv::Win64 => win64_way(s, false),
        Conv::SysV if s.is_record && lives_in_memory(s) => Way::Address,
        Conv::SysV => sysv_way(s)?,
        _ => arm_way(s),
    })
}
