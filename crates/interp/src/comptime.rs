use crate::fast::{Target, Vm};
use crate::memory::Kind;
use crate::val::*;
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::*;

#[derive(Clone, Debug, Default)]
pub struct Shape {
    pub size: u64,
    pub align_log2: u8,
    pub fields: Vec<(u64, Field)>,
}
#[derive(Clone, Debug)]
pub enum Field {
    Func,
    Null,
    Number,
    Hidden { cases: Vec<Case> },
    Refused(String),
    Ptr { to: usize, count: Count },
    Array { of: usize, count: u64 },
    Variant { tag: Type, at: u64, cases: Vec<(i64, Option<usize>)>, other: Option<usize> },
}
#[derive(Clone, Copy, Debug)]
pub struct Case {
    pub table: GlobalId,
    pub shape: usize,
    pub in_place: bool,
}
#[derive(Clone, Copy, Debug)]
pub enum Count {
    Fixed(u64),
    At(i64),
    ToZero,
}

pub enum Returns<'a> {
    Pointer,
    Scalars(&'a [u64]),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Link {
    Blob(usize),
    Sym(Sym),
}
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Blob {
    pub data: Vec<u8>,
    pub align_log2: u8,
    pub links: Vec<(u32, Link, i64)>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Image {
    pub blobs: Vec<Blob>,
    pub numbers: Vec<u64>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Error {
    Failed(Vec<Val>),
    Trapped(TrapCode, Span),
    Undefined(String),
    OutOfFuel,
    OutOfMemory,
    Unsupported(String),
    DanglingResult(String),
    Refused(String),
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Failed(_) => f.write_str("evaluation failed with an error value"),
            Error::Trapped(c, _) => f.write_str(c.reason()),
            Error::Undefined(s) => write!(f, "evaluation is undefined: {s}"),
            Error::OutOfFuel => f.write_str("evaluation takes too long"),
            Error::OutOfMemory => f.write_str("evaluation needs too much memory"),
            Error::Unsupported(s) => write!(f, "not possible at compile time: {s}"),
            Error::Refused(s) => f.write_str(s),
            Error::DanglingResult(s) => write!(f, "the result cannot be kept: {s}"),
        }
    }
}

pub fn evaluate(vm: &mut Vm, f: FuncId, returns: Returns, shapes: &[Shape], root: usize) -> Result<Image, Error> {
    let size = shapes[root].size;
    let out = vm.mem.allocate(Kind::Host, size, true).map_err(stopped)?;
    let args = if matches!(returns, Returns::Pointer) { vec![Val::pointer(vm.mem.narrow, out)] } else { vec![] };
    let vals = match vm.call(f, &args) {
        Outcome::Returned(v) => v,
        Outcome::Failed(v) => return Err(Error::Failed(v)),
        Outcome::Trapped(c, s) => return Err(Error::Trapped(c, s)),
        Outcome::UndefinedBehaviour(s) => return Err(Error::Undefined(s)),
        Outcome::OutOfFuel => return Err(Error::OutOfFuel),
        Outcome::OutOfMemory => return Err(Error::OutOfMemory),
        Outcome::Unsupported(s) => return Err(Error::Unsupported(s)),
    };
    if let Returns::Scalars(offsets) = returns {
        for (v, o) in vals.iter().zip(offsets) {
            let n = v.ty.bytes() as usize;
            vm.mem.slice_mut(out + o, n as u64).map_err(stopped)?.copy_from_slice(&v.to_bytes()[..n]);
        }
    }
    extract(vm, out, shapes, root)
}

fn stopped(s: Stop) -> Error {
    match s {
        Stop::Trap(c) => Error::Trapped(c, Span::NONE),
        Stop::Ub(s) => Error::Undefined(s),
        Stop::Fuel => Error::OutOfFuel,
        Stop::Memory => Error::OutOfMemory,
        Stop::Unsupported(s) => Error::Unsupported(s),
    }
}

struct Range {
    start: u64,
    end: u64,
    align_log2: u8,
}

pub fn extract(vm: &Vm, root: u64, shapes: &[Shape], shape: usize) -> Result<Image, Error> {
    let bad = |s: &str| Err(Error::DanglingResult(s.into()));
    let word = |at: u64| -> Result<u64, Error> { vm.mem.read_word(at).map_err(stopped) };
    let word_size = vm.mem.word() as usize;
    let mut ranges: FxHashMap<u32, Vec<Range>> = FxHashMap::default();
    let mut order: Vec<u32> = vec![];
    let mut seen: FxHashSet<(u64, usize)> = FxHashSet::default();
    let mut links: Vec<(u64, Target)> = vec![];
    let mut empty: Vec<(u64, u8)> = vec![];
    let mut numbers: Vec<u64> = vec![];
    let mut note = |addr: u64, len: u64, align_log2: u8| {
        let (region, start) = vm.mem.split(addr);
        if !ranges.contains_key(&region) {
            order.push(region);
        }
        ranges.entry(region).or_default().push(Range { start, end: start + len, align_log2 });
    };
    note(root, shapes[shape].size, shapes[shape].align_log2);
    let mut work = vec![(root, shape)];
    while let Some((at, k)) = work.pop() {
        if shapes[k].fields.is_empty() || !seen.insert((at, k)) {
            continue;
        }
        for (off, field) in &shapes[k].fields {
            let here = at + off;
            match field {
                Field::Array { of, count } => work.extend((0..*count).map(|i| (here + i * shapes[*of].size, *of))),
                Field::Variant { tag, at: tag_at, cases, other } => {
                    let v = Val::from_bytes(*tag, vm.mem.slice(here + tag_at, tag.bytes() as u64).map_err(stopped)?).as_i64();
                    if let Some(s) = cases.iter().find(|c| c.0 == v).map_or(*other, |c| c.1) {
                        work.push((here, s));
                    }
                }
                Field::Func => match vm.resolve(word(here)?) {
                    Target::Null => {}
                    t @ Target::Func(_) => links.push((here, t)),
                    _ => return bad("a function pointer does not point to a function"),
                },
                Field::Number => numbers.push(word(here)?),
                Field::Refused(why) => return Err(Error::Refused(why.clone())),
                Field::Null if word(here)? == 0 => {}
                Field::Null => return bad("a pointer that is known while compiling can only be the null pointer"),
                Field::Hidden { .. } | Field::Ptr { .. } => {
                    let p = word(here)?;
                    let hidden;
                    let (to, count) = match field {
                        Field::Ptr { to, count } => (to, count),
                        Field::Hidden { cases } => {
                            let at = here + word_size as u64;
                            let table = vm.resolve(word(at)?);
                            let Target::Data { global: Some(g), .. } = table else { return bad("nobody knows which value lies behind it") };
                            links.push((at, table));
                            let Some(case) = cases.iter().find(|c| c.table == g).filter(|c| shapes[c.shape].size > 0) else { continue };
                            if case.in_place {
                                work.push((here, case.shape));
                                continue;
                            }
                            hidden = case.shape;
                            (&hidden, &Count::Fixed(1))
                        }
                        _ => unreachable!(),
                    };
                    let n = match count {
                        Count::Fixed(n) => *n,
                        Count::At(d) => word(here.wrapping_add(*d as u64))?,
                        Count::ToZero if p == 0 => 0,
                        Count::ToZero => {
                            let mut n = 1;
                            let size = shapes[*to].size;
                            while vm.mem.slice(p + (n - 1) * size, size).map_err(stopped)?.iter().any(|b| *b != 0) {
                                n += 1;
                            }
                            n
                        }
                    };
                    let len = n.checked_mul(shapes[*to].size).filter(|l| *l < 1 << 31);
                    let Some(len) = len else { return bad("a length is out of range") };
                    if p == 0 {
                        continue;
                    }
                    if len == 0 {
                        empty.push((here, shapes[*to].align_log2));
                        continue;
                    }
                    match vm.resolve(p) {
                        t @ Target::Data { global: Some(_), .. } => links.push((here, t)),
                        t @ Target::Data { .. } => {
                            if vm.mem.slice(p, len).is_err() {
                                return bad("it points outside its allocation or to freed memory");
                            }
                            note(p, len, shapes[*to].align_log2);
                            links.push((here, t));
                            if !shapes[*to].fields.is_empty() {
                                work.extend((0..n).map(|i| (p + i * shapes[*to].size, *to)));
                            }
                        }
                        Target::Transient => return bad("it points to a local variable of the evaluated function"),
                        _ => return bad("it contains an invalid pointer"),
                    }
                }
            }
        }
    }
    let mut blobs: Vec<Blob> = vec![];
    let mut placed: FxHashMap<u32, Vec<(u64, u64, usize)>> = FxHashMap::default();
    for region in order {
        let mut v = ranges.remove(&region).unwrap();
        v.sort_by_key(|r| (r.start, std::cmp::Reverse(r.end)));
        let mut merged: Vec<Range> = vec![];
        for r in v {
            match merged.last_mut() {
                Some(l) if r.start < l.end => {
                    l.end = l.end.max(r.end);
                    l.align_log2 = l.align_log2.max(r.align_log2);
                }
                _ => merged.push(r),
            }
        }
        for r in merged {
            let base = r.start >> r.align_log2 << r.align_log2;
            let data = vm.mem.slice(vm.mem.join(region, base), r.end - base).map_err(stopped)?.to_vec();
            placed.entry(region).or_default().push((r.start, base, blobs.len()));
            blobs.push(Blob { data, align_log2: r.align_log2, links: vec![] });
        }
    }
    let find = |region: u32, at: u64| {
        let all = &placed[&region];
        let (_, base, k) = all[all.partition_point(|(start, ..)| *start <= at) - 1];
        (k, at - base)
    };
    for (at, align_log2) in empty {
        let (region, o) = vm.mem.split(at);
        let (k, o) = find(region, o);
        blobs[k].data[o as usize..][..word_size].copy_from_slice(&(1u64 << align_log2).to_le_bytes()[..word_size]);
    }
    for (at, t) in links {
        let (region, o) = vm.mem.split(at);
        let (k, o) = find(region, o);
        let link = match t {
            Target::Func(f) => (Link::Sym(Sym::Func(f)), 0),
            Target::Data { global: Some(g), offset, .. } => (Link::Sym(Sym::Global(g)), offset as i64),
            Target::Data { region, offset, .. } => {
                let (to, add) = find(region, offset);
                (Link::Blob(to), add as i64)
            }
            _ => unreachable!(),
        };
        blobs[k].data[o as usize..][..word_size].fill(0);
        blobs[k].links.push((o as u32, link.0, link.1));
    }
    for b in &mut blobs {
        b.links.sort_by_key(|l| l.0);
        b.links.dedup();
    }
    Ok(Image { blobs, numbers })
}

pub fn may_hold_an_address(vm: &Vm, m: &Module, image: &Image, is_of_std: impl Fn(FuncId) -> bool) -> bool {
    let is_place = |w: &[u8]| {
        let at = w.iter().rev().fold(0, |n, b| n << 8 | *b as u64);
        at != 0 && !matches!(vm.resolve(at), Target::Null | Target::Invalid)
    };
    let makes_a_number = |f: &Function| f.insts.iter().any(|i| matches!(i.op, Inst::Cast(CastOp::PtrToInt, ..)));
    let holds = |b: &Blob| b.data.chunks_exact(vm.mem.word() as usize).any(is_place);
    let mut all = m.bodies.iter_enumerated().filter(|(_, b)| b.as_ref().is_some_and(makes_a_number)).map(|(f, _)| f).peekable();
    all.peek().is_some() && (image.blobs.iter().any(holds) || !all.all(is_of_std))
}

impl Image {
    pub fn into_globals(self, m: &mut Module, name: &str) -> GlobalId {
        let first = m.globals.len() as u32;
        for (k, b) in self.blobs.into_iter().enumerate() {
            let relocs = b
                .links
                .into_iter()
                .map(|(o, l, add)| {
                    let s = match l {
                        Link::Sym(s) => s,
                        Link::Blob(k) => Sym::Global(GlobalId(first + k as u32)),
                    };
                    (o, s, add)
                })
                .collect();
            let name = if k == 0 { name.to_string() } else { format!("{name}.{k}") };
            m.globals.push(Global { name, data: b.data, zeroed: 0, align_log2: b.align_log2, writable: false, relocs });
        }
        GlobalId(first)
    }
}
