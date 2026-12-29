use dream_ir::Type;
use dream_thir::{CKind, Ty};
use dream_thir::reads::Reads;

pub const MAX_COMPS: usize = 6;
pub const WIDEST_VECTOR: u64 = 64;
pub const TOO_LARGE: u64 = 1 << 31;
pub const MOST_ELEMENTS: u64 = i64::MAX as u64;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Comp {
    pub ty: Type,
    pub off: u32,
    pub holds: Holds,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Holds {
    #[default]
    Anything,
    Plain,
    Header,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Niche {
    pub ty: Type,
    pub off: u32,
    pub first: i64,
    pub step: i64,
    pub count: u32,
    pub is_raw: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Leaf {
    pub comp: u8,
    pub shift: u8,
    pub ty: Type,
}

#[derive(Clone, Debug)]
pub struct FieldLay {
    pub off: u32,
    pub lay: Lay,
    pub first: u8,
    pub leaves: Box<[Leaf]>,
}
impl FieldLay {
    pub fn is_loose_in(&self, whole: Lay) -> bool {
        (whole.align | self.off).trailing_zeros() < self.lay.align.trailing_zeros()
    }
}

#[derive(Clone, Debug)]
pub struct VariantLay {
    pub fields: Box<[FieldLay]>,
    pub tag: i64,
    pub absent: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tag {
    None { only: u32 },
    Direct { ty: Type },
    Niche { ty: Type, off: u32, leaf: Leaf, dataful: u32 },
}

#[derive(Clone, Debug)]
pub enum Kind {
    Scalar,
    Struct(Box<[FieldLay]>),
    Enum { tag: Tag, variants: Box<[VariantLay]> },
    Array { elem: Lay, count: u64 },
}

#[derive(Debug)]
pub struct Layout {
    pub ty: Ty,
    pub size: u64,
    pub align: u32,
    pub ssa: bool,
    pub dead: bool,
    pub comps: Box<[Comp]>,
    pub niche: Option<Niche>,
    pub kind: Kind,
    pub reads: Reads,
    pub endless: bool,
}
pub type Lay = &'static Layout;

impl Layout {
    pub(crate) fn is_like(&self, other: &Layout) -> bool {
        let sizes = |l: &Layout| (l.size.min(TOO_LARGE), l.align, l.ssa, l.dead, l.is_endless());
        let of = |fields: &[FieldLay]| fields.iter().map(|f| f.off).collect::<Vec<u32>>();
        let places = |l: &Layout| match &l.kind {
            Kind::Struct(fields) => vec![of(fields)],
            Kind::Enum { variants, .. } => variants.iter().map(|v| of(&v.fields)).collect(),
            Kind::Scalar | Kind::Array { .. } => vec![],
        };
        sizes(self) == sizes(other) && places(self) == places(other) && format!("{:?} {:?}", self.comps, self.niche) == format!("{:?} {:?}", other.comps, other.niche)
    }
    pub fn zero(&self) -> bool {
        self.size == 0
    }
    pub fn lazy(&self) -> bool {
        self.size == u64::MAX
    }
    pub fn is_endless(&self) -> bool {
        let any = |fields: &[FieldLay]| fields.iter().any(|f| f.lay.endless);
        match &self.kind {
            Kind::Scalar => false,
            Kind::Struct(fields) => any(fields),
            Kind::Enum { variants, .. } => variants.iter().any(|v| any(&v.fields)),
            Kind::Array { elem, count } => *count > MOST_ELEMENTS || elem.endless,
        }
    }
    pub fn n(&self) -> usize {
        self.comps.len()
    }
    pub fn stride(&self) -> u32 {
        assert!(!self.lazy(), "the size of {:?} is not known yet", self.ty);
        self.size as u32
    }
    pub fn fields(&self) -> &[FieldLay] {
        match &self.kind {
            Kind::Struct(f) => f,
            k => panic!("{:?} has no fields: {k:?}", self.ty),
        }
    }
    pub fn variant(&self, v: u32) -> &VariantLay {
        match &self.kind {
            Kind::Enum { variants, .. } => &variants[v as usize],
            k => panic!("{:?} has no variants: {k:?}", self.ty),
        }
    }
    pub fn varies(&self) -> bool {
        let is_raw = |f: &FieldLay| f.lay.niche.map(|n| n.is_raw);
        match &self.kind {
            Kind::Struct(fields) => fields.iter().any(|f| is_raw(f) == Some(true)) && fields.iter().any(|f| is_raw(f) == Some(false)),
            Kind::Enum { variants, .. } => variants.iter().flat_map(|v| &v.fields).any(|f| is_raw(f) == Some(true)),
            _ => false,
        }
    }
    pub fn is_enum(&self) -> bool {
        matches!(self.kind, Kind::Enum { .. })
    }
    pub fn class_count(&self) -> (usize, usize) {
        let g = self.comps.iter().filter(|c| c.ty.is_gpr()).count();
        (g, registers(&self.comps) - g)
    }
    pub fn halves(&self) -> usize {
        self.comps.iter().filter(|c| c.ty.bytes() == Type::MAX_PASSED_BYTES).count()
    }
}

fn registers(comps: &[Comp]) -> usize {
    comps.iter().map(|c| if c.ty.bytes() > Type::MAX_PASSED_BYTES { (c.ty.bytes() / 16) as usize } else { 1 }).sum()
}

pub fn scalar(ty: Ty, t: Type, niche: Option<(i64, i64, u32)>) -> Layout {
    let niche = niche.map(|(first, step, count)| Niche { ty: t, off: 0, first, step, count, is_raw: false });
    Layout { ty, size: t.bytes() as u64, align: t.bytes(), ssa: true, dead: false, comps: Box::new([Comp { ty: t, off: 0, holds: Holds::Anything }]), niche, kind: Kind::Scalar, reads: Reads::default(), endless: false }
}

pub fn plain(ty: Ty, t: Type, niche: Option<(i64, i64, u32)>) -> Layout {
    holding(Holds::Plain, scalar(ty, t, niche))
}

pub fn holding(what: Holds, l: Layout) -> Layout {
    Layout { comps: l.comps.iter().map(|c| Comp { holds: what, ..*c }).collect(), ..l }
}

pub fn empty(ty: Ty, dead: bool) -> Layout {
    Layout { ty, size: 0, align: 1, ssa: true, dead, comps: Box::new([]), niche: None, kind: Kind::Scalar, reads: Reads::default(), endless: false }
}

pub const NONNULL: Option<(i64, i64, u32)> = Some((0, -1, 256));
pub const RAW: Option<(i64, i64, u32)> = Some((-1, -1, 255));

fn round_up(v: u64, a: u32) -> u64 {
    v.div_ceil(a as u64) * a as u64
}

pub fn fat(ty: Ty, pointer: Type) -> Layout {
    let n = NONNULL.map(|(first, step, count)| Niche { ty: pointer, off: 0, first, step, count, is_raw: false });
    let word = pointer.bytes();
    Layout { ty, size: 2 * word as u64, align: word, ssa: true, dead: false, comps: Box::new([Comp { ty: pointer, off: 0, holds: Holds::Header }, Comp { ty: Type::int_of_bytes(word), off: word, holds: Holds::Header }]), niche: n, kind: Kind::Scalar, reads: Reads::default(), endless: false }
}

pub fn code_and_env(ty: Ty, pointer: Type) -> Layout {
    let mut l = fat(ty, pointer);
    l.comps[1].ty = pointer;
    l.niche = l.niche.map(|n| Niche { off: l.comps[1].off, ..n });
    l
}

struct Placed {
    offs: Vec<u32>,
    size: u64,
    align: u32,
}
#[derive(Clone, Copy, PartialEq)]
enum Lead {
    Any,
    First(usize),
    Last(usize),
}
fn place(fields: &[Lay], start: u64, ascending: bool, lead: Lead) -> Placed {
    let mut order: Vec<usize> = (0..fields.len()).collect();
    order.sort_by_key(|i| {
        let l = fields[*i];
        let a = if l.zero() { 0 } else { l.align as i64 };
        let turn = match lead {
            Lead::First(k) if k == *i => -1,
            Lead::Last(k) if k == *i => 1,
            _ => 0,
        };
        (if ascending { a } else { -a }, turn)
    });
    let mut offs = vec![0; fields.len()];
    let (mut at, mut align) = (start, 1);
    for i in order {
        let l = fields[i];
        at = round_up(at, l.align);
        offs[i] = at as u32;
        at += l.size;
        align = align.max(l.align);
    }
    Placed { offs, size: at, align }
}
fn place_around(fields: &[Lay], mut holes: Vec<(u64, u64)>) -> Option<Placed> {
    let mut order: Vec<usize> = (0..fields.len()).collect();
    order.sort_by_key(|i| std::cmp::Reverse((fields[*i].align, fields[*i].size)));
    let mut offs = vec![0; fields.len()];
    let (mut size, mut align) = (0, 1);
    for i in order {
        let l = fields[i];
        if l.zero() {
            continue;
        }
        let (k, at) = holes.iter().enumerate().find_map(|(k, h)| {
            let at = round_up(h.0, l.align);
            (at + l.size <= h.1).then_some((k, at))
        })?;
        let (from, to) = holes[k];
        holes.splice(k..=k, [(from, at), (at + l.size, to)].into_iter().filter(|h| h.0 < h.1));
        offs[i] = at as u32;
        size = size.max(at + l.size);
        align = align.max(l.align);
    }
    Some(Placed { offs, size, align })
}
fn place_after(fields: &[Lay], start: u64) -> Placed {
    let ascending = place(fields, start, true, Lead::Any);
    match place_around(fields, vec![(start, u64::MAX)]) {
        Some(p) if p.size < ascending.size => Placed { align: ascending.align, ..p },
        _ => ascending,
    }
}

type Slots = Vec<(u32, u32)>;
fn slots_of(fields: &[Lay], p: &Placed) -> Slots {
    fields.iter().zip(&p.offs).flat_map(|(l, off)| l.comps.iter().map(move |c| (c.off + off, c.off + off + c.ty.bytes()))).collect()
}
fn slots_together(mut all: Slots) -> Slots {
    all.sort_by_key(|(from, to)| (*from, std::cmp::Reverse(*to)));
    let mut end = 0;
    all.retain(|(from, to)| *from >= end && { end = *to; true });
    all
}
fn share_slots(variants: &[Vec<Lay>], mut placed: Vec<Placed>, absent: &[bool], start: u64, size: u64) -> Vec<Placed> {
    let small = |l: &Lay| l.ssa && l.comps.iter().all(|c| !c.ty.is_vector());
    if !variants.iter().flatten().all(small) {
        return placed;
    }
    let mut order: Vec<usize> = (0..variants.len()).filter(|i| !absent[*i]).collect();
    order.sort_by_key(|i| std::cmp::Reverse(placed[*i].size));
    let mut slots: Slots = vec![];
    for i in order {
        let v = &variants[i];
        let with = |p: &Placed| slots_together(slots.iter().copied().chain(slots_of(v, p)).collect());
        let mut best = with(&placed[i]);
        for from in slots.iter().map(|s| s.0 as u64).filter(|from| *from >= start) {
            let p = place(v, from, true, Lead::Any);
            let together = with(&p);
            if p.size <= size && together.len() < best.len() {
                (best, placed[i]) = (together, p);
            }
        }
        slots = best;
        if slots.len() >= MAX_COMPS {
            return placed;
        }
    }
    placed
}

fn best_niche(fields: &[Lay]) -> Option<(usize, Niche)> {
    fields.iter().enumerate().filter_map(|(i, l)| Some((i, l.niche?))).reduce(|a, b| if b.1.count > a.1.count { b } else { a })
}
fn lead(fields: &[Lay]) -> Lead {
    let align = fields.iter().map(|f| f.align).max().unwrap_or(1);
    match best_niche(fields) {
        Some((i, _)) if fields[i].align == align => Lead::First(i),
        Some((i, _)) => Lead::Last(i),
        None => Lead::Any,
    }
}

pub fn structure(ty: Ty, fields: &[Lay]) -> Layout {
    placed(ty, fields, place(fields, 0, false, lead(fields)))
}
pub fn arranged(ty: Ty, fields: &[Lay], ordered: bool, align: u32) -> Layout {
    let mut p = if ordered { place_in_order(fields) } else { place(fields, 0, false, lead(fields)) };
    p.align = p.align.max(align);
    placed(ty, fields, p)
}
pub fn as_in_c(ty: Ty, fields: &[Lay], kind: CKind, align: u32) -> Layout {
    if kind == CKind::Opaque {
        return opaque_bytes(ty, 1, 1);
    }
    let mut p = match kind {
        CKind::Union => Placed { offs: vec![0; fields.len()], size: fields.iter().map(|f| f.size).max().unwrap_or(0), align: fields.iter().map(|f| f.align).max().unwrap_or(1) },
        CKind::Packed => fields.iter().fold(Placed { offs: vec![], size: 0, align: 1 }, |mut p, f| {
            p.offs.push(p.size as u32);
            p.size += f.size;
            p
        }),
        _ => place_in_order(fields),
    };
    p.align = p.align.max(align);
    match kind {
        CKind::Union | CKind::Packed => in_memory(ty, fields, p),
        _ => placed(ty, fields, p),
    }
}
fn in_memory(ty: Ty, fields: &[Lay], p: Placed) -> Layout {
    let kept = fields.iter().zip(&p.offs).map(|(l, off)| FieldLay { off: *off, lay: l, first: 0, leaves: Box::default() }).collect();
    let size = round_up(p.size, p.align);
    Layout { size, align: p.align, ssa: size == 0, dead: fields.iter().any(|f| f.dead), kind: Kind::Struct(kept), ..empty(ty, false) }
}
pub fn opaque_bytes(ty: Ty, size: u64, align: u32) -> Layout {
    Layout { size, align, ssa: size == 0, kind: Kind::Struct(Box::default()), ..empty(ty, false) }
}
fn place_in_order(fields: &[Lay]) -> Placed {
    let mut p = Placed { offs: vec![], size: 0, align: 1 };
    for l in fields {
        let at = round_up(p.size, l.align);
        p.offs.push(at as u32);
        p = Placed { size: at + l.size, align: p.align.max(l.align), ..p };
    }
    p
}
fn placed(ty: Ty, fields: &[Lay], p: Placed) -> Layout {
    let ssa = fields.iter().all(|f| f.ssa) && fields.iter().map(|f| registers(&f.comps)).sum::<usize>() <= MAX_COMPS;
    let mut comps = vec![];
    let mut out = vec![];
    for (l, &off) in fields.iter().zip(&p.offs) {
        let first = comps.len();
        if ssa {
            comps.extend(l.comps.iter().map(|c| Comp { off: c.off + off, ..*c }));
        }
        let leaves = if ssa { l.comps.iter().enumerate().map(|(k, c)| Leaf { comp: (first + k) as u8, shift: 0, ty: c.ty }).collect() } else { Box::default() };
        out.push(FieldLay { off, lay: l, first: first as u8, leaves });
    }
    let niche = best_niche(fields).map(|(i, n)| Niche { off: n.off + p.offs[i], ..n });
    Layout {
        ty,
        size: round_up(p.size, p.align),
        align: p.align,
        ssa,
        dead: fields.iter().any(|f| f.dead),
        comps: comps.into(),
        niche,
        kind: Kind::Struct(out.into()),
        reads: Reads::default(),
        endless: false,
    }
}

pub fn array(ty: Ty, elem: Lay, count: u64) -> Layout {
    let size = if count > MOST_ELEMENTS { TOO_LARGE } else { elem.size.saturating_mul(count).min(TOO_LARGE) };
    let mut l = empty(ty, elem.dead && count > 0);
    l.size = size;
    l.align = elem.align;
    l.ssa = size == 0;
    l.niche = if size > 0 { elem.niche } else { None };
    l.kind = Kind::Array { elem, count };
    l
}

pub enum Tagging<'a> {
    Any,
    Fixed(&'a [i64]),
}

pub fn enumeration(ty: Ty, variants: &[Vec<Lay>], tagging: Tagging) -> Layout {
    let absent: Vec<bool> = variants.iter().map(|v| v.iter().any(|f| f.dead)).collect();
    let live: Vec<usize> = (0..variants.len()).filter(|i| !absent[*i]).collect();
    if live.is_empty() {
        let lays = variants.iter().map(|v| variant_fields(v, &vec![0; v.len()], None, 0)).collect();
        let mut l = empty(ty, true);
        l.kind = Kind::Enum { tag: Tag::None { only: u32::MAX }, variants: finish_variants(lays, &absent, |_| 0) };
        return l;
    }
    if let ([only], Tagging::Any) = (&live[..], &tagging) {
        let s = structure(ty, &variants[*only]);
        let Kind::Struct(fields) = s.kind else { unreachable!() };
        let mut fields = Some(fields);
        let lays = variants
            .iter()
            .enumerate()
            .map(|(i, v)| if i == *only { fields.take().unwrap() } else { variant_fields(v, &vec![0; v.len()], None, 0) })
            .collect();
        return Layout { kind: Kind::Enum { tag: Tag::None { only: *only as u32 }, variants: finish_variants(lays, &absent, |_| 0) }, ..s };
    }
    let (tag_ty, start) = match tagging {
        Tagging::Fixed(_) => (Type::I32, 8),
        Tagging::Any => {
            let t = match variants.len() {
                ..=0x100 => Type::I8,
                ..=0x1_0000 => Type::I16,
                _ => Type::I32,
            };
            (t, t.bytes() as u64)
        }
    };
    let placed: Vec<Placed> = variants.iter().zip(&absent).map(|(v, a)| place_after(if *a { &[] } else { v }, start)).collect();
    let align = placed.iter().map(|p| p.align).max().unwrap_or(1).max(tag_ty.bytes());
    let size = round_up(placed.iter().map(|p| p.size).max().unwrap_or(0).max(tag_ty.bytes() as u64), align);
    if let Tagging::Any = tagging
        && let Some(l) = with_niche(ty, variants, &live, &absent, size)
    {
        return l;
    }
    let placed = match tagging {
        Tagging::Any => share_slots(variants, placed, &absent, start, size),
        Tagging::Fixed(_) => placed,
    };
    let comps = merge(variants, &placed, &absent, vec![Comp { ty: tag_ty, off: 0, holds: Holds::Anything }], None);
    let n = variants.len();
    let tag_of = |i: usize| match &tagging {
        Tagging::Any => narrow_tag(i as i64, tag_ty),
        Tagging::Fixed(t) => t[i],
    };
    let lays = variants.iter().zip(&placed).zip(&absent).map(|((v, p), a)| if *a { variant_fields(v, &vec![0; v.len()], None, 0) } else { variant_fields(v, &p.offs, comps.as_deref(), 1) }).collect();
    let niche = match tagging {
        Tagging::Any => {
            let count = if tag_ty == Type::I32 { 1 << 16 } else { (1 << tag_ty.scalar_bits()) - n as u32 };
            (count > 0).then_some(Niche { ty: tag_ty, off: 0, first: n as i64, step: 1, count, is_raw: false })
        }
        Tagging::Fixed(_) => None,
    };
    Layout {
        ty,
        size,
        align,
        ssa: comps.is_some(),
        dead: false,
        comps: comps.unwrap_or_default().into(),
        niche,
        kind: Kind::Enum { tag: Tag::Direct { ty: tag_ty }, variants: finish_variants(lays, &absent, tag_of) },
        reads: Reads::default(),
        endless: false,
    }
}

fn finish_variants(lays: Vec<Box<[FieldLay]>>, absent: &[bool], tag: impl Fn(usize) -> i64) -> Box<[VariantLay]> {
    lays.into_iter().enumerate().map(|(i, fields)| VariantLay { fields, tag: tag(i), absent: absent[i] }).collect()
}

const NICHE_CANDIDATES: usize = 4;

struct Around {
    niche: Niche,
    dataful: usize,
    placed: Vec<Placed>,
}
fn around_niche(variants: &[Vec<Lay>], live: &[usize], size: u64, align: u32) -> Option<Around> {
    let others = live.len() as u32 - 1;
    let big = live.iter().copied().filter(|i| round_up(place(&variants[*i], 0, false, Lead::Any).size, align) == size);
    for dataful in big.take(NICHE_CANDIDATES) {
        let v = &variants[dataful];
        let holders = v.iter().enumerate().filter_map(|(i, l)| Some((i, l.niche.filter(|n| n.count >= others)?)));
        for (i, n) in holders.take(NICHE_CANDIDATES) {
            for (ascending, lead) in [(false, Lead::First(i)), (false, Lead::Last(i)), (true, Lead::First(i)), (true, Lead::Last(i))] {
                let data = place(v, 0, ascending, lead);
                if data.size > size {
                    continue;
                }
                let niche = Niche { off: data.offs[i] + n.off, ..n };
                let holes = || vec![(0, niche.off as u64), ((niche.off + niche.ty.bytes()) as u64, size)];
                let mut placed: Vec<Option<Placed>> = (0..variants.len()).map(|_| None).collect();
                let fits = live.iter().filter(|k| **k != dataful).all(|k| {
                    placed[*k] = place_around(&variants[*k], holes());
                    placed[*k].is_some()
                });
                if fits {
                    placed[dataful] = Some(data);
                    let placed = placed.into_iter().enumerate().map(|(k, p)| p.unwrap_or_else(|| Placed { offs: vec![0; variants[k].len()], size: 0, align: 1 })).collect();
                    return Some(Around { niche, dataful, placed });
                }
            }
        }
    }
    None
}

fn with_niche(ty: Ty, variants: &[Vec<Lay>], live: &[usize], absent: &[bool], tagged_size: u64) -> Option<Layout> {
    let sized: Vec<usize> = live.iter().copied().filter(|i| variants[*i].iter().any(|f| !f.zero())).collect();
    let align = live.iter().flat_map(|i| &variants[*i]).map(|f| f.align).max().unwrap_or(1);
    let size = sized.iter().map(|i| round_up(place(&variants[*i], 0, false, Lead::Any).size, align)).max()?;
    let others = live.len() as u32 - 1;
    let Around { niche: n, dataful, placed } = match sized[..] {
        [only] => {
            let v = &variants[only];
            let (i, n) = best_niche(v).filter(|(_, n)| n.count >= others)?;
            let placed: Vec<Placed> =
                variants.iter().enumerate().map(|(k, w)| if k == only { place(w, 0, false, lead(w)) } else { Placed { offs: vec![0; w.len()], size: 0, align: 1 } }).collect();
            Around { niche: Niche { off: n.off + placed[only].offs[i], ..n }, dataful: only, placed }
        }
        _ if size < tagged_size => around_niche(variants, live, size, align)?,
        _ => return None,
    };
    let comps = merge(variants, &placed, absent, vec![], Some(n));
    let leaf = comps.as_ref().map_or(Leaf { comp: 0, shift: 0, ty: n.ty }, |c| find_leaf(c, 0, Comp { ty: n.ty, off: n.off, holds: Holds::Anything }));
    let mut next = n.first;
    let tags: Vec<i64> = (0..variants.len())
        .map(|i| {
            if i == dataful || absent[i] {
                return 0;
            }
            let t = narrow_tag(next, niche_type(n.ty));
            next += n.step;
            t
        })
        .collect();
    let lays = variants.iter().zip(&placed).zip(absent).map(|((v, p), a)| variant_fields(v, &p.offs, if *a { None } else { comps.as_deref() }, 0)).collect();
    Some(Layout {
        ty,
        size,
        align,
        ssa: comps.is_some(),
        dead: false,
        comps: comps.unwrap_or_default().into(),
        niche: (n.count > others).then_some(Niche { first: next, count: n.count - others, ..n }),
        kind: Kind::Enum { tag: Tag::Niche { ty: niche_type(n.ty), off: n.off, leaf: Leaf { ty: niche_type(n.ty), ..leaf }, dataful: dataful as u32 }, variants: finish_variants(lays, absent, |i| tags[i]) },
        reads: Reads::default(),
        endless: false,
    })
}

fn narrow_tag(v: i64, t: Type) -> i64 {
    dream_interp::sem::sx(v as u64, t.scalar_bits())
}

pub fn niche_type(t: Type) -> Type {
    if t == Type::B1 { Type::I8 } else { t }
}

fn merge(variants: &[Vec<Lay>], placed: &[Placed], absent: &[bool], fixed: Vec<Comp>, niche: Option<Niche>) -> Option<Vec<Comp>> {
    let mut all: Vec<(u32, u32, Type)> = vec![];
    for ((v, p), a) in variants.iter().zip(placed).zip(absent) {
        if *a {
            continue;
        }
        for (l, off) in v.iter().zip(&p.offs) {
            if !l.ssa {
                return None;
            }
            all.extend(l.comps.iter().map(|c| (c.off + off, c.ty.bytes(), c.ty)));
        }
    }
    if let Some(n) = niche {
        all.push((n.off, n.ty.bytes(), niche_type(n.ty)));
    }
    all.sort_by_key(|(o, s, _)| (*o, std::cmp::Reverse(*s)));
    let mut comps = fixed;
    let skip = comps.len();
    let mut end = 0;
    for (off, size, ty) in all {
        if comps.len() > skip && off < end {
            let last = comps.last_mut().unwrap();
            if last.ty != ty || last.off != off {
                if last.ty.is_vector() || ty.is_vector() {
                    return None;
                }
                let pointer = [last.ty, ty].into_iter().find(|t| t.is_ptr()).filter(|t| last.off == off && t.bytes() == last.ty.bytes());
                last.ty = if let Some(pointer) = pointer { pointer } else { Type::int_of_bytes(last.ty.bytes()) };
            }
            continue;
        }
        comps.push(Comp { ty, off, holds: Holds::Anything });
        end = off + size;
    }
    (registers(&comps) <= MAX_COMPS).then_some(comps)
}

fn find_leaf(comps: &[Comp], skip: usize, c: Comp) -> Leaf {
    let k = comps.iter().enumerate().skip(skip).find(|(_, s)| s.off <= c.off && c.off < s.off + s.ty.bytes()).expect("leaf outside of every slot").0;
    Leaf { comp: k as u8, shift: ((c.off - comps[k].off) * 8) as u8, ty: c.ty }
}

fn variant_fields(v: &[Lay], offs: &[u32], comps: Option<&[Comp]>, skip: usize) -> Box<[FieldLay]> {
    v.iter()
        .zip(offs)
        .map(|(l, &off)| {
            let leaves = match comps {
                Some(s) => l.comps.iter().map(|c| find_leaf(s, skip, Comp { off: c.off + off, ..*c })).collect(),
                None => Box::default(),
            };
            FieldLay { off, lay: l, first: 0, leaves }
        })
        .collect()
}

