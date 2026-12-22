use dream_ir::Type;
use dream_thir::Ty;

pub const MAX_COMPS: usize = 6;
pub const WIDE: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Comp {
    pub ty: Type,
    pub off: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Niche {
    pub ty: Type,
    pub off: u32,
    pub first: i64,
    pub step: i64,
    pub count: u32,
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
}
pub type Lay = &'static Layout;

impl Layout {
    pub fn zero(&self) -> bool {
        self.size == 0
    }
    pub fn lazy(&self) -> bool {
        self.size == u64::MAX
    }
    pub fn n(&self) -> usize {
        self.comps.len()
    }
    pub fn stride(&self) -> u32 {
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
    pub fn is_enum(&self) -> bool {
        matches!(self.kind, Kind::Enum { .. })
    }
    pub fn class_count(&self) -> (usize, usize) {
        let g = self.comps.iter().filter(|c| c.ty.is_gpr()).count();
        (g, self.comps.len() - g)
    }
}

pub fn scalar(ty: Ty, t: Type, niche: Option<(i64, i64, u32)>) -> Layout {
    let niche = niche.map(|(first, step, count)| Niche { ty: t, off: 0, first, step, count });
    Layout { ty, size: t.bytes() as u64, align: t.bytes(), ssa: true, dead: false, comps: Box::new([Comp { ty: t, off: 0 }]), niche, kind: Kind::Scalar }
}

pub fn empty(ty: Ty, dead: bool) -> Layout {
    Layout { ty, size: 0, align: 1, ssa: true, dead, comps: Box::new([]), niche: None, kind: Kind::Scalar }
}

pub const NONNULL: Option<(i64, i64, u32)> = Some((0, -1, 256));
pub const RAW: Option<(i64, i64, u32)> = Some((-1, -1, 255));

fn round_up(v: u64, a: u32) -> u64 {
    v.div_ceil(a as u64) * a as u64
}

pub fn fat(ty: Ty) -> Layout {
    let n = NONNULL.map(|(first, step, count)| Niche { ty: Type::PTR, off: 0, first, step, count });
    Layout { ty, size: 16, align: 8, ssa: true, dead: false, comps: Box::new([Comp { ty: Type::PTR, off: 0 }, Comp { ty: Type::I64, off: 8 }]), niche: n, kind: Kind::Scalar }
}

pub fn code_and_env(ty: Ty) -> Layout {
    let mut l = fat(ty);
    l.comps[1].ty = Type::PTR;
    l
}

struct Placed {
    offs: Vec<u32>,
    size: u64,
    align: u32,
}
fn place(fields: &[Lay], start: u64, ascending: bool) -> Placed {
    let mut order: Vec<usize> = (0..fields.len()).collect();
    order.sort_by_key(|i| {
        let l = fields[*i];
        let a = if l.zero() { 0 } else { l.align as i64 };
        if ascending { a } else { -a }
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

pub fn structure(ty: Ty, fields: &[Lay]) -> Layout {
    let p = place(fields, 0, false);
    let ssa = fields.iter().all(|f| f.ssa) && fields.iter().map(|f| f.n()).sum::<usize>() <= MAX_COMPS;
    let mut comps = vec![];
    let mut out = vec![];
    for (l, &off) in fields.iter().zip(&p.offs) {
        let first = comps.len();
        if ssa {
            comps.extend(l.comps.iter().map(|c| Comp { ty: c.ty, off: c.off + off }));
        }
        let leaves = if ssa { l.comps.iter().enumerate().map(|(k, c)| Leaf { comp: (first + k) as u8, shift: 0, ty: c.ty }).collect() } else { Box::default() };
        out.push(FieldLay { off, lay: l, first: first as u8, leaves });
    }
    let niche = fields.iter().zip(&p.offs).filter_map(|(l, off)| l.niche.map(|n| Niche { off: n.off + off, ..n })).reduce(|a, b| if b.count > a.count { b } else { a });
    Layout {
        ty,
        size: round_up(p.size, p.align),
        align: p.align,
        ssa,
        dead: fields.iter().any(|f| f.dead),
        comps: comps.into(),
        niche,
        kind: Kind::Struct(out.into()),
    }
}

pub fn array(ty: Ty, elem: Lay, count: u64) -> Layout {
    let size = elem.size * count;
    let mut l = empty(ty, elem.dead && count > 0);
    l.size = size;
    l.align = elem.align;
    l.ssa = size == 0;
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
    if let Tagging::Any = tagging
        && let Some(l) = with_niche(ty, variants, &live, &absent)
    {
        return l;
    }
    let (tag_ty, start) = match tagging {
        Tagging::Fixed(_) => (Type::I32, 8),
        Tagging::Any if variants.len() <= 256 => (Type::I8, 1),
        Tagging::Any => (Type::I32, 4),
    };
    let placed: Vec<Placed> = variants.iter().zip(&absent).map(|(v, a)| if *a { place(&[], 0, true) } else { place(v, start, true) }).collect();
    let align = placed.iter().map(|p| p.align).max().unwrap_or(1).max(tag_ty.bytes());
    let size = round_up(placed.iter().map(|p| p.size).max().unwrap_or(0).max(tag_ty.bytes() as u64), align);
    let comps = merge(variants, &placed, &absent, vec![Comp { ty: tag_ty, off: 0 }], None);
    let n = variants.len();
    let tag_of = |i: usize| match &tagging {
        Tagging::Any => i as i64,
        Tagging::Fixed(t) => t[i],
    };
    let lays = variants.iter().zip(&placed).zip(&absent).map(|((v, p), a)| if *a { variant_fields(v, &vec![0; v.len()], None, 0) } else { variant_fields(v, &p.offs, comps.as_deref(), 1) }).collect();
    let niche = match tagging {
        Tagging::Any if n < 256 => Some(Niche { ty: tag_ty, off: 0, first: n as i64, step: 1, count: 256 - n as u32 }),
        Tagging::Any => Some(Niche { ty: tag_ty, off: 0, first: n as i64, step: 1, count: 1 << 16 }),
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
    }
}

fn finish_variants(lays: Vec<Box<[FieldLay]>>, absent: &[bool], tag: impl Fn(usize) -> i64) -> Box<[VariantLay]> {
    lays.into_iter().enumerate().map(|(i, fields)| VariantLay { fields, tag: tag(i), absent: absent[i] }).collect()
}

fn with_niche(ty: Ty, variants: &[Vec<Lay>], live: &[usize], absent: &[bool]) -> Option<Layout> {
    let mut sized = live.iter().copied().filter(|i| variants[*i].iter().any(|f| !f.zero()));
    let dataful = sized.next()?;
    if sized.next().is_some() {
        return None;
    }
    let inner = structure(ty, &variants[dataful]);
    let n = inner.niche?;
    let others = live.len() as u32 - 1;
    if n.count < others {
        return None;
    }
    let placed: Vec<Placed> = variants
        .iter()
        .enumerate()
        .map(|(i, v)| if i == dataful { place(v, 0, false) } else { Placed { offs: vec![0; v.len()], size: 0, align: 1 } })
        .collect();
    let comps = if inner.ssa { merge(variants, &placed, absent, vec![], Some(n)) } else { None };
    let leaf = comps.as_ref().map_or(Leaf { comp: 0, shift: 0, ty: n.ty }, |c| find_leaf(c, 0, Comp { ty: n.ty, off: n.off }));
    let mut next = n.first;
    let tags: Vec<i64> = (0..variants.len())
        .map(|i| {
            if i == dataful || absent[i] {
                return 0;
            }
            let t = next;
            next += n.step;
            t
        })
        .collect();
    let lays = variants.iter().zip(&placed).map(|(v, p)| variant_fields(v, &p.offs, comps.as_deref(), 0)).collect();
    Some(Layout {
        ty,
        size: inner.size,
        align: inner.align,
        ssa: comps.is_some(),
        dead: false,
        comps: comps.unwrap_or_default().into(),
        niche: (n.count > others).then_some(Niche { first: next, count: n.count - others, ..n }),
        kind: Kind::Enum { tag: Tag::Niche { ty: niche_type(n.ty), off: n.off, leaf: Leaf { ty: niche_type(n.ty), ..leaf }, dataful: dataful as u32 }, variants: finish_variants(lays, absent, |i| tags[i]) },
    })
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
                if last.ty.is_vector() {
                    return None;
                }
                last.ty = Type::int_of_bytes(last.ty.bytes());
            }
            continue;
        }
        comps.push(Comp { ty, off });
        end = off + size;
    }
    (comps.len() <= MAX_COMPS).then_some(comps)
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
                Some(s) => l.comps.iter().map(|c| find_leaf(s, skip, Comp { ty: c.ty, off: c.off + off })).collect(),
                None => Box::default(),
            };
            FieldLay { off, lay: l, first: 0, leaves }
        })
        .collect()
}

