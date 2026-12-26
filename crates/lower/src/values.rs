use crate::consts::{ConstImage, ConstLink, value_everywhere};
use crate::cx::{Cx, LangIds, Opts, Roles, Shared, Tables};
use crate::layout::*;
use dream_base::{FxHashMap, SourceMap, sym};
use dream_obj::Target;
use dream_thir::*;
use std::sync::{Arc, LazyLock, Mutex};

const FUEL: u64 = 1 << 26;
const MOST: usize = 1 << 20;

#[derive(Clone, Debug, PartialEq)]
pub enum Known {
    Int(i128),
    Bool(bool),
    Text(Box<[u8]>),
    Fields(u32, Box<[Known]>),
    Elements(Box<[Known]>),
    List(Box<[Known]>),
    Unknown,
}

pub struct Values {
    opts: Opts,
    lang: LangIds,
    roles: Arc<Roles>,
    shared: Arc<Shared>,
    worked_out: Mutex<Vec<WorkedOut>>,
}

impl Values {
    pub fn new(p: &Program) -> Values {
        let opts = Opts { target: Target::for_comptime(dream_base::word::bits() == 32), without_program: crate::is_without_program(p), ..Opts::default() };
        let cx = Cx::new(p, p, nowhere(), opts);
        Values { opts, lang: cx.lang, roles: cx.roles.clone(), shared: cx.shared.clone(), worked_out: Mutex::default() }
    }
    pub fn of(&self, p: &Program, d: DefId, ty: Ty) -> Option<Known> {
        let made = dream_base::crash::catch(|| {
            let mut cx = Cx::with(p, p, nowhere(), self.opts, self.lang, self.roles.clone(), self.shared.clone(), Tables::default());
            (cx.everywhere, cx.fuel) = (true, FUEL);
            let (image, new) = value_everywhere(&cx, d, ty)?;
            self.worked_out.lock().unwrap().extend(new);
            let links = (0..).zip(image.iter()).flat_map(|(k, b)| b.links.iter().map(move |(at, to, add)| ((k, *at as u64), (*to, *add)))).collect();
            Reader { cx: &cx, image: &image, links, left: MOST }.read(0, 0, ty, cx.layout(ty))
        });
        made.ok().flatten()
    }
    pub fn take_worked_out(&self) -> Vec<WorkedOut> {
        std::mem::take(&mut self.worked_out.lock().unwrap())
    }
}

fn nowhere() -> &'static SourceMap {
    static NOWHERE: LazyLock<SourceMap> = LazyLock::new(SourceMap::default);
    &NOWHERE
}

struct Reader<'r, 'a> {
    cx: &'r Cx<'a>,
    image: &'r ConstImage,
    links: FxHashMap<(usize, u64), (ConstLink, i64)>,
    left: usize,
}
impl Reader<'_, '_> {
    fn word(&self, blob: usize, at: u64, bytes: u64) -> Option<u64> {
        let mut all = [0u8; 8];
        all.get_mut(..bytes as usize)?.copy_from_slice(self.image[blob].data.get(at as usize..(at + bytes) as usize)?);
        Some(u64::from_le_bytes(all))
    }
    fn behind(&self, blob: usize, at: u64) -> Option<(usize, u64)> {
        let (ConstLink::Blob(to), add) = *self.links.get(&(blob, at))? else { return None };
        Some((to, u64::try_from(add).ok()?))
    }
    fn elements(&mut self, blob: usize, at: u64, count: u64, elem: Lay) -> Option<Box<[Known]>> {
        if count as usize > self.left || elem.lazy() {
            return None;
        }
        (0..count).map(|k| self.read(blob, at + k * elem.size, elem.ty, elem)).collect()
    }
    fn pointed(&mut self, blob: usize, ptr: u64, len: u64, elem: Ty) -> Option<(usize, u64, u64, Lay)> {
        let (count, elem) = (self.word(blob, len, self.cx.word() as u64)?, self.cx.layout(elem));
        if count == 0 || elem.zero() {
            return Some((blob, 0, count, elem));
        }
        let (to, from) = self.behind(blob, ptr)?;
        Some((to, from, count, elem))
    }
    fn fields(&mut self, blob: usize, at: u64, fields: &[FieldLay]) -> Option<Box<[Known]>> {
        fields.iter().map(|f| self.read(blob, at + f.off as u64, f.lay.ty, f.lay)).collect()
    }
    fn read(&mut self, blob: usize, at: u64, ty: Ty, l: Lay) -> Option<Known> {
        self.left = self.left.checked_sub(1)?;
        Some(match (ty.kind(), &l.kind) {
            (TyKind::Int(i), _) => {
                let v = self.word(blob, at, l.size)?;
                let unused = 64 - i.bits();
                Known::Int(if i.signed() { ((v << unused) as i64 >> unused) as i128 } else { v as i128 })
            }
            (TyKind::Char, _) => Known::Int(self.word(blob, at, l.size)? as i128),
            (TyKind::Bool, _) => Known::Bool(self.word(blob, at, 1)? != 0),
            (TyKind::Str, _) => {
                let (blob, from, n, _) = self.pointed(blob, at, at + self.cx.word() as u64, Ty::U8)?;
                let text = if n == 0 { &[][..] } else { self.image[blob].data.get(from as usize..(from + n) as usize)? };
                self.left = self.left.checked_sub(text.len() / 8)?;
                Known::Text(text.into())
            }
            (TyKind::Slice(t), _) => {
                let (blob, from, n, elem) = self.pointed(blob, at, at + self.cx.word() as u64, t)?;
                Known::List(self.elements(blob, from, n, elem)?)
            }
            (TyKind::View(t), _) => {
                let inner = self.cx.layout(t);
                if inner.lazy() || inner.zero() {
                    return None;
                } else if inner.ssa {
                    self.read(blob, at, t, inner)?
                } else {
                    let (to, from) = self.behind(blob, at)?;
                    self.read(to, from, t, inner)?
                }
            }
            (TyKind::Adt(d, args), Kind::Struct(f)) if d == self.cx.lang.vec => {
                let (blob, from, n, elem) = self.pointed(blob, at + f[0].off as u64, at + f[1].off as u64, args[0])?;
                Known::List(self.elements(blob, from, n, elem)?)
            }
            (TyKind::Adt(d, _), _) if self.cx.p.is_std(d) && ![sym::OPTION, sym::RESULT_TYPE, sym::ORDERING].iter().any(|n| self.cx.p.lang.items.get(n) == Some(&d)) => Known::Unknown,
            (TyKind::Tuple(_) | TyKind::Adt(..), Kind::Struct(f)) => Known::Fields(0, self.fields(blob, at, f)?),
            (_, Kind::Array { elem, count }) => Known::Elements(self.elements(blob, at, *count, elem)?),
            (TyKind::Adt(..), Kind::Enum { tag, variants }) => {
                let holds = |tag: u64, v: &VariantLay, bytes: u64| !v.absent && (v.tag as u64) << (64 - 8 * bytes) == tag << (64 - 8 * bytes);
                let is = match *tag {
                    Tag::None { only } => only as usize,
                    Tag::Direct { ty } => {
                        let tag = self.word(blob, at, ty.bytes() as u64)?;
                        variants.iter().position(|v| holds(tag, v, ty.bytes() as u64))?
                    }
                    Tag::Niche { dataful, off, .. } if self.links.contains_key(&(blob, at + off as u64)) => dataful as usize,
                    Tag::Niche { ty, off, dataful, .. } => {
                        let (tag, bytes) = (self.word(blob, at + off as u64, ty.bytes() as u64)?, ty.bytes() as u64);
                        (0..variants.len()).find(|i| *i != dataful as usize && holds(tag, &variants[*i], bytes)).unwrap_or(dataful as usize)
                    }
                };
                Known::Fields(is as u32, self.fields(blob, at, &variants[is].fields)?)
            }
            _ => Known::Unknown,
        })
    }
}
