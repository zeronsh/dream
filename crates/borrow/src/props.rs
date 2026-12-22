use dream_base::{FxHashMap, Symbol};
use dream_thir::*;

pub const O: u16 = 1;
pub const V0: u16 = 2;
pub const V1: u16 = 4;
pub const SLOTS: u16 = O | V0 | V1;
pub const LINEAR: u16 = 8;
pub const EXCLUSIVE: u16 = 16;
pub const ITERATOR: u16 = 32;
pub const LENDS: u16 = 64;
pub const STORES_LINEAR: u16 = 128;
pub const VIEWS_OWNED: u16 = 256;
pub const CONFINED: u16 = 512;
pub const GENERIC: u16 = 1024;
pub const GROWS: u16 = 2048;
pub const SHARED: u16 = 4096;
pub const RAW: u16 = 8192;
const KNOWN: u16 = 1 << 15;
const UNKNOWN_CONTENT: u16 = SLOTS | LENDS | VIEWS_OWNED | GROWS | RAW;

#[derive(Default)]
pub struct Props {
    known: Vec<u16>,
    open: FxHashMap<Ty, u16>,
    touched_open: bool,
    pub linear_param: Option<u32>,
}

fn behind_view(content: u16) -> u16 {
    let kept = if content & SLOTS != 0 { V1 } else { 0 };
    let owned = if content & O != 0 { VIEWS_OWNED } else { 0 };
    kept | owned | content & (EXCLUSIVE | STORES_LINEAR | VIEWS_OWNED | CONFINED | GENERIC | SHARED)
}
fn behind_ptr(content: u16) -> u16 {
    let views = if content & (V0 | V1) != 0 { V1 } else { 0 };
    let linear = if content & LINEAR != 0 { STORES_LINEAR } else { 0 };
    views | linear | content & (EXCLUSIVE | STORES_LINEAR | VIEWS_OWNED | CONFINED | GENERIC | SHARED)
}

impl Props {
    #[inline]
    pub fn of(&mut self, p: &Program, t: Ty) -> u16 {
        match self.known.get(t.0 as usize) {
            Some(k) if k & KNOWN != 0 => k & !KNOWN,
            _ => self.compute(p, t),
        }
    }
    fn compute(&mut self, p: &Program, t: Ty) -> u16 {
        if let Some(assumed) = self.open.get(&t) {
            self.touched_open = true;
            return *assumed;
        }
        let outer = std::mem::replace(&mut self.touched_open, false);
        let mut r = 0;
        if let TyKind::Adt(..) = t.kind() {
            if self.open.len() > 40 {
                self.touched_open = true;
                return UNKNOWN_CONTENT | EXCLUSIVE | GENERIC;
            }
            loop {
                self.open.insert(t, r);
                let next = self.shallow(p, t);
                if next == r {
                    break;
                }
                r = next;
            }
            self.open.remove(&t);
        } else {
            r = self.shallow(p, t);
        }
        if !self.touched_open || self.open.is_empty() {
            if self.known.len() <= t.0 as usize {
                self.known.resize(t.0 as usize + 256, 0);
            }
            self.known[t.0 as usize] = r | KNOWN;
        }
        self.touched_open |= outer;
        r
    }
    fn shallow(&mut self, p: &Program, t: Ty) -> u16 {
        match t.kind() {
            TyKind::Str => V0,
            TyKind::Slice(x) | TyKind::View(x) => {
                let content = self.of(p, x);
                V0 | behind_view(content) | if content & SHARED != 0 { content & GROWS } else { 0 }
            }
            TyKind::MutRef(x) => {
                let content = self.of(p, x);
                V0 | EXCLUSIVE | behind_view(content) | content & GROWS
            }
            TyKind::Ptr(x) => O | V0 | RAW | behind_ptr(self.of(p, x)),
            TyKind::Array(x, _) => LENDS | self.of(p, x),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().fold(0, |a, x| a | self.of(p, *x)),
            TyKind::Adt(d, args) => {
                let Some(a) = p.adts.get(&d) else { return UNKNOWN_CONTENT };
                let confined = p.lang.items.get(&Symbol::intern("Confined")) == Some(&d);
                let mut r = if a.linear { LINEAR } else { 0 } | if confined { CONFINED | SHARED } else { 0 };
                for f in a.variants.iter().flat_map(|v| &v.fields) {
                    r |= match f.ty.kind() {
                        TyKind::Ptr(x) => O | LENDS | GROWS | behind_ptr(self.of(p, x.subst(args))),
                        _ => self.of(p, f.ty.subst(args)),
                    };
                }
                if r & O != 0 && dream_sema::resolve::is_copy(p, t) {
                    r |= RAW;
                }
                r
            }
            TyKind::Fn(_) => UNKNOWN_CONTENT | CONFINED,
            TyKind::Closure(..) => UNKNOWN_CONTENT | EXCLUSIVE,
            TyKind::Opaque(f, args) => {
                let item = p.opaque.get(&f).map_or(UNKNOWN_CONTENT, |o| self.of(p, dream_sema::resolve::normalize(p, o.item.subst(args))));
                let unviewed = if item & (V0 | V1) == 0 { V1 } else { 0 } | if item & (O | VIEWS_OWNED) == 0 { VIEWS_OWNED } else { 0 };
                (UNKNOWN_CONTENT | EXCLUSIVE | ITERATOR | CONFINED) & !unviewed & !(!item & GROWS)
            }
            TyKind::Param(..) | TyKind::Assoc { .. } => {
                let linear = self.linear_param.is_some_and(|i| t.any(&mut |x| matches!(x.kind(), TyKind::Param(j, _) if j == i)));
                UNKNOWN_CONTENT | GENERIC | if linear { LINEAR } else { 0 }
            }
            TyKind::Error | TyKind::Never | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::ConstInt(_) | TyKind::Service(..) | TyKind::Infer(_) => 0,
        }
    }
}

pub fn is_scalar(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Ptr(_) | TyKind::Never | TyKind::Tuple(&[]) | TyKind::Simd(..))
}
