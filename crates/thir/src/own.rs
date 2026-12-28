use crate::body::Body;
use crate::compact::{pack_code, unpack_code};
use dream_base::compact::{Reader, Writer};
use dream_base::opened::Opened;
use std::ops::{Deref, DerefMut};

#[derive(Clone)]
pub enum OwnBody {
    Open(Box<Body>),
    Folded(Box<FoldedBody>),
}

pub struct FoldedBody {
    open: Opened<Body>,
    code: Box<[u8]>,
    facts: Vec<u8>,
    may_be_changed: bool,
}

fn folded(b: &Body) -> Box<[u8]> {
    let mut w = Writer::default();
    pack_code(b, &mut w);
    w.done().into_boxed_slice()
}

impl FoldedBody {
    fn opened(&self) -> &Body {
        self.open.get_or_make(|| Body { facts: self.facts.clone(), ..unpack_code(&mut Reader::new(&self.code)) })
    }
}

impl Clone for FoldedBody {
    fn clone(&self) -> FoldedBody {
        let of_open = self.open.get().filter(|_| self.may_be_changed);
        FoldedBody { open: Opened::new(), code: of_open.map_or_else(|| self.code.clone(), folded), facts: of_open.map_or(&self.facts, |b| &b.facts).clone(), may_be_changed: false }
    }
}

impl OwnBody {
    pub fn fold(&mut self) {
        match self {
            OwnBody::Open(b) => {
                let facts = std::mem::take(&mut b.facts);
                *self = OwnBody::Folded(Box::new(FoldedBody { open: Opened::new(), code: folded(b), facts, may_be_changed: false }));
            }
            OwnBody::Folded(f) => {
                let open = f.open.take();
                if let Some(mut b) = open.filter(|_| std::mem::take(&mut f.may_be_changed)) {
                    let facts = std::mem::take(&mut b.facts);
                    let code = folded(&b);
                    if code != f.code {
                        f.code = code;
                    }
                    if facts != f.facts {
                        f.facts = facts;
                    }
                }
            }
        }
    }
    pub fn forget_what_was_proven(&mut self) {
        let facts = match self {
            OwnBody::Open(b) => &mut b.facts,
            OwnBody::Folded(f) => {
                f.open.get_mut().into_iter().for_each(|b| std::mem::forget(std::mem::take(&mut b.facts)));
                &mut f.facts
            }
        };
        std::mem::forget(std::mem::take(facts));
    }
}
impl From<Box<Body>> for OwnBody {
    fn from(b: Box<Body>) -> OwnBody {
        OwnBody::Open(b)
    }
}
impl Deref for OwnBody {
    type Target = Body;
    #[inline]
    fn deref(&self) -> &Body {
        match self {
            OwnBody::Open(b) => b,
            OwnBody::Folded(f) => f.opened(),
        }
    }
}
impl DerefMut for OwnBody {
    fn deref_mut(&mut self) -> &mut Body {
        match self {
            OwnBody::Open(b) => b,
            OwnBody::Folded(f) => {
                f.opened();
                f.may_be_changed = true;
                f.open.get_mut().expect("it was opened just now")
            }
        }
    }
}
