use crate::compact::{Compact, Reader, Writer};
use std::fmt::{Debug, Formatter, Result};
use std::ops::{Deref, DerefMut};
use std::sync::OnceLock;

#[derive(Clone)]
pub enum Folding<T> {
    Open(T),
    Folded(Box<Folded<T>>),
}

#[derive(Clone)]
pub struct Folded<T> {
    open: OnceLock<T>,
    bytes: Box<[u8]>,
}

impl<T: Compact> Folded<T> {
    fn unfolded(&self) -> T {
        T::take(&mut Reader::new(&self.bytes))
    }
    #[cold]
    #[inline(never)]
    fn opened(&self) -> &T {
        self.open.get_or_init(|| self.unfolded())
    }
}
impl<T: Compact> Folding<T> {
    pub fn fold(&mut self) {
        match self {
            Folding::Open(open) => {
                let mut w = Writer::default();
                open.put(&mut w);
                *self = Folding::Folded(Box::new(Folded { open: OnceLock::new(), bytes: w.done().into_boxed_slice() }));
            }
            Folding::Folded(f) => f.open = OnceLock::new(),
        }
    }
    #[cold]
    #[inline(never)]
    fn stay_open(&mut self) {
        if let Folding::Folded(f) = self {
            *self = Folding::Open(f.open.take().unwrap_or_else(|| f.unfolded()));
        }
    }
}
impl<T: Compact> Deref for Folding<T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        match self {
            Folding::Open(open) => open,
            Folding::Folded(f) => f.opened(),
        }
    }
}
impl<T: Compact> DerefMut for Folding<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        if let Folding::Folded(_) = self {
            self.stay_open();
        }
        match self {
            Folding::Open(open) => open,
            Folding::Folded(_) => unreachable!(),
        }
    }
}
impl<T> From<T> for Folding<T> {
    #[inline]
    fn from(open: T) -> Folding<T> {
        Folding::Open(open)
    }
}
impl<T: Default> Default for Folding<T> {
    fn default() -> Folding<T> {
        T::default().into()
    }
}
impl<T: Compact + Debug> Debug for Folding<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        (**self).fmt(f)
    }
}
impl<T: Compact + PartialEq> PartialEq for Folding<T> {
    fn eq(&self, other: &Folding<T>) -> bool {
        **self == **other
    }
}
