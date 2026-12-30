use crate::*;
use dream_base::compact::{Compact, Reader, Writer};
use dream_base::source::Squeezed;
use dream_base::{FileId, Opened};
use std::ops::{Deref, DerefMut};

#[derive(Clone, Debug)]
pub enum Sheet {
    Open(Box<Ast>, Option<Written>),
    Closed(Closed),
}
#[derive(Clone, Copy, Debug)]
pub struct Written {
    pub file: FileId,
    pub text: &'static Squeezed,
    pub base: u32,
    pub parse: fn(FileId, &str, u32) -> Ast,
}
#[derive(Clone, Debug)]
pub struct Closed {
    from: Written,
    files: u32,
    since: Box<[u8]>,
}
macro_rules! folding {
    ($run:ident) => { $run!(tokens exprs pats tys stmts expr_lists pat_lists ty_lists segs generic_args args fn_ty_params closure_params field_inits field_pats arms interp loop_specs) };
}
static OPENED: Opened<Ast> = Opened::new();

impl Default for Sheet {
    fn default() -> Sheet {
        Sheet::Open(Box::default(), None)
    }
}
impl Sheet {
    pub fn as_written(ast: Ast, from: Written) -> Sheet {
        Sheet::Open(Box::new(ast), Some(from))
    }
    pub fn close(&mut self, from: Written, files: usize) {
        let mut w = Writer::default();
        match self {
            Sheet::Open(a, Some(_)) => Since::nothing(a).put(&mut w),
            _ => Since::between(&(from.parse)(from.file, &from.text.read_once(), from.base), self).put(&mut w),
        }
        *self = Sheet::Closed(Closed { from, files: files as u32, since: w.done().into_boxed_slice() });
    }
    pub fn is_folded(&self) -> bool {
        matches!(self, Sheet::Open(a, _) if a.tokens.is_folded())
    }
    pub fn fold(&mut self) {
        let Sheet::Open(a, _) = self else { return };
        macro_rules! folded {
            ($($part:ident)*) => { $(a.$part.fold();)* };
        }
        folding!(folded);
    }
    pub fn file(&self) -> FileId {
        match self {
            Sheet::Open(a, _) => a.file.0,
            Sheet::Closed(c) => c.from.file,
        }
    }
    pub fn is(&self, ast: &Ast) -> bool {
        match self {
            Sheet::Open(a, _) => std::ptr::eq(&**a, ast),
            Sheet::Closed(c) => c.from.file == ast.file.0 && std::ptr::eq(Sheet::open(c), ast),
        }
    }
    #[cold]
    fn open(c: &Closed) -> &'static Ast {
        OPENED.get(c.from.parse as usize, c.files as usize, c.from.file.0 as usize, || {
            let mut a = (c.from.parse)(c.from.file, c.from.text, c.from.base);
            Since::take(&mut Reader::new(&c.since)).apply(&mut a);
            a
        })
    }
}
impl Ast {
    pub fn take_folded(&mut self) -> Ast {
        macro_rules! folded {
            ($($part:ident)*) => {{
                $(let $part = self.$part.take_folded();)*
                Ast { $($part,)* ..self.take_all() }
            }};
        }
        folding!(folded)
    }
}
impl Deref for Sheet {
    type Target = Ast;
    #[inline]
    fn deref(&self) -> &Ast {
        match self {
            Sheet::Open(a, _) => a,
            Sheet::Closed(c) => Sheet::open(c),
        }
    }
}
impl DerefMut for Sheet {
    #[inline]
    fn deref_mut(&mut self) -> &mut Ast {
        if let Sheet::Closed(c) = self {
            *self = Sheet::Open(Box::new(Sheet::open(c).clone()), None);
        }
        match self {
            Sheet::Open(a, from) => {
                *from = None;
                a
            }
            Sheet::Closed(_) => unreachable!("it was opened"),
        }
    }
}
impl From<Ast> for Sheet {
    fn from(a: Ast) -> Sheet {
        Sheet::Open(Box::new(a), None)
    }
}

struct Changes<T> {
    len: u32,
    changed: Vec<(u32, T)>,
    more: Vec<T>,
}
impl<T: Clone + PartialEq> Changes<T> {
    fn none(len: usize) -> Changes<T> {
        Changes { len: len as u32, changed: vec![], more: vec![] }
    }
    fn between(before: &[T], after: &[T]) -> Changes<T> {
        let len = before.len().min(after.len());
        let changed = (0..len).filter(|i| before[*i] != after[*i]).map(|i| (i as u32, after[i].clone())).collect();
        Changes { len: len as u32, changed, more: after[len..].to_vec() }
    }
    fn apply(self, to: &mut Vec<T>) {
        to.truncate(self.len as usize);
        self.changed.into_iter().for_each(|(i, x)| to[i as usize] = x);
        to.extend(self.more);
    }
}
impl<T: Compact> Compact for Changes<T> {
    fn put(&self, w: &mut Writer) {
        self.len.put(w);
        self.changed.put(w);
        self.more.put(w);
    }
    fn take(r: &mut Reader) -> Changes<T> {
        Changes { len: Compact::take(r), changed: Compact::take(r), more: Compact::take(r) }
    }
}

macro_rules! since {
    ($($arena:ident: $t:ty),* $(,)?) => {
        struct Since { damaged: Span, strays: u32, written: usize, trusted: Option<Span>, speaks_c: bool, tokens: Changes<Token>, sites: Changes<u32>, root: Changes<ItemId>, $($arena: Changes<$t>),* }
        impl Since {
            fn nothing(a: &Ast) -> Since {
                Since {
                    damaged: a.damaged, strays: a.strays, written: a.written, trusted: a.trusted, speaks_c: a.speaks_c,
                    tokens: Changes::none(a.tokens.len()), sites: Changes::none(a.sites.len()), root: Changes::none(a.root.len()), $($arena: Changes::none(a.$arena.len())),*
                }
            }
            fn between(before: &Ast, after: &Ast) -> Since {
                Since {
                    damaged: after.damaged, strays: after.strays, written: after.written, trusted: after.trusted, speaks_c: after.speaks_c,
                    tokens: Changes::between(&before.tokens, &after.tokens), sites: Changes::between(&before.sites, &after.sites), root: Changes::between(&before.root, &after.root),
                    $($arena: Changes::between(&before.$arena.raw, &after.$arena.raw)),*
                }
            }
            fn apply(self, to: &mut Ast) {
                (to.damaged, to.strays, to.written, to.trusted, to.speaks_c) = (self.damaged, self.strays, self.written, self.trusted, self.speaks_c);
                self.tokens.apply(&mut to.tokens);
                self.sites.apply(&mut to.sites);
                self.root.apply(&mut to.root);
                $(self.$arena.apply(&mut to.$arena.raw);)*
            }
        }
        impl Compact for Since {
            fn put(&self, w: &mut Writer) {
                self.damaged.put(w);
                self.strays.put(w);
                w.len(self.written);
                self.trusted.put(w);
                self.speaks_c.put(w);
                self.tokens.put(w);
                self.sites.put(w);
                self.root.put(w);
                $(self.$arena.put(w);)*
            }
            fn take(r: &mut Reader) -> Since {
                Since {
                    damaged: Compact::take(r), strays: Compact::take(r), written: r.len(), trusted: Compact::take(r), speaks_c: Compact::take(r),
                    tokens: Compact::take(r), sites: Compact::take(r), root: Compact::take(r), $($arena: Compact::take(r)),*
                }
            }
        }
    };
}
crate::join::arenas!(since);
