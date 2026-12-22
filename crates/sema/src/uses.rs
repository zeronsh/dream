use crate::choices::Cursor;
use crate::cx::{Cx, Names};
use dream_ast::Ident;
use dream_thir::DefId;
use std::cell::Cell;
use std::sync::Mutex;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Meaning {
    Def(DefId),
    Variant(DefId, u32),
    Field(DefId, u32, u32),
    TypeParam,
    Local { declared: u32, mutable: bool, param: bool },
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Name {
    pub at: u32,
    pub meaning: Meaning,
    pub reader: Reader,
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Reader {
    Import,
    Header(DefId),
    Body(DefId),
}

thread_local! {
    static READER: Cell<Reader> = const { Cell::new(Reader::Import) };
}

const SHARDS: usize = 16;

#[derive(Default)]
pub struct Uses {
    shards: [Mutex<Vec<Name>>; SHARDS],
    pub(crate) cursor: Cursor,
}
impl Uses {
    fn add(&self, at: u32, meaning: Meaning) {
        self.shards[at as usize / 256 % SHARDS].lock().unwrap().push(Name { at, meaning, reader: READER.get() });
    }
    pub fn take_names(&self) -> Vec<Name> {
        let mut all: Vec<_> = self.shards.iter().flat_map(|s| std::mem::take(&mut *s.lock().unwrap())).collect();
        all.sort_unstable();
        all.dedup();
        all
    }
    pub fn sorted(self) -> Vec<(u32, Meaning)> {
        let mut all: Vec<_> = self.take_names().into_iter().map(|n| (n.at, n.meaning)).collect();
        all.dedup();
        all
    }
}
pub(crate) fn read_by<T>(reader: Reader, run: impl FnOnce() -> T) -> T {
    let outer = READER.replace(reader);
    let result = run();
    READER.set(outer);
    result
}

impl Cx<'_> {
    pub fn note(&self, name: Ident, meaning: Meaning) {
        if let Some(uses) = self.uses
            && !name.span.is_none()
            && self.sm.text(name.span) == name.sym.as_str()
        {
            uses.add(name.span.lo, meaning);
        }
    }
    pub fn note_def(&self, name: Ident, d: DefId) {
        if d.is_some() {
            self.note(name, Meaning::Def(d));
        }
    }
    pub fn note_names(&self, name: Ident, n: Names) {
        if n.variant.0.is_some() {
            self.note(name, Meaning::Variant(n.variant.0, n.variant.1));
        }
        [n.ty, n.val, n.module].into_iter().find(|d| d.is_some()).into_iter().for_each(|d| self.note_def(name, d));
    }
}
