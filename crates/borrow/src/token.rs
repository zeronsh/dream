use crate::flow;
use crate::path::Path;
use crate::sets::{Set, Sets};
use dream_base::{FxHashMap, Span};
use dream_thir::{DefId, LocalId};

pub const NOWHERE: u32 = u32::MAX;
pub const ITSELF: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Token {
    Loan { root: u32, path: Path, exclusive: bool, site: Span, within: u32 },
    Param { local: LocalId, slot: u8 },
    Region { handler: LocalId },
    Caller { alloc: bool },
    Behind { root: u32, site: Span },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Death {
    Written,
    Borrowed,
    Ran,
    Moved,
    Read,
    ScopeEnd,
    StatementEnd,
    Handed,
    Waited,
    Freed,
}
#[derive(Clone, Copy, Debug)]
pub struct Event {
    pub death: Death,
    pub span: Span,
    pub token: u32,
    pub callee: DefId,
    pub in_content: bool,
    pub of_a_part: bool,
    pub by_pointer: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Gone {
    pub path: Path,
    pub span: Span,
    pub unset: bool,
}

#[derive(Default)]
pub struct Tokens {
    pub all: Vec<Token>,
    ids: FxHashMap<Token, u32>,
    roots: Vec<u8>,
    blooms: Vec<u64>,
    pub gone: Vec<Gone>,
    gone_ids: FxHashMap<Gone, u32>,
    pub paths: Vec<Path>,
    path_ids: FxHashMap<Path, u32>,
    ties: FxHashMap<(u32, bool), u32>,
    rooms: FxHashMap<u32, u32>,
    shown: FxHashMap<u32, u32>,
    kinds: Vec<Tie>,
    addresses: FxHashMap<(u32, Tie), u32>,
    through: FxHashMap<u32, u32>,
    pub only_views: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Tie {
    None,
    Handed,
    Run,
    Room,
    Shown,
    Address,
    AddressToChange,
    AddressToRead,
    ChangedWhenRun,
    Through,
}

const LENT: u8 = 1;
const LENT_EXCLUSIVELY: u8 = 2;

#[inline]
fn root_bit(root: u32) -> u64 {
    1 << (root.wrapping_mul(0x9e37_79b1) >> 26)
}

impl Tokens {
    pub fn clear(&mut self, roots: usize) {
        self.all.clear();
        self.ids.clear();
        self.roots.clear();
        self.roots.resize(roots, 0);
        self.blooms.clear();
        self.gone.clear();
        self.gone_ids.clear();
        self.paths.clear();
        self.path_ids.clear();
        self.ties.clear();
        self.rooms.clear();
        self.shown.clear();
        self.kinds.clear();
        self.addresses.clear();
        self.through.clear();
    }
    pub fn tie(&mut self, t: u32, of_run: bool) -> u32 {
        if self.is_tie_of_run(t) || self.is_tie(t) && !of_run {
            return t;
        }
        let next = self.all.len() as u32;
        let id = *self.ties.entry((t, of_run)).or_insert(next);
        if id == next {
            self.all.push(self.all[t as usize]);
            self.kinds.resize(next as usize + 1, Tie::None);
            self.kinds[next as usize] = if of_run { Tie::Run } else { Tie::Handed };
        }
        id
    }
    pub fn room(&mut self, t: u32) -> u32 {
        if self.kinds.get(t as usize).is_some_and(|k| *k != Tie::None) {
            return t;
        }
        let next = self.all.len() as u32;
        let id = *self.rooms.entry(t).or_insert(next);
        if id == next {
            self.all.push(self.all[t as usize]);
            self.kinds.resize(next as usize + 1, Tie::None);
            self.kinds[next as usize] = Tie::Room;
        }
        id
    }
    pub fn without_cells(&mut self, t: u32) -> u32 {
        if self.kinds.get(t as usize).is_some_and(|k| *k != Tie::None) {
            return t;
        }
        let next = self.all.len() as u32;
        let id = *self.shown.entry(t).or_insert(next);
        if id == next {
            self.all.push(self.all[t as usize]);
            self.kinds.resize(next as usize + 1, Tie::None);
            self.kinds[next as usize] = Tie::Shown;
        }
        id
    }
    pub fn address(&mut self, t: u32, how: Tie) -> u32 {
        if self.kinds.get(t as usize).is_some_and(|k| *k != Tie::None) {
            return t;
        }
        let next = self.all.len() as u32;
        let id = *self.addresses.entry((t, how)).or_insert(next);
        if id == next {
            self.all.push(self.all[t as usize]);
            self.kinds.resize(next as usize + 1, Tie::None);
            self.kinds[next as usize] = how;
        }
        id
    }
    pub fn through(&mut self, t: u32) -> u32 {
        let next = self.all.len() as u32;
        let id = *self.through.entry(t).or_insert(next);
        if id == next {
            self.all.push(self.all[t as usize]);
            self.kinds.resize(next as usize + 1, Tie::None);
            self.kinds[next as usize] = Tie::Through;
        }
        id
    }
    pub fn changes_by_pointer(&self, sets: &Sets, s: Set, root: u32) -> bool {
        sets.get(s).iter().any(|t| self.is_address_to_change(*t) && matches!(self.all[*t as usize], Token::Loan { root: r, exclusive: true, .. } if r == root))
    }
    pub fn any_through(&self) -> bool {
        !self.through.is_empty()
    }
    pub fn is_through(&self, t: u32) -> bool {
        self.kinds.get(t as usize) == Some(&Tie::Through)
    }
    #[inline]
    fn is_no_view(&self, t: u32) -> bool {
        matches!(self.kinds.get(t as usize), Some(Tie::Address | Tie::AddressToChange | Tie::AddressToRead | Tie::ChangedWhenRun | Tie::Through))
    }
    #[inline]
    pub fn is_address(&self, t: u32) -> bool {
        matches!(self.kinds.get(t as usize), Some(Tie::Address | Tie::AddressToChange | Tie::AddressToRead | Tie::ChangedWhenRun))
    }
    pub fn kind(&self, t: u32) -> Tie {
        self.kinds.get(t as usize).copied().unwrap_or(Tie::None)
    }
    #[inline]
    pub fn is_address_to_change(&self, t: u32) -> bool {
        matches!(self.kinds.get(t as usize), Some(Tie::AddressToChange | Tie::ChangedWhenRun))
    }
    pub fn is_changed_when_run(&self, t: u32) -> bool {
        self.kind(t) == Tie::ChangedWhenRun || self.is_address_to_change(t) && matches!(self.all[t as usize], Token::Loan { exclusive: true, .. })
    }
    #[inline]
    pub fn is_without_cells(&self, t: u32) -> bool {
        self.kinds.get(t as usize) == Some(&Tie::Shown)
    }
    #[inline]
    pub fn is_room(&self, t: u32) -> bool {
        self.kinds.get(t as usize) == Some(&Tie::Room)
    }
    #[inline]
    pub fn is_tie(&self, t: u32) -> bool {
        matches!(self.kinds.get(t as usize), Some(Tie::Handed | Tie::Run))
    }
    #[inline]
    pub fn is_tie_of_run(&self, t: u32) -> bool {
        self.kinds.get(t as usize) == Some(&Tie::Run)
    }
    #[inline]
    pub fn has_ties(&self) -> bool {
        !self.ties.is_empty()
    }
    pub fn new_root(&mut self) -> u32 {
        self.roots.push(0);
        self.roots.len() as u32 - 1
    }
    pub fn ensure_root(&mut self, root: u32) {
        if self.roots.len() <= root as usize {
            self.roots.resize(root as usize + 1, 0);
        }
    }
    pub fn id(&mut self, t: Token) -> u32 {
        if let Some(i) = self.ids.get(&t) {
            return *i;
        }
        let i = self.all.len() as u32;
        self.all.push(t);
        self.ids.insert(t, i);
        let (root, flags) = match t {
            Token::Loan { root, exclusive, .. } => (root, if exclusive { LENT | LENT_EXCLUSIVELY } else { LENT }),
            Token::Param { local, .. } | Token::Region { handler: local } => (local.0, LENT),
            Token::Behind { root, .. } => (root, LENT),
            Token::Caller { .. } => return i,
        };
        self.roots[root as usize] |= flags;
        i
    }
    pub fn gone_id(&mut self, g: Gone) -> u32 {
        let next = self.gone.len() as u32;
        let id = *self.gone_ids.entry(g).or_insert(next);
        if id == next {
            self.gone.push(g);
        }
        id
    }
    pub fn path_id(&mut self, p: Path) -> u32 {
        let next = self.paths.len() as u32;
        let id = *self.path_ids.entry(p).or_insert(next);
        if id == next {
            self.paths.push(p);
        }
        id
    }
    #[inline]
    pub fn is_lent(&self, root: u32) -> bool {
        self.roots[root as usize] & LENT != 0
    }
    #[inline]
    pub fn is_lent_exclusively(&self, root: u32) -> bool {
        self.roots[root as usize] & LENT_EXCLUSIVELY != 0
    }
    pub fn root(&self, t: u32) -> u32 {
        match self.all[t as usize] {
            Token::Loan { root, .. } | Token::Behind { root, .. } => root,
            Token::Param { local, .. } | Token::Region { handler: local } => local.0,
            Token::Caller { .. } => NOWHERE,
        }
    }
    fn bloom(&mut self, sets: &Sets, s: Set) -> u64 {
        let i = s.0 as usize;
        if self.blooms.len() <= i {
            self.blooms.resize(i + 64, 0);
        }
        if self.blooms[i] == 0 {
            self.blooms[i] = sets.get(s).iter().fold(0, |b, t| b | root_bit(self.root(*t)));
        }
        self.blooms[i]
    }
    pub fn hit(&mut self, sets: &Sets, s: Set, root: u32, path: Path, death: Death) -> Option<u32> {
        self.hit_apart_from(sets, s, root, path, death, &[], false)
    }
    pub fn hit_apart_from(&mut self, sets: &Sets, s: Set, root: u32, path: Path, death: Death, spared: &[u32], views_last: bool) -> Option<u32> {
        if s.is_empty() || self.bloom(sets, s) & root_bit(root) == 0 {
            return None;
        }
        sets.get(s).iter().copied().filter(|t| !self.only_views || !self.is_no_view(*t) || death == Death::Freed && self.is_through(*t)).find(|t| match self.all[*t as usize] {
            Token::Loan { root: r, path: p, exclusive, .. } => r == root && p.overlaps(path) && (exclusive || death != Death::Read) && !spared.contains(t),
            Token::Param { local, slot } if views_last && matches!(slot as usize, flow::TOP | flow::DEEP) && local.0 == root => false,
            Token::Param { local: r, .. } | Token::Region { handler: r } => r.0 == root && matches!(death, Death::ScopeEnd | Death::Handed),
            Token::Behind { root: r, .. } => r == root && matches!(death, Death::Written | Death::Freed),
            Token::Caller { .. } => false,
        })
    }
}
