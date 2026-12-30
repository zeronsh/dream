use crate::shared::{FnInfo, Several, Shared};
use crate::visit::children;
use dream_sema::resolve;
use dream_base::{BitSet, FxHashMap, FxHashSet, Hash128, List, Pool, Slots, StableHasher, StrongHasher, Symbol, par::par_map};
use dream_thir::reads::{Read, Reads, What, note, separately, tracked};
use dream_thir::*;
use std::borrow::Cow;
use std::sync::OnceLock;

pub trait ProofCache: Sync {
    fn get(&self, key: Hash128) -> Option<Vec<u8>>;
    fn put(&self, key: Hash128, proof: &[u8]);
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum View {
    Contract,
    Whole,
    Deep,
    Spoken,
}

pub type Node = (DefId, View);

const BODY: u64 = 0;
const SUMMARY: u64 = 1;
const AROUND: u64 = 2;
const KINDS: u64 = 3;
const IS_KNOWN: u32 = 1 << 31;

#[derive(Clone, Copy)]
struct PathsOfDefs<'a> {
    std: &'a [Hash128],
    own: &'a [Hash128],
}
impl PathsOfDefs<'_> {
    fn of(&self, d: DefId) -> Option<Hash128> {
        let d = d.0 as usize;
        self.std.get(d).or_else(|| self.own.get(d.checked_sub(self.std.len())?)).copied()
    }
    fn iter(&self) -> impl ExactSizeIterator<Item = Hash128> {
        (0..self.std.len() + self.own.len()).map(|d| if d < self.std.len() { self.std[d] } else { self.own[d - self.std.len()] })
    }
}
fn known_paths(p: &Program) -> &[Hash128] {
    if p.std_is_built_in { &p.library.paths } else { &[] }
}

pub struct ByPath<'a> {
    paths: PathsOfDefs<'a>,
    defs: OnceLock<Option<FxHashMap<u64, DefId>>>,
}
impl<'a> ByPath<'a> {
    pub fn new(sh: &'a Shared, closures: &'a Closures) -> ByPath<'a> {
        ByPath { paths: PathsOfDefs { std: known_paths(sh.p), own: sh.settled().map_or(&closures.paths, |s| &s.paths) }, defs: OnceLock::new() }
    }
    pub fn encode_entry(&self, answered: Hash128, asked: &[Read], reads: Option<&[Read]>, out: &mut Vec<u8>) {
        out.extend([answered.0, answered.1].into_iter().flat_map(u64::to_le_bytes));
        self.encode(Some(asked), out);
        self.encode(reads, out);
    }
    #[allow(clippy::type_complexity)]
    pub fn entry<'d>(&self, data: &'d [u8]) -> Option<(Hash128, Vec<Read>, Option<Vec<Read>>, &'d [u8])> {
        let (answered, data) = data.split_first_chunk::<16>()?;
        let half = |i: usize| u64::from_le_bytes(answered[i..i + 8].try_into().unwrap());
        let (asked, data) = self.decode(data)?;
        let (reads, data) = self.decode(data)?;
        Some((Hash128(half(0), half(8)), asked?, reads, data))
    }
    fn encode(&self, reads: Option<&[Read]>, out: &mut Vec<u8>) {
        let one = |r: &Read| {
            let (kind, d) = match r.what() {
                What::Body(d) => (BODY, d),
                What::Summary(d) => (SUMMARY, d),
                What::Around(d) => (AROUND, d),
                What::Note(_) | What::Line(_) => return None,
            };
            Some(self.paths.of(d)?.0 & !KINDS | kind)
        };
        match reads.and_then(|r| r.iter().map(one).collect::<Option<Vec<u64>>>()) {
            Some(all) => {
                out.extend((IS_KNOWN | all.len() as u32).to_le_bytes());
                out.extend(all.iter().flat_map(|x| x.to_le_bytes()));
            }
            None => out.extend(0u32.to_le_bytes()),
        }
    }
    fn decode<'d>(&self, data: &'d [u8]) -> Option<(Option<Vec<Read>>, &'d [u8])> {
        let (count, data) = data.split_first_chunk()?;
        let count = u32::from_le_bytes(*count);
        if count & IS_KNOWN == 0 {
            return Some((None, data));
        }
        if count == IS_KNOWN {
            return Some((Some(vec![]), data));
        }
        let (all, data) = data.split_at_checked((count & !IS_KNOWN) as usize * 8)?;
        let apart = || {
            let defs: FxHashMap<u64, DefId> = self.paths.iter().enumerate().map(|(i, p)| (p.0 & !KINDS, DefId(i as u32))).collect();
            (defs.len() == self.paths.iter().len()).then_some(defs)
        };
        let defs = self.defs.get_or_init(apart).as_ref()?;
        let one = |x: &[u8]| {
            let x = u64::from_le_bytes(x.try_into().unwrap());
            let d = *defs.get(&(x & !KINDS))?;
            match x & KINDS {
                BODY => Some(Read::body(d)),
                SUMMARY => Some(Read::summary(d)),
                AROUND => Some(Read::around(d)),
                _ => None,
            }
        };
        Some((all.chunks_exact(8).map(one).collect(), data))
    }
}
pub fn besides(key: Hash128, answers: Hash128) -> Hash128 {
    StrongHasher::default().hash(key).hash(answers).finish()
}
const OF_USERS_FOR_STD: DefId = DefId::NONE;

struct Own {
    hash: Hash128,
    mentions: Vec<DefId>,
    impls: Vec<DefId>,
}
impl Own {
    fn all(&self) -> impl Iterator<Item = DefId> {
        self.mentions.iter().chain(&self.impls).copied()
    }
}
#[derive(Default)]
pub struct Closures {
    paths: Vec<Hash128>,
    own: Vec<(Node, Own, Reads)>,
    views: Vec<u8>,
    belong: FxHashSet<(Node, Node)>,
}
impl Closures {
    fn views_of(&self, d: DefId, is_deep: bool) -> u8 {
        self.views.get(place(d) * 2 + is_deep as usize).copied().unwrap_or(0)
    }
}
fn place(d: DefId) -> usize {
    if d.is_none() { 0 } else { d.0 as usize + 1 }
}
fn place_of((d, view): Node) -> usize {
    place(d) * 4 + view as usize
}

pub struct Key {
    pub hash: Hash128,
    pub of_course: Hash128,
    pub mentions: Vec<DefId>,
    pub node: Node,
    pub leads_there: bool,
}
type Shape = (Hash128, Vec<DefId>);

struct Keys<'a, 'p> {
    sh: &'a Shared<'p>,
    paths: Cow<'a, [Hash128]>,
    types: Slots<Shape>,
}
const LATELY: usize = 16;

struct Digest<'a, 'p> {
    keys: &'a Keys<'a, 'p>,
    h: StrongHasher,
    mentions: Vec<DefId>,
    lately: [Ty; LATELY],
    met: usize,
}

fn names_alone(p: &Program) -> FxHashMap<Symbol, Symbol> {
    let of_program: FxHashSet<&str> = p.mains.iter().filter_map(|m| p.defs[p.module_of(*m)].name.as_str().split_once('@').map(|n| n.1)).collect();
    if of_program.is_empty() {
        let root = p.main.filter(|_| p.homes.is_empty()).map(|m| &p.defs[p.module_of(m)]).filter(|m| m.parent.is_none() && m.name != dream_base::sym::STD);
        return root.map(|m| (m.name, dream_base::sym::EMPTY)).into_iter().collect();
    }
    let outermost: FxHashSet<Symbol> = p.defs.iter().filter(|d| d.parent.is_none()).map(|d| d.name).collect();
    let alone = |n: &Symbol| {
        let (name, program) = n.as_str().split_once('@')?;
        let name = Symbol::intern(name);
        (of_program.contains(program) && !outermost.contains(&name)).then_some((*n, name))
    };
    outermost.iter().filter_map(alone).collect()
}

struct Paths<'p> {
    p: &'p Program,
    std_is_built_in: bool,
    known: &'p [Hash128],
    twins: Vec<u32>,
    alone: FxHashMap<Symbol, Symbol>,
    impls: FxHashMap<DefId, Said>,
    made: Vec<Hash128>,
}
#[derive(Clone, Copy)]
struct Said {
    all: Hash128,
    is_inherent: bool,
    first: DefId,
}
impl Paths<'_> {
    fn of(&mut self, d: DefId) -> Hash128 {
        if d.is_none() {
            return Hash128::default();
        }
        let Some(at) = (d.0 as usize).checked_sub(self.known.len()) else { return self.known[d.0 as usize] };
        if self.made[at] != Hash128::default() {
            return self.made[at];
        }
        let def = &self.p.defs[d];
        let twin = self.twins[at];
        let made = if self.std_is_built_in && self.p.is_std(d) {
            let above = self.of(def.parent);
            StableHasher::default().hash(above).u32(def.kind as u32).u64(def.name.stable_hash()).u32(twin).finish()
        } else {
            let above = match self.impls.get(&def.parent).copied() {
                Some(i) if i.is_inherent => {
                    let around = self.of(self.p.defs[def.parent].parent);
                    StrongHasher::default().hash(around).hash(i.all).finish()
                }
                _ => self.of(def.parent),
            };
            let name = if def.parent.is_none() { self.alone.get(&def.name).copied().unwrap_or(def.name) } else { def.name };
            let mut h = StrongHasher::default();
            h.hash(above).u32(def.kind as u32).str(name.as_str()).u32(twin);
            self.impls.get(&d).into_iter().for_each(|i| _ = h.hash(i.all));
            h.finish()
        };
        self.made[at] = made;
        made
    }
}
fn what_it_says(p: &Program, d: DefId, i: &Impl) -> Said {
    let (kind, args) = match i.of {
        ImplOf::Inherent => (DefId::NONE, &[][..]),
        ImplOf::Trait(t) => (t.def, t.args),
        ImplOf::Service(d, args) => (d, args),
    };
    let mut h = StrongHasher::default();
    h.str(&p.ty_str(i.ty)).str(&if kind.is_none() { String::new() } else { p.path(kind) });
    args.iter().for_each(|t| _ = h.str(&p.ty_str(*t)));
    Said { all: h.finish(), is_inherent: i.of == ImplOf::Inherent, first: d }
}

pub(crate) fn paths_after(p: &Program, known: &[Hash128], std_is_built_in: bool) -> Vec<Hash128> {
    let own = || p.defs.iter_enumerated().skip(known.len());
    let shared: FxHashSet<DefId> = own().map(|(_, d)| d.parent).filter(|d| d.is_none() || (d.0 as usize) < known.len()).collect();
    let mut first: FxHashMap<(DefId, Hash128), DefId> = FxHashMap::default();
    let impls: FxHashMap<DefId, Said> = p.impls.iter().filter(|(d, _)| (d.0 as usize) >= known.len() && !(std_is_built_in && p.is_std(**d))).map(|(d, i)| {
        let said = what_it_says(p, *d, i);
        (*d, Said { first: *first.entry((p.defs[*d].parent, said.all)).or_insert(*d), ..said })
    }).collect();
    let mut met: FxHashMap<(DefId, Symbol, DefKind), u32> = FxHashMap::default();
    let mut number = |(id, d): (DefId, &Def)| {
        let above = match (impls.get(&id), impls.get(&d.parent)) {
            (Some(i), _) => i.first,
            (_, Some(i)) if i.is_inherent => i.first,
            _ => d.parent,
        };
        let twin = met.entry((above, d.name, d.kind)).or_default();
        *twin += 1;
        *twin
    };
    p.defs.iter_enumerated().take(known.len()).filter(|(_, d)| shared.contains(&d.parent)).for_each(|d| _ = number(d));
    let twins: Vec<u32> = own().map(number).collect();
    let mut paths = Paths { p, std_is_built_in, known, alone: names_alone(p), impls, made: vec![Hash128::default(); twins.len()], twins };
    (known.len()..p.defs.len()).for_each(|d| _ = paths.of(DefId(d as u32)));
    paths.made
}
fn paths(p: &Program) -> Vec<Hash128> {
    paths_after(p, known_paths(p), p.std_is_built_in)
}
pub fn paths_of_std(p: &Program) -> Vec<Hash128> {
    paths_after(p, &[], true)
}

impl<'a, 'p> Keys<'a, 'p> {
    fn paths(&'a self) -> PathsOfDefs<'a> {
        PathsOfDefs { std: known_paths(self.sh.p), own: &self.paths }
    }
    fn digest(&'a self) -> Digest<'a, 'p> {
        Digest { keys: self, h: StrongHasher::default(), mentions: vec![], lately: [Ty::ERROR; LATELY], met: 0 }
    }
    fn shape(&'a self, t: Ty) -> Cow<'a, Shape> {
        let new = || {
            let mut d = self.digest();
            d.kind(t.kind());
            d.done()
        };
        if t.place() < self.types.len() { Cow::Borrowed(self.types.get_or_init(t.place(), new)) } else { Cow::Owned(new()) }
    }
    fn of_users_for_std(&'a self) -> Own {
        let p = self.sh.p;
        let d = self.digest();
        let mut users: Vec<DefId> = p.traits.keys().chain(p.services.keys()).copied().filter(|t| is_fixed(self.sh, *t)).collect();
        users.sort_unstable();
        let mut impls = vec![];
        for t in users {
            note(Read::around(t));
            unless_left_out!(ImplsForAnyType, impls.extend(implementations(p, t).filter(|i| !is_fixed(self.sh, *i) && belongs_to(self.sh, &p.impls[i]).is_none())));
        }
        impls.iter().for_each(|i| _ = crate::law::lawful_if_compared(self.sh, *i));
        let (hash, mentions) = d.done();
        Own { hash, mentions, impls }
    }
    fn own(&'a self, def: DefId, view: View) -> Own {
        if def == OF_USERS_FOR_STD {
            return self.of_users_for_std();
        }
        let p = self.sh.p;
        let mut d = self.digest();
        if is_fixed(self.sh, def) {
            d.path(def);
            return Own { hash: d.h.finish(), mentions: vec![OF_USERS_FOR_STD], impls: vec![] };
        }
        let mut impls = vec![];
        let is_inherent = |d: DefId| p.impls.get(&d).is_some_and(|i| i.of == ImplOf::Inherent);
        if !is_inherent(def) {
            d.def(def);
        }
        if is_inherent(p.defs[def].parent) { d.mentions.push(p.defs[def].parent) } else { d.def(p.defs[def].parent) }
        let marks = &p.defs[def];
        d.n(p.is_trusted(def) as u32 | (marks.raw as u32) << 1 | (marks.sealed as u32) << 2 | (marks.shared as u32) << 3);
        if let Some(t) = p.consts.get(&def) {
            d.ty(*t);
            if p.body(def).is_some_and(|b| b.value.0.is_some() && !b.exprs.iter().all(crate::tables::is_written_out)) {
                let table = self.sh.table(def, *t);
                d.n(table.is_some() as u32);
                unless_left_out!(Tables, table.iter().for_each(|t| t.note(&mut d.h)));
            }
        }
        if let Some(o) = p.opaque.get(&def) {
            d.ty(o.item);
            d.n(o.hidden.is_some() as u32);
            o.hidden.iter().for_each(|t| d.ty(*t));
        }
        if let Some(a) = p.adts.get(&def) {
            d.generics(&a.generics);
            d.n(a.linear as u32 | (a.is_enum as u32) << 1 | (a.ordered as u32) << 2 | a.align << 3);
            d.n(a.c.map_or(0, |c| c as u32 + 1));
            d.n(a.variants.len() as u32);
            d.n(a.invariant.is_some() as u32);
            if p.is_trusted(def) && !p.is_std(def) {
                d.n(self.sh.hands_out(def) as u32 | (self.sh.raw_promises(def).is_some() && self.sh.lends_views(def)) as u32 * 2 | (self.sh.stays_where_it_lies(def, false) as u32) << 2);
            }
            a.invariant.iter().for_each(|i| d.def(*i));
            for v in &a.variants {
                d.sym(v.name);
                d.n(v.fields.len() as u32);
                v.fields.iter().for_each(|f| d.ty(f.ty));
            }
            let ids = &self.sh.ids;
            for t in [ids.eq, ids.ord].into_iter().filter(|t| is_fixed(self.sh, *t)) {
                note(Read::around(t));
                impls.extend(resolve::candidates(p, t, Ty::adt(def, &[])).filter(|i| compared_type(self.sh, *i) == Some(def)));
            }
            impls.iter().for_each(|i| _ = crate::law::lawful_if_compared(self.sh, *i));
        }
        if let Some(t) = p.traits.get(&def) {
            d.generics(&t.generics);
            d.n(t.supers.len() as u32);
            t.supers.iter().for_each(|s| d.bound(s));
            d.n(t.assoc.len() as u32);
            t.assoc.iter().for_each(|s| d.sym(*s));
            d.n(t.promises.len() as u32);
            t.promises.iter().for_each(|b| {
                d.sym(b.0);
                d.bound(&b.1);
            });
            d.n(t.equal.len() as u32);
            t.equal.iter().for_each(|b| {
                d.ty(b.ty);
                d.bound(&b.trait_);
            });
            d.methods(&t.methods);
            d.methods(&t.consts);
            note(Read::around(def));
            if [self.sh.ids.eq, self.sh.ids.ord].contains(&def) {
                impls.extend(implementations(p, def));
            }
            impls.iter().for_each(|i| _ = crate::law::lawful_if_compared(self.sh, *i));
        }
        if let Some(s) = p.services.get(&def) {
            d.generics(&s.generics);
            d.methods(&s.methods);
            note(Read::around(def));
        }
        if let Some(i) = p.impls.get(&def) {
            d.implementation(i);
        }
        if let Some(l) = p.laws.get(&def) {
            d.n(l.sampled as u32);
        }
        if let Some(s) = p.fns.get(&def) {
            d.signature(s);
            p.changeable.note_summary(def);
        }
        match view {
            View::Contract => unless_left_out!(Contracts, p.contract(def).into_iter().for_each(|b| d.contracts(b))),
            View::Whole | View::Deep | View::Spoken => p.body(def).into_iter().for_each(|b| d.body(b)),
        }
        let (hash, mentions) = d.done();
        Own { hash, mentions, impls }
    }
}

fn implementations(p: &Program, of: DefId) -> impl Iterator<Item = DefId> + '_ {
    p.impls_of_trait.get(&of).or_else(|| p.impls_of_service.get(&of)).into_iter().flatten().copied()
}
fn is_fixed(sh: &Shared, def: DefId) -> bool {
    sh.p.std_is_built_in && sh.is_std(def)
}
fn compared_type(sh: &Shared, im: DefId) -> Option<DefId> {
    let i = &sh.p.impls[&im];
    match (i.of, i.ty.kind()) {
        (ImplOf::Trait(t), TyKind::Adt(d, _)) if is_fixed(sh, t.def) && [sh.ids.eq, sh.ids.ord].contains(&t.def) && !is_fixed(sh, d) => Some(d),
        _ => None,
    }
}
fn belongs_to(sh: &Shared, i: &Impl) -> Option<DefId> {
    let own = |t: Ty| match t.kind() {
        TyKind::Adt(d, _) if !is_fixed(sh, d) => Some(d),
        _ => None,
    };
    let within = |t: Ty| {
        let mut found = None;
        t.any(&mut |t| {
            found = found.or_else(|| own(t));
            found.is_some()
        });
        found.filter(|_| !t.has(flags::ASSOC))
    };
    let (def, args) = match i.of {
        ImplOf::Trait(t) => (Some(t.def), Some(t.args)),
        ImplOf::Service(d, args) => (Some(d), Some(args)),
        ImplOf::Inherent => (None, None),
    };
    own(i.ty).or(def.filter(|d| !is_fixed(sh, *d))).or_else(|| within(i.ty)).or_else(|| args?.iter().find_map(|t| within(*t)))
}
fn view(sh: &Shared, def: DefId, from: View, is_claimed: impl Fn() -> bool) -> View {
    if def == OF_USERS_FOR_STD || is_fixed(sh, def) {
        return View::Contract;
    }
    match sh.p.fns.get(&def) {
        _ if from == View::Deep || sh.p.defs[def].kind == DefKind::Law => View::Deep,
        Some(s) if s.flavor == FnFlavor::Ghost => View::Deep,
        Some(_) => match sh.info(def) {
            _ if crate::any_order::is_told_of(sh, def) || crate::ends::has_a_word(sh, def) && is_claimed() => View::Deep,
            FnInfo { inline: false, .. } => View::Contract,
            FnInfo { recursive: true, .. } => View::Deep,
            _ if crate::ends::leads_to_a_word(sh, def) && is_claimed() => View::Spoken,
            _ => View::Whole,
        },
        None => View::Whole,
    }
}
fn is_claimed(sh: &Shared, (from, view): Node, d: DefId) -> bool {
    match view {
        _ if !sh.p.fns.contains_key(&from) => true,
        View::Deep | View::Spoken => true,
        View::Contract => crate::ends::named_in_contracts(sh, from).contains(&d),
        View::Whole => crate::ends::named_in_claims(sh, from).contains(&d),
    }
}
fn root(sh: &Shared, def: DefId) -> Node {
    (def, if view(sh, def, View::Whole, || false) == View::Deep { View::Deep } else { View::Whole })
}

struct Within<'a, 'p> {
    sh: &'a Shared<'p>,
    met: Vec<u32>,
    nodes: Vec<(Node, u32)>,
    to: Vec<Vec<u32>>,
    named: Vec<u32>,
    with_own: usize,
}
impl<'a, 'p> Within<'a, 'p> {
    fn new(sh: &'a Shared<'p>) -> Within<'a, 'p> {
        Within { sh, met: vec![0; (sh.p.defs.len() + 1) * 4], nodes: vec![], to: vec![], named: vec![], with_own: 0 }
    }
    fn number(&mut self, n: Node, later: &mut Vec<u32>) -> u32 {
        let known = &mut self.met[place_of(n)];
        if *known == 0 {
            self.nodes.push((n, u32::MAX));
            *known = self.nodes.len() as u32;
            later.push(*known - 1);
        }
        *known - 1
    }
    fn what_leads(&self, there: &FxHashSet<DefId>) -> (BitSet, Vec<(Node, Node)>) {
        let mut from: Vec<Vec<u32>> = vec![vec![]; self.nodes.len()];
        self.to.iter().enumerate().for_each(|(i, to)| to.iter().for_each(|m| from[*m as usize].push(i as u32)));
        let mut implemented_by = vec![];
        for (i, (n, _)) in self.nodes.iter().enumerate() {
            let others: Vec<DefId> = match n.0 {
                OF_USERS_FOR_STD => self.sh.p.impls.iter().filter(|(_, i)| implemented(i).is_some_and(|t| is_fixed(self.sh, t))).map(|(i, _)| *i).collect(),
                d if is_fixed(self.sh, d) => continue,
                d => implementations(self.sh.p, d).collect(),
            };
            for im in others.into_iter().map(|i| (i, View::Whole)) {
                if let Some(at) = self.met[place_of(im)].checked_sub(1) {
                    from[at as usize].push(i as u32);
                    implemented_by.push((im, *n));
                }
            }
        }
        let mut found = BitSet::new(self.nodes.len());
        let mut open: Vec<u32> = (0..self.nodes.len() as u32).filter(|i| there.contains(&self.nodes[*i as usize].0.0)).collect();
        while let Some(i) = open.pop() {
            if found.insert(i as usize) {
                open.extend(&from[i as usize]);
            }
        }
        (found, implemented_by)
    }
    fn own_implementations<'b>(&'b self, (def, from): Node, belonging: &'b FxHashMap<DefId, Vec<DefId>>) -> impl Iterator<Item = Node> + 'b {
        belonging.get(&def).into_iter().flatten().filter(|d| self.sh.meets(**d)).map(move |d| (*d, view(self.sh, *d, from, || true)))
    }
    fn number_what_belongs(&mut self, belonging: &FxHashMap<DefId, Vec<DefId>>, belong: &mut FxHashSet<(Node, Node)>, later: &mut Vec<u32>) {
        for at in self.with_own..self.nodes.len() {
            let n = self.nodes[at].0;
            let own: Vec<Node> = self.own_implementations(n, belonging).collect();
            belong.extend(own.iter().map(|i| (*i, n)));
            let own: Vec<u32> = own.into_iter().map(|i| self.number(i, later)).collect();
            unless_left_out!(ImplsOfATypeOrTrait, self.to[at].extend(own));
            self.with_own += 1;
        }
    }
    fn whatever_others_implement(&self, belonging: &FxHashMap<DefId, Vec<DefId>>) -> Vec<Vec<u32>> {
        let tells = |d: DefId| d != OF_USERS_FOR_STD && self.sh.p.defs[d].kind != DefKind::Module;
        let to = |i: usize| {
            let named = self.to[i][..self.named[i] as usize].iter().copied().filter(|m| tells(self.nodes[*m as usize].0.0));
            let own = self.own_implementations(self.nodes[i].0, belonging).map(|n| self.met[place_of(n)] - 1);
            named.chain(own).collect()
        };
        par_map(self.nodes.len(), 64, to)
    }
}

fn close(sh: &Shared, paths: PathsOfDefs, own: &[(Node, Own, Reads)], nodes: &[(Node, u32)], to: &[Vec<u32>], with_all_implementations: bool) -> Vec<Hash128> {
    struct Alone {
        hash: Hash128,
        met: Vec<Hash128>,
    }
    let is_lawful = |i: DefId| crate::law::lawful_if_compared(sh, i);
    let alone: Vec<Alone> = par_map(nodes.len(), 64, |i| {
        let (n, at) = nodes[i];
        let Own { hash, impls, .. } = &own[at as usize].1;
        let met = impls.iter().filter(|i| with_all_implementations && sh.meets(**i)).map(|i| StrongHasher::default().hash(*hash).hash(paths.of(*i).expect("a definition has a path")).u32(is_lawful(*i) as u32).finish()).collect();
        if !sh.p.fns.contains_key(&n.0) || is_fixed(sh, n.0) {
            return Alone { hash: *hash, met };
        }
        let info = sh.info(n.0);
        let known = packed(&info);
        let mut hash = *hash;
        unless_left_out!(FactsOfFunctions, hash.0 ^= known);
        Alone { hash, met }
    });
    const CLOSED: u32 = u32::MAX;
    let mut low = vec![0u32; nodes.len()];
    let mut order = vec![0u32; nodes.len()];
    let mut closed = vec![Hash128::default(); nodes.len()];
    let (mut next, mut open, mut path, mut parts) = (0, vec![], vec![], vec![]);
    for r in 0..nodes.len() as u32 {
        if low[r as usize] != 0 {
            continue;
        }
        path.push((r, 0));
        while let Some((n, step)) = path.last_mut() {
            let i = *n as usize;
            if *step == 0 {
                next += 1;
                (low[i], order[i]) = (next, next);
                open.push(*n);
            }
            if let Some(m) = to[i].get(*step) {
                *step += 1;
                match low[*m as usize] {
                    0 => path.push((*m, 0)),
                    CLOSED => {}
                    _ => low[i] = low[i].min(order[*m as usize]),
                }
                continue;
            }
            path.pop();
            if let Some((up, _)) = path.last() {
                low[*up as usize] = low[*up as usize].min(low[i]);
            }
            if low[i] == order[i] {
                let group = open.split_off(open.iter().rposition(|x| *x as usize == i).unwrap());
                parts.clear();
                for g in group.iter().map(|g| *g as usize) {
                    parts.push(alone[g].hash);
                    parts.extend_from_slice(&alone[g].met);
                    parts.extend(to[g].iter().filter(|m| low[**m as usize] == CLOSED).map(|m| closed[*m as usize]));
                }
                parts.sort_unstable();
                parts.dedup();
                let mut h = StrongHasher::default();
                parts.iter().for_each(|p| _ = h.hash(*p));
                let all = h.finish();
                if let [one] = group[..] {
                    (low[one as usize], closed[one as usize]) = (CLOSED, all);
                    continue;
                }
                for g in group.iter().map(|g| *g as usize) {
                    low[g] = CLOSED;
                    closed[g] = StrongHasher::default().hash(all).hash(alone[g].hash).finish();
                }
            }
        }
    }
    closed
}

#[derive(Default)]
pub struct Settled {
    pub paths: Vec<Hash128>,
    reads: Vec<(Read, Node)>,
    above: Vec<(Node, Node)>,
}
impl Settled {
    pub fn new(p: &Program, closures: Closures) -> Settled {
        let (mut reads, mut above) = (vec![], vec![]);
        above.extend(closures.belong.iter().copied());
        for (n, own, read) in &closures.own {
            reads.extend(read.iter().map(|r| (*r, *n)));
            for d in own.all() {
                let views = closures.views_of(d, n.1 == View::Deep);
                above.extend([View::Contract, View::Whole, View::Deep, View::Spoken].into_iter().filter(|v| views >> *v as u8 & 1 != 0).map(|v| ((d, v), *n)));
            }
        }
        reads.sort_unstable();
        above.sort_unstable();
        Settled { paths: paths(p), reads, above }
    }

    pub fn closures_with(&self, changed: &[Read]) -> FxHashSet<Node> {
        fn of<K: Ord + Copy>(all: &[(K, Node)], k: K) -> impl Iterator<Item = Node> {
            all[all.partition_point(|e| e.0 < k)..].iter().take_while(move |e| e.0 == k).map(|e| e.1)
        }
        let mut found = FxHashSet::default();
        let mut open: Vec<Node> = changed.iter().flat_map(|r| of(&self.reads, *r)).collect();
        while let Some(n) = open.pop() {
            if found.insert(n) {
                open.extend(of(&self.above, n));
            }
        }
        found
    }
}

pub fn rest_on(p: &Program, defs: impl Iterator<Item = DefId>, on: &FxHashSet<DefId>) -> FxHashSet<DefId> {
    let sh = Shared::new(p);
    let defs: Vec<DefId> = defs.collect();
    let (keys, _) = keys(&Several::around(&sh), &defs, 0, Of::default(), on);
    defs.into_iter().zip(keys).filter(|(_, key)| key.leads_there).map(|(d, _)| d).collect()
}

#[derive(Clone, Copy, Default)]
pub struct Of {
    pub proofs: bool,
    pub courses: bool,
}

struct Graph<'a, 'p> {
    several: &'a Several<'p>,
    keys: Keys<'a, 'p>,
    found: Closures,
    own_at: Vec<u32>,
    worlds: Vec<Within<'a, 'p>>,
    numbers: FxHashMap<u32, u32>,
    belonging: FxHashMap<DefId, Vec<DefId>>,
    orders_are_open: bool,
}
impl<'a, 'p> Graph<'a, 'p> {
    fn new(several: &'a Several<'p>) -> Graph<'a, 'p> {
        let (wide, p) = (several.wide, several.wide.p);
        let keys = Keys { sh: wide, paths: wide.settled().map_or_else(|| Cow::Owned(paths(p)), |s| Cow::Borrowed(&s.paths[..])), types: Slots::new(Ty::known()) };
        let found = Closures { views: vec![0; (p.defs.len() + 1) * 2], ..Closures::default() };
        let mut belonging: FxHashMap<DefId, Vec<DefId>> = FxHashMap::default();
        own_impls(wide).filter(|(_, i)| i.of != ImplOf::Inherent).filter_map(|(d, i)| Some((belongs_to(wide, i)?, d))).for_each(|(to, i)| belonging.entry(to).or_default().push(i));
        Graph { several, keys, found, own_at: vec![0; (p.defs.len() + 1) * 4], worlds: vec![], numbers: FxHashMap::default(), belonging, orders_are_open: true }
    }
    fn world(&mut self, number: u32) -> u32 {
        *self.numbers.entry(number).or_insert_with(|| {
            self.worlds.push(Within::new(self.several.numbered(number)));
            self.worlds.len() as u32 - 1
        })
    }
    fn close_over(&mut self, roots: &[(u32, Node)]) -> Vec<(u32, u32)> {
        let wide = self.several.wide;
        let p = wide.p;
        let orders = [wide.ids.eq, wide.ids.ord];
        let mut wave: Vec<(u32, u32)> = vec![];
        let mut later = vec![];
        let starts: Vec<(u32, u32)> = roots.iter().map(|(number, n)| {
            let w = self.world(*number);
            let start = self.worlds[w as usize].number(*n, &mut later);
            wave.extend(later.drain(..).map(|i| (w, i)));
            (w, start)
        }).collect();
        while !wave.is_empty() {
            let before = self.found.own.len();
            let mut new: Vec<Node> = vec![];
            for (w, i) in &wave {
                let (n, at) = &mut self.worlds[*w as usize].nodes[*i as usize];
                let known = &mut self.own_at[place_of(*n)];
                if *known == 0 {
                    new.push(*n);
                    *known = (before + new.len()) as u32;
                }
                *at = *known - 1;
            }
            if self.orders_are_open && new.iter().any(|n| n.0 == OF_USERS_FOR_STD || orders.contains(&n.0)) {
                self.orders_are_open = false;
                let all: Vec<DefId> = orders.iter().filter_map(|t| p.impls_of_trait.get(t)).flatten().filter(|i| !is_fixed(wide, **i)).copied().collect();
                par_map(all.len(), 1, |i| _ = separately(|| crate::law::lawful(wide, all[i])));
            }
            let k = &self.keys;
            self.found.own.extend(par_map(new.len(), 16, |i| {
                let (own, reads) = tracked(|| k.own(new[i].0, new[i].1));
                (new[i], own, reads)
            }));
            let next = par_map(wave.len(), 32, |i| {
                let world = &self.worlds[wave[i].0 as usize];
                let (n, at) = world.nodes[wave[i].1 as usize];
                let Own { mentions, impls, .. } = &self.found.own[at as usize].1;
                mentions.iter().chain(impls.iter().filter(|i| world.sh.meets(**i))).map(|d| (*d, view(world.sh, *d, n.1, || is_claimed(world.sh, n, *d)))).collect::<Vec<_>>()
            });
            for ((w, i), next) in std::mem::take(&mut wave).into_iter().zip(next) {
                let world = &mut self.worlds[w as usize];
                let is_deep = world.nodes[i as usize].0.1 == View::Deep;
                let to = next.into_iter().map(|m| {
                    self.found.views[place(m.0) * 2 + is_deep as usize] |= 1 << m.1 as u8;
                    world.number(m, &mut later)
                }).collect();
                world.to.resize_with(world.nodes.len(), Vec::new);
                world.to[i as usize] = to;
                world.named.resize(world.nodes.len(), 0);
                world.named[i as usize] = self.found.own[world.nodes[i as usize].1 as usize].1.mentions.len() as u32;
                wave.extend(later.drain(..).map(|i| (w, i)));
            }
            if wave.is_empty() {
                for (w, world) in self.worlds.iter_mut().enumerate() {
                    world.number_what_belongs(&self.belonging, &mut self.found.belong, &mut later);
                    wave.extend(later.drain(..).map(|i| (w as u32, i)));
                }
            }
        }
        starts
    }
    fn all_implementations(&mut self, numbers: &[u32]) -> Vec<(DefId, u32, u32)> {
        let sh = self.several.wide;
        let all: Vec<(DefId, DefId)> = own_impls(sh).filter_map(|(d, i)| Some((implemented(i)?, d))).collect();
        let met: Vec<(DefId, (u32, Node))> = numbers.iter().flat_map(|n| all.iter().filter(|(_, i)| self.several.numbered(*n).meets(*i)).map(|(t, i)| (*t, (*n, (*i, View::Whole))))).collect();
        let starts = self.close_over(&met.iter().map(|m| m.1).collect::<Vec<_>>());
        met.into_iter().zip(starts).map(|((t, _), (w, at))| (t, w, at)).collect()
    }
    fn closed(&self, w: usize) -> Vec<Hash128> {
        close(self.worlds[w].sh, self.keys.paths(), &self.found.own, &self.worlds[w].nodes, &self.worlds[w].to, true)
    }
}
fn own_impls<'a>(sh: &'a Shared) -> impl Iterator<Item = (DefId, &'a Impl)> {
    let first = if sh.p.std_is_built_in { sh.p.library.impls } else { 0 };
    sh.p.impls.iter_from(first).map(|(d, i)| (*d, i)).filter(|(d, _)| !is_fixed(sh, *d))
}
fn implemented(i: &Impl) -> Option<DefId> {
    match i.of {
        ImplOf::Trait(t) => Some(t.def),
        ImplOf::Service(d, _) => Some(d),
        ImplOf::Inherent => None,
    }
}

pub fn keys<'p>(several: &'p Several<'p>, work: &[DefId], configuration: u64, of: Of, there: &FxHashSet<DefId>) -> (Vec<Key>, Closures) {
    let mut g = Graph::new(several);
    let roots: Vec<(u32, Node)> = par_map(work.len(), 16, |i| (several.number_of(work[i]), root(several.of(work[i]), work[i])));
    let starts = g.close_over(&roots);
    let closed = par_map(if of.proofs { g.worlds.len() } else { 0 }, 1, |w| g.closed(w));
    let for_courses: Vec<Vec<Hash128>> = par_map(if of.courses { g.worlds.len() } else { 0 }, 1, |w| close(g.worlds[w].sh, g.keys.paths(), &g.found.own, &g.worlds[w].nodes, &g.worlds[w].whatever_others_implement(&g.belonging), false));
    let hashes: Vec<(Hash128, Hash128)> = starts.iter().map(|(w, at)| {
        let sh = g.worlds[*w as usize].sh;
        let settings = StrongHasher::default().u64(configuration | (sh.any_invariant as u64) << 1 | (sh.any_ghost as u64) << 2 | ((dream_base::word::bits() == 32) as u64) << 62).finish();
        let of = |all: &[Vec<Hash128>]| all.get(*w as usize).map(|c| StrongHasher::default().hash(settings).hash(c[*at as usize]).finish()).unwrap_or_default();
        (of(&closed), of(&for_courses))
    }).collect();
    let (lead_there, implemented_by): (Vec<BitSet>, Vec<Vec<(Node, Node)>>) = if there.is_empty() { Default::default() } else {
        let numbers: Vec<u32> = g.numbers.keys().copied().collect();
        g.all_implementations(&numbers);
        par_map(g.worlds.len(), 1, |w| g.worlds[w].what_leads(there)).into_iter().unzip()
    };
    let own_of = |(w, i): (u32, u32)| &g.found.own[g.worlds[w as usize].nodes[i as usize].1 as usize].1;
    let keys = roots.iter().zip(&starts).zip(hashes).map(|((r, start), (hash, of_course))| Key { hash, of_course, mentions: own_of(*start).mentions.clone(), node: r.1, leads_there: lead_there.get(start.0 as usize).is_some_and(|l| l.contains(start.1 as usize)) }).collect();
    let mut found = g.found;
    found.belong.extend(implemented_by.into_iter().flatten());
    if let Cow::Owned(paths) = g.keys.paths {
        found.paths = paths;
    }
    (keys, found)
}

pub struct Answers<'p> {
    several: &'p Several<'p>,
    of_all: Vec<OnceLock<FxHashMap<DefId, Hash128>>>,
}
impl<'p> Answers<'p> {
    pub fn new(several: &'p Several<'p>) -> Answers<'p> {
        Answers { several, of_all: several.all().map(|_| OnceLock::new()).collect() }
    }
    pub fn to(&self, number: u32, asked: &[Read], by_path: &ByPath) -> Hash128 {
        if asked.is_empty() {
            return Hash128::default();
        }
        let sh = self.several.numbered(number);
        let mut all: Vec<Hash128> = asked.iter().map(|r| {
            let mut answer = Hash128::default();
            let (kind, d) = match r.what() {
                What::Around(t) => {
                    unless_left_out!(AllWhoImplement, answer = self.of_all[number as usize].get_or_init(|| separately(|| self.all_who_implement(number)).0).get(&t).copied().unwrap_or_default());
                    (AROUND, t)
                }
                What::Summary(d) => {
                    unless_left_out!(FactsOfStd, answer.0 = packed(&separately(|| sh.info(d)).0));
                    (SUMMARY, d)
                }
                _ => return Hash128(u64::MAX, r.0 as u64),
            };
            StrongHasher::default().hash(by_path.paths.of(d).unwrap_or_default()).u64(kind).hash(answer).finish()
        }).collect();
        all.sort_unstable();
        let mut h = StrongHasher::default();
        all.iter().for_each(|a| _ = h.hash(*a));
        h.finish()
    }
    fn all_who_implement(&self, number: u32) -> FxHashMap<DefId, Hash128> {
        let mut g = Graph::new(self.several);
        let all = g.all_implementations(&[number]);
        let closed: Vec<Vec<Hash128>> = (0..g.worlds.len()).map(|w| g.closed(w)).collect();
        let mut of: FxHashMap<DefId, Vec<Hash128>> = FxHashMap::default();
        all.into_iter().for_each(|(t, w, at)| of.entry(t).or_default().push(closed[w as usize][at as usize]));
        let together = |mut each: Vec<Hash128>| {
            each.sort_unstable();
            let mut h = StrongHasher::default();
            each.iter().for_each(|e| _ = h.hash(*e));
            h.finish()
        };
        of.into_iter().map(|(t, each)| (t, together(each))).collect()
    }
}
#[cfg(test)]
pub fn beyond_the_key(several: &Several, d: DefId, reads: &[Read]) -> (Vec<Read>, usize) {
    let sh = several.of(d);
    let number = several.number_of(d);
    let asked = asked(sh, reads);
    let mut g = Graph::new(several);
    let mut roots = vec![(number, root(sh, d))];
    let is_asked = |i: &Impl| implemented(i).is_some_and(|t| asked.contains(&Read::around(t)));
    roots.extend(own_impls(sh).filter(|(_, i)| is_asked(i)).map(|(d, _)| (number, (d, View::Whole))));
    g.close_over(&roots);
    let is_met = |d: DefId, views: &[View]| g.worlds.iter().any(|w| views.iter().any(|v| w.met[place_of((d, *v))] != 0));
    let is_there = |d: DefId| is_met(d, &[View::Contract, View::Whole, View::Deep, View::Spoken]);
    let mut by_value: FxHashSet<Read> = FxHashSet::default();
    let mut answered = |f: &mut dyn FnMut()| by_value.extend(dream_thir::reads::separately(f).1);
    for d in sh.p.defs.ids().filter(|d| !is_fixed(sh, *d) && is_there(*d)) {
        if let Some(t) = sh.p.consts.get(&d) {
            answered(&mut || _ = sh.table(d, *t));
        }
        if sh.p.impls.contains_key(&d) {
            answered(&mut || _ = crate::law::lawful_if_compared(sh, d));
        }
        if sh.p.fns.contains_key(&d) {
            answered(&mut || _ = (crate::ends::has_a_word(sh, d), crate::ends::leads_to_a_word(sh, d)));
        }
        if sh.p.adts.contains_key(&d) && sh.p.is_trusted(d) {
            answered(&mut || _ = (sh.hands_out(d), sh.raw_promises(d).is_some() && sh.lends_views(d), sh.stays_where_it_lies(d, false)));
        }
    }
    let is_beyond = |r: &Read| match r.what() {
        _ if by_value.contains(r) => false,
        What::Body(d) => !is_fixed(sh, d) && !is_met(d, &[View::Whole, View::Deep, View::Spoken]),
        What::Summary(d) => !is_fixed(sh, d) && !is_there(d),
        What::Around(d) => !is_fixed(sh, d) && !asked.contains(r),
        _ => true,
    };
    (reads.iter().copied().filter(is_beyond).collect(), reads.iter().filter(|r| by_value.contains(r)).count())
}
pub fn asked(sh: &Shared, reads: &[Read]) -> Vec<Read> {
    let p = sh.p;
    let is_asked = |r: &Read| match r.what() {
        What::Around(t) => p.traits.contains_key(&t) || p.services.contains_key(&t),
        What::Summary(d) => is_fixed(sh, d),
        _ => false,
    };
    reads.iter().copied().filter(is_asked).collect()
}
fn packed(info: &FnInfo) -> u64 {
    let marks = info.deterministic as u32 | (info.inline as u32) << 1 | (info.recursive as u32) << 2 | (info.acts as u32) << 3 | (info.varies as u32) << 4 | (info.heavy as u32) << 5 | (info.folded as u32) << 6 | (info.still as u32) << 7 | (info.steps as u32) << 8 | (info.steady_in_all as u32) << 9;
    marks as u64 | (info.cost as u64) << 32
}

impl Digest<'_, '_> {
    fn done(mut self) -> (Hash128, Vec<DefId>) {
        let mut seen = FxHashSet::default();
        self.mentions.retain(|d| seen.insert(*d));
        (self.h.finish(), self.mentions)
    }
    fn n(&mut self, v: u32) {
        self.h.u32(v);
    }
    fn wide(&mut self, v: i128) {
        self.h.u64(v as u64).u64((v >> 64) as u64);
    }
    fn sym(&mut self, s: Symbol) {
        self.h.str(s.as_str());
    }
    fn def(&mut self, d: DefId) {
        if d.is_none() {
            return self.n(u32::MAX);
        }
        self.path(d);
        self.mentions.push(d);
    }
    fn path(&mut self, d: DefId) {
        self.h.hash(self.keys.paths().of(d).unwrap_or_default());
    }
    fn ty(&mut self, t: Ty) {
        if let Some(at) = self.lately[..self.met.min(LATELY)].iter().position(|l| *l == t) {
            return self.n(at as u32);
        }
        let s = self.keys.shape(t);
        self.n(LATELY as u32);
        self.h.hash(s.0);
        self.mentions.extend_from_slice(&s.1);
        self.lately[self.met % LATELY] = t;
        self.met += 1;
    }
    fn tys(&mut self, ts: &[Ty]) {
        self.n(ts.len() as u32);
        ts.iter().for_each(|t| self.ty(*t));
    }
    fn kind(&mut self, k: TyKind) {
        match k {
            TyKind::Error => self.n(0),
            TyKind::Never => self.n(1),
            TyKind::Bool => self.n(2),
            TyKind::Char => self.n(3),
            TyKind::Str => self.n(4),
            TyKind::Int(i) => self.n(0x100 + i as u32),
            TyKind::Float(f) => self.n(0x200 + f as u32),
            TyKind::Slice(t) => self.one(5, t),
            TyKind::MutRef(t) => self.one(6, t),
            TyKind::View(t) => self.one(7, t),
            TyKind::Ptr(t) => self.one(8, t),
            TyKind::Array(t, n) => {
                self.one(9, t);
                self.ty(n);
            }
            TyKind::Simd(t, n) => {
                self.one(10, t);
                self.ty(n);
            }
            TyKind::Tuple(ts) => {
                self.n(11);
                self.tys(ts);
            }
            TyKind::ErrorSet(ts) => {
                self.n(12);
                self.tys(ts);
            }
            TyKind::Adt(d, ts) => self.applied(13, d, ts),
            TyKind::Opaque(d, ts) => self.applied(14, d, ts),
            TyKind::Service(d, ts) => self.applied(15, d, ts),
            TyKind::Any(ts) => {
                self.n(22);
                self.tys(ts);
            }
            TyKind::Closure(d, i, ts) => {
                self.applied(16, d, ts);
                self.n(i);
            }
            TyKind::Fn(f) => {
                self.n(17);
                self.n(f.kind as u32);
                self.n(f.params.len() as u32);
                for (m, t) in f.params {
                    self.one(*m as u32, *t);
                }
                self.ty(f.ret);
                self.tys(f.needs);
                self.tys(f.fails);
                self.n(f.from.len() as u32);
                f.from.iter().for_each(|c| self.ids(&[c.into, c.from]));
                self.n(f.like.is_some() as u32);
                if f.like.is_some() {
                    self.applied(23, f.like, &[]);
                }
            }
            TyKind::ConstInt(v) => {
                self.n(18);
                self.wide(v);
            }
            TyKind::Param(i, name) => {
                self.n(19);
                self.n(i);
                self.sym(name);
            }
            TyKind::Assoc { of, trait_, args, name } => {
                self.one(20, of);
                self.applied(21, trait_, args);
                self.sym(name);
            }
            TyKind::Infer(i) => {
                self.n(22);
                self.n(i);
            }
        }
    }
    fn one(&mut self, tag: u32, t: Ty) {
        self.n(tag);
        self.ty(t);
    }
    fn applied(&mut self, tag: u32, d: DefId, ts: &[Ty]) {
        self.n(tag);
        self.def(d);
        self.tys(ts);
    }
    fn bound(&mut self, t: &TraitRef) {
        self.applied(0, t.def, t.args);
    }
    fn generics(&mut self, g: &Generics) {
        self.n(g.params.len() as u32);
        for x in &g.params {
            match x.kind {
                GenericKind::Type => self.n(0),
                GenericKind::Errors => self.n(1),
                GenericKind::Const(t) => self.one(2, t),
                GenericKind::Implicit(t) => self.one(3, t),
            }
        }
        self.n(g.bounds.len() as u32);
        for b in &g.bounds {
            self.ty(b.ty);
            self.bound(&b.trait_);
        }
    }
    fn methods(&mut self, ms: &[(Symbol, DefId)]) {
        self.n(ms.len() as u32);
        ms.iter().for_each(|m| self.def(m.1));
    }
    fn implementation(&mut self, i: &Impl) {
        self.generics(&i.generics);
        match i.of {
            ImplOf::Inherent => self.n(2),
            ImplOf::Trait(t) => self.bound(&t),
            ImplOf::Service(d, ts) => self.applied(1, d, ts),
        }
        self.ty(i.ty);
        let mut ms: Vec<(Symbol, DefId)> = i.methods.iter().map(|m| (*m.0, *m.1)).collect();
        ms.sort_by_key(|m| m.1);
        if i.of != ImplOf::Inherent {
            unless_left_out!(MethodsOfImpls, self.methods(&ms));
        }
        self.n(i.assoc.len() as u32);
        for (s, t) in &i.assoc {
            self.sym(*s);
            self.ty(*t);
        }
    }
    fn signature(&mut self, s: &FnSig) {
        self.generics(&s.generics);
        self.n(s.flavor as u32);
        self.n(s.has_self as u32);
        self.n(s.params.len() as u32);
        s.params.iter().for_each(|x| self.one(x.mode as u32, x.ty));
        self.ty(s.ret);
        self.n(s.generator.is_some() as u32);
        s.generator.iter().for_each(|t| self.ty(*t));
        self.tys(&s.needs);
        self.tys(&s.fails);
        self.n(s.from.len() as u32);
        s.from.iter().for_each(|c| self.ids(&[c.into, c.from]));
        self.n(s.callbacks.0 as u32);
        self.n(s.intrinsic.map_or(u32::MAX, |i| i as u32));
        self.n(s.has_body as u32 | (s.checked as u32) << 1);
    }

    fn contracts(&mut self, b: &Body) {
        self.n(b.requires.len() as u32 * 2 | !b.raw_requires.is_empty() as u32);
        self.n(b.ensures.len() as u32);
        let mut stack: Vec<ExprId> = b.requires.iter().chain(&b.ensures).copied().collect();
        let mut seen = FxHashSet::default();
        while let Some(e) = stack.pop() {
            if seen.insert(e) {
                self.n(e.0);
                self.expr(b, e);
                children(b, e, &mut |c| stack.push(c));
            }
        }
        self.n(u32::MAX);
        if !seen.is_empty() {
            self.frame(b);
            self.patterns(b);
        }
    }
    fn body(&mut self, b: &Body) {
        self.frame(b);
        for l in [&b.requires, &b.ensures, &b.raw_requires, &b.raw_ensures] {
            self.n(l.len() as u32);
            l.iter().for_each(|e| self.n(e.0));
        }
        self.n(b.value.0.0);
        self.n(b.exprs.len() as u32);
        b.exprs.iter_enumerated().for_each(|e| self.expr(b, e.0));
        self.patterns(b);
        self.n(b.locals.len() as u32);
        for l in b.locals.iter() {
            self.ty(l.ty);
            self.n(l.mutable as u32);
            match l.kind {
                LocalKind::Param(m) => self.n(m as u32),
                LocalKind::Var => self.n(4),
                LocalKind::Borrow => self.n(5),
                LocalKind::MutBorrow => self.n(6),
                LocalKind::Result => self.n(7),
                LocalKind::Quant => self.n(8),
            }
        }
        self.n(b.closures.len() as u32);
        for c in b.closures.iter() {
            self.n(c.kind as u32);
            self.n(c.params.len() as u32);
            for x in &c.params {
                self.n(x.mode as u32);
                self.n(x.local.0);
                self.n(x.pat.0);
            }
            self.n(c.captures.len() as u32);
            for x in &c.captures {
                self.ids(&[x.local.0, x.mode as u32]);
                self.ty(x.ty);
            }
            self.n(c.copies.len() as u32);
            for x in &c.copies {
                self.ids(&[x.0.0, x.1.0]);
            }
            self.n(c.body.0);
            self.ty(c.ret);
            self.tys(&c.needs);
            self.n(c.given.len() as u32);
            c.given.iter().for_each(|g| self.ty(g.0));
            self.tys(&c.fails);
        }
    }
    fn frame(&mut self, b: &Body) {
        self.n(b.params.len() as u32);
        b.params.iter().for_each(|l| self.n(l.0));
        self.n(b.result_local.0.0);
    }
    fn callee(&mut self, c: Callee) {
        match c {
            Callee::Fn { def, args } => self.applied(0, def, args),
            Callee::Trait { method, self_ty, args } => {
                self.applied(1, method, args);
                self.ty(self_ty);
            }
            Callee::Service { service, method, args } => {
                self.applied(2, method, args);
                self.ty(service);
            }
            Callee::Value(e) => {
                self.n(3);
                self.n(e.0);
            }
        }
    }
    fn map(&mut self, m: ErrorMap) {
        match m {
            ErrorMap::Same => self.n(0),
            ErrorMap::Widen => self.n(1),
            ErrorMap::From { def, args } => self.applied(2, def, args),
        }
    }
    fn list(&mut self, b: &Body, l: List<ExprId>) {
        let l = &b.expr_lists[l];
        self.n(l.len() as u32);
        l.iter().for_each(|e| self.n(e.0));
    }
    fn arms(&mut self, b: &Body, l: List<Arm>) {
        let l = &b.arms[l];
        self.n(l.len() as u32);
        for a in l {
            self.ids(&[a.pat.0, a.guard.0, a.body.0]);
        }
    }
    fn ids(&mut self, l: &[u32]) {
        l.chunks(2).for_each(|c| {
            self.h.u64(c[0] as u64 | (c.get(1).copied().unwrap_or(0) as u64) << 32);
        });
    }
    fn expr(&mut self, b: &Body, e: ExprId) {
        let x = &b.exprs[e];
        self.ty(x.ty);
        match x.kind {
            ExprKind::Error => self.n(0),
            ExprKind::Int(v) => {
                self.n(1);
                self.wide(v);
            }
            ExprKind::Float(v) => {
                self.n(2);
                self.h.u64(v);
            }
            ExprKind::Bool(v) => self.ids(&[3, v as u32]),
            ExprKind::Char(v) => self.ids(&[4, v]),
            ExprKind::Str(s) => {
                self.n(5);
                self.sym(s);
            }
            ExprKind::Bytes(s) => {
                self.n(6);
                self.sym(s);
            }
            ExprKind::Wide(s) => {
                self.n(57);
                self.sym(s);
            }
            ExprKind::Local(l) => self.ids(&[7, l.0]),
            ExprKind::Const(d, ts) => self.applied(8, d, ts),
            ExprKind::ConstParam(t) => self.one(9, t),
            ExprKind::FnItem(d, ts) => self.applied(10, d, ts),
            ExprKind::Interp { parts, scratch } => {
                self.ids(&[11, scratch as u32]);
                self.n(b.interp[parts].len() as u32);
                for p in &b.interp[parts] {
                    match *p {
                        InterpPart::Lit(s) => {
                            self.n(0);
                            self.sym(s);
                        }
                        InterpPart::Expr { value, spec, method } => {
                            self.n(1);
                            self.n(value.0);
                            self.sym(spec);
                            self.callee(method);
                        }
                    }
                }
            }
            ExprKind::Unary(op, ov, a) => self.ids(&[12, op as u32, ov as u32, a.0]),
            ExprKind::Binary(op, ov, l, r) => {
                self.ids(&[13, op as u32, ov as u32, l.0, r.0]);
                if !matches!(b.ty(l).kind(), TyKind::Int(_) | TyKind::Bool | TyKind::Char) {
                    let ids = &self.keys.sh.ids;
                    self.def(ids.eq);
                    self.def(ids.ord);
                }
            }
            ExprKind::Logic(op, l, r) => self.ids(&[14, op as u32, l.0, r.0]),
            ExprKind::Cast(a) => self.ids(&[15, a.0]),
            ExprKind::Coerce(c, a) => self.ids(&[16, c as u32, a.0]),
            ExprKind::Is(a, m, q) => self.ids(&[17, a.0, m as u32, q.0]),
            ExprKind::Field(a, i) => self.ids(&[18, a.0, i]),
            ExprKind::Len(a) => self.ids(&[19, a.0]),
            ExprKind::Index(a, i) => self.ids(&[20, a.0, i.0]),
            ExprKind::Slice { base, lo, hi, inclusive } => self.ids(&[21, base.0, lo.0, hi.0, inclusive as u32]),
            ExprKind::Adt { variant, fields, base } => {
                self.ids(&[22, variant, base.0, b.field_inits[fields].len() as u32]);
                b.field_inits[fields].iter().for_each(|f| self.ids(&[f.field, f.mode as u32, f.value.0]));
            }
            ExprKind::Tuple(l) => {
                self.n(23);
                self.list(b, l);
            }
            ExprKind::Array(l) => {
                self.n(24);
                self.list(b, l);
            }
            ExprKind::VecLit(l) => {
                self.n(25);
                self.list(b, l);
            }
            ExprKind::Repeat(a, n) => {
                self.ids(&[26, a.0]);
                self.ty(n);
            }
            ExprKind::VecRepeat(a, n) => self.ids(&[27, a.0, n.0]),
            ExprKind::Range { lo, hi, inclusive } => self.ids(&[28, lo.0, hi.0, inclusive as u32]),
            ExprKind::Call { callee, args, fails, .. } => {
                self.n(29);
                self.callee(callee);
                self.n(b.args[args].len() as u32);
                b.args[args].iter().for_each(|a| self.ids(&[a.mode as u32, a.value.0]));
                self.ty(fails);
            }
            ExprKind::Intrinsic { op, targs, args } => {
                self.ids(&[30, op as u32]);
                self.tys(targs);
                self.list(b, args);
            }
            ExprKind::Block { stmts, tail } => {
                self.ids(&[31, tail.0, b.stmts[stmts].len() as u32]);
                for s in &b.stmts[stmts] {
                    match s.kind {
                        StmtKind::Let { pat, init, els, mode } => self.ids(&[0, pat.0, init.0, els.0, mode as u32]),
                        StmtKind::Expr(a) => self.ids(&[1, a.0]),
                        StmtKind::Provide { service, handler, value } => {
                            self.ids(&[2, handler.0, value.0]);
                            self.ty(service);
                        }
                        StmtKind::Defer(a) => self.ids(&[3, a.0]),
                        StmtKind::Assert { cond, by } => self.ids(&[4, cond.0, by.0]),
                        StmtKind::Assume(a) => self.ids(&[5, a.0]),
                        StmtKind::Expect(a) => self.ids(&[6, a.0]),
                        StmtKind::Ghost(a) => self.ids(&[7, a.0]),
                    }
                }
            }
            ExprKind::If { cond, then, els } => self.ids(&[32, cond.0, then.0, els.0]),
            ExprKind::Match { scrut, mode, arms } => {
                self.ids(&[33, scrut.0, mode as u32]);
                self.arms(b, arms);
            }
            ExprKind::Loop { id, invariants, decreases, body } => {
                self.ids(&[34, id.0, body.0]);
                self.list(b, invariants);
                self.list(b, decreases);
            }
            ExprKind::While { id, cond, invariants, decreases, body } => {
                self.ids(&[35, id.0, cond.0, body.0]);
                self.list(b, invariants);
                self.list(b, decreases);
            }
            ExprKind::For { id, pat, iter, source, mode, invariants, body } => {
                self.ids(&[36, id.0, pat.0, iter.0, mode as u32, body.0]);
                match source {
                    IterSource::Range => self.n(0),
                    IterSource::Slice => self.n(1),
                    IterSource::Array => self.n(2),
                    IterSource::Generator => self.n(3),
                    IterSource::Next { method, args } => self.applied(4, method, args),
                }
                self.list(b, invariants);
            }
            ExprKind::Break { id, value } => self.ids(&[37, id.0, value.0]),
            ExprKind::Continue { id } => self.ids(&[38, id.0]),
            ExprKind::Return(a) => self.ids(&[39, a.0]),
            ExprKind::Fail { value, set } => {
                self.ids(&[40, value.0]);
                self.ty(set);
            }
            ExprKind::Yield(a) => self.ids(&[41, a.0]),
            ExprKind::Propagate { call, map } => {
                self.ids(&[42, call.0]);
                self.map(map);
            }
            ExprKind::PropagateOption(a) => self.ids(&[43, a.0]),
            ExprKind::PropagateResult { value, map } => {
                self.ids(&[44, value.0]);
                self.map(map);
            }
            ExprKind::ToResult(a) => self.ids(&[45, a.0]),
            ExprKind::Catch { value, arms } => {
                self.ids(&[46, value.0]);
                self.arms(b, arms);
            }
            ExprKind::CatchResult { value, arms } => {
                self.ids(&[47, value.0]);
                self.arms(b, arms);
            }
            ExprKind::ElseFail { value, block } => self.ids(&[48, value.0, block.0]),
            ExprKind::ElseOption { value, block } => self.ids(&[49, value.0, block.0]),
            ExprKind::ElseResult { value, block } => self.ids(&[50, value.0, block.0]),
            ExprKind::Closure(c) => self.ids(&[51, c.0]),
            ExprKind::Assign { place, value } => self.ids(&[52, place.0, value.0]),
            ExprKind::AssignOp { op, ov, place, value } => self.ids(&[53, op as u32, ov as u32, place.0, value.0]),
            ExprKind::Comptime(a) => self.ids(&[54, a.0]),
            ExprKind::Quant { forall, var, lo, hi, body } => self.ids(&[55, forall as u32, var.0, lo.0, hi.0, body.0]),
            ExprKind::Old(a) => self.ids(&[56, a.0]),
        }
    }
    fn patterns(&mut self, b: &Body) {
        fn pats(d: &mut Digest, pool: &Pool<PatId>, l: List<PatId>) {
            d.n(pool[l].len() as u32);
            pool[l].iter().for_each(|q| d.n(q.0));
        }
        fn fields(d: &mut Digest, pool: &Pool<(u32, PatId)>, l: List<(u32, PatId)>) {
            d.n(pool[l].len() as u32);
            pool[l].iter().for_each(|f| d.ids(&[f.0, f.1.0]));
        }
        self.n(b.pats.len() as u32);
        for q in b.pats.iter() {
            self.ty(q.ty);
            match q.kind {
                PatKind::Error => self.n(0),
                PatKind::Wild => self.n(1),
                PatKind::Bind { local, sub } => self.ids(&[2, local.0, sub.0]),
                PatKind::Lit(e) => self.ids(&[3, e.0]),
                PatKind::Range { lo, hi, inclusive } => self.ids(&[4, lo.0, hi.0, inclusive as u32]),
                PatKind::Variant { variant, fields: l } => {
                    self.ids(&[5, variant]);
                    fields(self, &b.field_pats, l);
                }
                PatKind::Struct { fields: l } => {
                    self.n(6);
                    fields(self, &b.field_pats, l);
                }
                PatKind::Tuple(l) => {
                    self.n(7);
                    pats(self, &b.pat_lists, l);
                }
                PatKind::ErrorCase { ty, pat } => {
                    self.ids(&[8, pat.0]);
                    self.ty(ty);
                }
                PatKind::Seq { before, rest, has_rest, after } => {
                    self.ids(&[9, rest.0, has_rest as u32]);
                    pats(self, &b.pat_lists, before);
                    pats(self, &b.pat_lists, after);
                }
                PatKind::IterSeq { items, next } => {
                    self.n(10);
                    pats(self, &b.pat_lists, items);
                    self.callee(next);
                }
                PatKind::Or(l) => {
                    self.n(11);
                    pats(self, &b.pat_lists, l);
                }
            }
        }
    }
}

#[cfg(test)]
pub mod left_out {
    use std::sync::OnceLock;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    #[repr(u32)]
    pub enum Part {
        ImplsOfATypeOrTrait = 1,
        ImplsForAnyType,
        AllWhoImplement,
        FactsOfStd,
        FactsOfFunctions,
        Contracts,
        Tables,
        MethodsOfImpls,
    }
    pub const NAME: &str = "PROVE_WITHOUT";

    pub fn lacks(p: Part) -> bool {
        static OUT: OnceLock<u32> = OnceLock::new();
        *OUT.get_or_init(|| std::env::var(NAME).map_or(0, |all| all.split(',').map(|n| 1 << n.parse::<u32>().unwrap()).sum())) >> p as u32 & 1 == 1
    }
}
#[cfg(test)]
macro_rules! unless_left_out {
    ($part:ident, $do:expr) => {
        if !left_out::lacks(left_out::Part::$part) {
            $do
        }
    };
}
#[cfg(not(test))]
macro_rules! unless_left_out {
    ($part:ident, $do:expr) => {
        $do
    };
}
use unless_left_out;
