use crate::shared::{FnInfo, Several, Shared};
use crate::visit::children;
use dream_base::{FxHashMap, FxHashSet, Hash128, List, Pool, StableHasher, Symbol, par::par_map};
use dream_thir::reads::{Read, Reads, note, tracked};
use dream_thir::*;
use std::borrow::Cow;
use std::sync::{Arc, Mutex};

pub trait ProofCache: Sync {
    fn get(&self, key: Hash128) -> Option<Vec<u8>>;
    fn put(&self, key: Hash128, proof: &[u8]);
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum View {
    Contract,
    Whole,
    Deep,
}

pub type Node = (DefId, View);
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
    own: FxHashMap<Node, (Own, Reads)>,
    views: FxHashMap<(DefId, bool), u8>,
}

pub struct Key {
    pub hash: Hash128,
    pub mentions: Vec<DefId>,
    pub node: Node,
}
type Shape = Arc<(Hash128, Vec<DefId>)>;

struct Keys<'a, 'p> {
    sh: &'a Shared<'p>,
    paths: Cow<'a, [Hash128]>,
    types: [Mutex<FxHashMap<Ty, Shape>>; 16],
}

struct Digest<'a, 'p> {
    keys: &'a Keys<'a, 'p>,
    h: StableHasher,
    mentions: Vec<DefId>,
}

fn names_alone(p: &Program) -> FxHashMap<Symbol, Symbol> {
    let of_program: FxHashSet<&str> = p.mains.iter().filter_map(|m| p.defs[p.module_of(*m)].name.as_str().split_once('@').map(|n| n.1)).collect();
    if of_program.is_empty() {
        return FxHashMap::default();
    }
    let outermost: FxHashSet<Symbol> = p.defs.iter().filter(|d| d.parent.is_none()).map(|d| d.name).collect();
    let alone = |n: &Symbol| {
        let (name, program) = n.as_str().split_once('@')?;
        let name = Symbol::intern(name);
        (of_program.contains(program) && !outermost.contains(&name)).then_some((*n, name))
    };
    outermost.iter().filter_map(alone).collect()
}

fn paths(p: &Program) -> Vec<Hash128> {
    let mut twins: FxHashMap<(DefId, Symbol, DefKind), u32> = FxHashMap::default();
    let own_name = names_alone(p);
    let steps: Vec<Hash128> = p
        .defs
        .iter()
        .map(|d| {
            let twin = twins.entry((d.parent, d.name, d.kind)).or_default();
            *twin += 1;
            let name = if d.parent.is_none() { own_name.get(&d.name).copied().unwrap_or(d.name) } else { d.name };
            StableHasher::default().u32(d.kind as u32).u64(name.stable_hash()).u32(*twin).finish()
        })
        .collect();
    let path = |mut d: DefId| {
        let mut h = StableHasher::default();
        while d.is_some() {
            h.hash(steps[d.0 as usize]);
            d = p.defs[d].parent;
        }
        h.finish()
    };
    (0..p.defs.len()).map(|d| path(DefId(d as u32))).collect()
}

impl<'a, 'p> Keys<'a, 'p> {
    fn digest(&'a self) -> Digest<'a, 'p> {
        Digest { keys: self, h: StableHasher::default(), mentions: vec![] }
    }
    fn shape(&'a self, t: Ty) -> Shape {
        let shard = &self.types[t.0 as usize % 16];
        if let Some(s) = shard.lock().unwrap().get(&t) {
            return s.clone();
        }
        let mut d = self.digest();
        d.kind(t.kind());
        let s = Arc::new(d.done());
        shard.lock().unwrap().insert(t, s.clone());
        s
    }
    fn of_users_for_std(&'a self) -> Own {
        let p = self.sh.p;
        let d = self.digest();
        let mut users: Vec<DefId> = p.traits.keys().chain(p.services.keys()).copied().filter(|t| is_fixed(self.sh, *t)).collect();
        users.sort_unstable();
        let mut impls = vec![];
        for t in users {
            note(Read::around(t));
            let all = p.impls_of_trait.get(&t).or_else(|| p.impls_of_service.get(&t));
            for i in all.into_iter().flatten().filter(|i| !is_fixed(self.sh, **i)) {
                crate::law::lawful_if_compared(self.sh, *i);
                impls.push(*i);
            }
        }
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
        d.def(def);
        d.def(p.defs[def].parent);
        let marks = &p.defs[def];
        d.n(p.is_trusted(def) as u32 | (marks.raw as u32) << 1 | (marks.sealed as u32) << 2);
        if let Some(t) = p.consts.get(&def) {
            d.ty(*t);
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
                d.n(self.sh.hands_out(def) as u32 | (self.sh.raw_promises(def).is_some() && self.sh.lends_views(def)) as u32 * 2);
            }
            a.invariant.iter().for_each(|i| d.def(*i));
            for v in &a.variants {
                d.sym(v.name);
                d.n(v.fields.len() as u32);
                v.fields.iter().for_each(|f| d.ty(f.ty));
            }
        }
        if let Some(t) = p.traits.get(&def) {
            d.generics(&t.generics);
            t.supers.iter().for_each(|s| d.bound(s));
            t.assoc.iter().for_each(|s| d.sym(*s));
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
            impls.extend(p.impls_of_trait.get(&def).into_iter().flatten());
            impls.iter().for_each(|i| _ = crate::law::lawful_if_compared(self.sh, *i));
        }
        if let Some(s) = p.services.get(&def) {
            d.generics(&s.generics);
            d.methods(&s.methods);
            if s.methods.iter().any(|m| p.fns.get(&m.1).is_some_and(|f| f.has_contracts)) {
                note(Read::around(def));
                impls.extend(p.impls_of_service.get(&def).into_iter().flatten());
            }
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
            View::Contract => p.contract(def).into_iter().for_each(|b| d.contracts(b)),
            View::Whole | View::Deep => p.body(def).into_iter().for_each(|b| d.body(b)),
        }
        let (hash, mentions) = d.done();
        Own { hash, mentions, impls }
    }
    fn impls(&'a self) -> Vec<(DefId, Hash128)> {
        let one = |(def, i): (&DefId, &Impl)| {
            let mut d = self.digest();
            d.def(*def);
            d.implementation(i);
            (*def, d.done().0)
        };
        self.sh.p.impls.iter().filter(|i| !is_fixed(self.sh, *i.0)).map(one).collect()
    }
}

fn is_fixed(sh: &Shared, def: DefId) -> bool {
    sh.p.std_is_built_in && sh.is_std(def)
}
fn view(sh: &Shared, def: DefId, from: View) -> View {
    if def == OF_USERS_FOR_STD || is_fixed(sh, def) {
        return View::Contract;
    }
    match sh.p.fns.get(&def) {
        _ if from == View::Deep || sh.p.defs[def].kind == DefKind::Law => View::Deep,
        Some(s) if s.flavor == FnFlavor::Ghost => View::Deep,
        Some(_) => match sh.info(def) {
            FnInfo { inline: false, .. } => View::Contract,
            FnInfo { recursive: true, .. } => View::Deep,
            _ => View::Whole,
        },
        None => View::Whole,
    }
}
fn root(sh: &Shared, def: DefId) -> Node {
    (def, if view(sh, def, View::Whole) == View::Deep { View::Deep } else { View::Whole })
}

fn close<'p>(sh: &'p Shared<'p>, paths: &[Hash128], own: &FxHashMap<Node, (Own, Reads)>, roots: &[Node]) -> FxHashMap<Node, Hash128> {
    let own_hash = |n: &Node| {
        if !sh.p.fns.contains_key(&n.0) || is_fixed(sh, n.0) {
            return own[n].0.hash;
        }
        let info = sh.info(n.0);
        let known = info.deterministic as u32 | (info.inline as u32) << 1 | (info.recursive as u32) << 2 | (info.acts as u32) << 3 | (info.varies as u32) << 4 | (info.heavy as u32) << 5 | (info.folded as u32) << 6 | (info.still as u32) << 7 | (info.steps as u32) << 8;
        StableHasher::default().hash(own[n].0.hash).u32(known).finish()
    };
    struct Visit {
        node: Node,
        next: usize,
    }
    let mut order: FxHashMap<Node, u32> = FxHashMap::default();
    let mut low: FxHashMap<Node, u32> = FxHashMap::default();
    let mut closed: FxHashMap<Node, Hash128> = FxHashMap::default();
    let mut open: Vec<Node> = vec![];
    for r in roots {
        if order.contains_key(r) {
            continue;
        }
        let mut path = vec![Visit { node: *r, next: 0 }];
        while let Some(v) = path.last_mut() {
            let n = v.node;
            if v.next == 0 {
                let at = order.len() as u32;
                order.insert(n, at);
                low.insert(n, at);
                open.push(n);
            }
            let Own { mentions, impls, .. } = &own[&n].0;
            let mut next = None;
            while next.is_none() && v.next < mentions.len() + impls.len() {
                next = mentions.get(v.next).copied().or_else(|| Some(impls[v.next - mentions.len()]).filter(|i| sh.meets(*i)));
                v.next += 1;
            }
            if let Some(d) = next {
                let m = (d, view(sh, d, n.1));
                match order.get(&m) {
                    None => path.push(Visit { node: m, next: 0 }),
                    Some(at) if !closed.contains_key(&m) => {
                        let l = low.get_mut(&n).unwrap();
                        *l = (*l).min(*at);
                    }
                    _ => {}
                }
                continue;
            }
            path.pop();
            let l = low[&n];
            if let Some(up) = path.last() {
                let u = low.get_mut(&up.node).unwrap();
                *u = (*u).min(l);
            }
            if l == order[&n] {
                let at = open.iter().rposition(|x| *x == n).unwrap();
                let group = open.split_off(at);
                let mut parts: Vec<Hash128> = group.iter().map(own_hash).collect();
                let inside: FxHashSet<Node> = group.iter().copied().collect();
                for g in &group {
                    let Own { mentions, impls, .. } = &own[g].0;
                    let met = || impls.iter().filter(|i| sh.meets(**i));
                    parts.extend(mentions.iter().copied().chain(met().copied()).map(|d| (d, view(sh, d, g.1))).filter(|m| !inside.contains(m)).map(|m| closed[&m]));
                    parts.extend(met().map(|i| StableHasher::default().hash(own[g].0.hash).hash(paths[i.0 as usize]).u32(crate::law::lawful_if_compared(sh, *i) as u32).finish()));
                }
                parts.sort();
                parts.dedup();
                let mut h = StableHasher::default();
                parts.iter().for_each(|p| {
                    h.hash(*p);
                });
                let all = h.finish();
                for g in group {
                    closed.insert(g, StableHasher::default().hash(all).hash(own_hash(&g)).finish());
                }
            }
        }
    }
    closed
}

#[derive(Default)]
pub struct Settled {
    pub paths: Vec<Hash128>,
    impls: Vec<(DefId, Hash128)>,
    reads: Vec<(Read, Node)>,
    above: Vec<(Node, Node)>,
}
impl Settled {
    pub fn new(p: &Program, closures: Closures) -> Settled {
        let sh = Shared::new(p);
        let k = Keys { sh: &sh, paths: Cow::Owned(paths(p)), types: Default::default() };
        let impls = k.impls();
        let (mut reads, mut above) = (vec![], vec![]);
        for (n, (own, read)) in &closures.own {
            reads.extend(read.iter().map(|r| (*r, *n)));
            for d in own.all() {
                let views = closures.views.get(&(d, n.1 == View::Deep)).copied().unwrap_or(0);
                above.extend([View::Contract, View::Whole, View::Deep].into_iter().filter(|v| views >> *v as u8 & 1 != 0).map(|v| ((d, v), *n)));
            }
        }
        reads.sort_unstable();
        above.sort_unstable();
        Settled { paths: k.paths.into_owned(), impls, reads, above }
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
    let k = unhashed(&sh);
    let mut mentioned = FxHashMap::default();
    defs.filter(|d| rests(&k, *d, on, &mut mentioned)).collect()
}
fn unhashed<'a, 'p>(sh: &'a Shared<'p>) -> Keys<'a, 'p> {
    Keys { sh, paths: Cow::Owned(vec![Hash128::default(); sh.p.defs.len()]), types: Default::default() }
}
fn rests(k: &Keys, root: DefId, on: &FxHashSet<DefId>, mentioned: &mut FxHashMap<Node, Vec<DefId>>) -> bool {
    let mut open = vec![self::root(k.sh, root)];
    let mut seen: FxHashSet<Node> = open.iter().copied().collect();
    while let Some(n) = open.pop() {
        if on.contains(&n.0) {
            return true;
        }
        let mentions = mentioned.entry(n).or_insert_with(|| k.own(n.0, n.1).all().collect());
        open.extend(mentions.iter().map(|d| (*d, view(k.sh, *d, n.1))).filter(|m| seen.insert(*m)));
    }
    false
}
pub fn rests_on_what_is_left_out(sh: &Shared, d: DefId) -> bool {
    let left_out = &sh.p.left_out;
    let does = !left_out.is_empty() && rests(&unhashed(sh), d, left_out, &mut FxHashMap::default());
    if does {
        left_out.iter().for_each(|l| sh.p.changeable.note(*l));
    }
    does
}

pub fn keys<'p>(several: &'p Several<'p>, work: &[DefId], configuration: u64) -> (Vec<Key>, Closures) {
    let (wide, p) = (several.wide, several.wide.p);
    let k = Keys { sh: wide, paths: wide.settled().map_or_else(|| Cow::Owned(paths(p)), |s| Cow::Borrowed(&s.paths[..])), types: Default::default() };
    let roots: Vec<(u32, Node)> = work.iter().map(|d| several.number_of(*d)).zip(work).map(|(w, d)| (w, root(several.numbered(w), *d))).collect();
    let mut found = Closures::default();
    let mut seen: FxHashSet<(u32, Node)> = roots.iter().copied().collect();
    let mut wave = roots.clone();
    while !wave.is_empty() {
        let new: FxHashSet<Node> = wave.iter().map(|n| n.1).filter(|n| !found.own.contains_key(n)).collect();
        let new: Vec<Node> = new.into_iter().collect();
        found.own.extend(new.iter().copied().zip(par_map(new.len(), 32, |i| tracked(|| k.own(new[i].0, new[i].1)))));
        let next = par_map(wave.len(), 32, |i| {
            let (w, n) = wave[i];
            let sh = several.numbered(w);
            let Own { mentions, impls, .. } = &found.own[&n].0;
            mentions.iter().chain(impls.iter().filter(|i| sh.meets(**i))).map(|d| (*d, view(sh, *d, n.1))).collect::<Vec<_>>()
        });
        let mut later = vec![];
        for ((w, n), next) in wave.iter().zip(next) {
            for m in next {
                *found.views.entry((m.0, n.1 == View::Deep)).or_default() |= 1 << m.1 as u8;
                if seen.insert((*w, m)) {
                    later.push((*w, m));
                }
            }
        }
        wave = later;
    }
    let impls = wide.settled().map_or_else(|| Cow::Owned(k.impls()), |s| Cow::Borrowed(&s.impls[..]));
    let homes: Vec<Option<u32>> = impls.iter().map(|i| p.home_of(i.0)).collect();
    let mut groups: FxHashMap<(u32, Option<u32>), Vec<usize>> = FxHashMap::default();
    roots.iter().zip(work).enumerate().for_each(|(i, ((w, _), d))| groups.entry((*w, p.home_of(*d))).or_default().push(i));
    let mut of_world: Vec<(u32, Vec<Node>)> = vec![];
    groups.iter().for_each(|((w, _), all)| match of_world.iter_mut().find(|x| x.0 == *w) {
        Some(x) => x.1.extend(all.iter().map(|i| roots[*i].1)),
        None => of_world.push((*w, all.iter().map(|i| roots[*i].1).collect())),
    });
    let closed: FxHashMap<u32, FxHashMap<Node, Hash128>> = par_map(of_world.len(), 1, |i| {
        let (w, all) = &of_world[i];
        (*w, close(several.numbered(*w), &k.paths, &found.own, all))
    }).into_iter().collect();
    let mut hashes = vec![Hash128::default(); roots.len()];
    for ((w, home), all) in &groups {
        let sh = several.numbered(*w);
        let settings = StableHasher::default().u64(configuration | (sh.any_invariant as u64) << 1 | (sh.any_ghost as u64) << 2 | ((dream_base::word::bits() == 32) as u64) << 62).finish();
        let mut around = StableHasher::default();
        let is_around = |of: &Option<u32>| p.homes.is_empty() || of.is_none_or(|m| p.worlds.is_of_std(m) || home.is_none_or(|h| p.worlds.met_by(h as usize).contains(m as usize)));
        impls.iter().zip(&homes).filter(|(_, of)| is_around(of)).for_each(|(i, _)| _ = around.hash(i.1));
        let around = around.finish();
        for i in all {
            hashes[*i] = StableHasher::default().hash(settings).hash(around).hash(closed[w][&roots[*i].1]).finish();
        }
    }
    let keys = roots.iter().zip(hashes).map(|((_, r), hash)| Key { hash, mentions: found.own[r].0.mentions.clone(), node: *r }).collect();
    (keys, found)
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
        self.h.u64(s.stable_hash());
    }
    fn def(&mut self, d: DefId) {
        if d.is_none() {
            return self.n(u32::MAX);
        }
        self.path(d);
        self.mentions.push(d);
    }
    fn path(&mut self, d: DefId) {
        self.h.hash(self.keys.paths[d.0 as usize]);
    }
    fn ty(&mut self, t: Ty) {
        let s = self.keys.shape(t);
        self.h.hash(s.0);
        self.mentions.extend_from_slice(&s.1);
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
                f.from.iter().for_each(|c| self.ids(&[c.into, c.from]));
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
            ImplOf::Inherent => self.n(0),
            ImplOf::Trait(t) => self.bound(&t),
            ImplOf::Service(d, ts) => self.applied(1, d, ts),
        }
        self.ty(i.ty);
        let mut ms: Vec<(Symbol, DefId)> = i.methods.iter().map(|m| (*m.0, *m.1)).collect();
        ms.sort_by_key(|m| m.1);
        match i.of {
            ImplOf::Inherent => ms.iter().for_each(|m| self.path(m.1)),
            _ => self.methods(&ms),
        }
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
        s.from.iter().for_each(|c| self.ids(&[c.into, c.from]));
        self.n(s.callbacks as u32);
        self.n(s.intrinsic.map_or(u32::MAX, |i| i as u32));
        self.n(s.has_body as u32 | (s.checked as u32) << 1);
    }

    fn contracts(&mut self, b: &Body) {
        self.n(b.requires.len() as u32 * 2 | !b.raw_requires.is_empty() as u32);
        let mut stack: Vec<ExprId> = b.requires.iter().chain(&b.ensures).copied().collect();
        let mut seen = FxHashSet::default();
        while let Some(e) = stack.pop() {
            if seen.insert(e) {
                self.n(e.0);
                self.expr(b, e);
                children(b, e, &mut |c| stack.push(c));
            }
        }
        if !seen.is_empty() {
            self.frame(b);
            self.patterns(b);
        }
    }
    fn body(&mut self, b: &Body) {
        self.frame(b);
        for l in [&b.requires, &b.ensures] {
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
                        InterpPart::Lit(s) => self.sym(s),
                        InterpPart::Expr { value, spec, method } => {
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
