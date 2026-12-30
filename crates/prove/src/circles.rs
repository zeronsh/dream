use crate::shared::{Doing, Next, Shared};
use dream_base::{FxHashMap, FxHashSet};
use dream_thir::reads::{Read, Reads, What, note, replay, separately};
use dream_thir::*;
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Member {
    pub def: DefId,
    pub doing: Doing,
    pub comes_back: bool,
}

pub struct Circle {
    pub members: Vec<Member>,
    pub reads: Reads,
    pub around: Arc<[Read]>,
    pub height: u32,
}
impl Circle {
    pub fn member(&self, d: DefId) -> &Member {
        &self.members[self.members.binary_search_by_key(&d, |m| m.def).expect("it is of this circle")]
    }
    fn has(&self, d: DefId) -> bool {
        self.members.binary_search_by_key(&d, |m| m.def).is_ok()
    }
    pub fn rests_on_nothing(&self) -> bool {
        self.reads.is_empty() && self.around.is_empty()
    }
}

#[derive(Clone)]
pub struct Known {
    pub world: u32,
    pub def: DefId,
    pub circle: Arc<Circle>,
}

impl Known {
    pub fn is_other_than(&self, now: &Circle) -> bool {
        now.member(self.def) != self.circle.member(self.def) || now.around != self.circle.around
    }
}

struct Edge {
    to: DefId,
    is_a_call: bool,
    is_one_of_many: bool,
}
struct Node {
    def: DefId,
    doing: Doing,
    edges: Vec<Edge>,
    reads: Reads,
    next: usize,
    order: u32,
    low: u32,
}

pub fn parts(many: usize, to: &dyn Fn(usize) -> Vec<usize>) -> Vec<Vec<usize>> {
    const CLOSED: u32 = u32::MAX;
    let (mut order, mut low, mut next) = (vec![0u32; many], vec![0u32; many], 0);
    let (mut open, mut found) = (vec![], vec![]);
    for first in 0..many {
        if order[first] != 0 {
            continue;
        }
        let mut path: Vec<(usize, Vec<usize>)> = vec![];
        let mut enter = Some(first);
        loop {
            if let Some(n) = enter.take() {
                next += 1;
                (order[n], low[n]) = (next, next);
                open.push(n);
                path.push((n, to(n)));
            }
            let Some((n, left)) = path.last_mut() else { break };
            let n = *n;
            if let Some(m) = left.pop() {
                match low[m] {
                    0 => enter = Some(m),
                    CLOSED => {}
                    _ => low[n] = low[n].min(order[m]),
                }
                continue;
            }
            path.pop();
            if let Some((up, _)) = path.last() {
                low[*up] = low[*up].min(low[n]);
            }
            if low[n] == order[n] {
                let part = open.split_off(open.iter().rposition(|x| *x == n).unwrap());
                part.iter().for_each(|x| low[*x] = CLOSED);
                found.push(part);
            }
        }
    }
    found
}

const COMES_BACK: u32 = 1 << 7;
const HEIGHT: u32 = 8;

pub fn doings_of_std(p: &Program) -> Vec<(DefId, u32)> {
    let sh = Shared::new(p);
    let mut all: Vec<DefId> = p.fns.keys().copied().filter(|d| p.is_std(*d) && p.body(*d).is_some()).collect();
    all.sort_unstable();
    let of_std = |r: &Read| matches!(r.what(), What::Body(d) | What::Summary(d) if p.is_std(d));
    let found = all.into_iter().filter_map(|d| {
        let c = sh.circle(d);
        let m = c.member(d);
        let bits = m.doing.bits() | if m.comes_back { COMES_BACK } else { 0 } | c.height << HEIGHT;
        (c.around.is_empty() && c.reads.iter().all(of_std)).then_some((d, bits))
    });
    found.collect()
}

impl<'p> Shared<'p> {
    fn node(&self, def: DefId) -> Node {
        let ((doing, edges), reads) = separately(|| {
            let (mut doing, all) = self.own_doing(def);
            let mut edges = vec![];
            for next in all {
                match *next {
                    Next::Goes(to) => edges.push(Edge { to, is_a_call: true, is_one_of_many: false }),
                    Next::Ends(_) => {}
                    Next::Implied(callee) => {
                        let all = self.run_by(callee);
                        edges.extend(all.iter().map(|to| Edge { to: *to, is_a_call: false, is_one_of_many: all.len() > 1 }));
                    }
                    Next::OneOf(method, args) => {
                        let all = self.may_run(method, args);
                        doing.stirs |= all.len() != 1;
                        edges.extend(all.iter().map(|to| Edge { to: *to, is_a_call: true, is_one_of_many: all.len() > 1 }));
                    }
                }
            }
            (doing, edges)
        });
        Node { def, doing, edges, reads, next: 0, order: 0, low: 0 }
    }
    fn known_circle(&self, d: DefId) -> Option<&Arc<Circle>> {
        if let Some(c) = self.circles.get(d.0 as usize) {
            return Some(c);
        }
        if let Some(c) = self.circle_before(d) {
            return Some(c);
        }
        if let Some(kept) = self.kept_of_std(d) {
            return Some(self.circles.get_or_init(d.0 as usize, || Arc::new(kept)));
        }
        let of_all = self.circle_in_the_wide(d)?;
        (!self.is_split(&of_all.around)).then_some(of_all)
    }
    fn kept_of_std(&self, d: DefId) -> Option<Circle> {
        let all = &self.p.library.doings;
        let of_it = all[all.binary_search_by_key(&d, |x| x.0).ok()?].1;
        let member = Member { def: d, doing: Doing::from_bits(of_it), comes_back: of_it & COMES_BACK != 0 };
        Some(Circle { members: vec![member], reads: Reads::default(), around: Arc::default(), height: of_it >> HEIGHT })
    }
    pub fn circle(&self, d: DefId) -> &Arc<Circle> {
        if self.known_circle(d).is_none() {
            self.walk(d);
        }
        self.known_circle(d).expect("it was walked")
    }
    pub fn leads_to(&self, d: DefId) -> Vec<DefId> {
        separately(|| self.node(d).edges.iter().map(|e| e.to).collect()).0
    }
    fn walk(&self, first: DefId) {
        let mut nodes: Vec<Node> = vec![];
        let mut met: FxHashMap<DefId, usize> = FxHashMap::default();
        let (mut open, mut path, mut order): (Vec<usize>, Vec<usize>, u32) = (vec![], vec![], 0);
        let mut enter = Some(first);
        loop {
            if let Some(d) = enter.take() {
                order += 1;
                let n = nodes.len();
                nodes.push(Node { order, low: order, ..self.node(d) });
                met.insert(d, n);
                open.push(n);
                path.push(n);
            }
            let Some(&n) = path.last() else { return };
            let at = nodes[n].next;
            if let Some(edge) = nodes[n].edges.get(at) {
                let to = edge.to;
                nodes[n].next += 1;
                match met.get(&to) {
                    Some(m) if nodes[*m].low != 0 => nodes[n].low = nodes[n].low.min(nodes[*m].order),
                    Some(_) => {}
                    None if self.known_circle(to).is_some() => {}
                    None => enter = Some(to),
                }
                continue;
            }
            path.pop();
            if let Some(up) = path.last() {
                nodes[*up].low = nodes[*up].low.min(nodes[n].low);
            }
            if nodes[n].low == nodes[n].order {
                let of_it = open.split_off(open.iter().rposition(|x| *x == n).unwrap());
                let circle = self.closed(&nodes, &of_it);
                circle.members.iter().for_each(|m| _ = self.circles.set(m.def.0 as usize, circle.clone()));
                of_it.iter().for_each(|x| (nodes[*x].low, nodes[*x].edges) = (0, vec![]));
            }
        }
    }
    fn closed(&self, nodes: &[Node], of_it: &[usize]) -> Arc<Circle> {
        if let [n] = of_it {
            return self.closed_alone(&nodes[*n]);
        }
        let of_it: Vec<&Node> = of_it.iter().map(|n| &nodes[*n]).collect();
        let place: FxHashMap<DefId, usize> = of_it.iter().enumerate().map(|(i, n)| (n.def, i)).collect();
        let mut others: FxHashMap<DefId, &Arc<Circle>> = FxHashMap::default();
        for e in of_it.iter().flat_map(|n| &n.edges).filter(|e| !place.contains_key(&e.to)) {
            let c = *others.entry(e.to).or_insert_with(|| self.known_circle(e.to).expect("it was walked before"));
            if c.has(of_it[0].def) {
                return c.clone();
            }
        }
        let mut doing: Vec<Doing> = of_it.iter().map(|n| n.doing).collect();
        for (n, d) in of_it.iter().zip(&mut doing) {
            n.edges.iter().filter_map(|e| Some((e, others.get(&e.to)?))).for_each(|(e, c)| _ = d.also(c.member(e.to).doing.seen_as(e.is_one_of_many)));
        }
        let mut callers: Vec<Vec<(usize, bool)>> = vec![vec![]; of_it.len()];
        for (i, e) in of_it.iter().enumerate().flat_map(|(i, n)| n.edges.iter().map(move |e| (i, e))) {
            if let Some(to) = place.get(&e.to).filter(|to| **to != i || e.is_one_of_many) {
                callers[*to].push((i, e.is_one_of_many));
            }
        }
        let mut open: Vec<usize> = (0..of_it.len()).collect();
        while let Some(n) = open.pop() {
            for (by, is_one_of_many) in &callers[n] {
                let of_this = doing[n].seen_as(*is_one_of_many);
                if doing[*by].also(of_this) {
                    open.push(*by);
                }
            }
        }
        let calls = |n: usize| -> Vec<usize> { of_it[n].edges.iter().filter(|e| e.is_a_call).filter_map(|e| place.get(&e.to).copied()).collect() };
        let mut comes_back: Vec<bool> = (0..of_it.len()).map(|n| calls(n).contains(&n)).collect();
        if of_it.len() > 1 {
            parts(of_it.len(), &calls).iter().filter(|p| p.len() > 1).flatten().for_each(|n| comes_back[*n] = true);
        }
        let ends = |d: DefId| self.p.fns.get(&d).is_some_and(FnSig::ends);
        let mut also_read: Vec<Reads> = vec![];
        for (n, back) in of_it.iter().zip(&mut comes_back).filter(|(n, back)| !**back && ends(n.def)) {
            let (ends_in_itself, reads) = separately(|| self.ends_in_itself(n.def));
            *back = ends_in_itself;
            also_read.push(reads);
        }
        let mut members: Vec<Member> = of_it.iter().zip(&doing).zip(&comes_back).map(|((n, doing), back)| Member { def: n.def, doing: *doing, comes_back: *back }).collect();
        members.sort_unstable_by_key(|m| m.def);
        let mut by_def: Vec<(DefId, &Arc<Circle>)> = others.into_iter().collect();
        by_def.sort_unstable_by_key(|o| o.0);
        let reads = separately(|| {
            of_it.iter().map(|n| &n.reads).chain(&also_read).for_each(|r| replay(r));
            by_def.iter().filter(|(_, c)| !c.rests_on_nothing()).for_each(|(d, _)| note(Read::summary(*d)));
        });
        let own: Vec<Read> = reads.1.iter().copied().filter(goes_up).collect();
        Arc::new(Circle { members, height: 1 + by_def.iter().map(|o| o.1.height).max().unwrap_or(0), around: all_of(own, by_def.iter().map(|o| &o.1.around)), reads: reads.1 })
    }
    fn closed_alone(&self, n: &Node) -> Arc<Circle> {
        let (mut doing, mut comes_back, mut is_one_of_its_own, mut height) = (n.doing, false, false, 0);
        let mut rests_on: Vec<(DefId, &Arc<Circle>)> = vec![];
        for e in &n.edges {
            if e.to == n.def {
                comes_back |= e.is_a_call;
                is_one_of_its_own |= e.is_one_of_many;
                continue;
            }
            let c = self.known_circle(e.to).expect("it was walked before");
            if c.has(n.def) {
                return c.clone();
            }
            doing.also(c.member(e.to).doing.seen_as(e.is_one_of_many));
            height = height.max(c.height);
            if !c.rests_on_nothing() {
                rests_on.push((e.to, c));
            }
        }
        if is_one_of_its_own {
            doing.also(doing.seen_as(true));
        }
        let mut also_read = Reads::default();
        if !comes_back && self.p.fns.get(&n.def).is_some_and(FnSig::ends) {
            (comes_back, also_read) = separately(|| self.ends_in_itself(n.def));
        }
        let members = vec![Member { def: n.def, doing, comes_back }];
        if n.reads.is_empty() && also_read.is_empty() && rests_on.is_empty() {
            return Arc::new(Circle { members, reads: Reads::default(), around: Arc::default(), height: height + 1 });
        }
        rests_on.sort_unstable_by_key(|o| o.0);
        rests_on.dedup_by_key(|o| o.0);
        let reads = separately(|| {
            [&n.reads, &also_read].into_iter().for_each(|r| replay(r));
            rests_on.iter().for_each(|(d, _)| note(Read::summary(*d)));
        });
        let own: Vec<Read> = reads.1.iter().copied().filter(goes_up).collect();
        Arc::new(Circle { members, height: height + 1, around: all_of(own, rests_on.iter().map(|o| &o.1.around)), reads: reads.1 })
    }
    fn ends_in_itself(&self, target: DefId) -> bool {
        let (mut seen, mut open) = (FxHashSet::default(), vec![target]);
        while let Some(d) = open.pop() {
            if !seen.insert(d) {
                continue;
            }
            for next in self.own_doing(d).1 {
                match *next {
                    Next::Ends(to) if to == target => return true,
                    Next::Goes(to) => open.push(to),
                    Next::OneOf(method, args) => open.extend(self.may_run(method, args).iter()),
                    Next::Ends(_) | Next::Implied(_) => {}
                }
            }
        }
        false
    }
}

pub fn goes_up(r: &Read) -> bool {
    matches!(r.what(), What::Around(_)) || *r == Read::unread()
}

pub fn all_of<'a>(mut own: Vec<Read>, others: impl Iterator<Item = &'a Arc<[Read]>>) -> Arc<[Read]> {
    let mut largest: Option<&Arc<[Read]>> = None;
    for o in others.filter(|o| !o.is_empty()) {
        if largest.is_none_or(|l| l.len() < o.len()) {
            largest = Some(o);
        }
        own.extend_from_slice(o);
    }
    own.sort_unstable();
    own.dedup();
    match largest {
        Some(l) if l.len() == own.len() => l.clone(),
        _ => own.into(),
    }
}
