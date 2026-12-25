use super::*;

const NOWHERE: usize = usize::MAX;

#[derive(Clone, Default)]
struct Knot {
    ways: Vec<usize>,
    lead: [Vec<Type>; 2],
    call: Option<Proto>,
}

struct Tangle {
    knots: Vec<Knot>,
    blocks: Vec<Block>,
    left: Slot,
}

fn above(knots: &[Knot]) -> Vec<Vec<usize>> {
    let n = knots.len();
    let (mut order, mut place) = (vec![], vec![NOWHERE; n]);
    let mut path = vec![(0, 0)];
    let mut seen = vec![false; n];
    seen[0] = true;
    while let Some((k, at)) = path.last_mut() {
        match knots[*k].ways.get(*at) {
            Some(&to) => {
                *at += 1;
                if to < n && !std::mem::replace(&mut seen[to], true) {
                    path.push((to, 0));
                }
            }
            None => {
                order.push(*k);
                path.pop();
            }
        }
    }
    order.reverse();
    order.iter().enumerate().for_each(|(at, k)| place[*k] = at);
    let mut from = vec![vec![]; n];
    for (k, knot) in knots.iter().enumerate() {
        knot.ways.iter().filter(|to| **to < n).for_each(|to| from[*to].push(k));
    }
    let mut parent = vec![NOWHERE; n];
    parent[0] = 0;
    let mut changed = true;
    while changed {
        changed = false;
        for &k in &order[1..] {
            let both = |mut a: usize, mut b: usize| {
                while a != b {
                    while place[a] > place[b] {
                        a = parent[a];
                    }
                    while place[b] > place[a] {
                        b = parent[b];
                    }
                }
                a
            };
            let new = from[k].iter().copied().filter(|p| parent[*p] != NOWHERE).reduce(both).unwrap();
            changed |= std::mem::replace(&mut parent[k], new) != new;
        }
    }
    let mut below = vec![vec![]; n];
    order[1..].iter().for_each(|k| below[parent[*k]].push(*k));
    below
}

impl Gen<'_> {
    fn ways(&mut self, n: usize) -> Vec<Knot> {
        let mut knots = vec![Knot::default(); n];
        let near = self.r.pick(&[1, 3, 10, n]);
        for k in 1..n {
            let from = k - 1 - self.r.below(near.min(k));
            knots[from].ways.push(k);
        }
        let more = self.r.pick(&[n / 4, n / 2, n, 2 * n]);
        let far = self.r.pick(&[2, 6, 30, n]);
        for _ in 0..more {
            let from = self.r.below(n);
            let to = if self.r.chance(15) { self.r.range(1, n) } else { (from + self.r.range(0, 2 * far)).saturating_sub(far).clamp(1, n) };
            knots[from].ways.push(to);
        }
        for knot in &mut knots {
            if knot.ways.is_empty() || self.r.chance(4) {
                knot.ways.push(n);
            }
            for k in (1..knot.ways.len()).rev() {
                knot.ways.swap(k, self.r.range(0, k));
            }
        }
        knots
    }
    pub(super) fn tangle(&mut self) -> bool {
        let room = self.c.dynamic.saturating_sub(self.cost) / self.mult;
        let huge = self.c.huge && self.mult == 1 && self.f.blocks.len() < 200;
        let turns = self.r.range(1, 24) as u64;
        if room < turns * 8 || self.f.blocks.len() > 150 {
            return true;
        }
        let n = if huge { self.r.range(200, 2500) } else { self.r.range(2, 16) };
        let mut knots = self.ways(n);
        let mut leads: Vec<Vec<Type>> = vec![vec![]; n + 1];
        let fallible: Vec<Proto> = self.protos.iter().filter(|p| p.sig.errs.is_some() && p.cost * (turns + 1) < room).cloned().collect();
        for knot in &mut knots {
            if knot.ways.len() != 2 || fallible.is_empty() || !self.r.chance(if huge { 2 } else { 20 }) {
                continue;
            }
            let p = &fallible[self.r.below(fallible.len())];
            let lists = [p.sig.rets.clone(), p.sig.errs.clone().unwrap()];
            for (list, to) in lists.iter().zip(&knot.ways) {
                if leads[*to].is_empty() {
                    leads[*to] = list.clone();
                }
            }
            if lists.iter().zip(&knot.ways).all(|(list, to)| leads[*to].starts_with(list)) {
                (knot.lead, knot.call) = (lists, Some(p.clone()));
            }
        }
        let left = self.b().slot(8, 8);
        let p = self.raw(Inst::SlotAddr(left, 0));
        let start = self.iconst(Type::I64, turns as i64);
        self.eff(Inst::Store(start, p, 0, Mem::natural(Type::I64)));
        let most = if self.c.pressure { 9 } else { 3 };
        let mut blocks = vec![self.cur];
        for lead in &leads[1..] {
            let more: Vec<Type> = (0..self.r.below(most + 1)).map(|_| self.any_ty()).collect();
            let b = self.block_with(&[&lead[..], &more].concat());
            self.f.blocks[b].cold = self.r.chance(5);
            blocks.push(b);
        }
        let below = above(&knots);
        let t = Tangle { knots, blocks, left };
        let mark = self.vals.len();
        let outer = self.mult;
        self.mult *= turns + 1;
        let mut work = vec![(0, mark)];
        while let Some((k, seen)) = work.pop() {
            self.vals.truncate(seen);
            if k > 0 {
                self.open(t.blocks[k]);
            }
            let count = if huge { self.r.below(3) } else { self.r.below(5) };
            let live = (0..count).all(|_| self.stmt(4));
            if live {
                self.untie(&t, k);
            }
            let seen = self.vals.len();
            work.extend(below[k].iter().map(|c| (*c, seen)));
        }
        self.mult = outer;
        self.vals.truncate(mark);
        self.open(t.blocks[n]);
        true
    }
    fn untie(&mut self, t: &Tangle, k: usize) {
        let knot = &t.knots[k];
        if k > 0 && knot.call.is_none() && self.r.chance(2) && !self.leave() {
            return;
        }
        if knot.ways.iter().any(|to| *to <= k) {
            let p = self.raw(Inst::SlotAddr(t.left, 0));
            let left = self.raw(Inst::Load(Type::I64, p, 0, Mem::natural(Type::I64)));
            let one = self.iconst(Type::I64, 1);
            let left = self.raw(Inst::Bin(BinOp::Sub, left, one));
            self.eff(Inst::Store(left, p, 0, Mem::natural(Type::I64)));
            let zero = self.iconst(Type::I64, 0);
            let over = self.raw(Inst::Cmp(Cc::Sle, left, zero));
            let on = self.f.add_block();
            let (then, els) = (self.way(t.blocks[t.knots.len()], 0), self.target(on, &[]));
            self.b().term(Term::Br { cond: over, then, els, hint: Hint::None });
            self.cur = on;
        }
        if let Some(p) = &knot.call
            && let Some(args) = self.call_args(p)
        {
            let callee = self.callee(p);
            let args = self.b().list(&args);
            let [ok, err] = [0, 1].map(|k| self.way(t.blocks[knot.ways[k]], knot.lead[k].len()));
            self.b().term(Term::Invoke { callee, args, ok, err });
            return;
        }
        let ways: Vec<Target> = knot.ways.iter().map(|to| self.way(t.blocks[*to], 0)).collect();
        match ways[..] {
            [] => unreachable!(),
            [to] => self.b().term(Term::Jump(to)),
            [then, els] if self.r.chance(80) => {
                let cond = self.val(Type::B1);
                let hint = self.r.pick(&[Hint::None, Hint::None, Hint::Likely, Hint::Unlikely]);
                self.b().term(Term::Br { cond, then, els, hint });
            }
            [default, ref rest @ ..] => {
                let ty = self.int_ty();
                let val = self.val(ty);
                let mask = self.iconst(ty, (2 * rest.len()).next_power_of_two() as i64 - 1);
                let val = if self.r.chance(85) { self.raw(Inst::Bin(BinOp::And, val, mask)) } else { val };
                let step = self.r.pick(&[1, 1, 1, 2, -1, 1000]);
                let mut cases: Vec<(i64, Target)> = vec![];
                for at in 0..self.r.range(rest.len(), 2 * rest.len()) {
                    let case = crate::sem::sx((at as i64 * step) as u64, ty.scalar_bits());
                    if cases.iter().all(|c| c.0 != case) {
                        let to = rest[at % rest.len()];
                        let args = self.f.vals[to.args].to_vec();
                        let to = if at < rest.len() { to } else { self.target(to.block, &args) };
                        cases.push((case, to));
                    }
                }
                let cases = self.f.cases.extend(cases);
                self.b().term(Term::Switch { val, cases, default });
            }
        }
    }
    fn way(&mut self, to: Block, given: usize) -> Target {
        let tys: Vec<Type> = self.f.blocks[to].params[given..].iter().map(|v| self.f.ty(*v)).collect();
        let args = self.args(&tys);
        self.target(to, &args)
    }
}
