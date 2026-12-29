use crate::sets::{Set, Sets};

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Val {
    pub owned: Set,
    pub top: Set,
    pub deep: Set,
    pub home: Set,
    pub beside: Set,
}
impl Val {
    pub const NONE: Val = Val { owned: Set::EMPTY, top: Set::EMPTY, deep: Set::EMPTY, home: Set::EMPTY, beside: Set::EMPTY };
    #[inline]
    pub fn is_none(self) -> bool {
        Val { home: Set::EMPTY, beside: Set::EMPTY, ..self } == Val::NONE
    }
    pub fn join(self, o: Val, s: &mut Sets) -> Val {
        if self == o {
            return self;
        }
        Val { owned: s.union(self.owned, o.owned), top: s.union(self.top, o.top), deep: s.union(self.deep, o.deep), home: s.union(self.home, o.home), beside: s.union(self.beside, o.beside) }
    }
    pub fn join_apart(self, o: Val, s: &mut Sets) -> Val {
        if self == o || self.is_none() || o.is_none() {
            return self.join(o, s);
        }
        let (a, b) = (self.views(s), o.views(s));
        let only_one = if a == b {
            Set::EMPTY
        } else {
            let of_a = s.without(a, b);
            let of_b = s.without(b, a);
            s.union(of_a, of_b)
        };
        let v = self.join(o, s);
        Val { beside: s.union(v.beside, only_one), ..v }
    }
    pub fn views(self, s: &mut Sets) -> Set {
        s.union(self.top, self.deep)
    }
    pub fn all(self, s: &mut Sets) -> Set {
        let v = self.views(s);
        s.union(v, self.owned)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Cell {
    pub val: Val,
    pub place: Set,
    pub gone: Set,
    pub done: Set,
    pub poison: u32,
    pub started: bool,
}
impl Cell {
    fn join(self, o: Cell, apart: bool, s: &mut Sets) -> Cell {
        Cell {
            val: if apart { self.val.join_apart(o.val, s) } else { self.val.join(o.val, s) },
            place: s.union(self.place, o.place),
            gone: s.union(self.gone, o.gone),
            done: s.intersect(self.done, o.done),
            poison: if self.poison != 0 { self.poison } else { o.poison },
            started: self.started | o.started,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Mark {
    pub trail: u32,
    pub born: u32,
}
#[derive(Clone, Copy)]
struct Change {
    cell: u32,
    now: Cell,
    base: Cell,
}
#[derive(Default)]
pub struct Delta {
    changes: Vec<Change>,
}

#[derive(Default)]
pub struct State {
    pub cells: Vec<Cell>,
    pub born: Vec<u32>,
    pub clock: u32,
    pub has_cells: bool,
    trail: Vec<(u32, Cell)>,
    marks: u32,
    stamps: Vec<u32>,
    epoch: u32,
    pool: Vec<Vec<Change>>,
}

impl State {
    pub fn reset(&mut self, cells: usize) {
        self.cells.clear();
        self.cells.resize(cells, Cell::default());
        self.born.clear();
        self.born.resize(cells, u32::MAX);
        self.stamps.clear();
        self.stamps.resize(cells, 0);
        self.epoch = 0;
        self.clock = 0;
        self.has_cells = false;
        self.trail.clear();
        self.marks = 0;
    }
    pub fn grow(&mut self, cells: usize) {
        if self.cells.len() < cells {
            self.cells.resize(cells, Cell::default());
            self.born.resize(cells, u32::MAX);
            self.stamps.resize(cells, 0);
        }
    }
    pub fn tick(&mut self) -> u32 {
        self.clock += 1;
        self.clock
    }
    #[inline]
    pub fn declare(&mut self, i: usize, c: Cell) {
        self.clock += 1;
        self.born[i] = self.clock;
        self.cells[i] = c;
    }
    #[inline]
    pub fn set(&mut self, i: usize, c: Cell) {
        let old = self.cells[i];
        if old != c {
            if self.marks != 0 {
                self.trail.push((i as u32, old));
            }
            self.cells[i] = c;
        }
    }
    pub fn mark(&mut self) -> Mark {
        self.marks += 1;
        Mark { trail: self.trail.len() as u32, born: self.clock }
    }
    pub fn here(&self, outer: Mark) -> Mark {
        Mark { trail: self.trail.len() as u32, born: outer.born }
    }
    pub fn cells_since(&mut self, m: Mark) -> Vec<(u32, Cell)> {
        let d = self.capture(m);
        let cells = d.changes.iter().map(|c| (c.cell, c.now)).collect();
        self.recycle(d);
        cells
    }
    pub fn absorb(&mut self, cell: u32, seen: Cell, sets: &mut Sets) {
        let joined = self.cells[cell as usize].join(seen, self.has_cells, sets);
        self.set(cell as usize, joined);
    }
    pub fn unmark(&mut self) {
        self.marks -= 1;
        if self.marks == 0 {
            self.trail.clear();
        }
    }
    pub fn capture(&mut self, m: Mark) -> Delta {
        if self.trail.len() == m.trail as usize {
            return Delta::default();
        }
        self.epoch += 1;
        let mut changes = self.pool.pop().unwrap_or_default();
        for &(cell, base) in &self.trail[m.trail as usize..] {
            let i = cell as usize;
            if self.stamps[i] == self.epoch || self.born[i] > m.born {
                continue;
            }
            self.stamps[i] = self.epoch;
            changes.push(Change { cell, now: self.cells[i], base });
        }
        Delta { changes }
    }
    pub fn undo(&mut self, m: Mark) {
        while self.trail.len() > m.trail as usize {
            let (i, c) = self.trail.pop().unwrap();
            if self.born[i as usize] <= m.born {
                self.cells[i as usize] = c;
            }
        }
    }
    pub fn recycle(&mut self, mut d: Delta) {
        if d.changes.capacity() != 0 {
            d.changes.clear();
            self.pool.push(d.changes);
        }
    }
    pub fn merge(&mut self, a: Option<Delta>, b: Option<Delta>, sets: &mut Sets) -> Option<Delta> {
        let (mut a, b) = match (a, b) {
            (None, x) | (x, None) => return x,
            (Some(a), Some(b)) => (a, b),
        };
        if a.changes.is_empty() && b.changes.is_empty() {
            return Some(a);
        }
        self.epoch += 1;
        let base_epoch = self.epoch;
        for c in &b.changes {
            self.stamps[c.cell as usize] = base_epoch;
        }
        let shared = a.changes.len();
        for c in &mut a.changes {
            if self.stamps[c.cell as usize] != base_epoch {
                c.now = c.now.join(c.base, self.has_cells, sets);
            }
        }
        self.epoch += 1;
        for c in &a.changes {
            self.stamps[c.cell as usize] = self.epoch;
        }
        let mut both = 0;
        for c in &b.changes {
            if self.stamps[c.cell as usize] != self.epoch {
                a.changes.push(Change { now: c.now.join(c.base, self.has_cells, sets), ..*c });
            } else {
                both += 1;
            }
        }
        if both != 0 {
            let theirs: dream_base::FxHashMap<u32, Cell> = if both > 8 { b.changes.iter().map(|c| (c.cell, c.now)).collect() } else { Default::default() };
            for c in &mut a.changes[..shared] {
                let other = if both > 8 { theirs.get(&c.cell).copied() } else { b.changes.iter().find(|o| o.cell == c.cell).map(|o| o.now) };
                if let Some(o) = other {
                    c.now = c.now.join(o, self.has_cells, sets);
                }
            }
        }
        self.recycle(b);
        Some(a)
    }
    pub fn apply(&mut self, d: Delta) {
        for c in &d.changes {
            self.set(c.cell as usize, c.now);
        }
        self.recycle(d);
    }
    pub fn moves_older(&self, d: &Delta, born: u32, sets: &Sets) -> bool {
        d.changes.iter().any(|c| {
            let before = sets.get(self.cells[c.cell as usize].gone);
            self.born[c.cell as usize] <= born && sets.get(c.now.gone).iter().any(|g| !before.contains(g))
        })
    }
    pub fn newly_gone(&self, d: &Delta, born: u32, sets: &Sets) -> Vec<(u32, u32)> {
        let changes = d.changes.iter().filter(|c| self.born[c.cell as usize] <= born);
        changes
            .flat_map(|c| {
                let before = sets.get(self.cells[c.cell as usize].gone);
                sets.get(c.now.gone).iter().filter(|g| !before.contains(g)).map(|g| (c.cell, *g))
            })
            .collect()
    }
    pub fn is_of_the_same_home(&self, d: &Delta, cell: u32) -> bool {
        d.changes.iter().filter(|c| c.cell == cell).all(|c| c.now.val.home == self.cells[cell as usize].val.home)
    }
    pub fn over_in(&self, d: &Delta, is_root: impl Fn(u32) -> bool, sets: &Sets) -> Vec<u32> {
        d.changes.iter().filter(|c| sets.get(c.now.done).iter().any(|d| is_root(*d))).map(|c| c.cell).collect()
    }
    pub fn done_in<'s>(&self, d: &'s Delta, cell: u32, sets: &'s Sets) -> impl Iterator<Item = u32> + 's {
        d.changes.iter().filter(move |c| c.cell == cell).flat_map(|c| sets.get(c.now.done).iter().copied())
    }
    pub fn widen(&mut self, d: Delta, sets: &mut Sets) -> bool {
        let mut grew = false;
        for c in &d.changes {
            let old = self.cells[c.cell as usize];
            let mut new = old.join(c.now, self.has_cells, sets);
            if old.poison != 0 {
                new.poison = old.poison;
            }
            if new != old {
                self.set(c.cell as usize, new);
                grew = true;
            }
        }
        self.recycle(d);
        grew
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn holding(s: Set) -> Cell {
        Cell { val: Val { top: s, ..Val::NONE }, ..Cell::default() }
    }
    #[test]
    fn branches_join_what_they_changed() {
        let mut sets = Sets::default();
        let mut st = State::default();
        st.reset(4);
        let (a, b, ab) = (sets.one(1), sets.one(2), sets.intern(&[1, 2]));
        (0..3).for_each(|i| st.declare(i, Cell::default()));
        let m = st.mark();
        st.set(0, holding(a));
        st.set(1, holding(a));
        st.declare(3, holding(a));
        st.set(3, holding(b));
        let left = st.capture(m);
        st.undo(m);
        assert_eq!(st.cells[0], Cell::default());
        st.set(1, holding(b));
        let right = st.capture(m);
        st.undo(m);
        let j = st.merge(Some(left), Some(right), &mut sets).unwrap();
        assert_eq!(j.changes.len(), 2);
        st.apply(j);
        st.unmark();
        assert_eq!(st.cells[0], holding(a));
        assert_eq!(st.cells[1], holding(ab));
        assert_eq!(st.cells[2], Cell::default());
    }
    #[test]
    fn definite_facts_need_both_sides() {
        let mut sets = Sets::default();
        let mut st = State::default();
        st.reset(1);
        st.declare(0, Cell::default());
        let one = sets.one(7);
        let m = st.mark();
        st.set(0, Cell { gone: one, done: one, ..Cell::default() });
        let moved = st.capture(m);
        st.undo(m);
        let kept = st.capture(m);
        let j = st.merge(Some(moved), Some(kept), &mut sets).unwrap();
        st.apply(j);
        assert_eq!((st.cells[0].gone, st.cells[0].done), (one, Set::EMPTY));
    }
}
