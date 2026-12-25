use crate::rat::{R, Rat, TooBig, forget_large, work_of_large};
use std::cmp::Reverse;
use std::collections::BinaryHeap;

pub const NONE: u32 = u32::MAX;
const MOST_APART: usize = 4;
const HUGE: i128 = 1 << 96;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Why {
    Static,
    Lit(u32, Rat),
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Bound {
    pub v: i128,
    pub why: Why,
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Source {
    Lit(u32),
    Low(u32),
    High(u32),
}
pub type Farkas = Vec<(Source, Rat)>;

struct Var {
    lo: Option<Bound>,
    hi: Option<Bound>,
    beta: Rat,
    row: u32,
    suspect: bool,
    column: Vec<u32>,
}
struct Row {
    basic: u32,
    cs: Vec<(u32, Rat)>,
}

#[derive(Default)]
pub struct Simplex {
    vars: Vec<Var>,
    rows: Vec<Row>,
    undo: Vec<(u32, bool, Option<Bound>)>,
    suspects: BinaryHeap<Reverse<u32>>,
    pub work: u64,
}

pub enum Failure {
    Conflict(Farkas),
    TooBig,
}
impl From<TooBig> for Failure {
    fn from(_: TooBig) -> Failure {
        Failure::TooBig
    }
}

fn axpy(a: &[(u32, Rat)], c: Rat, b: &[(u32, Rat)]) -> R<Vec<(u32, Rat)>> {
    let mut r = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        let x = a.get(i).map_or(NONE, |t| t.0);
        let y = b.get(j).map_or(NONE, |t| t.0);
        if x < y {
            r.push(a[i]);
            i += 1;
        } else if y < x {
            r.push((y, b[j].1.mul(c)?));
            j += 1;
        } else {
            let v = a[i].1.add(b[j].1.mul(c)?)?;
            if !v.is_zero() {
                r.push((x, v));
            }
            i += 1;
            j += 1;
        }
    }
    Ok(r)
}

fn fixed(v: i128) -> Option<Bound> {
    (-HUGE < v && v < HUGE).then_some(Bound { v, why: Why::Static })
}

impl Simplex {
    pub fn clear(&mut self) {
        self.vars.clear();
        self.rows.clear();
        self.undo.clear();
        self.suspects.clear();
        self.work = 0;
        forget_large();
    }
    pub fn new_var(&mut self, lo: i128, hi: i128) -> u32 {
        let start = if lo > 0 && lo < HUGE {
            lo
        } else if hi < 0 && hi > -HUGE {
            hi
        } else {
            0
        };
        self.vars.push(Var { lo: fixed(lo), hi: fixed(hi), beta: Rat::int(start), row: NONE, suspect: false, column: vec![] });
        self.vars.len() as u32 - 1
    }
    pub fn new_row(&mut self, form: &[(u32, i128)]) -> R<u32> {
        let mut cs: Vec<(u32, Rat)> = vec![];
        for &(v, c) in form {
            let r = self.vars[v as usize].row;
            cs = if r == NONE { axpy(&cs, Rat::int(c), &[(v, Rat::ONE)])? } else { axpy(&cs, Rat::int(c), &self.rows[r as usize].cs)? };
        }
        let mut beta = Rat::ZERO;
        for &(v, c) in &cs {
            beta = beta.add(c.mul(self.vars[v as usize].beta)?)?;
        }
        let id = self.vars.len() as u32;
        let row = self.rows.len() as u32;
        for &(v, _) in &cs {
            self.vars[v as usize].column.push(row);
        }
        self.vars.push(Var { lo: None, hi: None, beta, row, suspect: false, column: vec![] });
        self.rows.push(Row { basic: id, cs });
        Ok(id)
    }
    pub fn confine(&mut self, v: u32, lo: i128, hi: i128) {
        let x = &mut self.vars[v as usize];
        (x.lo, x.hi) = (fixed(lo), fixed(hi));
        self.suspect(v);
    }
    pub fn value(&self, v: u32) -> Rat {
        self.vars[v as usize].beta
    }
    pub fn bounds(&self, v: u32) -> (Option<Bound>, Option<Bound>) {
        (self.vars[v as usize].lo, self.vars[v as usize].hi)
    }
    pub fn whole_part(&self, v: u32) -> Option<Vec<(u32, i128)>> {
        let row = self.vars[v as usize].row;
        let part: Vec<(u32, i128)> = self.rows.get(row as usize)?.cs.iter().filter(|c| c.1.is_int()).map(|c| Some((c.0, c.1.floor()?))).collect::<Option<_>>()?;
        (1..=MOST_APART).contains(&part.len()).then_some(part)
    }
    pub fn mark(&self) -> usize {
        self.undo.len()
    }
    pub fn backtrack(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let (v, upper, old) = self.undo.pop().unwrap();
            let x = &mut self.vars[v as usize];
            *(if upper { &mut x.hi } else { &mut x.lo }) = old;
        }
    }
    fn item(&self, v: u32, upper: bool, scale: Rat) -> R<(Source, Rat)> {
        let x = &self.vars[v as usize];
        let b = if upper { x.hi } else { x.lo }.unwrap();
        Ok(match b.why {
            Why::Static => (if upper { Source::High(v) } else { Source::Low(v) }, scale),
            Why::Lit(l, s) => (Source::Lit(l), scale.mul(s)?),
        })
    }
    pub fn assert(&mut self, v: u32, upper: bool, b: Bound) -> Result<bool, Failure> {
        let x = &self.vars[v as usize];
        let (cur, other) = if upper { (x.hi, x.lo) } else { (x.lo, x.hi) };
        if cur.is_some_and(|c| if upper { c.v <= b.v } else { c.v >= b.v }) {
            return Ok(false);
        }
        if b.v == i128::MIN {
            return Err(Failure::TooBig);
        }
        self.undo.push((v, upper, cur));
        let x = &mut self.vars[v as usize];
        *(if upper { &mut x.hi } else { &mut x.lo }) = Some(b);
        if other.is_some_and(|o| if upper { o.v > b.v } else { o.v < b.v }) {
            let c = vec![self.item(v, true, Rat::ONE)?, self.item(v, false, Rat::ONE)?];
            return Err(Failure::Conflict(c));
        }
        let x = &self.vars[v as usize];
        let t = Rat::int(b.v);
        if if upper { t.less(x.beta) } else { x.beta.less(t) } {
            if x.row == NONE {
                self.shift(v, t)?;
            } else {
                self.suspect(v);
            }
        }
        Ok(true)
    }
    fn suspect(&mut self, v: u32) {
        let x = &mut self.vars[v as usize];
        if !x.suspect {
            x.suspect = true;
            self.suspects.push(Reverse(v));
        }
    }
    fn shift(&mut self, v: u32, to: Rat) -> R<()> {
        let d = to.sub(self.vars[v as usize].beta)?;
        self.vars[v as usize].beta = to;
        let column = std::mem::take(&mut self.vars[v as usize].column);
        self.work += column.len() as u64;
        for &o in &column {
            let r = &self.rows[o as usize];
            let c = r.cs[r.cs.binary_search_by_key(&v, |c| c.0).unwrap()].1;
            let basic = r.basic;
            let b = &mut self.vars[basic as usize].beta;
            *b = b.add(c.mul(d)?)?;
            self.suspect(basic);
        }
        self.vars[v as usize].column = column;
        Ok(())
    }
    fn pivot(&mut self, r: u32, v: u32) -> R<()> {
        let basic = self.rows[r as usize].basic;
        let mut cs = std::mem::take(&mut self.rows[r as usize].cs);
        let i = cs.binary_search_by_key(&v, |c| c.0).unwrap();
        let a = cs.remove(i).1;
        let inv = Rat::ONE.div(a)?;
        for c in &mut cs {
            c.1 = c.1.mul(inv)?.neg();
        }
        let at = cs.partition_point(|c| c.0 < basic);
        cs.insert(at, (basic, inv));
        let column = std::mem::take(&mut self.vars[v as usize].column);
        self.vars[basic as usize].column.push(r);
        for o in column {
            if o == r {
                continue;
            }
            let mut old = std::mem::take(&mut self.rows[o as usize].cs);
            let i = old.binary_search_by_key(&v, |c| c.0).unwrap();
            let c = old.remove(i).1;
            let new = axpy(&old, c, &cs)?;
            self.work += new.len() as u64;
            self.relist(o, &old, &new);
            self.rows[o as usize].cs = new;
        }
        self.rows[r as usize] = Row { basic: v, cs };
        self.vars[v as usize].row = r;
        self.vars[basic as usize].row = NONE;
        Ok(())
    }
    fn relist(&mut self, row: u32, old: &[(u32, Rat)], new: &[(u32, Rat)]) {
        let (mut i, mut j) = (0, 0);
        while i < old.len() || j < new.len() {
            let x = old.get(i).map_or(NONE, |t| t.0);
            let y = new.get(j).map_or(NONE, |t| t.0);
            if x < y {
                let column = &mut self.vars[x as usize].column;
                let at = column.iter().position(|&o| o == row).unwrap();
                column.swap_remove(at);
            } else if y < x {
                self.vars[y as usize].column.push(row);
            }
            i += (x <= y) as usize;
            j += (y <= x) as usize;
        }
    }
    pub fn check(&mut self, limit: u64) -> Result<bool, Failure> {
        loop {
            self.work += work_of_large();
            if self.work > limit {
                return Ok(false);
            }
            let Some(&Reverse(b)) = self.suspects.peek() else { return Ok(true) };
            let x = &self.vars[b as usize];
            let low = x.lo.filter(|l| x.beta.less(Rat::int(l.v)));
            let high = x.hi.filter(|h| Rat::int(h.v).less(x.beta));
            let (r, below, target) = match (x.row, low, high) {
                (NONE, ..) | (_, None, None) => {
                    self.suspects.pop();
                    self.vars[b as usize].suspect = false;
                    continue;
                }
                (r, Some(l), _) => (r, true, l.v),
                (r, None, Some(h)) => (r, false, h.v),
            };
            let mut enter = None;
            for &(v, c) in &self.rows[r as usize].cs {
                let x = &self.vars[v as usize];
                let up = (c.n > 0) == below;
                let room = match if up { x.hi } else { x.lo } {
                    None => true,
                    Some(l) => {
                        if up {
                            x.beta.less(Rat::int(l.v))
                        } else {
                            Rat::int(l.v).less(x.beta)
                        }
                    }
                };
                if room {
                    enter = Some((v, c));
                    break;
                }
            }
            let Some((v, c)) = enter else {
                let mut out = vec![self.item(b, !below, Rat::ONE)?];
                for &(v, c) in &self.rows[r as usize].cs {
                    let up = (c.n > 0) == below;
                    out.push(self.item(v, up, if c.n < 0 { c.neg() } else { c })?);
                }
                return Err(Failure::Conflict(out));
            };
            let theta = Rat::int(target).sub(self.vars[b as usize].beta)?.div(c)?;
            let to = self.vars[v as usize].beta.add(theta)?;
            self.shift(v, to)?;
            self.vars[b as usize].beta = Rat::int(target);
            self.pivot(r, v)?;
            self.suspect(v);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{INF, NEG_INF};
    fn lit(l: u32) -> Why {
        Why::Lit(l, Rat::ONE)
    }
    #[test]
    fn infeasible_triangle() {
        let mut s = Simplex::default();
        let v: Vec<u32> = (0..3).map(|_| s.new_var(NEG_INF, INF)).collect();
        for i in 0..3 {
            let r = s.new_row(&[(v[i], 1), (v[(i + 1) % 3], -1)]).unwrap();
            assert!(matches!(s.assert(r, true, Bound { v: -1, why: lit(i as u32) }), Ok(true)));
        }
        match s.check(1000) {
            Err(Failure::Conflict(c)) => assert_eq!(c.len(), 3),
            _ => panic!(),
        }
    }
    #[test]
    fn feasible_after_backtrack() {
        let mut s = Simplex::default();
        let (x, y) = (s.new_var(0, 10), s.new_var(0, 10));
        let r = s.new_row(&[(x, 1), (y, 1)]).unwrap();
        assert!(s.assert(r, false, Bound { v: 15, why: lit(0) }).is_ok());
        assert!(matches!(s.check(100), Ok(true)));
        let m = s.mark();
        assert!(s.assert(x, true, Bound { v: 3, why: lit(1) }).is_ok());
        assert!(matches!(s.check(100), Err(Failure::Conflict(_))));
        s.backtrack(m);
        assert!(matches!(s.check(100), Ok(true)));
        assert!(!s.value(x).add(s.value(y)).unwrap().less(Rat::int(15)));
    }
}
