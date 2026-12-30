use crate::emit::{Emit, Emitter};
use crate::emitted::Seen;
use crate::mir::*;
use crate::resolve::{Loc, Step};
use dream_follow::{Act, CARRY, Cell, Do, FLAGS, Goes, LANES_OF, Spot};
use std::collections::BTreeMap;

const WORD: i64 = 8;
const WHOLE: u8 = 8;
const MOST: u8 = 8;
const HELD_BY_A_LANE_REGISTER: u8 = 2;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Place {
    Reg(u8, u8),
    Cell(i64),
}
#[derive(Clone, PartialEq, Eq, Debug)]
enum Holds {
    First(Vec<Place>),
    Number(i64),
    Stack(i64),
    New,
}
use Holds::{First, New, Number, Stack};
type Word = (Holds, u8);

#[derive(Clone)]
struct World {
    vectors: u8,
    as_planned: bool,
    at: BTreeMap<Place, Word>,
    lanes: Option<(u8, u16)>,
}

fn place_in(r: u8, k: u8) -> Place {
    if r >= 64 && r < FLAGS { Place::Reg(r + k / HELD_BY_A_LANE_REGISTER, k % HELD_BY_A_LANE_REGISTER) } else { Place::Reg(r, k) }
}
fn words(bytes: u8) -> impl Iterator<Item = (u8, u8)> {
    (0..bytes.div_ceil(WHOLE)).map(move |k| (k, (bytes - WHOLE * k).min(WHOLE)))
}
fn either(a: &Word, b: &Word) -> Word {
    match (&a.0, &b.0) {
        (First(x), First(y)) => {
            let one = |x: &[Place], y: &[Place]| x.iter().copied().filter(|p| !y.contains(p)).collect::<Vec<_>>();
            let mut all = [one(x, y), one(y, x)].concat();
            all.sort_unstable();
            (First(all), a.1.min(b.1))
        }
        _ => (New, WHOLE),
    }
}

impl World {
    fn get(&self, p: Place) -> Word {
        self.at.get(&p).cloned().unwrap_or_else(|| (First(vec![p]), WHOLE))
    }
    fn first(&self, r: u8) -> Holds {
        self.get(place_in(r, 0)).0
    }
    fn set(&mut self, r: u8, h: Holds) {
        self.at.insert(place_in(r, 0), (h, WHOLE));
        for k in 1..if r < self.vectors || r >= FLAGS { 1 } else if r >= 64 { HELD_BY_A_LANE_REGISTER } else { MOST } {
            self.at.insert(place_in(r, k), (New, WHOLE));
        }
    }
    fn cell(&self, c: Cell) -> Option<i64> {
        match self.first(c.base) {
            Stack(o) => Some(o + c.disp),
            _ => None,
        }
    }
    fn read(&self, from: Spot, k: u8, bytes: u8) -> Word {
        let (h, valid) = match from {
            Spot::Reg(r) => self.get(place_in(r, k)),
            Spot::Cell(c) => match self.cell(c) {
                Some(o) if self.as_planned || !self.is_overwritten(o + WORD * k as i64) => self.get(Place::Cell(o + WORD * k as i64)),
                _ => (New, WHOLE),
            },
        };
        (h, valid.min(bytes))
    }
    fn is_overwritten(&self, o: i64) -> bool {
        self.at.range(Place::Cell(o - WORD + 1)..Place::Cell(o + WORD)).any(|c| *c.0 != Place::Cell(o))
    }
    fn bytes(&self, bytes: u8) -> Result<u8, String> {
        match bytes {
            0..LANES_OF => Ok(bytes),
            _ => self.lanes.and_then(|n| n.0.checked_mul(1 << (bytes - LANES_OF))).ok_or("nobody has said how many lanes".into()),
        }
    }
    fn write(&mut self, to: Spot, k: u8, w: Word) -> Result<(), String> {
        let p = match to {
            Spot::Reg(r) => place_in(r, k),
            Spot::Cell(c) => match self.cell(c) {
                Some(o) if w.0 == New && o % WORD == WORD / 2 => Place::Cell(o - WORD / 2),
                Some(o) => Place::Cell(o + WORD * k as i64),
                o => return Err(format!("writes to a strange place: {o:?}")),
            },
        };
        self.at.insert(p, w);
        Ok(())
    }
    fn act(&mut self, act: &Act) -> Result<(), String> {
        if !matches!(act.goes, Goes::On | Goes::Resume(_)) && !matches!(act.goes, Goes::To(to) if to > act.end()) {
            return Err("goes elsewhere".into());
        }
        let read: Vec<u8> = act.does.iter().filter_map(|d| if let Do::Read(r) = d { Some(*r) } else { None }).collect();
        for d in &act.does {
            match *d {
                Do::Read(_) | Do::Merge(_) | Do::Look { .. } | Do::ByLanes | Do::Shorten(_) => {}
                Do::Set(r) => {
                    let mixed: Option<Vec<Word>> = match read[..] {
                        [a, b] if a != b && (r == a || r == b) && r >= self.vectors && r < FLAGS => Some((0..MOST).map(|k| either(&self.get(place_in(a, k)), &self.get(place_in(b, k)))).collect()),
                        _ => None,
                    };
                    self.set(r, New);
                    for (k, w) in mixed.into_iter().flatten().enumerate() {
                        self.at.insert(place_in(r, k as u8), w);
                    }
                }
                Do::Part(r) => self.set(r, New),
                Do::Know(r, n) => {
                    self.set(r, Number(n));
                    if n == 0 {
                        for k in 1..if r < self.vectors { 1 } else { MOST } {
                            self.at.insert(place_in(r, k), (Number(0), WHOLE));
                        }
                    }
                }
                Do::Sum { to, a, b, minus } => {
                    let by = |n: i64| if minus { n.wrapping_neg() } else { n };
                    let h = match (self.first(a), self.first(b)) {
                        (Stack(o), Number(n)) => Stack(o + by(n)),
                        (Number(n), Stack(o)) if !minus => Stack(o + n),
                        _ => New,
                    };
                    self.set(to, h);
                }
                Do::Calc { to, from, how } => {
                    let h = if let Number(n) = self.first(from) { Number(how.of(n)) } else { New };
                    self.set(to, h);
                }
                Do::Add { to, from, by } => {
                    let h = match self.first(from) {
                        Stack(o) => Stack(o + by),
                        Number(n) => Number(n.wrapping_add(by)),
                        _ => New,
                    };
                    self.set(to, h);
                }
                Do::Round { to, .. } | Do::Align { to, .. } | Do::Down { to, .. } | Do::Place { to, .. } => self.set(to, New),
                Do::Group { to, .. } => {
                    let (_, kind) = self.lanes.ok_or("nobody has said how many lanes")?;
                    let count = if kind & 4 == 0 { 1 << (kind & 3) } else { 1 };
                    (0..count).for_each(|k| self.set(to + k, New));
                }
                Do::Lanes { count, from, kind } => {
                    self.lanes = match from.map(|r| self.first(r)) {
                        None => Some((count, kind)),
                        Some(Number(n)) => u8::try_from(n).ok().map(|n| (n, kind)),
                        Some(_) => None,
                    }
                }
                Do::Move { to, from, bytes } | Do::Short { to, from, bytes, .. } => {
                    let bytes = self.bytes(bytes)?;
                    let all: Vec<(u8, Word)> = words(bytes).map(|(k, n)| (k, self.read(from, k, n))).collect();
                    if let Spot::Reg(r) = to {
                        self.set(r, New);
                    }
                    all.into_iter().try_for_each(|(k, w)| self.write(to, k, w))?;
                }
                Do::Exchange(a, b) => {
                    let (x, y) = (self.get(place_in(a, 0)), self.get(place_in(b, 0)));
                    self.at.insert(place_in(a, 0), y);
                    self.at.insert(place_in(b, 0), x);
                }
                Do::Fill { at, bytes } => words(self.bytes(bytes)?).try_for_each(|(k, _)| self.write(Spot::Cell(at), k, (New, WHOLE)))?,
                Do::Clear { at, bytes } => words(self.bytes(bytes)?).try_for_each(|(k, n)| self.write(Spot::Cell(at), k, (Number(0), n)))?,
                Do::FillLanes { .. } => return Err("writes some lanes".into()),
            }
        }
        Ok(())
    }
}

pub fn check<'a, M: Machine>(e: &mut Emitter<'a, M>, steps: &[Step], flags_stay: bool)
where
    Emitter<'a, M>: Emit<M>,
{
    let mut seen = e.seen.take().unwrap();
    let agreed = agrees(e, &mut seen, steps, flags_stay);
    #[cfg(test)]
    if agreed.is_ok() {
        crate::tests::wrong_moves_are_found(steps, |steps| agrees(e, &mut seen, steps, flags_stay).is_err());
    }
    e.seen = Some(seen);
    if let Err((why, bytes)) = agreed {
        let bytes: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
        panic!("what is written for moves does not move so: {why}\n{bytes}\n{steps:?}");
    }
}

fn agrees<'a, M: Machine>(e: &Emitter<'a, M>, seen: &mut Seen, steps: &[Step], flags_stay: bool) -> Result<(), (String, Vec<u8>)>
where
    Emitter<'a, M>: Emit<M>,
{
    let (before, code) = seen.around(e.asm);
    let of = |why: String| (why, code.bytes.clone());
    let mut wanted = World { as_planned: true, vectors: M::VECS.0.trailing_zeros() as u8, at: BTreeMap::new(), lanes: seen.lanes };
    wanted.at.insert(Place::Reg(M::STACK.0, 0), (Stack(0), WHOLE));
    let mut is = World { as_planned: false, ..wanted.clone() };
    for (world, code) in [(&mut wanted, &before), (&mut is, &code)] {
        for act in dream_follow::acts(M::ARCH, code).map_err(of)? {
            world.act(&act).map_err(|why| of(format!("{:#x} {why}", act.at)))?;
        }
    }
    let mut needed: BTreeMap<Place, (u8, Option<u32>)> = BTreeMap::new();
    for s in steps {
        let place = |l: Loc, k: u8| match l {
            Loc::Reg(r) => Some(place_in(r.0, k)),
            Loc::Spill(_) | Loc::In(_) => Some(Place::Cell(e.stack_offset(l) + WORD * k as i64)),
            _ => None,
        };
        let bytes = if s.class == Class::Gpr { WHOLE } else { s.bytes.min(M::held(e.f.way)) };
        let moved = |from: Loc, to: Loc| -> Vec<(Place, Word, (u8, Option<u32>))> {
            let known = if let Loc::Remat(k) = from { Some(k) } else { None };
            words(bytes).map(|(k, n)| (place(to, k).unwrap(), place(from, k).map_or((New, WHOLE), |p| wanted.get(p)), (n, known.map(|r| r << 3 | k as u32)))).collect()
        };
        let mut all = moved(s.src, s.dst);
        if s.swap {
            all.extend(moved(s.dst, s.src));
        }
        for (p, w, n) in all {
            wanted.at.insert(p, w);
            if let Place::Reg(r, 0) = p {
                for k in 1..MOST {
                    wanted.at.insert(Place::Reg(r, k), (New, WHOLE));
                    needed.remove(&Place::Reg(r, k));
                }
            }
            needed.insert(p, n);
        }
    }
    let temps = M::TEMPS.union(M::withheld(e.f.way)).union(e.also_changed).0 | if flags_stay { 0 } else { 1 << FLAGS | 1 << CARRY };
    for (p, (n, known)) in &needed {
        let ((w, _), (i, valid)) = (wanted.get(*p), is.get(*p));
        let name = |p: Place| match p {
            Place::Reg(r, _) => M::name(Reg(r)),
            Place::Cell(o) => format!("[{} + {o}]", M::name(M::STACK)),
        };
        let fits = match (&w, &i) {
            (New, First(x)) => x.is_empty(),
            (New, i) => known.is_none_or(|known| match (e.f.remats[known as usize >> 3], i) {
                (Remat::Int(c), Number(is)) if known & 7 == 0 => c == *is,
                (Remat::Slot(s, o), i) => *i == Stack(e.frame.slots[s as usize].unwrap() as i64 + o as i64),
                (_, i) => !matches!(i, Stack(_)),
            }),
            (w, i) => w == i,
        };
        if !fits || valid < *n {
            return Err(of(format!("{} holds {i:?} ({valid} bytes), but it must be {w:?} ({n} bytes)", name(*p))));
        }
    }
    for (p, w) in &is.at {
        let allowed = match *p {
            _ if needed.contains_key(p) || wanted.get(*p) == *w => true,
            Place::Reg(r, k) => temps >> r & 1 != 0 || k > 0 && needed.keys().any(|p| matches!(p, Place::Reg(n, _) if *n == r)),
            Place::Cell(o) => o < 0,
        };
        if !allowed {
            return Err(of(format!("changes {p:?}, which is no goal of a move")));
        }
    }
    Ok(())
}
