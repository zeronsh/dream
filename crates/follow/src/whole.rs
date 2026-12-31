use crate::act::{Act, CARRY, Callee, Cell, Do, FLAGS, Goes, LANES_OF, Spot};
use crate::places::{At, Packed, Places};
use crate::bits::{After, Bits, EQUAL_ONLY, FLAGS_AT, How, In, Of, UNKNOWN, Wide, compared, decided, made, mask};
use crate::shares::{Share, Shares};
use dream_base::{BitSet, FxHashMap, FxHashSet, par::par_map};
use dream_ir::{BinOp, Conv, Function, Inst, Module, Param, Sig, Term, Type, Value};
use dream_ir::{Callee as Called, FuncId};
use dream_obj::{Code, Os, Reloc, RelocKind, RelocTarget};
use dream_x64::abi::Place;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::ops::{Index, IndexMut};
use std::rc::Rc;

pub struct Relocs {
    code: FxHashMap<u32, Reloc>,
    data: FxHashMap<u32, Reloc>,
    starts: FxHashSet<u32>,
}
impl Relocs {
    fn of(code: &Code) -> Relocs {
        let mut data = FxHashMap::default();
        for r in &code.rodata_relocs {
            data.entry(r.offset).or_insert(*r);
        }
        let start = |r: &Reloc| if let RelocTarget::Rodata(o) = r.target { Some((o as i64 + r.addend.max(0)) as u32) } else { None };
        Relocs { code: code.relocs.iter().map(|r| (r.offset, *r)).collect(), data, starts: code.relocs.iter().filter_map(start).collect() }
    }
    pub fn get(&self, at: &u32) -> Option<&Reloc> {
        self.code.get(at)
    }
    pub fn constant<'a>(&self, code: &'a Code, at: i64, bytes: usize) -> Option<&'a [u8]> {
        let at = usize::try_from(at).ok()?;
        let found = code.rodata.get(at..at + bytes)?;
        (at.saturating_sub(7)..at + bytes).all(|k| !self.data.contains_key(&(k as u32))).then_some(found)
    }
}

pub trait Arch {
    const COUNT: usize;
    const STACK: u8;
    const LINK: Option<u8>;
    const KEPT_OF_A_VECTOR: u8;
    const WHOLE_VECTOR: u8;
    const FAILED: u8;
    const GIVEN: u128;
    const KEPT_BY_A_SWITCH: u128;
    const RESUMES_ABOVE: i64;
    const CHAIN_STACK: u32;
    fn is_vector(r: u8) -> bool;
    fn name(r: u8) -> String;
    fn table_at(_: &Code, _: u32) -> Vec<u32> {
        vec![]
    }
    fn act(code: &Code, relocs: &Relocs, at: u32) -> Result<Act, String>;
    fn args(conv: Conv, params: &[Param], given: &[u8]) -> (Vec<Place>, u32);
    fn results(conv: Conv, tys: &[Type]) -> Vec<u8>;
    const LOADS_WORDS_SIGNED: bool = false;
    fn results_of(conv: Conv, tys: &[Type]) -> Vec<(u8, Type)> {
        let all = Self::results(conv, tys);
        let is_whole = all.len() == tys.len();
        all.into_iter().zip(tys).map(|(r, ty)| (r, if is_whole { *ty } else { Type::F64 })).collect()
    }
    fn given_bits(ty: Type) -> Bits {
        if ty == Type::B1 { Bits::of(0).over(Bits::low(8), !1) } else { Bits::low(ty.scalar_bits()) }
    }
    fn wanted_bits(ty: Type) -> (u64, u32) {
        (mask(ty.scalar_bits().max(8)), 63)
    }
    fn told(bits: u64) -> u128;
    fn lost(conv: Conv) -> u128;
    fn halves_kept(conv: Conv) -> u128;
    fn lost_in_system(os: Os) -> u128;
}

pub fn acts<A: Arch>(code: &Code) -> Result<Vec<Act>, String> {
    let relocs = Relocs::of(code);
    let mut out: Vec<Act> = vec![];
    let mut at = 0;
    while (at as usize) < code.bytes.len() {
        out.push(A::act(code, &relocs, at).map_err(|e| format!("{at:#x}: {e}"))?);
        let last = &out[out.len() - 1];
        let meant = |a: &Act| match a.goes {
            Goes::To(to) | Goes::Either { to, .. } => to,
            _ => 0,
        };
        let (end, to) = (last.end(), if matches!(last.goes, Goes::To(_)) { meant(last) } else { 0 });
        if matches!(last.goes, Goes::Through(_) | Goes::Table(_)) {
            break;
        }
        at = if to > end && !out.iter().any(|a| (end..to).contains(&meant(a))) { to } else { end };
    }
    Ok(out)
}

pub fn table(relocs: &Relocs, start: u32) -> Vec<u32> {
    let mut out = vec![];
    let mut at = start;
    while let Some(r) = relocs.data.get(&at) {
        let RelocTarget::Code(to) = r.target else { break };
        if at != start && relocs.starts.contains(&at) {
            break;
        }
        match r.kind {
            RelocKind::Abs64 => {
                out.push((to as i64 + r.addend) as u32);
                at += 8;
            }
            RelocKind::Pc32 if r.addend == (at - start) as i64 => {
                out.push(to);
                at += 4;
            }
            _ => break,
        }
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Holds {
    Something,
    Nothing(u32),
    Caller(u8),
    HalfOfCaller(u8),
    RestOfCaller(u8),
    PerhapsCaller(u8),
    Frame(u32, i64),
    AtMost(u32, i64),
    Number(i64),
    Of(u32, bool),
    Tells(u32),
    Table(u32),
    InTable(u32),
    Back(u32),
}
use Holds::*;

impl Holds {
    fn of_caller(self) -> Option<u8> {
        if let Caller(r) | HalfOfCaller(r) | RestOfCaller(r) = self { Some(r) } else { None }
    }
}
impl Packed for Holds {
    type As = u128;
    fn pack(self) -> u128 {
        let (kind, a, b) = match self {
            Something => (0, 0, 0),
            Nothing(at) => (1, at, 0),
            Caller(r) => (2, r as u32, 0),
            HalfOfCaller(r) => (3, r as u32, 0),
            RestOfCaller(r) => (4, r as u32, 0),
            Frame(b, off) => (5, b, off),
            Number(n) => (6, 0, n),
            Of(at, err) => (7, at, err as i64),
            Tells(at) => (8, at, 0),
            Table(at) => (9, at, 0),
            InTable(at) => (10, at, 0),
            Back(at) => (11, at, 0),
            AtMost(b, off) => (12, b, off),
            PerhapsCaller(r) => (13, r as u32, 0),
        };
        (kind as u128) << 96 | (a as u128) << 64 | b as u64 as u128
    }
    fn unpack(x: u128) -> Holds {
        let (a, b) = ((x >> 64) as u32, x as u64 as i64);
        match (x >> 96) as u32 {
            0 => Something,
            1 => Nothing(a),
            2 => Caller(a as u8),
            3 => HalfOfCaller(a as u8),
            4 => RestOfCaller(a as u8),
            5 => Frame(a, b),
            6 => Number(b),
            7 => Of(a, b != 0),
            8 => Tells(a),
            9 => Table(a),
            10 => InTable(a),
            11 => Back(a),
            13 => PerhapsCaller(a as u8),
            _ => AtMost(a, b),
        }
    }
}
impl Packed for Bits {
    type As = [u64; 4];
    fn pack(self) -> [u64; 4] {
        [self.said, self.zero, self.one, self.same as u64]
    }
    fn unpack([said, zero, one, same]: [u64; 4]) -> Bits {
        Bits { said, zero, one, same: same as u8 }
    }
}

const PER_TASK: usize = 16;
const INWARDS: usize = 3;
const NOBODY: u32 = u32::MAX;
const CALLERS: u32 = 0;
const RETURN: u8 = 125;
const GRANULE: i64 = 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Lanes {
    Unsaid(u32),
    Varies,
    Are { count: u8, kind: u16 },
}
impl Lanes {
    fn registers_log2(self) -> i32 {
        let Lanes::Are { kind, .. } = self else { return 0 };
        ((kind & 7) as i32 ^ 4) - 4
    }
    fn bytes(self, bytes: u8) -> Option<u8> {
        match self {
            _ if bytes < LANES_OF => Some(bytes),
            Lanes::Are { count, .. } if count != 0 => count.checked_mul(1 << (bytes - LANES_OF)),
            _ => None,
        }
    }
}

struct Registers<T> {
    held: Vec<T>,
    touched: u128,
    written: u128,
}
impl<T: Copy + PartialEq> Registers<T> {
    fn new(held: Vec<T>) -> Registers<T> {
        Registers { held, touched: 0, written: 0 }
    }
    fn all(&mut self) -> impl Iterator<Item = &mut T> {
        (self.touched, self.written) = (!0, !0);
        self.held.iter_mut()
    }
    fn touched(&self) -> impl Iterator<Item = usize> + use<T> {
        let all = self.held.len();
        regs(self.touched).map(|r| r as usize).take_while(move |r| *r < all)
    }
    fn meet(&mut self, o: &Registers<T>, both: impl Fn(T, T) -> T) -> bool {
        self.touched |= o.touched;
        let mut changed = false;
        for r in self.touched() {
            let (a, b) = (self.held[r], o.held[r]);
            if a != b {
                self.held[r] = both(a, b);
                changed |= self.held[r] != a;
            }
        }
        changed
    }
}
impl<T: Clone> Clone for Registers<T> {
    fn clone(&self) -> Registers<T> {
        Registers { held: self.held.clone(), touched: self.touched, written: self.written }
    }
    fn clone_from(&mut self, o: &Registers<T>) {
        self.held.clone_from(&o.held);
        (self.touched, self.written) = (o.touched, o.written);
    }
}
impl<T> Index<usize> for Registers<T> {
    type Output = T;
    fn index(&self, r: usize) -> &T {
        &self.held[r]
    }
}
impl<T> IndexMut<usize> for Registers<T> {
    fn index_mut(&mut self, r: usize) -> &mut T {
        self.touched |= 1 << r;
        self.written |= 1 << r;
        &mut self.held[r]
    }
}

#[derive(Clone)]
struct Known(Registers<Bits>);

impl Known {
    fn at(&self, r: u8) -> usize {
        if r == FLAGS_AT { self.0.held.len() - 1 } else { r as usize }
    }
}
impl Index<u8> for Known {
    type Output = Bits;
    fn index(&self, r: u8) -> &Bits {
        &self.0[self.at(r)]
    }
}
impl IndexMut<u8> for Known {
    fn index_mut(&mut self, r: u8) -> &mut Bits {
        let k = self.at(r);
        &mut self.0[k]
    }
}

struct Acts {
    at: Vec<u32>,
    all: Vec<Act>,
}

impl Acts {
    fn insert(&mut self, act: Act) {
        self.at[act.at as usize] = self.all.len() as u32;
        self.all.push(act);
    }
    fn get(&self, at: u32) -> Option<&Act> {
        self.all.get(*self.at.get(at as usize)? as usize)
    }
}

struct State {
    regs: Registers<Holds>,
    flags: Holds,
    carry: Holds,
    cells: Places<Holds>,
    bits: Known,
    parts: Places<Bits>,
    lanes: Lanes,
    is_never: bool,
    asked: Option<Asked>,
    shares: Shares,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Asked {
    a: In,
    b: In,
    bits: u32,
}
impl Asked {
    fn of(a: In, b: In, bits: u32) -> Option<Asked> {
        (a.is_plain() && b.is_plain()).then_some(Asked { a, b, bits })
    }
    fn regs(&self) -> u128 {
        [self.a, self.b].iter().fold(0, |all, x| if let Of::Reg(r) = x.of { all | 1 << r } else { all })
    }
    fn takes_the_least(&self, how: How, or: In, then: In, bits: u32) -> bool {
        let (a, b) = match how {
            How::IfBelow => (then, or),
            How::IfAbove => (or, then),
            _ => return false,
        };
        *self == Asked { a, b, bits }
    }
}

impl Clone for State {
    fn clone(&self) -> State {
        State { regs: self.regs.clone(), cells: self.cells.clone(), bits: self.bits.clone(), parts: self.parts.clone(), shares: self.shares.clone(), ..*self }
    }
    fn clone_from(&mut self, o: &State) {
        self.regs.clone_from(&o.regs);
        self.cells.clone_from(&o.cells);
        self.bits.0.clone_from(&o.bits.0);
        self.parts.clone_from(&o.parts);
        self.shares.clone_from(&o.shares);
        (self.flags, self.carry, self.lanes, self.is_never, self.asked) = (o.flags, o.carry, o.lanes, o.is_never, o.asked);
    }
}

fn both(a: Holds, b: Holds) -> Holds {
    match (a, b) {
        _ if a == b => a,
        (Nothing(at), _) | (_, Nothing(at)) => Nothing(at),
        (Caller(r) | HalfOfCaller(r), Caller(s) | HalfOfCaller(s)) if r == s => HalfOfCaller(r),
        (PerhapsCaller(r), Caller(s)) | (Caller(s), PerhapsCaller(r)) if r == s => PerhapsCaller(r),
        _ => match [a, b].into_iter().filter_map(Holds::of_caller).min() {
            Some(r) => RestOfCaller(r),
            None => Something,
        },
    }
}

pub struct Whole<'a> {
    pub m: &'a Module,
    pub code: &'a [Option<Code>],
    pub os: Os,
    pub gives: bool,
    pub asked: Option<(FuncId, u32)>,
}

#[derive(Default, Debug, Clone)]
pub struct Told {
    pub followed: usize,
    pub places: usize,
    pub visits: usize,
    pub not: BTreeMap<String, Vec<FuncId>>,
    pub wrong: Vec<(FuncId, String)>,
}

enum Stop {
    Wrong(String),
    Unknown(String),
}
type Res<T> = Result<T, Stop>;
fn wrong<T>(s: String) -> Res<T> {
    Err(Stop::Wrong(s))
}
fn unknown<T>(s: &str) -> Res<T> {
    Err(Stop::Unknown(s.into()))
}

struct One<'a, A: Arch> {
    w: &'a Whole<'a>,
    id: FuncId,
    code: &'a Code,
    params: u128,
    unknown_callees: Vec<&'a Sig>,
    places: Slots,
    never: FxHashSet<(u32, bool)>,
    put_away: std::cell::Cell<Option<(Cell, Holds)>>,
    acts: Rc<Acts>,
    starts: BitSet,
    helps: bool,
    past: Past,
    rooms: RefCell<FxHashMap<u32, i64>>,
    turns: Rc<Turns>,
    visits: usize,
    arch: std::marker::PhantomData<A>,
}

#[derive(Clone)]
struct Slots {
    above: i64,
    known: Option<Rc<[(i64, i64)]>>,
}
impl Slots {
    fn holds(&self, off: i64) -> bool {
        self.known.as_ref().is_some_and(|p| p.iter().any(|(at, n)| (*at..at + n).contains(&off)))
    }
    fn is_open(&self, b: u32, off: i64) -> bool {
        b != CALLERS || off >= self.above || self.known.is_none() || self.holds(off)
    }
}

fn regs_of(places: &[Place]) -> u128 {
    places.iter().fold(0, |all, p| if let Place::Reg(r) = p { all | 1 << r.0 } else { all })
}
fn regs(mut all: u128) -> impl Iterator<Item = u8> {
    std::iter::from_fn(move || {
        let r = all.trailing_zeros() as u8;
        all &= all.wrapping_sub(1);
        (r < 128).then_some(r)
    })
}

pub const REACHED: &str = "is reached";

pub fn follow<A: Arch>(w: &Whole, id: FuncId, work: &mut (usize, usize)) -> Result<(), Result<String, String>> {
    let Some(code) = w.code.get(id.0 as usize).and_then(|c| c.as_ref()) else { return Ok(()) };
    let done = One::<A>::new(w, id, code).and_then(|mut o| {
        let done = match o.run() {
            Err(Stop::Wrong(why)) if why != REACHED => match past_its_slots(w.m, id, code) {
                Past::Nowhere => wrong(why),
                past => {
                    o.past = past;
                    o.never.clear();
                    o.run().and_then(|()| unknown("it may reach past its own memory"))
                }
            },
            r => r,
        };
        *work = (o.turns.places.len(), o.visits);
        done
    });
    done.map_err(|e| match e {
        Stop::Wrong(s) => Ok(s),
        Stop::Unknown(s) => Err(s),
    })
}

struct Turns {
    of: Vec<u32>,
    places: Vec<u32>,
    joins: BitSet,
}
impl Turns {
    fn new<A: Arch>(code: &Code, acts: &Acts, starts: &BitSet) -> Turns {
        let bytes = code.bytes.len();
        let (mut reached, mut joins) = (BitSet::new(bytes), BitSet::new(bytes));
        let mut left_to_go: Vec<u32> = vec![];
        let mut goes_on = |start: u32, all: &mut Vec<u32>| {
            let first = all.len();
            let mut at = start;
            while let Some(a) = acts.get(at) {
                for d in &a.does {
                    if let Do::Place { at, .. } = d {
                        all.extend(A::table_at(code, *at));
                    }
                }
                match &a.goes {
                    Goes::To(to) | Goes::Resume(to) => all.push(*to),
                    Goes::Either { to, .. } => all.extend([*to, a.end()]),
                    Goes::Table(to) => all.extend(to),
                    _ => {}
                }
                if matches!(a.goes, Goes::To(_) | Goes::Either { .. } | Goes::Table(_) | Goes::Through(_) | Goes::Leave(_) | Goes::Return | Goes::End) {
                    break;
                }
                at = a.end();
                if starts.contains(at as usize) {
                    all.push(at);
                    break;
                }
            }
            for to in &all[first..] {
                if !reached.insert(*to as usize) {
                    joins.insert(*to as usize);
                }
            }
            first
        };
        let mut done = BitSet::new(bytes);
        let mut last_first = vec![];
        for first in starts.iter() {
            if !done.insert(first) {
                continue;
            }
            let mut way = vec![(first as u32, goes_on(first as u32, &mut left_to_go))];
            while let Some((at, from)) = way.last() {
                if left_to_go.len() == *from {
                    last_first.push(*at);
                    way.pop();
                } else {
                    let to = left_to_go.pop().unwrap();
                    if starts.contains(to as usize) && done.insert(to as usize) {
                        way.push((to, goes_on(to, &mut left_to_go)));
                    }
                }
            }
        }
        last_first.reverse();
        let mut of = vec![0; bytes];
        last_first.iter().enumerate().for_each(|(turn, at)| of[*at as usize] = turn as u32);
        Turns { of, places: last_first, joins }
    }
}

struct Waiting {
    words: Vec<u64>,
    lowest: usize,
    highest: usize,
    count: usize,
}
impl Waiting {
    fn new(all: usize) -> Waiting {
        Waiting { words: vec![0; all.div_ceil(64)], lowest: usize::MAX, highest: 0, count: 0 }
    }
    fn insert(&mut self, turn: u32) {
        let (word, bit) = (turn as usize / 64, 1 << (turn % 64));
        self.count += (self.words[word] & bit == 0) as usize;
        self.words[word] |= bit;
        (self.lowest, self.highest) = (self.lowest.min(word), self.highest.max(word));
    }
    fn pop(&mut self, last: bool) -> Option<u32> {
        if self.count == 0 {
            (self.lowest, self.highest) = (usize::MAX, 0);
            return None;
        }
        let (word, bit) = if last {
            while self.words[self.highest] == 0 {
                self.highest -= 1;
            }
            (self.highest, 63 - self.words[self.highest].leading_zeros())
        } else {
            while self.words[self.lowest] == 0 {
                self.lowest += 1;
            }
            (self.lowest, self.words[self.lowest].trailing_zeros())
        };
        self.words[word] &= !(1 << bit);
        self.count -= 1;
        Some(word as u32 * 64 + bit)
    }
}
enum Past {
    Nowhere,
    Anywhere,
    At { read: Vec<(i64, i64)>, written: Vec<(i64, i64)> },
}
impl Past {
    fn may_be(&self, is_written: bool, b: u32, at: i64, bytes: i64) -> bool {
        match self {
            Past::Nowhere => false,
            Past::Anywhere => true,
            Past::At { read, written } => b != CALLERS || if is_written { written } else { read }.iter().any(|(from, to)| at < *to && *from < at + bytes),
        }
    }
    fn may_leave_the_frame(&self) -> bool {
        !matches!(self, Past::Nowhere)
    }
}

const REACH_OF_AN_UNKNOWN_LENGTH: i64 = 512;

fn past_its_slots(m: &Module, id: FuncId, code: &Code) -> Past {
    let Some(f) = m.bodies.raw.get(id.0 as usize).and_then(|b| b.as_ref()) else { return if code.slots.iter().any(|s| s.is_some()) { Past::Anywhere } else { Past::Nowhere } };
    if !code.knows_slots && !f.slots.raw.is_empty() {
        return Past::Anywhere;
    }
    let (mut read, mut written) = (vec![], vec![]);
    let touches = |all: &mut Vec<(i64, i64)>, p: Value, off: i64, bytes: i64| {
        if let Some((s, at)) = in_a_slot(f, p, off)
            && let Some(Some((first, size))) = code.slots.get(s as usize)
        {
            let (from, to, end) = (*first as i64 + at, (*first as i64 + at).saturating_add(bytes), *first as i64 + *size as i64);
            all.extend([(from, to.min(*first as i64)), (from.max(end), to)].into_iter().filter(|(from, to)| from < to));
        }
    };
    let length = |n: Value| f.as_iconst(n).map_or(REACH_OF_AN_UNKNOWN_LENGTH, |n| if n < 0 { i64::MAX } else { n });
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        match f.insts[*i].op {
            Inst::MemCopy(p, q, n, _) | Inst::MemMove(p, q, n, _) => {
                let n = length(n);
                touches(&mut written, p, 0, n);
                touches(&mut read, q, 0, n);
            }
            Inst::MemEq(p, q, n) | Inst::MemCmp(p, q, n) => {
                let n = length(n);
                touches(&mut read, p, 0, n);
                touches(&mut read, q, 0, n);
            }
            Inst::MemSet(p, _, n, _) => touches(&mut written, p, 0, length(n)),
            Inst::MaskLoad(ty, _, p, off, _) | Inst::Load(ty, p, off, _) => touches(&mut read, p, off as i64, ty.bytes() as i64),
            Inst::MaskStore(_, v, p, off, _) | Inst::Store(v, p, off, _) => touches(&mut written, p, off as i64, f.ty(v).bytes() as i64),
            Inst::AtomicLoad(ty, p, _) => touches(&mut read, p, 0, ty.bytes() as i64),
            Inst::AtomicStore(v, p, _) => touches(&mut written, p, 0, f.ty(v).bytes() as i64),
            Inst::AtomicRmw(_, p, v, _) | Inst::CmpXchg(p, _, v, _) => {
                touches(&mut read, p, 0, f.ty(v).bytes() as i64);
                touches(&mut written, p, 0, f.ty(v).bytes() as i64);
            }
            _ => {}
        }
    }
    if read.is_empty() && written.is_empty() { Past::Nowhere } else { Past::At { read, written } }
}
fn in_a_slot(f: &Function, mut p: Value, mut off: i64) -> Option<(u32, i64)> {
    loop {
        match *f.def_inst(p).as_ref()? {
            Inst::SlotAddr(s, by) => return Some((s.0, off + by as i64)),
            Inst::Addr { base, index, disp, .. } if index.is_none() => (p, off) = (base, off + disp as i64),
            Inst::Bin(BinOp::Add, a, b) => (p, off) = (a, off + f.as_iconst(b)?),
            _ => return None,
        }
    }
}

pub fn all<A: Arch>(w: &Whole) -> Told {
    let mut told = Told::default();
    let one = |i: usize| {
        let mut work = (0, 0);
        (follow::<A>(w, FuncId(i as u32), &mut work), work)
    };
    for (i, (r, work)) in par_map(w.m.decls.len(), PER_TASK, one).into_iter().enumerate() {
        let id = FuncId(i as u32);
        told.places += work.0;
        told.visits += work.1;
        match r {
            Ok(()) => told.followed += w.code.get(i).is_some_and(|c| c.is_some()) as usize,
            Err(Ok(e)) => told.wrong.push((id, e)),
            Err(Err(why)) => told.not.entry(why).or_default().push(id),
        }
    }
    told
}

impl<'a, A: Arch> One<'a, A> {
    fn new(w: &'a Whole<'a>, id: FuncId, code: &'a Code) -> Res<One<'a, A>> {
        let decl = &w.m.decls[id];
        if decl.sig.conv == Conv::Interrupt {
            return unknown("it answers interrupts");
        }
        let body = w.m.bodies.raw.get(id.0 as usize).and_then(|b| b.as_ref());
        let relocs = Relocs::of(code);
        let mut acts = Acts { at: vec![u32::MAX; code.bytes.len()], all: vec![] };
        let mut starts = BitSet::new(code.bytes.len());
        starts.insert(0);
        let mut work = vec![0u32];
        while let Some(mut at) = work.pop() {
            while acts.get(at).is_none() {
                if at as usize >= code.bytes.len() {
                    return wrong("runs past the end of its code".into());
                }
                let act = A::act(code, &relocs, at).map_err(|_| Stop::Unknown("instructions nobody here knows".into()))?;
                let next = act.end();
                match &act.goes {
                    Goes::To(to) | Goes::Either { to, .. } | Goes::Call(Callee::Here(to)) | Goes::Resume(to) => work.push(*to),
                    Goes::Table(all) => work.extend(all),
                    _ => {}
                }
                for d in &act.does {
                    if let Do::Place { at, .. } = d {
                        let places = A::table_at(code, *at);
                        places.iter().for_each(|to| _ = starts.insert(*to as usize));
                        work.extend(places);
                    }
                }
                let ends = matches!(act.goes, Goes::To(_) | Goes::Table(_) | Goes::Through(_) | Goes::Leave(_) | Goes::Return | Goes::End);
                acts.insert(act);
                if ends {
                    break;
                }
                at = next;
            }
        }
        for a in &acts.all {
            let mut starts_at = |to: u32| _ = starts.insert(to as usize);
            match &a.goes {
                Goes::To(to) | Goes::Resume(to) | Goes::Call(Callee::Here(to)) => starts_at(*to),
                Goes::Either { to, .. } => [*to, a.end()].into_iter().for_each(starts_at),
                Goes::Table(all) => all.iter().for_each(|to| starts_at(*to)),
                _ => {}
            }
        }
        let turns = Rc::new(Turns::new::<A>(code, &acts, &starts));
        let acts = Rc::new(acts);
        let mut unknown_callees = vec![];
        if let Some(f) = body {
            let calls = f.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| if let Inst::Call(c, _) = &f.insts[*i].op { Some(*c) } else { None });
            let ends = f.blocks.iter().filter_map(|b| match &b.term {
                Term::Invoke { callee, .. } => Some(*callee),
                Term::TailCall(c, _) => Some(*c),
                _ => None,
            });
            unknown_callees.extend(calls.chain(ends).filter_map(|c| if let Called::Indirect(_, s) = c { Some(&w.m.sigs[s]) } else { None }));
        }
        let (params, given) = A::args(decl.sig.conv, &decl.sig.params, if w.gives { &decl.given } else { &[] });
        let params = regs_of(&params);
        let room = if A::LINK.is_none() { 8 } else { 0 } + if decl.sig.conv == Conv::Chain { A::CHAIN_STACK } else { given } as i64;
        let places = Slots { above: if A::LINK.is_none() { 8 } else { 0 }, known: code.knows_slots.then(|| code.slots.iter().flatten().map(|(at, size)| (*at as i64, *size as i64)).collect()) };
        Ok(One { w, id, code, params, unknown_callees, places, never: FxHashSet::default(), put_away: Default::default(), starts, helps: false, past: Past::Nowhere, rooms: RefCell::new(FxHashMap::from_iter([(CALLERS, room)])), acts, turns, visits: 0, arch: std::marker::PhantomData })
    }

    fn begin(&self) -> State {
        let mut regs: Vec<Holds> = (0..A::COUNT as u8).map(Caller).collect();
        regs[A::STACK as usize] = Frame(CALLERS, 0);
        let mut cells = Places::new();
        match A::LINK {
            None => cells.insert((CALLERS, 0), Caller(RETURN)),
            Some(l) => regs[l as usize] = Caller(RETURN),
        }
        let mut bits = Known(Registers::new(vec![Bits::ALL; A::COUNT + 1]));
        let mut parts = Places::new();
        let decl = &self.w.m.decls[self.id];
        let (places, _) = A::args(decl.sig.conv, &decl.sig.params, if self.w.gives { &decl.given } else { &[] });
        let mut packed = vec![];
        for (p, param) in places.iter().zip(&decl.sig.params) {
            let given = if param.ty.is_gpr() { A::given_bits(param.ty) } else { Bits::ALL };
            match p {
                Place::Reg(r) => bits[r.0] = given,
                Place::Stack(o) => {
                    let at = *o as i64 + if A::LINK.is_none() { 8 } else { 0 };
                    if at % GRANULE != 0 {
                        packed.push((at, param.ty.bytes(), given));
                    } else if given != Bits::ALL {
                        parts.insert((CALLERS, at), given);
                    }
                }
            }
        }
        let mut s = State { regs: Registers::new(regs), flags: Nothing(NOBODY), carry: Nothing(NOBODY), cells, bits, parts, lanes: Lanes::Unsaid(NOBODY), is_never: false, asked: None, shares: Shares::default() };
        packed.into_iter().for_each(|(at, bytes, given)| s.store(CALLERS, at, bytes, given));
        s
    }

    fn run(&mut self) -> Res<()> {
        let s = self.begin();
        self.follow(0, s, None).map(|_| ())
    }
    fn follow(&mut self, first: u32, s: State, called: Option<(u32, Holds)>) -> Res<Option<State>> {
        let mut back: Option<State> = None;
        let turns = self.turns.clone();
        let (mut leaders, mut led) = (vec![s], vec![u32::MAX; turns.places.len()]);
        led[turns.of[first as usize] as usize] = 0;
        let is_join = |at: u32, to: u32| to <= at || to == first || turns.joins.contains(to as usize);
        let (mut straight, mut spare): (Vec<(u32, State)>, Vec<State>) = (vec![], vec![]);
        let waiting = || Waiting::new(turns.places.len());
        let (mut now, mut later, mut done) = (waiting(), waiting(), BitSet::new(turns.places.len()));
        now.insert(turns.of[first as usize]);
        let (mut sweeps, mut outwards) = (0, false);
        let acts = self.acts.clone();
        let slots = self.places.clone();
        let mut s = leaders[0].clone();
        let mut taken = s.clone();
        loop {
            let Some(turn) = now.pop(outwards) else {
                if later.count == 0 {
                    break;
                }
                std::mem::swap(&mut now, &mut later);
                sweeps += 1;
                outwards = sweeps > INWARDS && !outwards;
                done = BitSet::new(turns.places.len());
                continue;
            };
            if outwards {
                done.insert(turn as usize);
            }
            let start = turns.places[turn as usize];
            s.clone_from(&leaders[led[turn as usize] as usize]);
            self.visits += 1;
            let mut at = start;
            let mut reach = |to: u32, s: &State| -> Res<()> {
                let next = turns.of[to as usize];
                match leaders.get_mut(led[next as usize] as usize) {
                    None => {
                        led[next as usize] = leaders.len() as u32;
                        leaders.push(s.clone());
                    }
                    Some(o) => {
                        let (a, b) = (o.regs[A::STACK as usize], s.regs[A::STACK as usize]);
                        if a != b {
                            return wrong(format!("at {to:#x} the stack is {a:?} on one way and {b:?} on another"));
                        }
                        if !o.meet(s, &slots) {
                            return Ok(());
                        }
                    }
                }
                let is_over = if outwards { done.contains(next as usize) } else { next <= turn };
                if is_over { later.insert(next) } else { now.insert(next) };
                Ok(())
            };
            loop {
                loop {
                    if self.w.asked == Some((self.id, at)) {
                        return wrong(REACHED.into());
                    }
                    let act = acts.get(at).unwrap();
                    let within = |e: Stop| if let Stop::Wrong(e) = e { Stop::Wrong(format!("{at:#x} [{}]: {e}", self.code.bytes[at as usize..act.end() as usize].iter().map(|b| format!("{b:02x}")).collect::<String>())) } else { e };
                    self.act(act, &mut s).map_err(within)?;
                    let next = act.end();
                    match &act.goes {
                        Goes::On => {}
                        Goes::To(to) => {
                            if is_join(at, *to) {
                                reach(*to, &s)?;
                                break;
                            }
                            self.visits += 1;
                            at = *to;
                            continue;
                        }
                        Goes::Grows { until } => {
                            let end = s.regs[*until as usize];
                            let (Frame(a, _), Frame(b, _)) = (end, s.regs[A::STACK as usize]) else { return unknown("a loop that moves the stack") };
                            if a != b {
                                return wrong(format!("{at:#x}: the stack grows until it is another one"));
                            }
                            self.set(&mut s, A::STACK, end)?;
                        }
                        Goes::Either { to, when, only } => {
                            let (is_taken, goes_on) = when.map_or((true, true), |(r, c)| (self.may_be(&s, r, c), self.may_be(&s, r, !c)));
                            let known = only.and_then(|o| {
                                let flags = match o.of {
                                    Some((a, b)) => compared(s.bits[a], s.bits[b], 64, false),
                                    None => if let Number(n) = s.flags { n } else { UNKNOWN },
                                };
                                decided(flags, o.is)
                            });
                            let mut go = |to: u32, s: &State| -> Res<()> {
                                if is_join(at, to) {
                                    return reach(to, s);
                                }
                                let mut kept = spare.pop().unwrap_or_else(|| s.clone());
                                kept.clone_from(s);
                                straight.push((to, kept));
                                Ok(())
                            };
                            match *when {
                                _ if is_taken && known == Some(false) => {
                                    taken.clone_from(&s);
                                    taken.is_never = true;
                                    if let Some((r, c)) = *when {
                                        taken.is_known(r, c);
                                    }
                                    go(*to, &taken)?;
                                }
                                Some((r, c)) if is_taken && matches!(s.held_by(r), Tells(_)) => {
                                    taken.clone_from(&s);
                                    taken.is_known(r, c);
                                    go(*to, &taken)?;
                                }
                                Some((r, c)) if is_taken => {
                                    let before = *s.held_by(r);
                                    s.is_known(r, c);
                                    go(*to, &s)?;
                                    *s.held_by(r) = before;
                                }
                                None if is_taken => go(*to, &s)?,
                                _ => {}
                            }
                            s.is_never |= known == Some(true);
                            if let Some((r, c)) = *when {
                                s.is_known(r, !c);
                            }
                            if !goes_on {
                                break;
                            }
                            if is_join(at, next) {
                                reach(next, &s)?;
                                break;
                            }
                            self.visits += 1;
                        }
                        Goes::Table(all) => {
                            if all.is_empty() {
                                return wrong(format!("{at:#x}: a table without places"));
                            }
                            all.iter().try_for_each(|to| reach(*to, &s))?;
                            break;
                        }
                        Goes::Through(r) => {
                            match s.regs[*r as usize] {
                                InTable(t) => A::table_at(self.code, t).iter().try_for_each(|to| reach(*to, &s))?,
                                h => {
                                    self.look(*r, h).map_err(within)?;
                                    if matches!(s.regs[A::STACK as usize], Frame(CALLERS, _)) {
                                        self.leaves(Callee::Unknown, &s).map_err(within)?;
                                    }
                                }
                            }
                            break;
                        }
                        Goes::Resume(to) => {
                            let mut t = s.clone();
                            let stays = A::GIVEN | A::KEPT_BY_A_SWITCH | 1 << A::STACK;
                            t.regs.all().enumerate().filter(|r| stays >> r.0 & 1 == 0).for_each(|r| *r.1 = Nothing(at));
                            (t.flags, t.carry, t.lanes) = (Nothing(at), Nothing(at), Lanes::Unsaid(at));
                            let Frame(b, off) = t.regs[A::STACK as usize] else { return unknown("a switch from a stack nobody knows") };
                            self.set(&mut t, A::STACK, Frame(b, off + A::RESUMES_ABOVE))?;
                            reach(*to, &t)?;
                        }
                        Goes::Call(Callee::Here(to)) if *to != 0 => match self.helps(at, next, *to, s.clone())? {
                            Some(after) => s = after,
                            None => break,
                        },
                        Goes::Call(c) => {
                            if !self.call(at, *c, &mut s).map_err(within)? {
                                break;
                            }
                        }
                        Goes::Leave(c) => {
                            if matches!(s.regs[A::STACK as usize], Frame(CALLERS, _)) {
                                self.leaves(*c, &s).map_err(within)?;
                            } else if *c != Callee::Unknown {
                                return wrong(format!("{at:#x}: leaves with a stack of its own"));
                            }
                            break;
                        }
                        Goes::LeaveIf { to, when } => {
                            let mut taken = s.clone();
                            if let Some((r, c)) = *when {
                                taken.is_known(r, c);
                                s.is_known(r, !c);
                            }
                            self.leaves(*to, &taken).map_err(within)?;
                        }
                        Goes::AskForThread { given } => {
                            self.set(&mut s, *given, Something)?;
                            A::LINK.iter().for_each(|l| s.regs[*l as usize] = Nothing(at));
                            (s.flags, s.carry) = (Nothing(at), Nothing(at));
                        }
                        Goes::System => {
                            let lost = A::lost_in_system(self.w.os);
                            regs(lost).for_each(|r| s.regs[r as usize] = Nothing(at));
                            s.flags = Something;
                            s.lanes = Lanes::Unsaid(at);
                        }
                        Goes::Return if called.is_some() => {
                            let (Some((to, stack)), Frame(b, off)) = (called, s.regs[A::STACK as usize]) else { return wrong(format!("{at:#x}: goes back on a stack nobody knows")) };
                            let way = A::LINK.map_or_else(|| s.cells.get((b, off)), |l| Some(s.regs[l as usize]));
                            if Frame(b, off) != stack || way != Some(Back(to)) {
                                return wrong(format!("{at:#x}: does not go back to where it was called"));
                            }
                            if A::LINK.is_none() {
                                self.set(&mut s, A::STACK, Frame(b, off + 8))?;
                            }
                            match &mut back {
                                Some(o) => _ = o.meet(&s, &slots),
                                None => back = Some(s.clone()),
                            }
                            break;
                        }
                        Goes::Return => {
                            self.returns(&s).map_err(within)?;
                            break;
                        }
                        Goes::End => break,
                    }
                    if self.starts.contains(next as usize) && !matches!(act.goes, Goes::Either { .. }) {
                        if is_join(at, next) {
                            reach(next, &s)?;
                            break;
                        }
                        self.visits += 1;
                    }
                    at = next;
                }
                let Some((to, kept)) = straight.pop() else { break };
                spare.push(std::mem::replace(&mut s, kept));
                self.visits += 1;
                at = to;
            }
        }
        Ok(back)
    }
    fn helps(&mut self, at: u32, next: u32, to: u32, mut s: State) -> Res<Option<State>> {
        let Frame(b, sp) = s.regs[A::STACK as usize] else { return unknown("a call on a stack nobody knows") };
        let sp = if let Some(l) = A::LINK {
            s.regs[l as usize] = Back(next);
            sp
        } else {
            self.set(&mut s, A::STACK, Frame(b, sp - 8))?;
            self.put(&mut s, b, sp - 8, 8, Back(next), Bits::ALL)?;
            sp - 8
        };
        let before = s.bits.clone();
        self.helps = true;
        let after = self.follow(to, s, Some((next, Frame(b, sp)))).map_err(|e| said(e, &format!("called at {at:#x}: ")));
        self.helps = false;
        after.map(|s| {
            s.map(|mut s| {
                s.bits.0.all().zip(before.0.held).filter(|(now, before)| *now != before).for_each(|(now, _)| *now = Bits::signed(32));
                s
            })
        })
    }

    fn why(&self, at: u32) -> String {
        if at == NOBODY {
            return "nobody has given it a value".into();
        }
        match self.acts.get(at).map(|a| &a.goes) {
            Some(Goes::Call(Callee::Func(f))) => format!("the call of @{} at {at:#x} destroys it", self.w.m.decls[*f].name),
            Some(Goes::Call(_)) => format!("the call at {at:#x} destroys it"),
            _ => format!("{at:#x} destroys it"),
        }
    }
    fn is_given(&self, x: u8) -> bool {
        x != RETURN && (self.params | A::GIVEN) >> x & 1 != 0
    }
    fn look(&self, r: u8, h: Holds) -> Res<()> {
        match h {
            Nothing(at) => wrong(format!("reads {}, but {}", A::name(r), self.why(at))),
            Caller(x) | HalfOfCaller(x) if !self.is_given(x) => wrong(format!("computes with {}, which holds what the caller had in {}", A::name(r), if x == RETURN { "the way back".into() } else { A::name(x) })),
            RestOfCaller(x) if !self.is_given(x) => wrong(format!("computes with half of {}", A::name(x))),
            _ => Ok(()),
        }
    }
    fn place(&self, s: &State, c: Cell) -> Option<(u32, i64)> {
        match s.regs[c.base as usize] {
            Frame(b, off) if c.base == A::STACK || !self.helps => Some((b, off + c.disp)),
            _ => None,
        }
    }
    fn loaded(&self, s: &State, c: Cell, bytes: u8) -> Bits {
        let Some((b, off)) = self.place(s, c) else { return Bits::ALL };
        let found = s.stored(b, off, bytes as u32 * 8);
        let is_its_own = self.is_in_a_slot(off) && self.is_in_a_slot(off + bytes as i64 - 1);
        if self.reads_past(s, b, off, bytes as i64) && !is_its_own { Bits { said: !0, ..found } } else { found }
    }
    fn may_leave_the_frame(&self, s: &State) -> bool {
        s.is_never || self.past.may_leave_the_frame()
    }
    fn reads_past(&self, s: &State, b: u32, at: i64, bytes: i64) -> bool {
        s.is_never || self.past.may_be(false, b, at, bytes)
    }
    fn writes_past(&self, s: &State, b: u32, at: i64, bytes: i64) -> bool {
        s.is_never || self.past.may_be(true, b, at, bytes)
    }
    fn is_in_a_slot(&self, off: i64) -> bool {
        self.places.holds(off)
    }
    fn is_open(&self, b: u32, off: i64) -> bool {
        self.places.is_open(b, off)
    }
    fn held(&self, s: &State, b: u32, at: i64, bytes: u8) -> Holds {
        let first = at.div_euclid(GRANULE) * GRANULE;
        if b == CALLERS && bytes > 8 && self.is_in_a_slot(at) {
            return Something;
        }
        let mut all = vec![];
        let mut k = first;
        while k < at + bytes as i64 {
            all.push(match s.cells.get((b, k)) {
                Some(h) => h,
                None if self.is_open(b, k.max(at)) => Something,
                None => Nothing(NOBODY),
            });
            k += GRANULE;
        }
        let goes_on_after_a_slot = b == CALLERS && bytes == 16 && self.is_in_a_slot(at - 16);
        if let Some(n) = all.iter().find(|h| matches!(h, Nothing(_))) {
            return if goes_on_after_a_slot { Something } else { *n };
        }
        match all[0] {
            h if at == first && bytes == 8 => h,
            Caller(r) if at == first && A::is_vector(r) && bytes >= A::KEPT_OF_A_VECTOR && all[1..].iter().take(1).all(|h| *h == RestOfCaller(r)) => if bytes >= A::WHOLE_VECTOR { Caller(r) } else { HalfOfCaller(r) },
            h @ (Caller(_) | HalfOfCaller(_)) if at == first && bytes >= 8 => h,
            _ if goes_on_after_a_slot => Something,
            _ => {
                all.iter().filter_map(|h| h.of_caller()).max_by_key(|r| !self.is_given(*r)).map_or(Something, RestOfCaller)
            }
        }
    }
    fn below(&self) -> i64 {
        if A::LINK.is_none() && self.w.os != Os::Windows { 128 } else { 0 }
    }
    fn put(&self, s: &mut State, b: u32, at: i64, bytes: u8, h: Holds, v: Bits) -> Res<()> {
        let strays = self.writes_past(s, b, at, bytes as i64);
        if b == CALLERS && A::LINK.is_none() && at < 8 && at + bytes as i64 > 0 && !strays {
            return wrong("overwrites the way back".into());
        }
        if !self.may_leave_the_frame(s) && self.rooms.borrow().get(&b).is_some_and(|room| at + bytes as i64 > *room) {
            return wrong(format!("writes at {at}, above its own part of the stack"));
        }
        if !self.may_leave_the_frame(s) && matches!(s.regs[A::STACK as usize], Frame(c, sp) if c == b && at < sp - self.below()) {
            return wrong(format!("writes at {at}, below the end of the stack"));
        }
        let first = at.div_euclid(GRANULE) * GRANULE;
        let mut k = first;
        let mut either = vec![];
        let is_a_frame = b == CALLERS || matches!(s.regs[A::STACK as usize], Frame(c, _) if c == b);
        let is_put_away = |r: u8| !(A::lost(self.w.m.decls[self.id].sig.conv) >> r & 1 != 0 || self.is_given(r));
        let is_the_way_back = || (first..at + bytes as i64).step_by(GRANULE as usize).any(|k| matches!(s.cells.get((b, k)), Some(Caller(RETURN))));
        let is_whole_and_kept = bytes == 8 && (matches!(h, Caller(r) if is_put_away(r) || !is_the_way_back()) || b != CALLERS && matches!(h, Frame(CALLERS, _)));
        while k < at + bytes as i64 {
            let whole = k >= at && k + GRANULE <= at + bytes as i64;
            if !whole && !self.is_open(b, k.max(at)) && matches!(s.cells.get((b, k)), Some(Nothing(_)) | None) {
                s.set_part((b, k), Bits::NONE);
            }
            let part = match h {
                _ if strays && b != CALLERS && matches!(s.cells.get((b, k)), Some(Frame(CALLERS, _))) => s.cells.get((b, k)).unwrap(),
                _ if self.writes_past(s, b, k, GRANULE) && is_a_frame && !self.is_in_a_slot(k) && !is_whole_and_kept && matches!(s.cells.get((b, k)), Some(Caller(_) | HalfOfCaller(_) | RestOfCaller(_) | PerhapsCaller(_))) => {
                    either.push((k, s.part((b, k))));
                    match s.cells.get((b, k)).unwrap() {
                        Caller(r) if r != RETURN && !A::is_vector(r) => PerhapsCaller(r),
                        old => old,
                    }
                }
                Nothing(_) if whole || matches!(s.cells.get((b, k)), Some(Nothing(_)) | None) => h,
                Nothing(_) => Something,
                _ if !whole => Something,
                Caller(r) | HalfOfCaller(r) if k != at => RestOfCaller(r),
                h if k == at && (bytes == 8 || matches!(h, Caller(_) | HalfOfCaller(_))) => h,
                _ => Something,
            };
            s.cells.insert((b, k), part);
            k += GRANULE;
        }
        s.store(b, at, bytes as u32, v);
        for (k, old) in either {
            s.set_part((b, k), s.part((b, k)).or_as_well(old));
        }
        Ok(())
    }

    fn set(&self, s: &mut State, r: u8, h: Holds) -> Res<()> {
        s.bits[if r >= FLAGS { FLAGS_AT } else { r }] = if let Number(n) = h { Bits::of(n as u64) } else { Bits::ALL };
        match r {
            FLAGS => (s.flags, s.asked) = (h, None),
            CARRY => s.carry = h,
            r if r == A::STACK => match h {
                Frame(b, off) => {
                    s.regs[r as usize] = h;
                    s.cells.cut_below((b, off));
                    s.parts.cut_below((b, off));
                }
                _ => return wrong(format!("the stack pointer gets {h:?}")),
            },
            r => s.regs[r as usize] = h,
        }
        Ok(())
    }
    fn get(&self, s: &State, r: u8) -> Holds {
        match r {
            FLAGS => s.flags,
            CARRY => s.carry,
            r => s.regs[r as usize],
        }
    }

    fn down(&self, h: Holds, by: i64) -> Holds {
        let body = self.w.m.bodies.raw.get(self.id.0 as usize).and_then(|b| b.as_ref());
        match h {
            Frame(b, off) if body.is_some_and(|f| f.slots.raw.iter().any(|s| 1u64 << s.align_log2 == by.unsigned_abs())) => AtMost(b, off),
            Number(n) => Number(n & by),
            _ => Something,
        }
    }
    fn align(&self, s: &mut State, at: u32, r: u8, b: u32, off: i64) -> Res<()> {
        let must_stay = !A::lost(self.w.m.decls[self.id].sig.conv);
        let from = if let Frame(c, sp) = s.regs[A::STACK as usize] && c == b { off.min(sp) } else { off };
        let above = s.cells.from((b, from)).find(|c| matches!(c.1, Caller(r) | HalfOfCaller(r) | RestOfCaller(r) if r == RETURN || must_stay >> r & 1 != 0));
        self.rooms.borrow_mut().extend(above.map(|c| (at + 1, c.0.1 - off)));
        self.set(s, r, Frame(at + 1, 0))
    }
    fn act(&self, act: &Act, s: &mut State) -> Res<()> {
        let at = act.at;
        let mut results: Vec<(u8, Bits)> = vec![];
        s.still_asked();
        let (mut flags, mut asks) = (UNKNOWN, None);
        let mut given: Vec<(u8, Share)> = vec![];
        for w in &act.wide {
            match *w {
                Wide::Make { to, how, a, b, bits, after } if s.asked.is_some_and(|q| q.takes_the_least(how, a, b, bits)) => results.push((to, made(How::Least, a, b, bits, after, |x| self.bits_of(s, x)))),
                Wide::Make { to, how, a, b, bits, after } => {
                    let mut is = made(how, a, b, bits, after, |x| self.bits_of(s, x));
                    if to != FLAGS_AT && !A::is_vector(to) && !matches!(after, After::Keeps(_)) && [a, b].iter().all(|x| !matches!(x.of, Of::Reg(r) if r == FLAGS_AT || A::is_vector(r))) {
                        let mut shares = std::mem::take(&mut s.shares);
                        let (share, below) = shares.made(at, how, a, b, bits, |x| self.bits_of(s, x));
                        s.shares = shares;
                        if let Some(d) = below {
                            is = is.up_to(d - 1);
                        }
                        given.extend(share.map(|h| (to, h)));
                    }
                    results.push((to, is));
                }
                Wide::More { to, a, bits, after } => {
                    let Some(k) = results.iter().rposition(|r| r.0 == to) else { continue };
                    given.retain(|g| g.0 != to);
                    results[k].1 = results[k].1.more(a.get(|x| self.bits_of(s, x), bits), bits, after);
                }
                Wide::Compare { a, b, bits, by_and } => {
                    asks = Asked::of(a, b, bits).filter(|_| !by_and);
                    flags = if a == b && a.of != Of::Unknown && !by_and { EQUAL_ONLY } else { compared(a.get(|x| self.bits_of(s, x), bits), b.get(|x| self.bits_of(s, x), bits), bits, by_and) };
                }
                Wide::Ask { of, bits, mask, signed, what } => self.ask(s, of, bits, mask, signed, what)?,
            }
        }
        for d in &act.does {
            if let Do::Move { to: Spot::Cell(at), bytes, .. } | Do::Short { to: Spot::Cell(at), bytes, .. } | Do::Fill { at, bytes } | Do::Clear { at, bytes } = *d
                && let AtMost(b, off) = s.regs[at.base as usize]
                && !self.may_leave_the_frame(s)
                && self.rooms.borrow().get(&b).is_some_and(|room| off + at.disp + s.lanes.bytes(bytes).unwrap_or(1) as i64 > *room)
            {
                return wrong(format!("writes at {off} and {} at most, above its own part of the stack", at.disp));
            }
            match *d {
                Do::Read(r) => self.look(r, self.get(s, r))?,
                Do::Merge(_) => {}
                Do::Set(r) => self.set(s, r, Something)?,
                Do::Lanes { count, from, kind } => {
                    let count = match from.map(|r| self.get(s, r)) {
                        Some(Number(n)) => n.clamp(0, u8::MAX as i64) as u8,
                        Some(_) => 0,
                        None => count,
                    };
                    s.lanes = Lanes::Are { count, kind };
                }
                Do::ByLanes => match s.lanes {
                    Lanes::Unsaid(at) => return wrong(format!("computes with vectors, but nobody has said how many lanes: {}", self.why(at))),
                    Lanes::Varies => return wrong("computes with vectors, but the number of lanes depends on the way".into()),
                    Lanes::Are { .. } => {}
                },
                Do::Group { to, wider } => {
                    let more = (s.lanes.registers_log2() + wider as i32).max(0);
                    (0..1u8 << more).try_for_each(|k| self.set(s, to + k, Something))?;
                }
                Do::Sum { to, a, b, minus } => {
                    let by = |n: i64| if minus { n.wrapping_neg() } else { n };
                    let h = match (self.get(s, a), self.get(s, b)) {
                        (Frame(f, off), Number(n)) => Frame(f, off.wrapping_add(by(n))),
                        (Number(n), Frame(f, off)) if !minus => Frame(f, off.wrapping_add(n)),
                        (Number(m), Number(n)) => Number(m.wrapping_add(by(n))),
                        (Table(t), Something) | (Something, Table(t)) if !minus => InTable(t),
                        (x, y) => {
                            self.look(a, x)?;
                            self.look(b, y)?;
                            Something
                        }
                    };
                    self.set(s, to, h)?;
                }
                Do::Down { to, from, by } => {
                    let h = self.down(s.regs[from as usize], by);
                    self.set(s, to, h)?;
                }
                Do::Round { to, a, b } => match (self.get(s, a), self.get(s, b)) {
                    (Frame(f, off), Number(n)) if to == A::STACK && n < 0 => self.align(s, act.at, to, f, off)?,
                    (h @ Frame(..), Number(n)) if n < 0 => self.set(s, to, self.down(h, n))?,
                    (x, y) => {
                        self.look(a, x)?;
                        self.look(b, y)?;
                        self.set(s, to, Something)?;
                    }
                },
                Do::Calc { to, from, how } => {
                    let h = self.get(s, from);
                    self.look(from, h)?;
                    self.set(s, to, if let Number(n) = h { Number(how.of(n)) } else { Something })?;
                }
                Do::Part(r) => s.regs[r as usize] = Something,
                Do::Know(r, n) => self.set(s, r, Number(n))?,
                Do::Shorten(r) => {
                    if let Caller(x) = s.regs[r as usize] {
                        s.regs[r as usize] = HalfOfCaller(x);
                    }
                }
                Do::Exchange(a, b) => {
                    let (x, y) = (s.regs[a as usize], s.regs[b as usize]);
                    let (p, q) = (s.bits[a], s.bits[b]);
                    self.set(s, a, y)?;
                    self.set(s, b, x)?;
                    (s.bits[a], s.bits[b]) = (q, p);
                }
                Do::Add { to, from, by } => {
                    let h = match s.regs[from as usize] {
                        Frame(b, off) => Frame(b, off.wrapping_add(by)),
                        AtMost(b, off) if to != A::STACK => AtMost(b, off.wrapping_add(by)),
                        Number(n) => Number(n.wrapping_add(by)),
                        h if to == A::STACK => {
                            self.look(from, h)?;
                            if let Some((_, h)) = self.put_away.take().filter(|p| p.0 == Cell { base: from, disp: by }) {
                                s.cells.insert((at + 1, 0), h);
                            }
                            Frame(at + 1, 0)
                        }
                        h => {
                            self.look(from, h)?;
                            Something
                        }
                    };
                    self.set(s, to, h)?;
                }
                Do::Place { to, at } => self.set(s, to, Table(at))?,
                Do::Align { to, from } => match s.regs[from as usize] {
                    Frame(b, off) => self.align(s, at, to, b, off)?,
                    _ => self.set(s, to, Frame(at + 1, 0))?,
                },
                Do::Short { to: Spot::Cell(c), from: Spot::Reg(r), bytes, .. } => {
                    self.look(r, s.regs[r as usize])?;
                    let v = s.bits[r];
                    match self.place(s, c) {
                        Some((b, off)) => self.put(s, b, off, bytes, Something, v)?,
                        None => self.ask(s, In::reg(r), 64, mask(bytes as u32 * 8), false, "gives memory")?,
                    }
                }
                Do::Short { to, from, bytes, signed } => {
                    let (Spot::Reg(r), Spot::Cell(c)) = (to, from) else { continue };
                    let v = self.loaded(s, c, bytes);
                    self.act(&Act { at, len: act.len, does: vec![Do::Look { at: c, bytes }, Do::Set(r)], wide: vec![], goes: Goes::On }, s)?;
                    let bits = bytes as u32 * 8;
                    s.bits[r] = if signed == 0 { v.cut(bits) } else { v.sign(bits).cut(signed as u32) };
                }
                Do::Look { at: c, bytes } => {
                    let Some(bytes) = s.lanes.bytes(bytes) else { continue };
                    if let Some((b, off)) = self.place(s, c).filter(|(b, off)| c.base == A::STACK && !self.reads_past(s, *b, *off, bytes as i64)) {
                        match self.held(s, b, off, bytes) {
                            Nothing(why) => return wrong(format!("reads a place of the stack ({off}), but {}", self.why(why))),
                            Caller(x) | HalfOfCaller(x) | RestOfCaller(x) if off < 0 && !self.is_given(x) => return wrong(format!("computes with a register of the caller that was put on the stack at {off}")),
                            _ => {}
                        }
                    }
                }
                Do::Fill { at: c, bytes } => {
                    let bytes = s.lanes.bytes(bytes).unwrap_or(A::KEPT_OF_A_VECTOR);
                    if let Some((b, off)) = self.place(s, c) {
                        self.put(s, b, off, bytes, Something, Bits::ALL)?;
                    }
                }
                Do::FillLanes { at: c, bytes, lane, chosen_by } => {
                    let lanes = (64 - s.bits[chosen_by].zero.leading_ones() as u8).min(bytes / lane);
                    if lanes > 0 {
                        self.act(&Act { at, len: act.len, does: vec![Do::Fill { at: c, bytes: lanes * lane }], wide: vec![], goes: Goes::On }, s)?;
                    }
                }
                Do::Clear { at: c, bytes } => {
                    if let Some((b, off)) = self.place(s, c) {
                        self.put(s, b, off, bytes, Something, Bits::of(0))?;
                    }
                }
                Do::Move { to, from, bytes } => {
                    let by_lanes = bytes >= LANES_OF;
                    let Some(bytes) = s.lanes.bytes(bytes) else {
                        if let Spot::Reg(r) = from {
                            self.look(r, s.regs[r as usize])?;
                        }
                        match to {
                            Spot::Reg(r) => self.set(s, r, Something)?,
                            Spot::Cell(c) => {
                                if let Some((b, off)) = self.place(s, c) {
                                    self.put(s, b, off, A::KEPT_OF_A_VECTOR, Something, Bits::ALL)?;
                                }
                            }
                        }
                        continue;
                    };
                    let h = match from {
                        Spot::Reg(r) => {
                            let h = s.regs[r as usize];
                            if bytes < 8 && !matches!(h, Nothing(_)) {
                                self.look(r, h)?;
                                Something
                            } else {
                                h
                            }
                        }
                        Spot::Cell(c) => match self.place(s, c) {
                            Some((b, off)) => match (self.held(s, b, off, bytes), to) {
                                (Caller(x) | HalfOfCaller(x), Spot::Reg(r)) if x == r || x == RETURN && A::LINK == Some(r) => Caller(x),
                                (PerhapsCaller(x), Spot::Reg(r)) if x != r => Something,
                                (_, Spot::Reg(_)) if self.reads_past(s, b, off, bytes as i64) && !self.is_in_a_slot(off) && bytes != 8 => Something,
                                (Nothing(_) | Caller(_) | HalfOfCaller(_) | RestOfCaller(_), Spot::Reg(_)) if self.reads_past(s, b, off, bytes as i64) && !(self.is_in_a_slot(off) && self.is_in_a_slot(off + bytes as i64 - 1)) => Something,
                                (h, _) if c.base == A::STACK || matches!(h, Frame(..)) => h,
                                _ => Something,
                            },
                            None => {
                                self.look(c.base, s.regs[c.base as usize])?;
                                Something
                            }
                        },
                    };
                    let v = match from {
                        Spot::Reg(r) if A::is_vector(r) => Bits::ALL,
                        Spot::Reg(r) => s.bits[r],
                        Spot::Cell(c) => self.loaded(s, c, bytes.min(8)),
                    };
                    match to {
                        Spot::Reg(r) if r == A::STACK && !matches!(h, Frame(..)) => {
                            if let Nothing(_) = h {
                                self.look(r, h)?;
                            }
                            self.set(s, r, Frame(at + 1, 0))?;
                        }
                        Spot::Reg(r) => {
                            let h = match h {
                                Caller(x) | HalfOfCaller(x) if A::is_vector(r) && A::is_vector(x) && bytes < A::KEPT_OF_A_VECTOR => RestOfCaller(x),
                                Caller(x) if A::is_vector(r) && A::is_vector(x) && bytes < A::WHOLE_VECTOR => HalfOfCaller(x),
                                Caller(x) if A::is_vector(r) != A::is_vector(x) && x != RETURN => Something,
                                h => h,
                            };
                            self.set(s, r, h)?;
                            s.bits[r] = match (h, from) {
                                (Number(_), _) => s.bits[r],
                                (_, Spot::Cell(_)) if bytes == 4 && A::LOADS_WORDS_SIGNED && !A::is_vector(r) => v.sign(32),
                                _ if bytes < 8 => v.cut(bytes as u32 * 8),
                                _ => v,
                            };
                            if by_lanes {
                                (1..bytes.div_ceil(A::KEPT_OF_A_VECTOR)).try_for_each(|k| self.set(s, r + k, Something))?;
                            }
                        }
                        Spot::Cell(c) => match self.place(s, c) {
                            Some((b, off)) => self.put(s, b, off, bytes, h, v)?,
                            None => {
                                self.look(c.base, s.regs[c.base as usize])?;
                                if let Frame(..) = h {
                                    self.put_away.set(Some((c, h)));
                                }
                                let r = if let Spot::Reg(r) = from { r } else { c.base };
                                self.look(r, h)?;
                                if let Spot::Reg(r) = from {
                                    self.ask(s, In::reg(r), 64, mask(bytes as u32 * 8), false, "gives memory")?;
                                }
                            }
                        },
                    }
                }
            }
        }
        let made = results.iter().filter(|r| r.0 != FLAGS_AT).fold(0, |all, r| all | 1 << r.0);
        for (r, v) in results.into_iter().filter(|r| r.0 == FLAGS_AT || !matches!(s.regs[r.0 as usize], Number(_))) {
            s.bits[r] = v;
        }
        if flags != UNKNOWN {
            s.flags = Number(flags);
        }
        s.regs.written |= made;
        let wrote = s.regs.written;
        s.still_asked();
        given.into_iter().for_each(|(r, h)| s.shares.give(r, h));
        if let Some(q) = asks
            && q.regs() & wrote == 0
        {
            s.asked = asks;
        }
        Ok(())
    }
    fn bits_of(&self, s: &State, of: Of) -> Bits {
        match of {
            Of::Reg(r) if r != FLAGS_AT && A::is_vector(r) => Bits::ALL,
            Of::Reg(r) | Of::Bytes(r) => s.bits[r],
            Of::Constant { zero, one } => Bits { zero, one, ..Bits::ALL },
            Of::Number(n) => Bits::of(n),
            Of::Cell(c, bytes) => self.loaded(s, c, bytes),
            Of::Unknown => Bits::ALL,
        }
    }
    fn ask(&self, s: &State, of: In, bits: u32, want: u64, signed: bool, what: &str) -> Res<()> {
        let v = of.get(|x| self.bits_of(s, x), bits);
        let Of::Reg(r) = of.of else { return Ok(()) };
        let holds = if r == FLAGS_AT { s.flags } else { s.regs[r as usize] };
        if matches!(holds, Nothing(_)) {
            return Ok(());
        }
        let name = if r == FLAGS_AT { "values".into() } else { A::name(r) };
        if want & !v.said != 0 {
            return wrong(format!("{what} {name}, but nobody has said its bits {:#x}", want & !v.said));
        }
        if signed && (v.same == 63 || v.zero >> 31 != 0 && v.one >> 31 != 0) {
            return wrong(format!("{what} {name}, but its upper half is not its sign"));
        }
        Ok(())
    }
    fn wants(&self, s: &State, r: u8, ty: Type, what: &str) -> Res<()> {
        if !ty.is_gpr() {
            return Ok(());
        }
        let (said, same) = A::wanted_bits(ty);
        self.ask(s, In::reg(r), 64, said, same < 63, what)
    }

    fn given(&self, s: &State, sig: &Sig, given: &[u8], who: &str) -> Res<()> {
        let (places, _) = A::args(sig.conv, &sig.params, if self.w.gives { given } else { &[] });
        for (k, (p, param)) in places.iter().zip(&sig.params).enumerate() {
            match p {
                Place::Reg(r) => self.look(r.0, s.regs[r.0 as usize]).and_then(|()| self.wants(s, r.0, param.ty, "gives")).map_err(|e| said(e, &format!("argument {k} of {who}: ")))?,
                Place::Stack(o) => {
                    let Frame(b, sp) = s.regs[A::STACK as usize] else { continue };
                    if let Nothing(at) = self.held(s, b, sp + *o as i64, param.ty.bytes().min(64) as u8) {
                        return wrong(format!("argument {k} of {who} is not on the stack: {}", self.why(at)));
                    }
                    let want = A::wanted_bits(param.ty).0;
                    if param.ty.is_gpr() && s.stored(b, sp + *o as i64, 64).said & want != want {
                        return wrong(format!("argument {k} of {who} is on the stack, but not all of its bits"));
                    }
                }
            }
        }
        Ok(())
    }

    fn call(&mut self, at: u32, c: Callee, s: &mut State) -> Res<bool> {
        let Frame(base, sp) = s.regs[A::STACK as usize] else { return unknown("a call on a stack nobody knows") };
        let c = if c == Callee::Here(0) { Callee::Func(self.id) } else { c };
        let (lost, sigs, known): (u128, Vec<&Sig>, bool) = match c {
            Callee::Here(_) => unreachable!(),
            Callee::Func(f) => {
                let d = &self.w.m.decls[f];
                self.given(s, &d.sig, &d.given, &format!("@{}", d.name))?;
                let lost = self.w.code.get(f.0 as usize).and_then(|c| c.as_ref()).map_or(A::lost(d.sig.conv), |c| A::told(c.clobbers));
                (lost, vec![&d.sig], true)
            }
            Callee::Unknown => {
                if self.unknown_callees.is_empty() {
                    return unknown("a call of something the program does not name");
                }
                let lost = self.unknown_callees.iter().fold(u128::MAX, |all, s| all & A::lost(s.conv));
                (lost, self.unknown_callees.clone(), false)
            }
        };
        s.cells.cut_below((base, sp));
        s.parts.cut_below((base, sp));
        if known {
            let (_, room) = A::args(sigs[0].conv, &sigs[0].params, &[]);
            (0..room as i64).step_by(8).for_each(|k| {
                s.cells.insert((base, sp + k), Nothing(at));
                s.parts.remove((base, sp + k));
            });
        }
        let kept: u128 = sigs.iter().fold(u128::MAX, |all, s| all & A::halves_kept(s.conv));
        for r in regs(lost).filter(|r| (*r as usize) < A::COUNT && *r != A::STACK) {
            let old = s.regs[r as usize];
            s.bits[r] = Bits::ALL;
            s.regs[r as usize] = match old {
                Caller(x) | HalfOfCaller(x) if kept >> r & 1 != 0 => HalfOfCaller(x),
                RestOfCaller(_) if kept >> r & 1 != 0 => old,
                Something | Number(_) if kept >> r & 1 != 0 => Something,
                _ => Nothing(at),
            };
        }
        if let Some(l) = A::LINK {
            s.regs[l as usize] = Nothing(at);
        }
        s.flags = Nothing(at);
        s.carry = Nothing(at);
        s.lanes = Lanes::Unsaid(at);
        let set = |s: &mut State, all: Vec<u8>, h: Holds| {
            for r in all {
                let old = &mut s.regs[r as usize];
                *old = match *old {
                    Nothing(_) => h,
                    Of(..) if h != *old => Something,
                    old => old,
                };
            }
        };
        for sig in &sigs {
            let results = A::results(sig.conv, &sig.rets);
            match &sig.errs {
                Some(errs) if known => {
                    let errs = A::results(sig.conv, errs);
                    set(s, results, Of(at, false));
                    set(s, errs, Of(at, true));
                    self.set(s, A::FAILED, Tells(at))?;
                }
                Some(errs) => {
                    set(s, results, Something);
                    set(s, A::results(sig.conv, errs), Something);
                    self.set(s, A::FAILED, Something)?;
                }
                None => set(s, results, Something),
            }
        }
        let given = if let Callee::Func(f) = c { regs_of(&A::args(sigs[0].conv, &sigs[0].params, if self.w.gives { &self.w.m.decls[f].given } else { &[] }).0) } else { 0 };
        let mut told: BTreeMap<u8, Bits> = BTreeMap::new();
        for (conv, tys) in sigs.iter().flat_map(|sig| [Some(&sig.rets), sig.errs.as_ref()].into_iter().flatten().map(|tys| (sig.conv, tys))) {
            for (r, ty) in A::results_of(conv, tys) {
                let b = if ty.is_gpr() { A::given_bits(ty) } else { Bits::ALL };
                told.entry(r).and_modify(|t| *t = t.or_as_well(b)).or_insert(b);
            }
        }
        for (r, b) in told {
            let old = s.bits[r];
            s.bits[r] = if lost >> r & 1 != 0 { b } else if given >> r & 1 != 0 { old.or_as_well(b) } else { old };
        }
        if let Callee::Func(f) = c {
            let d = &self.w.m.decls[f];
            let given = regs_of(&A::args(d.sig.conv, &d.sig.params, if self.w.gives { &d.given } else { &[] }).0);
            let can = |tys: &[Type]| A::results(d.sig.conv, tys).iter().all(|r| (lost | given) >> r & 1 != 0);
            let ways = [can(&d.sig.rets), d.sig.errs.as_deref().is_some_and(can)];
            for (err, _) in ways.iter().enumerate().filter(|w| !*w.1) {
                self.never.insert((at, err == 1));
            }
            return Ok(ways != [false, false]);
        }
        Ok(true)
    }

    fn may_be(&self, s: &State, r: u8, failed: bool) -> bool {
        !matches!(self.get(s, r), Tells(call) if self.never.contains(&(call, failed)))
    }
    fn kept(&self, s: &State, own: &Sig) -> Res<()> {
        let stack = s.regs[A::STACK as usize];
        let at = match stack {
            Frame(CALLERS, at) if at == 0 => at,
            _ => return wrong(format!("leaves with the stack pointer at {stack:?}")),
        };
        let back = match A::LINK {
            None => s.cells.get((CALLERS, at)).unwrap_or(Nothing(NOBODY)),
            Some(l) => s.regs[l as usize],
        };
        if back != Caller(RETURN) {
            return wrong(format!("the way back is lost: {back:?}"));
        }
        let halves = A::halves_kept(own.conv);
        for r in (0..A::COUNT as u8).filter(|r| *r != A::STACK && Some(*r) != A::LINK) {
            let h = s.regs[r as usize];
            let told = A::told(self.code.clobbers) >> r & 1 != 0;
            if !told && h != Caller(r) && h != PerhapsCaller(r) {
                return wrong(format!("leaves something else in {} than its caller had there, and tells nobody", A::name(r)));
            }
            if halves >> r & 1 != 0 && h != Caller(r) && h != HalfOfCaller(r) {
                return wrong(format!("does not give back {}", A::name(r)));
            }
        }
        let must = !A::lost(own.conv) & ((1 << A::COUNT) - 1) & !(1 << A::STACK);
        let told = A::told(self.code.clobbers) & must;
        if told != 0 {
            return wrong(format!("tells that it destroys {}, which it must keep", A::name(told.trailing_zeros() as u8)));
        }
        Ok(())
    }

    fn returns(&self, s: &State) -> Res<()> {
        let sig = &self.w.m.decls[self.id].sig;
        self.kept(s, sig)?;
        let ok = A::results_of(sig.conv, &sig.rets);
        let needed: Vec<(u8, Type)> = match (&sig.errs, self.get(s, A::FAILED)) {
            (None, _) => ok,
            (Some(_), Number(0)) => ok,
            (Some(errs), Number(_)) => A::results_of(sig.conv, errs),
            (Some(_), Nothing(at)) => return wrong(format!("returns without telling whether it failed: {}", self.why(at))),
            (Some(_), Caller(r)) if !self.is_given(r) => return wrong("returns without telling whether it failed".into()),
            (Some(errs), _) => {
                let errs = A::results(sig.conv, errs);
                ok.into_iter().filter(|r| errs.contains(&r.0)).map(|(r, _)| (r, Type::F64)).collect()
            }
        };
        needed.into_iter().try_for_each(|(r, ty)| self.look(r, s.regs[r as usize]).and_then(|()| self.wants(s, r, ty, "gives back")).map_err(|e| said(e, "result: ")))
    }

    fn leaves(&self, c: Callee, s: &State) -> Res<()> {
        let own = &self.w.m.decls[self.id].sig;
        self.kept(s, own)?;
        let lost = match c {
            Callee::Func(f) => {
                let d = &self.w.m.decls[f];
                let (places, _) = A::args(d.sig.conv, &d.sig.params, if self.w.gives { &d.given } else { &[] });
                for (k, r) in places.iter().enumerate().filter_map(|(k, p)| if let Place::Reg(r) = p { Some((k, r.0)) } else { None }) {
                    self.look(r, s.regs[r as usize]).and_then(|()| self.wants(s, r, d.sig.params[k].ty, "gives")).map_err(|e| said(e, &format!("argument {k} of @{}: ", d.name)))?;
                }
                self.w.code.get(f.0 as usize).and_then(|c| c.as_ref()).map_or(A::lost(d.sig.conv), |c| A::told(c.clobbers))
            }
            _ => self.unknown_callees.iter().fold(u128::MAX, |all, s| all & A::lost(s.conv)),
        };
        let more = lost & !(A::told(self.code.clobbers)) & ((1 << A::COUNT) - 1) & !(1 << A::STACK);
        if more != 0 && c != Callee::Unknown {
            return wrong(format!("leaves for a function that destroys {}, and tells nobody", A::name(more.trailing_zeros() as u8)));
        }
        Ok(())
    }
}

fn said(e: Stop, before: &str) -> Stop {
    if let Stop::Wrong(e) = e { Stop::Wrong(format!("{before}{e}")) } else { e }
}

impl State {
    fn part(&self, k: (u32, i64)) -> Bits {
        self.parts.get(k).unwrap_or(Bits::ALL)
    }
    fn set_part(&mut self, k: (u32, i64), b: Bits) {
        if b == Bits::ALL { self.parts.remove(k) } else { self.parts.insert(k, b) }
    }
    fn stored(&self, b: u32, at: i64, bits: u32) -> Bits {
        let first = at.div_euclid(GRANULE) * GRANULE;
        let by = (at - first) as u32 * 8;
        let low = self.part((b, first));
        if by == 0 {
            return low;
        }
        if by + bits <= 64 {
            return low.right(by);
        }
        let high = self.part((b, first + GRANULE));
        low.right(by).over(high.left(64 - by), mask(64 - by))
    }
    fn store(&mut self, b: u32, at: i64, bytes: u32, v: Bits) {
        let first = at.div_euclid(GRANULE) * GRANULE;
        let mut k = first;
        while k < at + bytes as i64 {
            let (from, to) = (at.max(k), (at + bytes as i64).min(k + GRANULE));
            let m = mask((to - from) as u32 * 8) << ((from - k) * 8);
            let v = match from - at {
                0 => v.left((from - k) as u32 * 8),
                by if by < 8 => v.right(by as u32 * 8),
                _ => Bits::ALL,
            };
            let new = if m == !0 { v } else { v.over(self.part((b, k)), m) };
            self.set_part((b, k), new);
            k += GRANULE;
        }
    }
    fn still_asked(&mut self) {
        let written = std::mem::take(&mut self.regs.written);
        self.asked = self.asked.filter(|q| q.regs() & written == 0);
        self.shares.forget(written);
    }
    fn meet(&mut self, o: &State, slots: &Slots) -> bool {
        if self.is_never != o.is_never {
            let is_first = self.is_never;
            if is_first {
                self.clone_from(o);
            }
            return is_first;
        }
        fn put<T: PartialEq>(old: &mut T, new: T) -> bool {
            let is_new = *old != new;
            if is_new {
                *old = new;
            }
            is_new
        }
        self.still_asked();
        let same = self.asked.filter(|q| o.asked == Some(*q) && q.regs() & o.regs.written == 0);
        let (flags, carry) = (both(self.flags, o.flags), both(self.carry, o.carry));
        let mut changed = put(&mut self.flags, flags) | put(&mut self.carry, carry) | put(&mut self.asked, same) | self.shares.meet(&o.shares, o.regs.written);
        changed |= self.regs.meet(&o.regs, both) | self.bits.0.meet(&o.bits.0, Bits::meet);
        let lanes = match (self.lanes, o.lanes) {
            (a, b) if a == b => a,
            (Lanes::Unsaid(at), _) | (_, Lanes::Unsaid(at)) => Lanes::Unsaid(at),
            _ => Lanes::Varies,
        };
        changed |= put(&mut self.lanes, lanes);
        changed |= self.cells.meet(&o.cells, |_, a, b| Some(both(a?, b?)));
        let is_read = |k: At| slots.is_open(k.0, k.1) || !matches!(self.cells.get(k), Some(Nothing(_)) | None);
        changed |= self.parts.meet(&o.parts, |k, a, b| match (a, b) {
            (Some(a), Some(b)) => Some(a.meet(b)).filter(|x| *x != Bits::ALL),
            _ => a.or(b).map(|x| Bits::ALL.meet(x)).filter(|x| *x != Bits::ALL && is_read(k)),
        });
        changed
    }
    fn held_by(&mut self, r: u8) -> &mut Holds {
        if r == CARRY { &mut self.carry } else { &mut self.regs[r as usize] }
    }
    fn is_known(&mut self, r: u8, failed: bool) {
        let told = *self.held_by(r);
        if let Tells(call) = told {
            let settled = |h: &mut Holds| match *h {
                Of(c, err) if c == call => *h = if err == failed { Something } else { Nothing(call) },
                Tells(c) if c == call => *h = Number(failed as i64),
                _ => {}
            };
            self.regs.touched().for_each(|r| settled(&mut self.regs.held[r]));
            self.cells.change(settled);
        }
        match r {
            CARRY => self.carry = Number(failed as i64),
            r if !failed && told == Something => self.regs[r as usize] = Number(0),
            _ => {}
        }
    }
}
