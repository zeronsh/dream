use crate::act::{Act, CARRY, Callee, Cell, Do, FLAGS, Goes, Spot};
use dream_base::{FxHashMap, FxHashSet, par::par_map};
use dream_ir::{BinOp, Conv, Function, Inst, Module, Param, Sig, Term, Type, Value};
use dream_ir::{Callee as Called, FuncId};
use dream_obj::{Code, Os, Reloc, RelocKind, RelocTarget};
use dream_x64::abi::Place;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

pub type Relocs = FxHashMap<u32, Reloc>;

pub trait Arch {
    const COUNT: usize;
    const STACK: u8;
    const LINK: Option<u8>;
    const KEPT_OF_A_VECTOR: u8;
    fn is_vector(r: u8) -> bool;
    fn name(r: u8) -> String;
    fn act(code: &Code, relocs: &Relocs, at: u32) -> Result<Act, String>;
    fn args(conv: Conv, params: &[Param], given: &[u8]) -> (Vec<Place>, u32);
    fn results(conv: Conv, tys: &[Type]) -> Vec<u8>;
    fn lost(conv: Conv) -> u128;
    fn halves_kept(conv: Conv) -> u128;
    fn lost_in_system(os: Os) -> u128;
}

pub fn table(code: &Code, start: u32) -> Vec<u32> {
    let is_start = |at: u32| code.relocs.iter().any(|r| matches!(r.target, RelocTarget::Rodata(o) if (o as i64 + r.addend.max(0)) as u32 == at));
    let mut out = vec![];
    let mut at = start;
    while let Some(r) = code.rodata_relocs.iter().find(|r| r.offset == at) {
        let (RelocTarget::Code(to), RelocKind::Abs64) = (r.target, r.kind) else { break };
        if at != start && is_start(at) {
            break;
        }
        out.push((to as i64 + r.addend) as u32);
        at += 8;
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
    Frame(u32, i64),
    Bit(bool),
    Of(u32, bool),
    Back(u32),
}
use Holds::*;

const PER_TASK: usize = 16;
const NOBODY: u32 = u32::MAX;
const CALLERS: u32 = 0;
const RETURN: u8 = 125;
const GRANULE: i64 = 8;

#[derive(Clone, PartialEq)]
struct State {
    regs: Vec<Holds>,
    flags: Holds,
    carry: Holds,
    cells: BTreeMap<(u32, i64), Holds>,
}

fn both(a: Holds, b: Holds) -> Holds {
    match (a, b) {
        _ if a == b => a,
        (Nothing(at), _) | (_, Nothing(at)) => Nothing(at),
        (Caller(r) | HalfOfCaller(r), Caller(s) | HalfOfCaller(s)) if r == s => HalfOfCaller(r),
        _ => Something,
    }
}

pub struct Whole<'a> {
    pub m: &'a Module,
    pub code: &'a [Option<Code>],
    pub os: Os,
    pub gives: bool,
}

#[derive(Default, Debug, Clone)]
pub struct Told {
    pub followed: usize,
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
    places: Option<Vec<(i64, i64)>>,
    never: FxHashSet<(u32, bool)>,
    put_away: std::cell::Cell<Option<(Cell, Holds)>>,
    acts: BTreeMap<u32, Rc<Act>>,
    starts: BTreeSet<u32>,
    helps: bool,
    may_stray: bool,
    rooms: RefCell<FxHashMap<u32, i64>>,
    arch: std::marker::PhantomData<A>,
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

pub fn follow<A: Arch>(w: &Whole, id: FuncId) -> Result<(), Result<String, String>> {
    let Some(code) = w.code.get(id.0 as usize).and_then(|c| c.as_ref()) else { return Ok(()) };
    let done = One::<A>::new(w, id, code).and_then(|mut o| match o.run() {
        Err(Stop::Wrong(_)) if may_leave_a_slot(w.m, id) => {
            o.may_stray = true;
            o.never.clear();
            o.run().and_then(|()| unknown("it may reach past its own memory"))
        }
        r => r,
    });
    done.map_err(|e| match e {
        Stop::Wrong(s) => Ok(s),
        Stop::Unknown(s) => Err(s),
    })
}

fn may_leave_a_slot(m: &Module, id: FuncId) -> bool {
    let Some(f) = m.bodies[id].as_ref() else { return false };
    let is_known = |v: Value| f.as_iconst(v).is_some();
    let leaves = |p: Value, off: i32, bytes: u32| in_a_slot(f, p, off as i64).is_some_and(|(s, at)| at < 0 || at + bytes as i64 > f.slots.raw[s as usize].size as i64);
    let does = |i: &Inst| match *i {
        Inst::MemCopy(_, _, n, _) | Inst::MemMove(_, _, n, _) | Inst::MemSet(_, _, n, _) | Inst::MemEq(_, _, n) | Inst::MemCmp(_, _, n) => !is_known(n),
        Inst::MaskLoad(ty, _, p, off, _) => leaves(p, off, ty.bytes()),
        Inst::MaskStore(_, v, p, off, _) => leaves(p, off, f.ty(v).bytes()),
        Inst::Load(ty, p, off, _) => leaves(p, off, ty.bytes()),
        Inst::Store(v, p, off, _) => leaves(p, off, f.ty(v).bytes()),
        _ => false,
    };
    !f.slots.raw.is_empty() && f.blocks.iter().flat_map(|b| &b.insts).any(|i| does(&f.insts[*i].op))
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
    for (i, r) in par_map(w.m.decls.len(), PER_TASK, |i| follow::<A>(w, FuncId(i as u32))).into_iter().enumerate() {
        let id = FuncId(i as u32);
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
        let body = w.m.bodies[id].as_ref();
        let relocs: Relocs = code.relocs.iter().map(|r| (r.offset, *r)).collect();
        let mut acts = BTreeMap::new();
        let mut work = vec![0u32];
        while let Some(mut at) = work.pop() {
            while !acts.contains_key(&at) {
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
                let ends = matches!(act.goes, Goes::To(_) | Goes::Table(_) | Goes::Leave(_) | Goes::Return | Goes::End);
                acts.insert(at, Rc::new(act));
                if ends {
                    break;
                }
                at = next;
            }
        }
        let mut starts = BTreeSet::from([0]);
        for a in acts.values() {
            match &a.goes {
                Goes::To(to) | Goes::Resume(to) => _ = starts.insert(*to),
                Goes::Either { to, .. } => starts.extend([*to, a.end()]),
                Goes::Table(all) => starts.extend(all),
                _ => {}
            }
        }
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
        let (places, _) = A::args(decl.sig.conv, &decl.sig.params, if w.gives { &decl.given } else { &[] });
        let sizes = |f: &Function| {
            (code.slots.len() >= f.slots.raw.len()).then_some(())?;
            let known = code.slots.iter().enumerate().map(|(s, at)| Some((*at, f.slots.raw.get(s)?.size as i64)));
            known.collect::<Option<Vec<_>>>().map(|all| all.into_iter().filter_map(|(at, n)| Some((at? as i64, n))).collect::<Vec<_>>())
        };
        Ok(One { w, id, code, params: regs_of(&places), unknown_callees, places: body.and_then(sizes), never: FxHashSet::default(), put_away: Default::default(), starts, helps: false, may_stray: false, rooms: Default::default(), acts, arch: std::marker::PhantomData })
    }

    fn begin(&self) -> State {
        let mut regs: Vec<Holds> = (0..A::COUNT as u8).map(Caller).collect();
        regs[A::STACK as usize] = Frame(CALLERS, 0);
        let mut cells = BTreeMap::new();
        match A::LINK {
            None => _ = cells.insert((CALLERS, 0), Caller(RETURN)),
            Some(l) => regs[l as usize] = Caller(RETURN),
        }
        State { regs, flags: Nothing(NOBODY), carry: Nothing(NOBODY), cells }
    }

    fn run(&mut self) -> Res<()> {
        let s = self.begin();
        self.follow(0, s, None).map(|_| ())
    }
    fn follow(&mut self, first: u32, s: State, called: Option<(u32, Holds)>) -> Res<Option<State>> {
        let mut back: Option<State> = None;
        let mut leaders: BTreeMap<u32, State> = BTreeMap::from([(first, s)]);
        let mut work = BTreeSet::from([first]);
        while let Some(start) = work.pop_first() {
            let mut s = leaders[&start].clone();
            let mut at = start;
            let mut reach = |to: u32, s: State| -> Res<()> {
                let met = match leaders.get(&to) {
                    None => s,
                    Some(o) => {
                        let (a, b) = (o.regs[A::STACK as usize], s.regs[A::STACK as usize]);
                        if a != b {
                            return wrong(format!("at {to:#x} the stack is {a:?} on one way and {b:?} on another"));
                        }
                        let met = o.with(&s);
                        if met == *o {
                            return Ok(());
                        }
                        met
                    }
                };
                leaders.insert(to, met);
                work.insert(to);
                Ok(())
            };
            loop {
                let act = self.acts[&at].clone();
                let within = |e: Stop| if let Stop::Wrong(e) = e { Stop::Wrong(format!("{at:#x} [{}]: {e}", self.code.bytes[at as usize..act.end() as usize].iter().map(|b| format!("{b:02x}")).collect::<String>())) } else { e };
                self.act(&act, &mut s).map_err(within)?;
                let next = act.end();
                match &act.goes {
                    Goes::On => {}
                    Goes::To(to) => {
                        reach(*to, s)?;
                        break;
                    }
                    Goes::Either { to, if_carry } => {
                        let mut taken = s.clone();
                        let (is_taken, goes_on) = if_carry.map_or((true, true), |c| (self.may_be(&s, c), self.may_be(&s, !c)));
                        if let Some(c) = if_carry {
                            taken.is_known(*c);
                            s.is_known(!*c);
                        }
                        if is_taken {
                            reach(*to, taken)?;
                        }
                        if goes_on {
                            reach(next, s)?;
                        }
                        break;
                    }
                    Goes::Table(all) => {
                        if all.is_empty() {
                            return wrong(format!("{at:#x}: a table without places"));
                        }
                        all.iter().try_for_each(|to| reach(*to, s.clone()))?;
                        break;
                    }
                    Goes::Resume(to) => {
                        let mut t = s.clone();
                        t.regs.iter_mut().enumerate().filter(|r| r.0 != A::STACK as usize).for_each(|r| *r.1 = Nothing(at));
                        (t.flags, t.carry) = (Nothing(at), Nothing(at));
                        reach(*to, t)?;
                    }
                    Goes::Call(Callee::Here(to)) if *to != 0 => match self.helps(at, next, *to, s)? {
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
                    Goes::LeaveIf { to, if_carry } => {
                        let mut taken = s.clone();
                        if let Some(c) = if_carry {
                            taken.is_known(*c);
                            s.is_known(!*c);
                        }
                        self.leaves(*to, &taken).map_err(within)?;
                    }
                    Goes::System => {
                        let lost = A::lost_in_system(self.w.os);
                        regs(lost).for_each(|r| s.regs[r as usize] = Nothing(at));
                        s.flags = Something;
                    }
                    Goes::Return if called.is_some() => {
                        let (Some((to, stack)), Frame(b, off)) = (called, s.regs[A::STACK as usize]) else { return wrong(format!("{at:#x}: goes back on a stack nobody knows")) };
                        if Frame(b, off) != stack || s.cells.get(&(b, off)) != Some(&Back(to)) {
                            return wrong(format!("{at:#x}: does not go back to where it was called"));
                        }
                        self.set(&mut s, A::STACK, Frame(b, off + 8))?;
                        back = Some(back.map_or_else(|| s.clone(), |o| o.with(&s)));
                        break;
                    }
                    Goes::Return => {
                        self.returns(&s).map_err(within)?;
                        break;
                    }
                    Goes::End => break,
                }
                if self.starts.contains(&next) {
                    reach(next, s)?;
                    break;
                }
                at = next;
            }
        }
        Ok(back)
    }
    fn helps(&mut self, at: u32, next: u32, to: u32, mut s: State) -> Res<Option<State>> {
        let Frame(b, sp) = s.regs[A::STACK as usize] else { return unknown("a call on a stack nobody knows") };
        if A::LINK.is_some() {
            return unknown("a call within the function");
        }
        self.put(&mut s, b, sp - 8, 8, Back(next))?;
        self.set(&mut s, A::STACK, Frame(b, sp - 8))?;
        self.helps = true;
        let after = self.follow(to, s, Some((next, Frame(b, sp - 8)))).map_err(|e| said(e, &format!("called at {at:#x}: ")));
        self.helps = false;
        after
    }

    fn why(&self, at: u32) -> String {
        if at == NOBODY {
            return "nobody has given it a value".into();
        }
        match self.acts.get(&at).map(|a| &a.goes) {
            Some(Goes::Call(Callee::Func(f))) => format!("the call of @{} at {at:#x} destroys it", self.w.m.decls[*f].name),
            Some(Goes::Call(_)) => format!("the call at {at:#x} destroys it"),
            _ => format!("{at:#x} destroys it"),
        }
    }
    fn is_given(&self, x: u8) -> bool {
        x != RETURN && self.params >> x & 1 != 0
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
    fn is_in_a_slot(&self, off: i64) -> bool {
        self.places.as_ref().is_some_and(|p| p.iter().any(|(at, n)| (*at..at + n).contains(&off)))
    }
    fn is_open(&self, b: u32, off: i64) -> bool {
        let incoming = if A::LINK.is_none() { 8 } else { 0 };
        b != CALLERS || off >= incoming || self.places.is_none() || self.is_in_a_slot(off)
    }
    fn held(&self, s: &State, b: u32, at: i64, bytes: u8) -> Holds {
        let first = at.div_euclid(GRANULE) * GRANULE;
        if b == CALLERS && bytes > 8 && self.is_in_a_slot(at) {
            return Something;
        }
        let mut all = vec![];
        let mut k = first;
        while k < at + bytes as i64 {
            all.push(match s.cells.get(&(b, k)) {
                Some(h) => *h,
                None if self.is_open(b, k) => Something,
                None => Nothing(NOBODY),
            });
            k += GRANULE;
        }
        if let Some(n) = all.iter().find(|h| matches!(h, Nothing(_))) {
            return *n;
        }
        match all[0] {
            h if at == first && bytes == 8 => h,
            Caller(r) if at == first && A::is_vector(r) && bytes >= A::KEPT_OF_A_VECTOR && all[1..].iter().take(1).all(|h| *h == RestOfCaller(r)) => HalfOfCaller(r),
            h @ (Caller(_) | HalfOfCaller(_)) if at == first && bytes >= 8 => h,
            _ => {
                let of_caller = |h: &Holds| if let Caller(r) | HalfOfCaller(r) | RestOfCaller(r) = h { Some(*r) } else { None };
                all.iter().filter_map(of_caller).max_by_key(|r| !self.is_given(*r)).map_or(Something, RestOfCaller)
            }
        }
    }
    fn put(&self, s: &mut State, b: u32, at: i64, bytes: u8, h: Holds) -> Res<()> {
        if b == CALLERS && A::LINK.is_none() && at < 8 && at + bytes as i64 > 0 && !self.may_stray {
            return wrong("overwrites the way back".into());
        }
        if !self.may_stray && self.rooms.borrow().get(&b).is_some_and(|room| at + bytes as i64 > *room) {
            return wrong(format!("writes at {at}, above its own part of the stack"));
        }
        let first = at.div_euclid(GRANULE) * GRANULE;
        let mut k = first;
        while k < at + bytes as i64 {
            let whole = k >= at && k + GRANULE <= at + bytes as i64;
            let part = match h {
                _ if self.may_stray && b == CALLERS && !self.is_in_a_slot(k) && matches!(s.cells.get(&(b, k)), Some(Caller(_) | HalfOfCaller(_) | RestOfCaller(_))) => s.cells[&(b, k)],
                Nothing(_) if whole || matches!(s.cells.get(&(b, k)), Some(Nothing(_)) | None) => h,
                Nothing(_) => Something,
                _ if !whole => Something,
                Caller(r) | HalfOfCaller(r) if k != at => RestOfCaller(r),
                h if k == at && (bytes == 8 || matches!(h, Caller(_) | HalfOfCaller(_))) => h,
                _ => Something,
            };
            s.cells.insert((b, k), part);
            k += GRANULE;
        }
        Ok(())
    }

    fn set(&self, s: &mut State, r: u8, h: Holds) -> Res<()> {
        match r {
            FLAGS => s.flags = h,
            CARRY => s.carry = h,
            r if r == A::STACK => match h {
                Frame(b, off) => {
                    s.regs[r as usize] = h;
                    let below = s.cells.range((b, i64::MIN)..(b, off)).map(|c| *c.0).collect::<Vec<_>>();
                    below.iter().for_each(|k| _ = s.cells.remove(k));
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

    fn act(&self, act: &Act, s: &mut State) -> Res<()> {
        let at = act.at;
        for d in &act.does {
            match *d {
                Do::Read(r) => self.look(r, self.get(s, r))?,
                Do::Merge(_) => {}
                Do::Set(r) => self.set(s, r, Something)?,
                Do::Part(r) => s.regs[r as usize] = Something,
                Do::Know(r, b) => self.set(s, r, Bit(b))?,
                Do::Shorten(r) => {
                    if let Caller(x) = s.regs[r as usize] {
                        s.regs[r as usize] = HalfOfCaller(x);
                    }
                }
                Do::Exchange(a, b) => {
                    let (x, y) = (s.regs[a as usize], s.regs[b as usize]);
                    self.set(s, a, y)?;
                    self.set(s, b, x)?;
                }
                Do::Add { to, from, by } => {
                    let h = match s.regs[from as usize] {
                        Frame(b, off) => Frame(b, off + by),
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
                Do::Align(r, _) => {
                    if let Frame(b, off) = s.regs[r as usize] {
                        let must_stay = !A::lost(self.w.m.decls[self.id].sig.conv);
                        let above = s.cells.range((b, off)..=(b, i64::MAX)).find(|c| matches!(c.1, Caller(r) | HalfOfCaller(r) | RestOfCaller(r) if *r == RETURN || must_stay >> r & 1 != 0));
                        self.rooms.borrow_mut().extend(above.map(|c| (at + 1, c.0.1 - off)));
                    }
                    self.set(s, r, Frame(at + 1, 0))?;
                }
                Do::Look { at: c, bytes } => {
                    if let Some((b, off)) = self.place(s, c).filter(|_| c.base == A::STACK && !self.may_stray) {
                        match self.held(s, b, off, bytes) {
                            Nothing(why) => return wrong(format!("reads a place of the stack ({off}), but {}", self.why(why))),
                            Caller(x) | HalfOfCaller(x) | RestOfCaller(x) if off < 0 && !self.is_given(x) => return wrong(format!("computes with a register of the caller that was put on the stack at {off}")),
                            _ => {}
                        }
                    }
                }
                Do::Fill { at: c, bytes } => {
                    if let Some((b, off)) = self.place(s, c) {
                        self.put(s, b, off, bytes, Something)?;
                    }
                }
                Do::Move { to, from, bytes } => {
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
                                (Caller(x) | HalfOfCaller(x), Spot::Reg(r)) if x == r => Caller(x),
                                (_, Spot::Reg(_)) if self.may_stray && !self.is_in_a_slot(off) && bytes != 8 => Something,
                                (Nothing(_), Spot::Reg(_)) if self.may_stray && !self.is_in_a_slot(off) => Something,
                                (h, _) if c.base == A::STACK || matches!(h, Frame(..)) => h,
                                _ => Something,
                            },
                            None => {
                                self.look(c.base, s.regs[c.base as usize])?;
                                Something
                            }
                        },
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
                                Caller(x) if A::is_vector(r) && bytes > 8 && A::is_vector(x) && bytes <= 16 => HalfOfCaller(x),
                                Caller(x) if A::is_vector(r) != A::is_vector(x) && x != RETURN => Something,
                                h => h,
                            };
                            self.set(s, r, h)?;
                        }
                        Spot::Cell(c) => match self.place(s, c) {
                            Some((b, off)) => self.put(s, b, off, bytes, h)?,
                            None => {
                                self.look(c.base, s.regs[c.base as usize])?;
                                if let Frame(..) = h {
                                    self.put_away.set(Some((c, h)));
                                }
                                let r = if let Spot::Reg(r) = from { r } else { c.base };
                                self.look(r, h)?;
                            }
                        },
                    }
                }
            }
        }
        Ok(())
    }

    fn given(&self, s: &State, sig: &Sig, given: &[u8], who: &str) -> Res<()> {
        let (places, _) = A::args(sig.conv, &sig.params, if self.w.gives { given } else { &[] });
        for (k, (p, param)) in places.iter().zip(&sig.params).enumerate() {
            match p {
                Place::Reg(r) => self.look(r.0, s.regs[r.0 as usize]).map_err(|e| said(e, &format!("argument {k} of {who}: ")))?,
                Place::Stack(o) => {
                    let Frame(b, sp) = s.regs[A::STACK as usize] else { continue };
                    if let Nothing(at) = self.held(s, b, sp + *o as i64, param.ty.bytes().min(64) as u8) {
                        return wrong(format!("argument {k} of {who} is not on the stack: {}", self.why(at)));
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
                let lost = self.w.code.get(f.0 as usize).and_then(|c| c.as_ref()).map_or(A::lost(d.sig.conv), |c| c.clobbers as u128);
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
        let below = s.cells.range((base, i64::MIN)..(base, sp)).map(|c| *c.0).collect::<Vec<_>>();
        below.iter().for_each(|k| _ = s.cells.remove(k));
        if known {
            let (_, room) = A::args(sigs[0].conv, &sigs[0].params, &[]);
            (0..room as i64).step_by(8).for_each(|k| _ = s.cells.insert((base, sp + k), Nothing(at)));
        }
        let kept: u128 = sigs.iter().fold(u128::MAX, |all, s| all & A::halves_kept(s.conv));
        for r in regs(lost).filter(|r| (*r as usize) < A::COUNT && *r != A::STACK) {
            let old = s.regs[r as usize];
            s.regs[r as usize] = match old {
                Caller(x) | HalfOfCaller(x) if kept >> r & 1 != 0 => HalfOfCaller(x),
                Something if kept >> r & 1 != 0 => Something,
                _ => Nothing(at),
            };
        }
        s.flags = Nothing(at);
        s.carry = Nothing(at);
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
                    s.carry = Of(at, true);
                }
                Some(errs) => {
                    set(s, results, Something);
                    set(s, A::results(sig.conv, errs), Something);
                    s.carry = Something;
                }
                None => set(s, results, Something),
            }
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

    fn may_be(&self, s: &State, carry: bool) -> bool {
        !matches!(s.carry, Of(call, _) if self.never.contains(&(call, carry)))
    }
    fn kept(&self, s: &State, own: &Sig) -> Res<()> {
        let stack = s.regs[A::STACK as usize];
        let at = match stack {
            Frame(CALLERS, at) if at == 0 || own.conv == Conv::Chain => at,
            _ => return wrong(format!("leaves with the stack pointer at {stack:?}")),
        };
        let back = match A::LINK {
            None => s.cells.get(&(CALLERS, at)).copied().unwrap_or(Nothing(NOBODY)),
            Some(l) => s.regs[l as usize],
        };
        if back != Caller(RETURN) {
            return wrong(format!("the way back is lost: {back:?}"));
        }
        let halves = A::halves_kept(own.conv);
        for r in (0..A::COUNT as u8).filter(|r| *r != A::STACK && Some(*r) != A::LINK) {
            let h = s.regs[r as usize];
            let told = self.code.clobbers as u128 >> r & 1 != 0;
            if !told && h != Caller(r) {
                return wrong(format!("leaves something else in {} than its caller had there, and tells nobody", A::name(r)));
            }
            if halves >> r & 1 != 0 && h != Caller(r) && h != HalfOfCaller(r) {
                return wrong(format!("does not give back {}", A::name(r)));
            }
        }
        let must = !A::lost(own.conv) & ((1 << A::COUNT) - 1) & !(1 << A::STACK);
        let told = self.code.clobbers as u128 & must;
        if told != 0 {
            return wrong(format!("tells that it destroys {}, which it must keep", A::name(told.trailing_zeros() as u8)));
        }
        Ok(())
    }

    fn returns(&self, s: &State) -> Res<()> {
        let sig = &self.w.m.decls[self.id].sig;
        self.kept(s, sig)?;
        let ok = A::results(sig.conv, &sig.rets);
        let needed: Vec<u8> = match (&sig.errs, s.carry) {
            (None, _) => ok,
            (Some(_), Bit(false)) => ok,
            (Some(errs), Bit(true)) => A::results(sig.conv, errs),
            (Some(_), Nothing(at)) => return wrong(format!("returns without telling whether it failed: {}", self.why(at))),
            (Some(errs), _) => {
                let errs = A::results(sig.conv, errs);
                ok.into_iter().filter(|r| errs.contains(r)).collect()
            }
        };
        needed.into_iter().try_for_each(|r| self.look(r, s.regs[r as usize]).map_err(|e| said(e, "result: ")))
    }

    fn leaves(&self, c: Callee, s: &State) -> Res<()> {
        let own = &self.w.m.decls[self.id].sig;
        self.kept(s, own)?;
        let lost = match c {
            Callee::Func(f) => {
                let d = &self.w.m.decls[f];
                let (places, _) = A::args(d.sig.conv, &d.sig.params, if self.w.gives { &d.given } else { &[] });
                for (k, r) in places.iter().enumerate().filter_map(|(k, p)| if let Place::Reg(r) = p { Some((k, r.0)) } else { None }) {
                    self.look(r, s.regs[r as usize]).map_err(|e| said(e, &format!("argument {k} of @{}: ", d.name)))?;
                }
                self.w.code.get(f.0 as usize).and_then(|c| c.as_ref()).map_or(A::lost(d.sig.conv), |c| c.clobbers as u128)
            }
            _ => self.unknown_callees.iter().fold(u128::MAX, |all, s| all & A::lost(s.conv)),
        };
        let more = lost & !(self.code.clobbers as u128) & ((1 << A::COUNT) - 1) & !(1 << A::STACK);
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
    fn with(&self, o: &State) -> State {
        State {
            regs: self.regs.iter().zip(&o.regs).map(|(a, b)| both(*a, *b)).collect(),
            flags: both(self.flags, o.flags),
            carry: both(self.carry, o.carry),
            cells: self.cells.iter().filter_map(|(k, a)| Some((*k, both(*a, *o.cells.get(k)?)))).collect(),
        }
    }
    fn is_known(&mut self, carry: bool) {
        if let Of(call, _) = self.carry {
            let settled = |h: &mut Holds| {
                if let Of(c, err) = *h
                    && c == call
                {
                    *h = if err == carry { Something } else { Nothing(call) };
                }
            };
            self.regs.iter_mut().for_each(settled);
            self.cells.values_mut().for_each(settled);
        }
        self.carry = Bit(carry);
    }
}
