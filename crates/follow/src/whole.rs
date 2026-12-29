use crate::act::{Act, CARRY, Callee, Cell, Do, FLAGS, Goes, LANES_OF, Spot};
use crate::bits::{Bits, FLAGS_AT, In, Of, Wide, made, mask};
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

pub fn table(code: &Code, start: u32) -> Vec<u32> {
    let is_start = |at: u32| code.relocs.iter().any(|r| matches!(r.target, RelocTarget::Rodata(o) if (o as i64 + r.addend.max(0)) as u32 == at));
    let mut out = vec![];
    let mut at = start;
    while let Some(r) = code.rodata_relocs.iter().find(|r| r.offset == at) {
        let RelocTarget::Code(to) = r.target else { break };
        if at != start && is_start(at) {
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
    Frame(u32, i64),
    Number(i64),
    Of(u32, bool),
    Tells(u32),
    Table(u32),
    InTable(u32),
    Back(u32),
}
use Holds::*;

const PER_TASK: usize = 16;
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

#[derive(Clone, PartialEq)]
struct State {
    regs: Vec<Holds>,
    flags: Holds,
    carry: Holds,
    cells: BTreeMap<(u32, i64), Holds>,
    bits: Vec<Bits>,
    parts: BTreeMap<(u32, i64), Bits>,
    lanes: Lanes,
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
    pub asked: Option<(FuncId, u32)>,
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

pub const REACHED: &str = "is reached";

pub fn follow<A: Arch>(w: &Whole, id: FuncId) -> Result<(), Result<String, String>> {
    let Some(code) = w.code.get(id.0 as usize).and_then(|c| c.as_ref()) else { return Ok(()) };
    let done = One::<A>::new(w, id, code).and_then(|mut o| match o.run() {
        Err(Stop::Wrong(why)) if why != REACHED && may_leave_a_slot(w.m, id) => {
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
    let Some(f) = m.bodies.raw.get(id.0 as usize).and_then(|b| b.as_ref()) else { return false };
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
        let body = w.m.bodies.raw.get(id.0 as usize).and_then(|b| b.as_ref());
        let relocs: Relocs = code.relocs.iter().map(|r| (r.offset, *r)).collect();
        let mut acts = BTreeMap::new();
        let mut starts = BTreeSet::from([0]);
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
                for d in &act.does {
                    if let Do::Place { at, .. } = d {
                        let places = A::table_at(code, *at);
                        starts.extend(&places);
                        work.extend(places);
                    }
                }
                let ends = matches!(act.goes, Goes::To(_) | Goes::Table(_) | Goes::Through(_) | Goes::Leave(_) | Goes::Return | Goes::End);
                acts.insert(at, Rc::new(act));
                if ends {
                    break;
                }
                at = next;
            }
        }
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
        let (params, given) = A::args(decl.sig.conv, &decl.sig.params, if w.gives { &decl.given } else { &[] });
        let params = regs_of(&params);
        let room = if A::LINK.is_none() { 8 } else { 0 } + if decl.sig.conv == Conv::Chain { A::CHAIN_STACK } else { given } as i64;
        let places = body.filter(|_| code.knows_slots).map(|_| code.slots.iter().flatten().map(|(at, size)| (*at as i64, *size as i64)).collect());
        Ok(One { w, id, code, params, unknown_callees, places, never: FxHashSet::default(), put_away: Default::default(), starts, helps: false, may_stray: false, rooms: RefCell::new(FxHashMap::from_iter([(CALLERS, room)])), acts, arch: std::marker::PhantomData })
    }

    fn begin(&self) -> State {
        let mut regs: Vec<Holds> = (0..A::COUNT as u8).map(Caller).collect();
        regs[A::STACK as usize] = Frame(CALLERS, 0);
        let mut cells = BTreeMap::new();
        match A::LINK {
            None => _ = cells.insert((CALLERS, 0), Caller(RETURN)),
            Some(l) => regs[l as usize] = Caller(RETURN),
        }
        let mut bits = vec![Bits::ALL; FLAGS_AT as usize + 1];
        let mut parts = BTreeMap::new();
        let decl = &self.w.m.decls[self.id];
        let (places, _) = A::args(decl.sig.conv, &decl.sig.params, if self.w.gives { &decl.given } else { &[] });
        let mut packed = vec![];
        for (p, param) in places.iter().zip(&decl.sig.params).filter(|p| p.1.ty.is_gpr()) {
            match p {
                Place::Reg(r) => bits[r.0 as usize] = A::given_bits(param.ty),
                Place::Stack(o) => {
                    let at = *o as i64 + if A::LINK.is_none() { 8 } else { 0 };
                    if at % GRANULE == 0 {
                        parts.insert((CALLERS, at), A::given_bits(param.ty));
                    } else {
                        packed.push((at, param.ty));
                    }
                }
            }
        }
        let mut s = State { regs, flags: Nothing(NOBODY), carry: Nothing(NOBODY), cells, bits, parts, lanes: Lanes::Unsaid(NOBODY) };
        packed.into_iter().for_each(|(at, ty)| s.store(CALLERS, at, ty.bytes(), A::given_bits(ty)));
        s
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
                if self.w.asked == Some((self.id, at)) {
                    return wrong(REACHED.into());
                }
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
                    Goes::Grows { until } => {
                        let end = s.regs[*until as usize];
                        let (Frame(a, _), Frame(b, _)) = (end, s.regs[A::STACK as usize]) else { return unknown("a loop that moves the stack") };
                        if a != b {
                            return wrong(format!("{at:#x}: the stack grows until it is another one"));
                        }
                        self.set(&mut s, A::STACK, end)?;
                    }
                    Goes::Either { to, when, only } => {
                        let mut taken = s.clone();
                        let (is_taken, goes_on) = when.map_or((true, true), |(r, c)| (self.may_be(&s, r, c), self.may_be(&s, r, !c)));
                        let known = only.and_then(|o| if let (Number(a), Number(b)) = (s.regs[o.a as usize], s.regs[o.b as usize]) { Some((o.is)(a, b)) } else { None });
                        if let Some((r, c)) = *when {
                            taken.is_known(r, c);
                            s.is_known(r, !c);
                        }
                        let (is_taken, goes_on) = (is_taken && known != Some(false), goes_on && known != Some(true));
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
                    Goes::Through(r) => {
                        match s.regs[*r as usize] {
                            InTable(t) => A::table_at(self.code, t).iter().try_for_each(|to| reach(*to, s.clone()))?,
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
                        t.regs.iter_mut().enumerate().filter(|r| stays >> r.0 & 1 == 0).for_each(|r| *r.1 = Nothing(at));
                        (t.flags, t.carry, t.lanes) = (Nothing(at), Nothing(at), Lanes::Unsaid(at));
                        let Frame(b, off) = t.regs[A::STACK as usize] else { return unknown("a switch from a stack nobody knows") };
                        self.set(&mut t, A::STACK, Frame(b, off + A::RESUMES_ABOVE))?;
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
                    Goes::LeaveIf { to, when } => {
                        let mut taken = s.clone();
                        if let Some((r, c)) = *when {
                            taken.is_known(r, c);
                            s.is_known(r, !c);
                        }
                        self.leaves(*to, &taken).map_err(within)?;
                    }
                    Goes::System => {
                        let lost = A::lost_in_system(self.w.os);
                        regs(lost).for_each(|r| s.regs[r as usize] = Nothing(at));
                        s.flags = Something;
                        s.lanes = Lanes::Unsaid(at);
                    }
                    Goes::Return if called.is_some() => {
                        let (Some((to, stack)), Frame(b, off)) = (called, s.regs[A::STACK as usize]) else { return wrong(format!("{at:#x}: goes back on a stack nobody knows")) };
                        let way = A::LINK.map_or_else(|| s.cells.get(&(b, off)).copied(), |l| Some(s.regs[l as usize]));
                        if Frame(b, off) != stack || way != Some(Back(to)) {
                            return wrong(format!("{at:#x}: does not go back to where it was called"));
                        }
                        if A::LINK.is_none() {
                            self.set(&mut s, A::STACK, Frame(b, off + 8))?;
                        }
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
                s.bits.iter_mut().zip(before).filter(|(now, before)| *now != before).for_each(|(now, _)| *now = Bits::signed(32));
                s
            })
        })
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
                None if self.is_open(b, k.max(at)) => Something,
                None => Nothing(NOBODY),
            });
            k += GRANULE;
        }
        if let Some(n) = all.iter().find(|h| matches!(h, Nothing(_))) {
            return *n;
        }
        match all[0] {
            h if at == first && bytes == 8 => h,
            Caller(r) if at == first && A::is_vector(r) && bytes >= A::KEPT_OF_A_VECTOR && all[1..].iter().take(1).all(|h| *h == RestOfCaller(r)) => if bytes >= A::WHOLE_VECTOR { Caller(r) } else { HalfOfCaller(r) },
            h @ (Caller(_) | HalfOfCaller(_)) if at == first && bytes >= 8 => h,
            _ => {
                let of_caller = |h: &Holds| if let Caller(r) | HalfOfCaller(r) | RestOfCaller(r) = h { Some(*r) } else { None };
                all.iter().filter_map(of_caller).max_by_key(|r| !self.is_given(*r)).map_or(Something, RestOfCaller)
            }
        }
    }
    fn below(&self) -> i64 {
        if A::LINK.is_none() && self.w.os != Os::Windows { 128 } else { 0 }
    }
    fn put(&self, s: &mut State, b: u32, at: i64, bytes: u8, h: Holds, v: Bits) -> Res<()> {
        if b == CALLERS && A::LINK.is_none() && at < 8 && at + bytes as i64 > 0 && !self.may_stray {
            return wrong("overwrites the way back".into());
        }
        if !self.may_stray && self.rooms.borrow().get(&b).is_some_and(|room| at + bytes as i64 > *room) {
            return wrong(format!("writes at {at}, above its own part of the stack"));
        }
        if !self.may_stray && matches!(s.regs[A::STACK as usize], Frame(c, sp) if c == b && at < sp - self.below()) {
            return wrong(format!("writes at {at}, below the end of the stack"));
        }
        let first = at.div_euclid(GRANULE) * GRANULE;
        let mut k = first;
        while k < at + bytes as i64 {
            let whole = k >= at && k + GRANULE <= at + bytes as i64;
            if !whole && !self.is_open(b, k.max(at)) && matches!(s.cells.get(&(b, k)), Some(Nothing(_)) | None) {
                s.set_part((b, k), Bits::NONE);
            }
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
        s.store(b, at, bytes as u32, v);
        Ok(())
    }

    fn set(&self, s: &mut State, r: u8, h: Holds) -> Res<()> {
        s.bits[if r >= FLAGS { FLAGS_AT } else { r } as usize] = if let Number(n) = h { Bits::of(n as u64) } else { Bits::ALL };
        match r {
            FLAGS => s.flags = h,
            CARRY => s.carry = h,
            r if r == A::STACK => match h {
                Frame(b, off) => {
                    s.regs[r as usize] = h;
                    let below = s.cells.range((b, i64::MIN)..(b, off)).map(|c| *c.0).collect::<Vec<_>>();
                    below.iter().for_each(|k| _ = s.cells.remove(k));
                    s.parts.retain(|k, _| k.0 != b || k.1 >= off);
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

    fn align(&self, s: &mut State, at: u32, r: u8, b: u32, off: i64) -> Res<()> {
        let must_stay = !A::lost(self.w.m.decls[self.id].sig.conv);
        let from = if let Frame(c, sp) = s.regs[A::STACK as usize] && c == b { off.min(sp) } else { off };
        let above = s.cells.range((b, from)..=(b, i64::MAX)).find(|c| matches!(c.1, Caller(r) | HalfOfCaller(r) | RestOfCaller(r) if *r == RETURN || must_stay >> r & 1 != 0));
        self.rooms.borrow_mut().extend(above.map(|c| (at + 1, c.0.1 - off)));
        self.set(s, r, Frame(at + 1, 0))
    }
    fn act(&self, act: &Act, s: &mut State) -> Res<()> {
        let at = act.at;
        let mut results: Vec<(u8, Bits)> = vec![];
        for w in &act.wide {
            match *w {
                Wide::Make { to, how, a, b, bits, after } => results.push((to, made(how, a, b, bits, after, |x| self.bits_of(s, x)))),
                Wide::More { to, a, bits, after } => {
                    let Some(k) = results.iter().rposition(|r| r.0 == to) else { continue };
                    results[k].1 = results[k].1.more(a.get(|x| self.bits_of(s, x), bits), bits, after);
                }
                Wide::Ask { of, bits, mask, signed, what } => self.ask(s, of, bits, mask, signed, what)?,
            }
        }
        for d in &act.does {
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
                Do::Round { to, a, b } => match (self.get(s, a), self.get(s, b)) {
                    (Frame(f, off), Number(n)) if to == A::STACK && n < 0 => self.align(s, act.at, to, f, off)?,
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
                    let (p, q) = (s.bits[a as usize], s.bits[b as usize]);
                    self.set(s, a, y)?;
                    self.set(s, b, x)?;
                    (s.bits[a as usize], s.bits[b as usize]) = (q, p);
                }
                Do::Add { to, from, by } => {
                    let h = match s.regs[from as usize] {
                        Frame(b, off) => Frame(b, off.wrapping_add(by)),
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
                    let v = s.bits[r as usize];
                    match self.place(s, c) {
                        Some((b, off)) => self.put(s, b, off, bytes, Something, v)?,
                        None => self.ask(s, In::reg(r), 64, mask(bytes as u32 * 8), false, "gives memory")?,
                    }
                }
                Do::Short { to, from, bytes, signed } => {
                    let (Spot::Reg(r), Spot::Cell(c)) = (to, from) else { continue };
                    let v = self.place(s, c).map_or(Bits::ALL, |(b, off)| s.stored(b, off, bytes as u32 * 8));
                    self.act(&Act { at, len: act.len, does: vec![Do::Look { at: c, bytes }, Do::Set(r)], wide: vec![], goes: Goes::On }, s)?;
                    let bits = bytes as u32 * 8;
                    s.bits[r as usize] = if signed == 0 { v.cut(bits) } else { v.sign(bits).cut(signed as u32) };
                }
                Do::Look { at: c, bytes } => {
                    let Some(bytes) = s.lanes.bytes(bytes) else { continue };
                    if let Some((b, off)) = self.place(s, c).filter(|_| c.base == A::STACK && !self.may_stray) {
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
                                (_, Spot::Reg(_)) if self.may_stray && !self.is_in_a_slot(off) && bytes != 8 => Something,
                                (Nothing(_) | Caller(_) | HalfOfCaller(_) | RestOfCaller(_), Spot::Reg(_)) if self.may_stray && !(self.is_in_a_slot(off) && self.is_in_a_slot(off + bytes as i64 - 1)) => Something,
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
                        Spot::Reg(r) => s.bits[r as usize],
                        Spot::Cell(c) => self.place(s, c).map_or(Bits::ALL, |(b, off)| s.stored(b, off, bytes.min(8) as u32 * 8)),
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
                            s.bits[r as usize] = match (h, from) {
                                (Number(_), _) => s.bits[r as usize],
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
        for (r, v) in results.into_iter().filter(|r| r.0 == FLAGS_AT || !matches!(s.regs[r.0 as usize], Number(_))) {
            s.bits[r as usize] = v;
        }
        Ok(())
    }
    fn bits_of(&self, s: &State, of: Of) -> Bits {
        match of {
            Of::Reg(r) => s.bits[r as usize],
            Of::Number(n) => Bits::of(n),
            Of::Cell(c, bytes) => self.place(s, c).map_or(Bits::ALL, |(b, off)| s.stored(b, off, bytes as u32 * 8)),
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
        if signed && v.same == 63 {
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
        let below = s.cells.range((base, i64::MIN)..(base, sp)).map(|c| *c.0).collect::<Vec<_>>();
        below.iter().for_each(|k| _ = s.cells.remove(k));
        s.parts.retain(|k, _| k.0 != base || k.1 >= sp);
        if known {
            let (_, room) = A::args(sigs[0].conv, &sigs[0].params, &[]);
            (0..room as i64).step_by(8).for_each(|k| {
                s.cells.insert((base, sp + k), Nothing(at));
                s.parts.remove(&(base, sp + k));
            });
        }
        let kept: u128 = sigs.iter().fold(u128::MAX, |all, s| all & A::halves_kept(s.conv));
        for r in regs(lost).filter(|r| (*r as usize) < A::COUNT && *r != A::STACK) {
            let old = s.regs[r as usize];
            s.bits[r as usize] = Bits::ALL;
            s.regs[r as usize] = match old {
                Caller(x) | HalfOfCaller(x) if kept >> r & 1 != 0 => HalfOfCaller(x),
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
            let old = s.bits[r as usize];
            s.bits[r as usize] = if lost >> r & 1 != 0 { b } else if given >> r & 1 != 0 { old.or_as_well(b) } else { old };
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
            None => s.cells.get(&(CALLERS, at)).copied().unwrap_or(Nothing(NOBODY)),
            Some(l) => s.regs[l as usize],
        };
        if back != Caller(RETURN) {
            return wrong(format!("the way back is lost: {back:?}"));
        }
        let halves = A::halves_kept(own.conv);
        for r in (0..A::COUNT as u8).filter(|r| *r != A::STACK && Some(*r) != A::LINK) {
            let h = s.regs[r as usize];
            let told = A::told(self.code.clobbers) >> r & 1 != 0;
            if !told && h != Caller(r) {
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
        self.parts.get(&k).copied().unwrap_or(Bits::ALL)
    }
    fn set_part(&mut self, k: (u32, i64), b: Bits) {
        if b == Bits::ALL { _ = self.parts.remove(&k) } else { _ = self.parts.insert(k, b) }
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
    fn with(&self, o: &State) -> State {
        State {
            regs: self.regs.iter().zip(&o.regs).map(|(a, b)| both(*a, *b)).collect(),
            flags: both(self.flags, o.flags),
            carry: both(self.carry, o.carry),
            lanes: match (self.lanes, o.lanes) {
                (a, b) if a == b => a,
                (Lanes::Unsaid(at), _) | (_, Lanes::Unsaid(at)) => Lanes::Unsaid(at),
                _ => Lanes::Varies,
            },
            cells: self.cells.iter().filter_map(|(k, a)| Some((*k, both(*a, *o.cells.get(k)?)))).collect(),
            bits: self.bits.iter().zip(&o.bits).map(|(a, b)| a.with(*b)).collect(),
            parts: self.parts.keys().chain(o.parts.keys()).map(|k| (*k, self.part(*k).with(o.part(*k)))).filter(|p| p.1 != Bits::ALL).collect(),
        }
    }
    fn is_known(&mut self, r: u8, failed: bool) {
        let told = if r == CARRY { self.carry } else { self.regs[r as usize] };
        if let Tells(call) = told {
            let settled = |h: &mut Holds| match *h {
                Of(c, err) if c == call => *h = if err == failed { Something } else { Nothing(call) },
                Tells(c) if c == call => *h = Number(failed as i64),
                _ => {}
            };
            self.regs.iter_mut().for_each(settled);
            self.cells.values_mut().for_each(settled);
        }
        match r {
            CARRY => self.carry = Number(failed as i64),
            r if !failed && told == Something => self.regs[r as usize] = Number(0),
            _ => {}
        }
    }
}
