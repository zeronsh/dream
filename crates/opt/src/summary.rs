use dream_asm::{Template, Touches};
use dream_base::compact::{Compact, Reader, Writer};
use dream_ir::{FuncId, Module, TrapCode};
use std::sync::OnceLock;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Touch {
    Nothing,
    Params(u64),
    Anything,
}
impl Touch {
    pub fn reaches(self, param: usize) -> bool {
        match self {
            Touch::Nothing => false,
            Touch::Params(mask) => param >= 64 || mask >> param & 1 != 0,
            Touch::Anything => true,
        }
    }
    pub fn union(self, o: Touch) -> Touch {
        match (self, o) {
            (Touch::Anything, _) | (_, Touch::Anything) => Touch::Anything,
            (Touch::Nothing, x) | (x, Touch::Nothing) => x,
            (Touch::Params(a), Touch::Params(b)) => Touch::Params(a | b),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Range {
    pub from: i32,
    pub to: i32,
}
impl Range {
    pub const NOTHING: Range = Range { from: 0, to: 0 };
    pub fn at(from: i64, size: u64) -> Option<Range> {
        let to = from.checked_add(i64::try_from(size).ok()?)?;
        Some(Range { from: from.try_into().ok()?, to: to.try_into().ok()? })
    }
    pub fn is_empty(self) -> bool {
        self.from >= self.to
    }
    pub fn size(self) -> u64 {
        (self.to as i64 - self.from as i64).max(0) as u64
    }
    pub fn moved(self, by: i64) -> Option<Range> {
        if self.is_empty() { Some(Range::NOTHING) } else { Range::at(by.checked_add(self.from as i64)?, self.size()) }
    }
    pub fn union(self, o: Range) -> Range {
        match (self.is_empty(), o.is_empty()) {
            (true, _) => o,
            (_, true) => self,
            _ => Range { from: self.from.min(o.from), to: self.to.max(o.to) },
        }
    }
}

#[derive(Clone, PartialEq, Hash, Debug)]
pub struct Within(Vec<Option<Range>>);
impl Within {
    pub const ANYWHERE: Within = Within(vec![]);
    pub fn new(mut all: Vec<Option<Range>>) -> Within {
        while all.last() == Some(&None) {
            all.pop();
        }
        Within(all)
    }
    pub fn of(&self, param: usize) -> Option<Range> {
        self.0.get(param).copied().flatten()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Codes(u16);
impl Codes {
    pub const ANY: Codes = Codes(u16::MAX);
    pub fn of(c: TrapCode) -> Codes {
        Codes(1 << c as u16)
    }
    pub fn union(self, o: Codes) -> Codes {
        Codes(self.0 | o.0)
    }
    pub fn some(self) -> bool {
        self.0 != 0
    }
    pub fn may_tell_another(self, before: Codes) -> bool {
        self.union(before).several() || TrapCode::ALL.iter().any(|c| c.tells_its_place() && self.0 & before.0 & Codes::of(*c).0 != 0)
    }
    pub fn several(self) -> bool {
        self.0.count_ones() > 1
    }
}

#[derive(Clone, PartialEq, Hash, Debug)]
pub struct Summary {
    pub reads: Touch,
    pub writes: Touch,
    pub within: Within,
    pub captures: u64,
    pub io: bool,
    pub fails: Codes,
    pub diverges: bool,
    pub hints: bool,
    pub returns: bool,
    pub removable: bool,
    pub harmless: bool,
}
impl Summary {
    pub const UNKNOWN: Summary =
        Summary { reads: Touch::Anything, writes: Touch::Anything, within: Within::ANYWHERE, captures: u64::MAX, io: true, fails: Codes::ANY, diverges: true, hints: true, returns: true, removable: false, harmless: false };
    pub fn touches(&self, param: usize) -> Option<Range> {
        if [self.reads, self.writes].iter().any(|t| t.reaches(param)) { self.within.of(param) } else { Some(Range::NOTHING) }
    }
    const CALCULATES: Summary = Summary { reads: Touch::Nothing, writes: Touch::Nothing, within: Within::ANYWHERE, captures: 0, io: false, fails: Codes(0), diverges: false, hints: false, returns: true, removable: true, harmless: true };
    pub fn unknown() -> &'static Summary {
        static UNKNOWN: Summary = Summary::UNKNOWN;
        &UNKNOWN
    }
    fn on_a_card(m: &Module, f: FuncId) -> Option<Summary> {
        let name = &m.decls[f].name;
        if !name.starts_with(ON_A_CARD) || m.bodies.get(f).is_some_and(|f| f.is_some()) {
            return None;
        }
        calculates(name).then_some(Summary::CALCULATES).or_else(|| (is_own(name) && drops(name)).then_some(Summary { io: true, removable: false, harmless: false, ..Summary::CALCULATES }))
    }
    pub fn of_machine(name: &str) -> Option<Summary> {
        let reads = match Template::touches(name)? {
            Touches::Nothing => Touch::Nothing,
            Touches::Reads => Touch::Anything,
            Touches::Everything => return None,
        };
        let harmless = reads == Touch::Nothing && Template::never_stops(name);
        Some(Summary { reads, writes: Touch::Nothing, within: Within::ANYWHERE, captures: u64::MAX, io: false, fails: Codes::default(), diverges: false, hints: false, returns: true, removable: true, harmless })
    }
}

const ON_A_CARD: &str = "gpu.";
const CALCULATES: [&str; 22] = ["half_wide", "half_near", "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "exp", "exp2", "log", "log2", "pow", "min", "max"];

pub fn calculates(name: &str) -> bool {
    name.strip_prefix(ON_A_CARD).is_some_and(|name| CALCULATES.contains(&name)) || is_own(name) && !drops(name)
}
fn is_own(name: &str) -> bool {
    name.strip_prefix(ON_A_CARD).and_then(|name| name.strip_prefix("own")).is_some_and(|k| k.starts_with(|c: char| c.is_ascii_digit()))
}
fn drops(name: &str) -> bool {
    name.ends_with(":d") || name.ends_with(":e")
}

#[derive(Clone, Default)]
pub struct Machines {
    of: usize,
    functions: Vec<FuncId>,
}
impl Machines {
    pub fn among(m: &Module) -> Machines {
        Machines { of: m.decls.len(), functions: m.decls.ids().filter(|f| Template::is_name(&m.decls[*f].name) || m.decls[*f].name.starts_with(ON_A_CARD)).collect() }
    }
}

#[derive(Clone, Default)]
pub struct Summaries(Vec<OnceLock<Summary>>);
impl Summaries {
    pub fn of_declared(m: &Module) -> Summaries {
        Summaries::after(m, &Machines::default())
    }
    pub fn after(m: &Module, known: &Machines) -> Summaries {
        let all = Summaries((0..m.decls.len()).map(|_| OnceLock::new()).collect());
        for f in known.functions.iter().copied().chain((known.of..m.decls.len()).map(|f| FuncId(f as u32))) {
            if let Some(s) = Summary::of_machine(&m.decls[f].name).or_else(|| Summary::on_a_card(m, f)) {
                all.set(f, s);
            }
        }
        all
    }
    pub fn get(&self, g: FuncId) -> &Summary {
        self.0[g.0 as usize].get().unwrap_or(Summary::unknown())
    }
    pub fn change(&mut self, g: FuncId, f: impl FnOnce(&Summary) -> Summary) {
        if let Some(s) = self.0[g.0 as usize].get_mut() {
            *s = f(s);
        }
    }
    pub fn set(&self, g: FuncId, s: Summary) {
        let _ = self.0[g.0 as usize].set(s);
    }
}

impl Compact for Touch {
    fn put(&self, w: &mut Writer) {
        match self {
            Touch::Nothing => w.out.push(0),
            Touch::Anything => w.out.push(1),
            Touch::Params(p) => {
                w.out.push(2);
                p.put(w);
            }
        }
    }
    fn take(r: &mut Reader) -> Touch {
        match r.byte() {
            0 => Touch::Nothing,
            1 => Touch::Anything,
            _ => Touch::Params(u64::take(r)),
        }
    }
}
impl Compact for Range {
    fn put(&self, w: &mut Writer) {
        w.signed(self.from);
        w.signed(self.to);
    }
    fn take(r: &mut Reader) -> Range {
        Range { from: r.signed(), to: r.signed() }
    }
}
impl Compact for Within {
    fn put(&self, w: &mut Writer) {
        self.0.put(w);
    }
    fn take(r: &mut Reader) -> Within {
        Within(Compact::take(r))
    }
}
dream_base::compact_numbers! { Codes: |x| x.0 as u64, |n| Codes(n as u16); }
impl Compact for Summary {
    fn put(&self, w: &mut Writer) {
        let Summary { reads, writes, within, captures, io, fails, diverges, hints, returns, removable, harmless } = self;
        within.put(w);
        [reads, writes].iter().for_each(|t| t.put(w));
        captures.put(w);
        fails.put(w);
        [io, diverges, hints, returns, removable, harmless].iter().for_each(|x| x.put(w));
    }
    fn take(r: &mut Reader) -> Summary {
        let (within, reads, writes, captures, fails) = (Within::take(r), Touch::take(r), Touch::take(r), u64::take(r), Codes::take(r));
        let mut flag = || bool::take(r);
        Summary { reads, writes, within, captures, fails, io: flag(), diverges: flag(), hints: flag(), returns: flag(), removable: flag(), harmless: flag() }
    }
}
