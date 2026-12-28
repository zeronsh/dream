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
    pub fn union(self, o: Touch) -> Touch {
        match (self, o) {
            (Touch::Anything, _) | (_, Touch::Anything) => Touch::Anything,
            (Touch::Nothing, x) | (x, Touch::Nothing) => x,
            (Touch::Params(a), Touch::Params(b)) => Touch::Params(a | b),
        }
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
        Summary { reads: Touch::Anything, writes: Touch::Anything, captures: u64::MAX, io: true, fails: Codes::ANY, diverges: true, hints: true, returns: true, removable: false, harmless: false };
    const CALCULATES: Summary = Summary { reads: Touch::Nothing, writes: Touch::Nothing, captures: 0, io: false, fails: Codes(0), diverges: false, hints: false, returns: true, removable: true, harmless: true };
    const CALCULATES_OR_DROPS: Summary = Summary { io: true, removable: false, harmless: false, ..Summary::CALCULATES };
    fn on_a_card(m: &Module, f: FuncId) -> Option<Summary> {
        let name = &m.decls[f].name;
        if !name.starts_with(ON_A_CARD) || m.bodies.get(f).is_some_and(|f| f.is_some()) {
            return None;
        }
        calculates(name).then_some(Summary::CALCULATES).or_else(|| (is_own(name) && drops(name)).then_some(Summary::CALCULATES_OR_DROPS))
    }
    pub fn of_machine(name: &str) -> Option<Summary> {
        let reads = match Template::touches(name)? {
            Touches::Nothing => Touch::Nothing,
            Touches::Reads => Touch::Anything,
            Touches::Everything => return None,
        };
        let harmless = reads == Touch::Nothing && Template::never_stops(name);
        Some(Summary { reads, writes: Touch::Nothing, captures: u64::MAX, io: false, fails: Codes::default(), diverges: false, hints: false, returns: true, removable: true, harmless })
    }
}

const ON_A_CARD: &str = "gpu.";
const CALCULATES: [&str; 20] = ["sin", "cos", "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "exp", "exp2", "log", "log2", "pow", "min", "max"];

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
        static UNKNOWN: Summary = Summary::UNKNOWN;
        self.0[g.0 as usize].get().unwrap_or(&UNKNOWN)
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
dream_base::compact_numbers! { Codes: |x| x.0 as u64, |n| Codes(n as u16); }
dream_base::compact_fields! { Summary { reads, writes, captures, io, fails, diverges, hints, returns, removable, harmless } }
