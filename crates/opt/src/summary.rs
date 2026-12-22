use dream_ir::FuncId;
use dream_ir::TrapCode;
use std::sync::OnceLock;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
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

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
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
    pub fn several(self) -> bool {
        self.0.count_ones() > 1
    }
}

#[derive(Clone, PartialEq, Debug)]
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
}

#[derive(Clone, Default)]
pub struct Summaries(Vec<OnceLock<Summary>>);
impl Summaries {
    pub fn unknown(n: usize) -> Summaries {
        Summaries((0..n).map(|_| OnceLock::new()).collect())
    }
    pub fn get(&self, g: FuncId) -> &Summary {
        static UNKNOWN: Summary = Summary::UNKNOWN;
        self.0[g.0 as usize].get().unwrap_or(&UNKNOWN)
    }
    pub fn map(&self, f: impl Fn(FuncId, &Summary) -> Summary) -> Summaries {
        Summaries(self.0.iter().enumerate().map(|(i, s)| s.get().map_or_else(OnceLock::new, |s| OnceLock::from(f(FuncId(i as u32), s)))).collect())
    }
    pub fn is_same(&self, o: &Summaries, g: FuncId) -> bool {
        let of = |s: &Summaries| s.0.get(g.0 as usize).and_then(OnceLock::get).cloned();
        of(self) == of(o)
    }
    pub fn set(&self, g: FuncId, s: Summary) {
        let _ = self.0[g.0 as usize].set(s);
    }
}
