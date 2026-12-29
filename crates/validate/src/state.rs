use dream_ir::{Fcc, Value};
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Frame {
    pub aligned: bool,
    pub off: i64,
}
impl Frame {
    pub fn plus(self, d: i64) -> Frame {
        Frame { off: self.off + d, ..self }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Loc {
    Gpr(u8),
    Vec(u8),
    Mask(u8),
    Frame(Frame),
    Flag(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Piece {
    Val(Value),
    Slice(Value, u8),
    Bool(Value),
    Const(u64),
    Sign(Value),
    Zero,
    Undef,
    Live(u32, Loc, u8),
    Frame(Frame),
    Return,
}

pub type Parts = Vec<(Piece, u8)>;

pub fn cut(p: Piece, len: u8, off: u8, n: u8) -> Piece {
    if off == 0 && n == len {
        return p;
    }
    match p {
        Piece::Val(v) => Piece::Slice(v, off),
        Piece::Slice(v, o) => Piece::Slice(v, o + off),
        Piece::Const(c) => Piece::Const(c >> (8 * off as u32) & if n >= 8 { u64::MAX } else { (1 << (8 * n as u32)) - 1 }),
        Piece::Live(b, l, o) => Piece::Live(b, l, o + off),
        Piece::Frame(_) | Piece::Return | Piece::Bool(_) => Piece::Undef,
        p => p,
    }
}

pub fn part(parts: &[(Piece, u8)], off: u8, n: u8) -> Parts {
    let mut out = vec![];
    let mut at = 0u8;
    for &(p, len) in parts {
        let (lo, hi) = (off.max(at), (off + n).min(at + len));
        if lo < hi {
            out.push((cut(p, len, lo - at, hi - lo), hi - lo));
        }
        at += len;
    }
    joined(out)
}

fn follows(l: Loc, o: i64, k: Loc, i: i64) -> bool {
    match (l, k) {
        (Loc::Frame(x), Loc::Frame(y)) => x.plus(o) == y.plus(i),
        _ => l == k && o == i,
    }
}

pub fn joined(parts: Parts) -> Parts {
    let mut out: Parts = vec![];
    for (p, n) in parts {
        if let Some((q, m)) = out.last_mut() {
            let both = match (*q, p) {
                (Piece::Zero, Piece::Zero) => Some(Piece::Zero),
                (Piece::Undef, Piece::Undef) => Some(Piece::Undef),
                (Piece::Const(a), Piece::Const(b)) if *m + n <= 8 => Some(Piece::Const(a | b << (8 * *m as u32))),
                (Piece::Const(a), Piece::Zero) if *m + n <= 8 => Some(Piece::Const(a)),
                (Piece::Slice(v, o), Piece::Slice(w, k)) if v == w && o + *m == k => Some(Piece::Slice(v, o)),
                (Piece::Live(b, l, o), Piece::Live(c, k, i)) if b == c && follows(l, o as i64 + *m as i64, k, i as i64) => Some(Piece::Live(b, l, o)),
                _ => None,
            };
            if let Some(b) = both {
                *q = b;
                *m += n;
                continue;
            }
        }
        out.push((p, n));
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Flag {
    Undef,
    Unknown,
    Const(bool),
    Live(u32),
    Val(Value),
    Zero(Value),
    Negative(Value),
    Below(Value, Value),
    SubOverflow(Value, Value),
    AddCarry(Value, Value),
    AddOverflow(Value, Value),
    MulOverflow(Value, Value),
    Float(Fcc, Value, Value),
}

pub const C: usize = 0;
pub const Z: usize = 1;
pub const S: usize = 2;
pub const O: usize = 3;
pub const P: usize = 4;

#[derive(Clone, Copy, Debug)]
pub struct Flags {
    pub each: [Flag; 5],
    pub compared: Option<(Value, Value)>,
    pub floats: Option<(Value, Value)>,
}
impl Flags {
    pub fn all(f: Flag) -> Flags {
        Flags { each: [f; 5], compared: None, floats: None }
    }
    pub fn compare(a: Value, b: Value, difference: Option<Value>) -> Flags {
        let s = difference.map_or(Flag::Unknown, Flag::Negative);
        Flags { each: [Flag::Below(a, b), Flag::Unknown, s, Flag::SubOverflow(a, b), Flag::Unknown], compared: Some((a, b)), floats: None }
    }
    pub fn float(a: Value, b: Value) -> Flags {
        Flags { each: [Flag::Unknown, Flag::Unknown, Flag::Const(false), Flag::Const(false), Flag::Float(Fcc::Uno, a, b)], compared: None, floats: Some((a, b)) }
    }
    pub fn with_carry(mut self, c: Flag) -> Flags {
        self.each[C] = c;
        self.compared = None;
        self.floats = None;
        self
    }
}

#[derive(Clone, Debug)]
pub struct State {
    pub gprs: Vec<Parts>,
    pub vecs: Vec<Parts>,
    pub masks: Vec<Parts>,
    pub cells: BTreeMap<(bool, i64), (Piece, i64)>,
    pub origin: Option<u32>,
    pub flags: Flags,
}
impl State {
    pub fn unknown(b: u32) -> State {
        State {
            gprs: (0..16).map(|r| vec![(Piece::Live(b, Loc::Gpr(r), 0), 8)]).collect(),
            vecs: (0..32).map(|r| vec![(Piece::Live(b, Loc::Vec(r), 0), 64)]).collect(),
            masks: (0..8).map(|r| vec![(Piece::Live(b, Loc::Mask(r), 0), 8)]).collect(),
            cells: BTreeMap::new(),
            origin: Some(b),
            flags: Flags::all(Flag::Live(b)),
        }
    }
    fn touching(&self, at: Frame, n: i64) -> Vec<(i64, Piece, i64)> {
        let below = self.cells.range((at.aligned, i64::MIN)..(at.aligned, at.off + n)).rev();
        let mut found: Vec<(i64, Piece, i64)> = below.take_while(|((_, s), (_, len))| s + len > at.off).map(|((_, s), (p, len))| (*s, *p, *len)).collect();
        found.reverse();
        found
    }
    fn trimmed(p: Piece, len: i64, off: i64, n: i64) -> Piece {
        if len > 64 { p } else { cut(p, len as u8, off as u8, n as u8) }
    }
    pub fn clear(&mut self, at: Frame, n: i64) {
        let (lo, hi, a) = (at.off, at.off + n, at.aligned);
        for (s, p, len) in self.touching(at, n) {
            self.cells.remove(&(a, s));
            if s < lo {
                self.cells.insert((a, s), (State::trimmed(p, len, 0, lo - s), lo - s));
            }
            let end = s + len;
            if end > hi {
                self.cells.insert((a, hi), (State::trimmed(p, len, hi - s, end - hi), end - hi));
            }
        }
    }
    pub fn put(&mut self, at: Frame, parts: &[(Piece, u8)]) {
        self.clear(at, parts.iter().map(|p| p.1 as i64).sum());
        let mut o = at.off;
        for &(p, n) in parts {
            self.cells.insert((at.aligned, o), (p, n as i64));
            o += n as i64;
        }
    }
    pub fn forget(&mut self, at: Frame, n: i64) {
        self.clear(at, n);
        self.cells.insert((at.aligned, at.off), (Piece::Undef, n));
    }
    pub fn address_around(&self, at: Frame, n: i64) -> Option<(Frame, Frame)> {
        match self.touching(at, n)[..] {
            [(start, Piece::Frame(f), 8)] if n < 8 => Some((Frame { off: start, ..at }, f)),
            _ => None,
        }
    }
    pub fn cell(&self, at: Frame, n: i64) -> Parts {
        let hole = |lo: i64, len: i64| {
            let p = self.origin.map_or(Piece::Undef, |b| Piece::Live(b, Loc::Frame(at.plus(lo - at.off)), 0));
            (p, len as u8)
        };
        let mut out = vec![];
        let (mut o, end) = (at.off, at.off + n);
        for (s, p, len) in self.touching(at, n) {
            if s > o {
                out.push(hole(o, s - o));
                o = s;
            }
            let k = (s + len).min(end) - o;
            out.push((State::trimmed(p, len, o - s, k), k as u8));
            o += k;
        }
        if o < end {
            out.push(hole(o, end - o));
        }
        joined(out)
    }
}
