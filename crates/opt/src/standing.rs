use crate::alias::{Pointers, Root};
use crate::pm::{Body, Change, Pass};
use crate::summary::Touch;
use crate::views::slot_of;
use dream_base::List;
use dream_ir::*;

pub const STANDING_WORDS: Pass = Pass { name: "standing-words", run };

const WORD: u64 = 8;
const LARGEST: u32 = 4096;
const UNTRACKED: usize = usize::MAX;

#[derive(Clone, Copy, PartialEq)]
enum Held {
    Nothing,
    One(i64),
    Any,
}

#[derive(Clone, Copy)]
enum From {
    Number(i64),
    Word(usize),
    Elsewhere,
}

struct Words<'a> {
    f: &'a Function,
    pointers: Pointers<'a>,
    first: Vec<usize>,
    held: Vec<Held>,
    given: Vec<Vec<usize>>,
}

pub fn reads_numbers_of_a_slot(f: &Function) -> bool {
    let is_in_one = |p: Value| slot_of(f, p).is_some_and(|s| is_followed(&f.slots[s]));
    let live = || f.blocks.iter().flat_map(|b| &b.insts).map(|i| &f.insts[*i].op);
    let is_number = |v: Value| matches!(f.def_inst(v), Some(Inst::Iconst(Type::I64, _) | Inst::Vconst(..)));
    f.slots.iter().any(is_followed)
        && live().any(|op| matches!(*op, Inst::Load(Type::I64, p, ..) if is_in_one(p)))
        && live().any(|op| match *op {
            Inst::Store(v, p, ..) => is_number(v) && is_in_one(p),
            Inst::MemSet(p, ..) => is_in_one(p),
            _ => false,
        })
}

fn is_followed(s: &SlotData) -> bool {
    s.size as u64 >= WORD && s.size <= LARGEST
}

fn run(body: &mut Body) -> Change {
    let cfg = body.cfg();
    let pointers = Pointers::compute(&body.f, &cfg, body.cx);
    let mut first = vec![UNTRACKED; body.f.slots.len()];
    let mut n = 0;
    for (k, s) in body.f.slots.iter().enumerate() {
        if is_followed(s) && !pointers.is_captured(Root::Slot(Slot(k as u32))) {
            first[k] = n;
            n += (s.size as u64 / WORD) as usize;
        }
    }
    if n == 0 {
        return Change::None;
    }
    let mut w = Words { f: &body.f, pointers, first, held: vec![Held::Nothing; n], given: vec![vec![]; n] };
    let f = &body.f;
    for &b in &cfg.rpo {
        f.blocks[b].insts.iter().for_each(|i| w.note(&f.insts[*i].op));
        if let Term::Invoke { callee, args, .. } | Term::TailCall(callee, args) = f.blocks[b].term {
            w.call(callee, args);
        }
    }
    w.settle();
    let mut found: Vec<(InstId, i64)> = vec![];
    for &b in &cfg.rpo {
        for &i in &f.blocks[b].insts {
            if let Inst::Load(Type::I64, p, off, m) = f.insts[i].op
                && !m.has(Mem::VOLATILE)
                && let Some(k) = w.word(p, off as i64, WORD)
                && let Held::One(c) = w.held[k]
            {
                found.push((i, c));
            }
        }
    }
    let changed = !found.is_empty();
    for (i, c) in found {
        body.f.insts[i].op = Inst::Iconst(Type::I64, c);
    }
    Change::insts(changed)
}

impl Words<'_> {
    fn slot(&self, p: Value) -> Option<Slot> {
        match self.pointers.root(p) {
            Root::Slot(s) if self.first[s.0 as usize] != UNTRACKED => Some(s),
            _ => None,
        }
    }
    fn span(&self, p: Value, off: i64, len: u64) -> Option<(Slot, u64)> {
        let s = self.slot(p)?;
        let at = u64::try_from(self.pointers.offset(p)?.checked_add(off)?).ok()?;
        (at.checked_add(len)? <= self.f.slots[s].size as u64).then_some((s, at))
    }
    fn word(&self, p: Value, off: i64, len: u64) -> Option<usize> {
        let (s, at) = self.span(p, off, len)?;
        (at.is_multiple_of(WORD) && len.is_multiple_of(WORD) && len > 0).then(|| self.first[s.0 as usize] + (at / WORD) as usize)
    }
    fn spoil(&mut self, p: Value) {
        if let Some(s) = self.slot(p) {
            let first = self.first[s.0 as usize];
            self.held[first..first + (self.f.slots[s].size as u64 / WORD) as usize].fill(Held::Any);
        }
    }
    fn write(&mut self, p: Value, off: i64, len: Option<u64>, from: impl Fn(&Self, usize) -> From) {
        if self.slot(p).is_none() || len == Some(0) {
            return;
        }
        let Some((len, (s, at))) = len.and_then(|n| Some((n, self.span(p, off, n)?))) else { return self.spoil(p) };
        let (first, whole) = (self.first[s.0 as usize], self.f.slots[s].size as u64 / WORD);
        for k in at / WORD..(at + len).div_ceil(WORD).min(whole) {
            let to = first + k as usize;
            let covered = k * WORD >= at && (k + 1) * WORD <= at + len && at.is_multiple_of(WORD);
            match if covered { from(self, (k - at / WORD) as usize) } else { From::Elsewhere } {
                From::Number(c) => self.meet(to, Held::One(c)),
                From::Word(w) => {
                    self.given[w].push(to);
                    false
                }
                From::Elsewhere => self.meet(to, Held::Any),
            };
        }
    }
    fn meet(&mut self, to: usize, with: Held) -> bool {
        let new = match (self.held[to], with) {
            (x, Held::Nothing) | (Held::Nothing, x) => x,
            (x, y) if x == y => x,
            _ => Held::Any,
        };
        std::mem::replace(&mut self.held[to], new) != new
    }
    fn part(&self, v: Value, k: usize) -> From {
        match self.f.def_inst(v) {
            Some(Inst::Iconst(Type::I64, c)) => From::Number(c),
            Some(Inst::Vconst(_, c)) => self.f.consts[c].chunks_exact(WORD as usize).nth(k).map_or(From::Elsewhere, |b| From::Number(i64::from_le_bytes(b.try_into().unwrap()))),
            Some(Inst::Load(ty, p, off, m)) if !m.has(Mem::VOLATILE) => self.word(p, off as i64, ty.bytes() as u64).map_or(From::Elsewhere, |w| From::Word(w + k)),
            _ => From::Elsewhere,
        }
    }
    fn call(&mut self, c: Callee, args: List<Value>) {
        let writes = self.pointers.effects(self.f, c, args).writes;
        for (k, v) in self.f.vals[args].iter().enumerate() {
            let changes = match writes {
                Touch::Nothing => false,
                Touch::Params(which) => k >= 64 || which >> k & 1 != 0,
                Touch::Anything => true,
            };
            if changes {
                self.spoil(*v);
            }
        }
    }
    fn note(&mut self, op: &Inst) {
        let number = |w: &Self, n: Value| w.f.as_iconst(n).and_then(|n| u64::try_from(n).ok());
        match *op {
            Inst::Store(v, p, off, m) if !m.has(Mem::VOLATILE) => {
                let len = self.f.ty(v).bytes() as u64;
                self.write(p, off as i64, Some(len), |w, k| w.part(v, k));
            }
            Inst::MemCopy(d, s, n, _) | Inst::MemMove(d, s, n, _) => {
                let len = number(self, n);
                self.write(d, 0, len, |w, k| len.map(|n| n / WORD * WORD).and_then(|n| w.word(s, 0, n)).map_or(From::Elsewhere, |at| From::Word(at + k)));
            }
            Inst::MemSet(d, x, n, _) => {
                let len = number(self, n);
                let zero = self.f.as_iconst(x) == Some(0);
                self.write(d, 0, len, |_, _| if zero { From::Number(0) } else { From::Elsewhere });
            }
            Inst::Call(c, args) => self.call(c, args),
            Inst::Load(..) | Inst::MaskLoad(..) | Inst::MemEq(..) | Inst::MemCmp(..) | Inst::AtomicLoad(..) | Inst::Prefetch(_) | Inst::Valid(..) => {}
            Inst::SlotAddr(..) | Inst::Addr { .. } | Inst::Select(..) | Inst::Cmp(..) | Inst::Check(..) | Inst::Assume(_) => {}
            op => {
                let mut used = vec![];
                self.f.operands(&op, |v| used.push(v));
                used.into_iter().for_each(|v| self.spoil(v));
            }
        }
    }
    fn settle(&mut self) {
        let mut work: Vec<usize> = (0..self.held.len()).filter(|k| self.held[*k] != Held::Nothing).collect();
        while let Some(k) = work.pop() {
            let now = self.held[k];
            let given = std::mem::take(&mut self.given[k]);
            work.extend(given.iter().copied().filter(|to| self.meet(*to, now)));
            self.given[k] = given;
        }
    }
}
