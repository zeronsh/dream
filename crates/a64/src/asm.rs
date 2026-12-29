use crate::abi::{Reg, STACK_PAGE, THREAD, TRAP};
use crate::imm;
use crate::obj::{Code, End, Endings, Form, Height, Jump, Label, Reloc, RelocKind, RelocTarget, Target, WayOut, cut_heights, distance_in, put_height};
use crate::insts::Encode;
use crate::op::{self, Access, Cond, Extend, Mem, Width};
use dream_base::Span;
use dream_ir::{Conv, PrivilegedOp, Sym, TrapCode};

const UNBOUND: u32 = u32::MAX;
const LONGEST_ENDING: u32 = 64;
const NEVER: usize = usize::MAX;
const NEAR: usize = 1 << 13;
const FAR: usize = 1 << 18;
const NEAR_MARGIN: usize = 32;
const FAR_MARGIN: usize = 4 * NEAR;
const FAR_WINDOW: usize = NEAR / 8;
const LITERAL_WINDOW: usize = 16;
const POOL: usize = FAR_MARGIN / 2;
const PAGE: usize = 1 << 10;
const UNROLLED_PROBES: u32 = 4;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Reach {
    Near,
    Far,
    Literal,
    Address,
    Whole,
    Table(u32),
}

#[derive(Clone, Copy, Debug)]
struct Fix {
    at: u32,
    label: u32,
    reach: Reach,
}

#[derive(Clone, Copy)]
struct Literal {
    bytes: [u8; 16],
    size: u8,
    label: u32,
}

#[derive(Default)]
pub struct Asm {
    pub buf: Vec<u32>,
    limit: usize,
    deadline: usize,
    labels: Vec<u32>,
    returns: Vec<u16>,
    fixes: Vec<Fix>,
    literals: Vec<Literal>,
    pool: usize,
    islands: Vec<(u32, u32)>,
    pub relocs: Vec<Reloc>,
    pub goes_straight: bool,
    pub traps: Vec<(u32, TrapCode, Span)>,
    pub lines: Vec<(u32, Span)>,
    pub heights: Vec<(u32, Height)>,
    pub bound: u32,
    bound_together: Vec<u32>,
    pub prologue: u32,
    pub changes: Vec<u32>,
    called: u32,
    ends: Vec<WayOut>,
    stops: Vec<u32>,
    pub thread_slot: Option<Conv>,
    asks_for_thread: bool,
    is_library: bool,
}

const FLAG_WORDS: [(u32, u32); 13] = [
    (0x3f80_0000, 0x3100_0000),
    (0x3f00_0000, 0x2b00_0000),
    (0x7f80_0000, 0x7200_0000),
    (0x7f00_0000, 0x6a00_0000),
    (0x3fe0_0000, 0x3a00_0000),
    (0x3fe0_0000, 0x3a40_0000),
    (0xff20_fc00, 0x1e20_2000),
    (0xff20_0c00, 0x1e20_0400),
    (0xffff_ffe0, 0xd51b_4200),
    (0xfc00_0000, 0x9400_0000),
    (0xffff_fc1f, 0xd63f_0000),
    (0xffe0_001f, 0xd400_0001),
    (0xffff_f01f, 0xd500_401f),
];

fn changes_flags(word: u32) -> bool {
    FLAG_WORDS.iter().any(|(mask, bits)| word & mask == *bits)
}

impl Encode for Asm {
    #[inline(always)]
    fn word(&mut self, w: u32) {
        if self.buf.len() >= self.limit {
            self.make_room(1);
        }
        unsafe {
            let n = self.buf.len();
            *self.buf.as_mut_ptr().add(n) = w;
            self.buf.set_len(n + 1);
        }
    }
}

impl Asm {
    pub fn new() -> Asm {
        Asm { deadline: NEVER, ..Asm::default() }
    }
    pub fn clear(&mut self) {
        self.buf.clear();
        self.deadline = NEVER;
        self.limit = self.buf.capacity();
        self.labels.clear();
        self.returns.clear();
        self.fixes.clear();
        self.literals.clear();
        self.pool = 0;
        self.islands.clear();
        self.relocs.clear();
        self.goes_straight = false;
        self.traps.clear();
        self.lines.clear();
        self.heights.clear();
        self.bound = 0;
        self.bound_together.clear();
        self.called = 0;
        self.prologue = 0;
        self.changes.clear();
        self.ends.clear();
        self.stops.clear();
    }

    #[cold]
    #[inline(never)]
    fn make_room(&mut self, words: usize) {
        if self.buf.len() + words > self.deadline {
            self.island(words);
        }
        self.buf.reserve(words.max(256));
        self.limit = self.buf.capacity().min(self.deadline);
    }
    pub fn room(&mut self, words: usize) {
        if self.buf.len() + words > self.limit {
            self.make_room(words);
        }
    }
    #[inline]
    pub fn pos(&self) -> u32 {
        self.buf.len() as u32 * 4
    }

    #[inline]
    pub fn label(&mut self) -> Label {
        self.labels.push(UNBOUND);
        Label(self.labels.len() as u32 - 1)
    }
    pub fn labels(&mut self, n: usize) -> Label {
        let first = self.labels.len() as u32;
        self.labels.resize(first as usize + n, UNBOUND);
        Label(first)
    }
    #[inline]
    pub fn bind(&mut self, l: Label) {
        debug_assert_eq!(self.labels[l.0 as usize], UNBOUND, "label bound twice");
        let here = self.buf.len() as u32;
        if self.bound_together.last().is_some_and(|b| self.labels[*b as usize] != here) {
            self.bound_together.clear();
        }
        self.bound_together.push(l.0);
        self.labels[l.0 as usize] = here;
        self.bound = self.pos();
    }
    pub fn align(&mut self, log2: u8) {
        while self.pos() & ((1 << log2) - 1) != 0 {
            self.nop();
        }
    }

    #[inline]
    fn refer(&mut self, label: Label, reach: Reach) {
        let at = self.buf.len();
        self.fixes.push(Fix { at: at as u32, label: label.0, reach });
        let deadline = due(at, reach);
        if deadline < self.deadline {
            self.deadline = deadline;
            self.limit = self.limit.min(deadline);
        }
    }
    fn tell_apart(&mut self, l: Label) {
        let l = l.0 as usize;
        if l >= self.returns.len() {
            self.returns.resize(self.labels.len(), 0);
        }
        if self.returns[l] >> (self.buf.len() % 16) & 1 != 0 {
            self.nop();
        }
        self.returns[l] |= 1 << (self.buf.len() % 16);
    }
    #[inline]
    fn branch(&mut self, w: u32, l: Label, reach: Reach) {
        self.room(4);
        let to = self.labels[l.0 as usize];
        if to == UNBOUND {
            self.refer(l, reach);
            return self.word(w);
        }
        if w >> 31 == 0 || reach != Reach::Whole {
            self.tell_apart(l);
        }
        let distance = to as i64 - self.buf.len() as i64;
        let span = match reach {
            Reach::Near => NEAR,
            Reach::Far => FAR,
            _ => 1 << 25,
        };
        if distance >= -(span as i64) {
            return self.word(w | place(reach, distance));
        }
        assert!(reach != Reach::Whole, "a function is too large for its jumps");
        self.word(opposite(w) | place(reach, 2));
        self.word(0x1400_0000 | place(Reach::Whole, distance - 1));
    }
    #[inline]
    pub fn b(&mut self, l: Label) {
        self.branch(0x1400_0000, l, Reach::Whole);
    }
    #[inline]
    pub fn b_if(&mut self, c: Cond, l: Label) {
        self.branch(0x5400_0000 | c as u32, l, Reach::Far);
    }
    #[inline]
    pub fn cbz(&mut self, w: Width, r: Reg, l: Label) {
        self.branch(0x3400_0000 | w.sf() | r.enc(), l, Reach::Far);
    }
    #[inline]
    pub fn cbnz(&mut self, w: Width, r: Reg, l: Label) {
        self.branch(0x3500_0000 | w.sf() | r.enc(), l, Reach::Far);
    }
    #[inline]
    pub fn tbz(&mut self, r: Reg, bit: u32, l: Label) {
        self.branch(0x3600_0000 | (bit >> 5) << 31 | (bit & 31) << 19 | r.enc(), l, Reach::Near);
    }
    #[inline]
    pub fn tbnz(&mut self, r: Reg, bit: u32, l: Label) {
        self.branch(0x3700_0000 | (bit >> 5) << 31 | (bit & 31) << 19 | r.enc(), l, Reach::Near);
    }
    pub fn bl(&mut self, l: Label) {
        self.branch(0x9400_0000, l, Reach::Whole);
    }
    pub fn reaches(&self, l: Label) -> bool {
        let to = self.labels[l.0 as usize];
        to != UNBOUND && self.buf.len() - (to as usize) < FAR
    }
    pub fn adr(&mut self, d: Reg, l: Label) {
        self.room(4);
        let to = self.labels[l.0 as usize];
        let w = 0x1000_0000 | d.enc();
        if to == UNBOUND {
            self.refer(l, Reach::Address);
            return self.word(w);
        }
        let mut beyond = (self.buf.len() - to as usize).saturating_sub(FAR).div_ceil(PAGE);
        self.word(w | place(Reach::Address, to as i64 - self.buf.len() as i64 + (beyond * PAGE) as i64));
        while beyond > 0 {
            let pages = beyond.min(0xfff);
            self.alu_imm12(op::SUB, Width::X, d, d, 1 << 12 | pages as u32);
            beyond -= pages;
        }
    }

    fn sym(&mut self, w: u32, kind: RelocKind, target: RelocTarget, addend: i64) {
        self.word(w);
        self.relocs.push(Reloc { offset: self.pos() - 4, kind, target, addend });
    }
    pub fn privileged(&mut self, op: PrivilegedOp, n: u32) {
        use PrivilegedOp::*;
        self.word(match op {
            ReadSystem => 0xd530_0000 | (n & 0x7fff) << 5,
            WriteSystem => 0xd510_0000 | (n & 0x7fff) << 5,
            System => 0xd508_0000 | (n & 0x3fff) << 5,
            AllowOnArm => 0xd503_40ff | (n & 15) << 8,
            ForbidOnArm => 0xd503_40df | (n & 15) << 8,
            Wait => 0xd503_207f,
            SyncData => 0xd503_309f | (n & 15) << 8,
            OrderData => 0xd503_30bf | (n & 15) << 8,
            SyncInstructions => 0xd503_3fdf,
            CallHypervisor => 0xd400_0002,
            CallMonitor => 0xd400_0003,
            _ => panic!("`{op}` is no instruction of ARM"),
        });
    }
    pub fn system_into(&mut self, d: Reg, register: u32) {
        self.word(0xd530_0000 | register << 5 | d.enc());
    }
    pub fn system_from(&mut self, s: Reg, register: u32) {
        self.word(0xd510_0000 | register << 5 | s.enc());
    }
    pub fn eret(&mut self) {
        self.word(0xd69f_03e0);
    }
    pub fn bl_sym(&mut self, s: Sym) {
        self.sym(0x9400_0000, RelocKind::Branch26, RelocTarget::Sym(s), 0);
    }
    pub fn b_sym(&mut self, s: Sym) {
        self.sym(0x1400_0000, RelocKind::Branch26, RelocTarget::Sym(s), 0);
    }
    pub fn adrp(&mut self, d: Reg, target: RelocTarget, addend: i64) {
        self.sym(0x9000_0000 | d.enc(), RelocKind::Page21, target, addend);
    }
    pub fn add_low(&mut self, d: Reg, n: Reg, target: RelocTarget, addend: i64) {
        self.sym(0x9100_0000 | n.enc() << 5 | d.enc(), RelocKind::Low12, target, addend);
    }
    pub fn access_low(&mut self, a: Access, t: Reg, n: Reg, target: RelocTarget, addend: i64) {
        self.sym(0x3900_0000 | a.0 | n.enc() << 5 | t.enc(), RelocKind::Low12, target, addend);
    }
    pub fn address(&mut self, d: Reg, s: Sym, addend: i64) {
        self.adrp(d, RelocTarget::Sym(s), addend);
        self.add_low(d, d, RelocTarget::Sym(s), addend);
    }

    pub fn literal(&mut self, bytes: &[u8]) -> Label {
        let mut full = [0; 16];
        full[..bytes.len()].copy_from_slice(bytes);
        let size = literal_size(bytes);
        let recent = self.literals.len().saturating_sub(LITERAL_WINDOW);
        if let Some(l) = self.literals[recent..].iter().find(|l| l.size == size && l.bytes == full && self.labels[l.label as usize] == UNBOUND) {
            return Label(l.label);
        }
        let label = self.label();
        self.literals.push(Literal { bytes: full, size, label: label.0 });
        self.pool += size as usize / 4;
        label
    }
    pub fn load_literal(&mut self, t: Reg, bytes: &[u8]) {
        if self.pool > POOL {
            self.deadline = self.buf.len();
            self.limit = self.deadline;
        }
        self.room(4);
        let l = self.literal(bytes);
        let form = match (t.is_vec(), literal_size(bytes)) {
            (false, 4) => 0x1800_0000,
            (false, _) => 0x5800_0000,
            (true, 4) => 0x1c00_0000,
            (true, 8) => 0x5c00_0000,
            _ => 0x9c00_0000,
        };
        self.refer(l, Reach::Literal);
        self.word(form | t.enc());
    }
    pub fn jump_table(&mut self, count: usize, targets: impl Iterator<Item = Label>) {
        self.room(count + 4);
        let table = self.buf.len() as u32;
        for l in targets {
            let to = self.labels[l.0 as usize];
            if to == UNBOUND {
                self.fixes.push(Fix { at: self.buf.len() as u32, label: l.0, reach: Reach::Table(table) });
            }
            self.word((to.wrapping_sub(table) as i32).wrapping_mul(4) as u32);
        }
    }

    fn island(&mut self, words: usize) {
        let mut fixes = std::mem::take(&mut self.fixes);
        let full = self.pool > POOL;
        let late = |at: usize, f: &Fix| due(f.at as usize, f.reach) <= at + words + FAR_WINDOW;
        let grows = full || fixes.iter().any(|f| f.reach != Reach::Near && late(self.buf.len(), f));
        self.deadline = NEVER;
        self.limit = self.buf.capacity();
        let over = self.buf.len();
        self.word(0x1400_0000);
        let start = self.buf.len();
        let mut bridges: Vec<(u32, u32)> = vec![];
        for near in [true, false] {
            if full && !near {
                self.finish_literals(0);
            }
            for f in fixes.iter_mut() {
                let to = self.labels[f.label as usize];
                if to != UNBOUND {
                    if !matches!(f.reach, Reach::Table(_)) {
                        self.buf[f.at as usize] |= place(f.reach, to as i64 - f.at as i64);
                        f.at = UNBOUND;
                    }
                    continue;
                }
                let end = due(f.at as usize, f.reach);
                let now = if near { grows || end <= self.buf.len() + words + NEAR_MARGIN } else { late(self.buf.len(), f) };
                if end == NEVER || (f.reach == Reach::Near) != near || !now {
                    continue;
                }
                if f.reach == Reach::Address {
                    let here = self.buf.len();
                    let asked = std::mem::replace(&mut self.buf[f.at as usize], 0x1400_0000 | place(Reach::Whole, here as i64 - f.at as i64));
                    self.fixes.push(Fix { at: here as u32, label: f.label, reach: Reach::Address });
                    self.word(asked);
                    self.word(0x1400_0000 | place(Reach::Whole, f.at as i64 - here as i64));
                    f.at = UNBOUND;
                    continue;
                }
                let here = match bridges.iter().rev().take(LITERAL_WINDOW).find(|b| b.0 == f.label) {
                    Some(b) => b.1,
                    None if f.reach == Reach::Literal => {
                        let l = *self.literals.iter().find(|l| l.label == f.label).unwrap();
                        let words = l.size as usize / 4;
                        while self.buf.len() % words != 0 {
                            self.word(0);
                        }
                        let here = self.buf.len() as u32;
                        self.literal_words(&l);
                        here
                    }
                    None => self.buf.len() as u32,
                };
                if here == self.buf.len() as u32 {
                    self.fixes.push(Fix { at: here, label: f.label, reach: Reach::Whole });
                    self.word(0x1400_0000);
                }
                bridges.push((f.label, here));
                self.buf[f.at as usize] |= place(f.reach, here as i64 - f.at as i64);
                f.at = UNBOUND;
            }
            fixes.retain(|f| f.at != UNBOUND);
        }
        if self.buf.len() == start {
            self.buf.pop();
        } else {
            self.buf[over] |= place(Reach::Whole, (self.buf.len() - over) as i64);
            self.bound = self.pos();
            self.islands.push((over as u32, self.buf.len() as u32));
        }
        fixes.append(&mut self.fixes);
        self.deadline = fixes.iter().map(|f| due(f.at as usize, f.reach)).min().unwrap_or(NEVER);
        self.fixes = fixes;
        assert!(self.buf.len() + words <= self.deadline, "a block of {words} instructions does not fit between branch islands");
    }
    fn literal_words(&mut self, l: &Literal) {
        for w in l.bytes[..l.size as usize].chunks(4) {
            self.word(u32::from_le_bytes(w.try_into().unwrap()));
        }
    }
    fn finish_literals(&mut self, start: usize) {
        if self.literals.is_empty() {
            return;
        }
        self.pool = 0;
        for size in [16, 8, 4] {
            for k in 0..self.literals.len() {
                let l = self.literals[k];
                if l.size != size {
                    continue;
                }
                self.room(8);
                while (self.buf.len() - start) % (size as usize / 4) != 0 {
                    self.word(0);
                }
                self.bind(Label(l.label));
                self.literal_words(&l);
            }
        }
        self.literals.clear();
    }

    pub fn wall(&mut self) {
        self.called = self.buf.len() as u32;
        self.labels.push(self.called);
    }
    pub fn has_changed_flags(&self, since: u32) -> bool {
        let changes = |from: usize, to: usize| self.buf[from.min(to)..to].iter().any(|w| changes_flags(*w));
        let mut from = since as usize / 4;
        for &(start, end) in &self.islands[self.islands.partition_point(|i| i.1 as usize <= from)..] {
            if changes(from, start as usize) {
                return true;
            }
            from = end as usize;
        }
        changes(from, self.buf.len())
    }
    pub fn ends_here(&mut self) {
        self.stops.push(self.buf.len() as u32);
    }
    fn endings(&self, skip: u32) -> Option<Box<Endings>> {
        let words = &self.buf[skip as usize..];
        let holds_data = !self.literals.is_empty() || self.fixes.iter().any(|f| matches!(f.reach, Reach::Table(_) | Reach::Literal | Reach::Address));
        if self.stops.is_empty() || holds_data {
            return None;
        }
        let mut jumps = vec![];
        let mut relocs = self.relocs.iter().peekable();
        for (at, w) in (0..).step_by(4).zip(words) {
            let known = relocs.next_if(|r| r.offset == at);
            if known.is_some_and(|r| !r.kind.is_shortcut()) {
                continue;
            }
            if let Some((low, bits)) = distance_in(*w) {
                let distance = (w << (32 - low - bits)) as i32 >> (32 - bits);
                jumps.push(Jump { field: at, target: at.wrapping_add_signed(distance * 4), is_wide: true });
            } else if w >> 24 & 0x1f == 0x10 || w >> 24 & 0x3b == 0x18 {
                return None;
            }
        }
        let inside = self.relocs.iter().filter(|r| !matches!(r.target, RelocTarget::Sym(_))).map(|r| r.offset);
        let after = jumps.iter().map(|j| j.field).chain(inside).chain(self.traps.iter().map(|t| t.0)).map(|at| at + 4).chain(jumps.iter().map(|j| j.target));
        let mut walls: Vec<u32> = self.labels.iter().filter(|l| **l != UNBOUND && **l >= skip).map(|l| (l - skip) * 4).chain(after).collect();
        walls.sort_unstable();
        let steps = |at: u32| (at - walls[..walls.partition_point(|w| *w < at)].last().copied().unwrap_or(0)).min(LONGEST_ENDING) as usize / 4;
        let ends = self.stops.iter().map(|at| (at - skip) * 4).map(|at| End { at, steps: vec![4; steps(at)] }).collect();
        jumps.sort_unstable_by_key(|j| (j.target, j.field));
        Some(Box::new(Endings { jumps, ends }))
    }
    pub fn share_end(&mut self, own: Label, alone: bool, next: Label) -> bool {
        let (start, end) = (self.labels[own.0 as usize], self.buf.len() as u32);
        let after = |at: Option<u32>| at.map_or(0, |at| at + 1);
        let last = after(self.fixes.last().map(|f| f.at)).max(after(self.relocs.last().map(|r| r.offset / 4))).max(after(self.traps.last().map(|t| t.0 / 4)));
        let plain = start.max(self.bound / 4).max(self.called).max(last);
        if plain >= end {
            return false;
        }
        let Some((n, at)) = WayOut::best(&self.ends, &self.buf, &self.buf[plain as usize..end as usize]) else {
            self.ends.push(WayOut::whole(last, end));
            return false;
        };
        let reaches = |f: &Fix| match f.reach {
            Reach::Near => (f.at.abs_diff(at) as usize) < NEAR,
            Reach::Far => (f.at.abs_diff(at) as usize) < FAR,
            Reach::Whole | Reach::Table(_) => true,
            Reach::Literal | Reach::Address => false,
        };
        let whole = plain == start && n == end - start && self.fixes.iter().filter(|f| f.label == own.0 || self.bound_together.contains(&f.label)).all(reaches);
        let over = self.fixes.last_mut().filter(|f| whole && !alone && f.at + 1 == start && f.label == next.0 && next != own && matches!(f.reach, Reach::Near | Reach::Far) && reaches(f));
        let turned = over.is_some();
        if let Some(f) = over {
            f.label = own.0;
            self.buf[f.at as usize] ^= if f.reach == Reach::Near || self.buf[f.at as usize] >> 24 != 0x54 { 1 << 24 } else { 1 };
        }
        if whole && (alone || turned) {
            while let Some(l) = self.bound_together.pop() {
                if self.labels[l as usize] == start {
                    self.labels[l as usize] = at;
                }
            }
            self.labels[own.0 as usize] = at;
            self.cut(start, 0);
        } else if n > 1 && end - at < 1 << 24 {
            self.cut(end - n, 1);
            self.ends.push(WayOut::cut(last.min(end - n), end - n, at, n));
            self.word(0x1400_0000 | place(Reach::Whole, at as i64 - (end - n) as i64));
        } else {
            self.ends.push(WayOut::whole(last, end));
        }
        turned
    }
    fn cut(&mut self, at: u32, jump: u32) {
        self.buf.truncate(at as usize);
        self.lines.truncate(self.lines.partition_point(|l| l.0 < at * 4));
        cut_heights(&mut self.heights, at * 4, (at + jump) * 4);
        self.changes.iter_mut().rev().take_while(|c| **c > at * 4).for_each(|c| *c = (at + jump) * 4);
        self.bound = at * 4;
        self.stops.truncate(self.stops.partition_point(|s| *s <= at));
    }
    fn go_straight(&mut self) {
        self.relocs.sort_by_key(|r| r.offset);
        let leaving = |relocs: &[Reloc], at: u32| relocs.binary_search_by_key(&(at * 4), |r| r.offset).ok().map(|k| relocs[k]);
        let first = self.relocs.len();
        for f in self.fixes.iter().filter(|f| matches!(f.reach, Reach::Near | Reach::Far)) {
            let mut to = self.labels[f.label as usize];
            for _ in 0..4 {
                let jump = self.buf[to as usize];
                if jump >> 26 != 0b000101 {
                    break;
                }
                if let Some(r) = leaving(&self.relocs[..first], to) {
                    let kind = if f.reach == Reach::Far { RelocKind::Shortcut19 } else { RelocKind::Shortcut14 };
                    self.relocs.push(Reloc { offset: f.at * 4, kind, ..r });
                    break;
                }
                let next = to as i64 + ((jump << 6) as i32 >> 6) as i64;
                let (distance, bits) = (next - f.at as i64, if f.reach == Reach::Far { 19 } else { 14 });
                if next == to as i64 || !(-(1i64 << (bits - 1))..1 << (bits - 1)).contains(&distance) {
                    break;
                }
                to = next as u32;
                let w = &mut self.buf[f.at as usize];
                *w = *w & !(((1 << bits) - 1) << 5) | place(f.reach, distance);
            }
        }
        self.relocs.sort_by_key(|r| r.offset);
    }
    pub fn finish(&mut self) -> Code {
        self.finish_from(0)
    }
    pub fn finish_from(&mut self, skip: u32) -> Code {
        self.finish_literals(skip as usize / 4);
        for f in &self.fixes {
            let to = self.labels[f.label as usize];
            assert!(to != UNBOUND, "label {} was never bound", f.label);
            let w = &mut self.buf[f.at as usize];
            match f.reach {
                Reach::Table(table) => *w = (to.wrapping_sub(table) as i32).wrapping_mul(4) as u32,
                reach => *w |= place(reach, to as i64 - f.at as i64),
            }
        }
        if self.goes_straight {
            self.go_straight();
        }
        self.relocs.iter_mut().for_each(|r| r.offset -= skip);
        self.traps.iter_mut().for_each(|t| t.0 -= skip);
        self.lines.iter_mut().for_each(|t| t.0 -= skip.min(t.0));
        self.heights.sort_by_key(|h| h.0);
        let end = self.pos();
        let mut heights = Vec::with_capacity(self.heights.len());
        self.heights.iter().filter(|h| h.0 < end).for_each(|h| put_height(&mut heights, h.0 - skip.min(h.0), h.1));
        let endings = self.endings(skip / 4);
        let words = &self.buf[skip as usize / 4..];
        let bytes = unsafe { std::slice::from_raw_parts(words.as_ptr() as *const u8, words.len() * 4) };
        let code = Code {
            bytes: bytes.into(),
            rodata_align: 1,
            relocs: self.relocs.as_slice().into(),
            traps: self.traps.as_slice().into(),
            lines: self.lines.as_slice().into(),
            heights,
            endings,
            ..Code::default()
        };
        self.clear();
        code
    }

    pub fn trap(&mut self, code: TrapCode, span: Span) {
        if !span.is_none() {
            self.line(span);
        }
        self.traps.push((self.pos(), code, span));
        if self.is_library {
            self.sym(0x9400_0000, RelocKind::Branch26, RelocTarget::TrapOfLibrary, 0);
            return self.traps.last_mut().unwrap().0 = self.pos() - 4;
        }
        self.brk(TRAP + code as u32);
        self.traps.last_mut().unwrap().0 = self.pos() - 4;
    }
    #[inline]
    pub fn height(&mut self, height: Height) {
        self.heights.push((self.pos(), height));
    }
    pub fn line(&mut self, span: Span) {
        let at = self.pos();
        match self.lines.last_mut() {
            Some(l) if l.1 == span => {}
            Some(l) if l.0 == at => l.1 = span,
            _ => self.lines.push((at, span)),
        }
    }
    fn ask_for_thread(&mut self) {
        self.mov(Width::X, Reg::X17, Reg::LR);
        self.adrp(Reg::X0, RelocTarget::ThreadSlot, 0);
        self.access_low(op::LDR_X, Reg::X16, Reg::X0, RelocTarget::ThreadSlot, 0);
        self.add_low(Reg::X0, Reg::X0, RelocTarget::ThreadSlot, 0);
        self.blr(Reg::X16);
        self.mov(Width::X, Reg::LR, Reg::X17);
        self.mrs(Reg::X16, op::TPIDR_EL0);
    }
    pub fn find_thread(&mut self, conv: Conv) {
        if self.asks_for_thread {
            self.mov(Width::X, THREAD, Reg::X0);
            self.ask_for_thread();
            self.load(op::LDR_X, Reg::X16, Mem::Index(Reg::X16, Reg::X0, Extend::Uxtx, false));
            self.mov(Width::X, Reg::X0, THREAD);
            return self.mov(Width::X, THREAD, Reg::X16);
        }
        if conv == Conv::Apple {
            self.mrs(THREAD, op::TPIDRRO_EL0);
            self.logic_field(op::AND, Width::X, THREAD, THREAD, imm::logical(!7, 64).unwrap());
        } else {
            self.mrs(THREAD, op::TPIDR_EL0);
        }
        self.adrp(Reg::X16, RelocTarget::ThreadSlot, 0);
        self.access_low(op::LDR_X, Reg::X16, Reg::X16, RelocTarget::ThreadSlot, 0);
        self.load(op::LDR_X, THREAD, Mem::Index(THREAD, Reg::X16, Extend::Uxtx, false));
    }
    pub fn set_thread_ptr(&mut self, block: Reg, free: Reg) {
        self.mov(Width::X, THREAD, block);
        let Some(conv) = self.thread_slot else { return };
        if self.asks_for_thread {
            self.mov(Width::X, free, Reg::X0);
            self.ask_for_thread();
            self.store(op::STR_X, block, Mem::Index(Reg::X16, Reg::X0, Extend::Uxtx, false));
            return self.mov(Width::X, Reg::X0, free);
        }
        if conv == Conv::Apple {
            self.mrs(free, op::TPIDRRO_EL0);
            self.logic_field(op::AND, Width::X, free, free, imm::logical(!7, 64).unwrap());
        } else {
            self.mrs(free, op::TPIDR_EL0);
        }
        self.adrp(Reg::X16, RelocTarget::ThreadSlot, 0);
        self.access_low(op::LDR_X, Reg::X16, Reg::X16, RelocTarget::ThreadSlot, 0);
        self.store(op::STR_X, block, Mem::Index(free, Reg::X16, Extend::Uxtx, false));
    }
    pub fn set_target(&mut self, target: Target) {
        self.asks_for_thread = target.asks_for_thread();
        self.is_library = target.form == Form::Library;
        self.thread_slot = (target.form != Form::Static).then_some(if target.os.is_apple() { Conv::Apple } else { Conv::Aapcs });
    }
    pub fn take_stack(&mut self, top: Reg) {
        self.mov_sp(Reg::X16, Reg::SP);
        self.store(op::STR_X, Reg::X16, Mem::Off(top, -16));
        self.alu_imm12(op::SUB, Width::X, Reg::SP, top, 16);
    }
    pub fn give_stack_back(&mut self) {
        self.load(op::LDR_X, Reg::X16, Mem::base(Reg::SP));
        self.mov_sp(Reg::SP, Reg::X16);
    }
    pub fn probe_stack(&mut self, size: u32) {
        let pages = size / STACK_PAGE;
        if pages <= UNROLLED_PROBES {
            for k in 1..=pages {
                self.load(op::LDR_X, Reg::ZR, Mem::Off(Reg::SP, (size - k * STACK_PAGE) as i32));
            }
            return;
        }
        let again = self.label();
        self.mov_imm(Reg::X16, (size - STACK_PAGE) as u64);
        self.mov_imm(Reg::X17, pages as u64);
        self.bind(again);
        self.load(op::LDR_X, Reg::ZR, Mem::Index(Reg::SP, Reg::X16, Extend::Uxtx, false));
        self.alu_imm12(op::SUB, Width::X, Reg::X16, Reg::X16, 1 << 12 | STACK_PAGE >> 12);
        self.alu_imm12(op::SUB, Width::W, Reg::X17, Reg::X17, 1);
        self.cbnz(Width::W, Reg::X17, again);
    }
}

fn literal_size(bytes: &[u8]) -> u8 {
    bytes.len().next_power_of_two().max(4) as u8
}
fn due(at: usize, reach: Reach) -> usize {
    match reach {
        Reach::Near => at + NEAR - NEAR_MARGIN,
        Reach::Far | Reach::Literal | Reach::Address => at + FAR - FAR_MARGIN,
        Reach::Whole | Reach::Table(_) => NEVER,
    }
}
fn place(reach: Reach, distance: i64) -> u32 {
    let field = |bits: u32| {
        assert!((-(1i64 << (bits - 1))..1 << (bits - 1)).contains(&distance), "a branch does not reach its target");
        distance as u32 & ((1 << bits) - 1)
    };
    match reach {
        Reach::Near => field(14) << 5,
        Reach::Far | Reach::Literal | Reach::Address => field(19) << 5,
        Reach::Whole => field(26),
        Reach::Table(_) => unreachable!(),
    }
}
fn opposite(w: u32) -> u32 {
    if w >> 24 == 0x54 { w ^ 1 } else { w ^ 1 << 24 }
}
