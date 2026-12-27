use crate::abi::{FRAME, Reg, SAVED_FLOATS, STACK_PAGE, SWITCHED_INTS, SWITCH_IMAGE, THREAD};
use crate::compress::{branch, compress, is_near_branch, jump};
use crate::imm;
use crate::insts::Encode;
use crate::op::*;
use dream_base::Span;
use dream_ir::{Sym, TrapCode};
use dream_obj::{Code, Form, Height, Label, Reloc, RelocKind, RelocTarget, Target, WayOut, cut_heights, put_height};

const UNBOUND: u32 = u32::MAX;
const NEAR: u32 = 500;
const TRAPS: u32 = 0;
const UNROLLED_PAGES: u32 = 4;
const CONSTANT_WINDOW: usize = 256;

#[derive(Clone, Copy, Debug)]
struct Jump {
    at: u32,
    label: u32,
}

#[derive(Clone, Copy, Debug)]
struct Entry {
    at: u32,
    table: u32,
    label: u32,
}

#[derive(Default)]
pub struct Asm {
    pub buf: Vec<u32>,
    labels: Vec<u32>,
    jumps: Vec<Jump>,
    addresses: Vec<(u32, u32)>,
    entries: Vec<Entry>,
    pub rodata: Vec<u8>,
    rodata_align: u32,
    pub relocs: Vec<Reloc>,
    pub traps: Vec<(u32, TrapCode, Span)>,
    pub lines: Vec<(u32, Span)>,
    pub heights: Vec<(u32, Height)>,
    pub prologue: u32,
    pub changes: Vec<u32>,
    bound: u32,
    ends: Vec<WayOut>,
    whole: Vec<(u32, u32)>,
    pub more: bool,
    has_thread_slot: bool,
    is_library: bool,
    sizes: Vec<u8>,
    places: Vec<u32>,
}

impl Encode for Asm {
    #[inline(always)]
    fn word(&mut self, w: u32) {
        self.buf.push(w);
    }
}

impl Asm {
    pub fn clear(&mut self) {
        self.buf.clear();
        self.labels.clear();
        self.jumps.clear();
        self.addresses.clear();
        self.entries.clear();
        self.rodata.clear();
        self.rodata_align = 1;
        self.relocs.clear();
        self.traps.clear();
        self.lines.clear();
        self.heights.clear();
        self.whole.clear();
        self.prologue = 0;
        self.changes.clear();
        self.bound = 0;
        self.ends.clear();
    }
    pub fn set_target(&mut self, target: Target) {
        self.has_thread_slot = target.has_libc();
        self.is_library = target.form == Form::Library;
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
        self.labels[l.0 as usize] = self.buf.len() as u32;
        self.bound = self.buf.len() as u32;
    }
    pub fn wall(&mut self) {
        self.bound = self.buf.len() as u32;
    }
    pub fn share_end(&mut self, own: Label, alone: bool, next: Label) -> bool {
        let (start, end) = (self.labels[own.0 as usize], self.buf.len() as u32);
        let after = |at: Option<u32>| at.map_or(0, |at| at + 1);
        let last = after(self.jumps.last().map(|j| j.at)).max(after(self.relocs.last().map(|r| r.offset / 4 + 1))).max(after(self.traps.last().map(|t| t.0 / 4))).max(self.whole.last().map_or(0, |w| w.1));
        let plain = start.max(self.bound).max(last);
        if plain >= end {
            return false;
        }
        let Some((n, at)) = WayOut::best(&self.ends, &self.buf, &self.buf[plain as usize..end as usize]) else {
            self.ends.push(WayOut::whole(last, end));
            return false;
        };
        let bytes: u32 = self.buf[(end - n) as usize..end as usize].iter().map(|w| if compress(*w, self.more).is_some() { 2 } else { 4 }).sum();
        let whole = plain == start && n == end - start;
        let is_branch = |w: u32| w & 0x7f == BEQ.0 & 0x7f;
        let over = self.jumps.last_mut().filter(|j| whole && !alone && j.at + 1 == start && j.label == next.0 && next != own && is_branch(self.buf[j.at as usize]));
        let turned = over.is_some();
        if let Some(j) = over {
            j.label = own.0;
            self.buf[j.at as usize] ^= 1 << 12;
        }
        if whole && (alone || turned) {
            self.labels[own.0 as usize] = at;
            self.cut(start, 0);
        } else if bytes > if end - at < NEAR { 2 } else { 4 } {
            self.cut(end - n, 1);
            self.ends.push(WayOut::cut(last.min(end - n), end - n, at, n));
            let shared = self.label();
            self.labels[shared.0 as usize] = at;
            self.j(shared);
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
        self.bound = at;
    }

    #[inline]
    pub fn j(&mut self, l: Label) {
        self.jumps.push(Jump { at: self.buf.len() as u32, label: l.0 });
        self.word(JAL.0);
    }
    pub fn call(&mut self, l: Label) {
        self.jumps.push(Jump { at: self.buf.len() as u32, label: l.0 });
        self.word(JAL.0 | Reg::RA.enc() << 7);
    }
    #[inline]
    pub fn branch(&mut self, o: Branch, s: Reg, t: Reg, l: Label) {
        let (s, t) = if s == Reg::ZERO && matches!(o, BEQ | BNE) { (t, s) } else { (s, t) };
        self.jumps.push(Jump { at: self.buf.len() as u32, label: l.0 });
        self.word(o.0 | s.enc() << 15 | t.enc() << 20);
    }

    fn pair(&mut self, kind: RelocKind, base: Reg, low: u32, target: RelocTarget, addend: i64) {
        self.relocs.push(Reloc { offset: self.pos(), kind, target, addend });
        self.word(AUIPC.0 | base.enc() << 7);
        self.word(low | base.enc() << 15);
    }
    pub fn call_sym(&mut self, s: Sym) {
        self.pair(RelocKind::FarCall, Reg::RA, JALR.0 | Reg::RA.enc() << 7, RelocTarget::Sym(s), 0);
    }
    pub fn jump_sym(&mut self, s: Sym) {
        self.pair(RelocKind::FarCall, Reg::T6, JALR.0, RelocTarget::Sym(s), 0);
    }
    pub fn address(&mut self, d: Reg, target: RelocTarget, addend: i64) {
        self.pair(RelocKind::FarPair, d, ADDI.0 | d.enc() << 7, target, addend);
    }
    pub fn load_from(&mut self, o: Load, d: Reg, target: RelocTarget, addend: i64, free: Reg) {
        let base = if d.is_float() { free } else { d };
        self.pair(RelocKind::FarPair, base, o.0 | d.enc() << 7, target, addend);
    }
    pub fn store_to(&mut self, o: Store, t: Reg, target: RelocTarget, addend: i64, free: Reg) {
        self.pair(RelocKind::FarPair, free, o.0 | t.enc() << 20, target, addend);
    }
    pub fn address_of(&mut self, d: Reg, l: Label) {
        self.addresses.push((self.relocs.len() as u32, l.0));
        self.address(d, RelocTarget::Code(0), 0);
    }

    pub fn constant(&mut self, bytes: &[u8]) -> u32 {
        let n = bytes.len();
        let from = self.rodata.len().saturating_sub(CONSTANT_WINDOW) / n * n;
        if let Some(k) = self.rodata[from..].chunks_exact(n).position(|c| c == bytes)
            && self.entries.iter().all(|e| (e.at as usize).abs_diff(from + k * n) >= n)
        {
            return (from + k * n) as u32;
        }
        self.rodata.resize(self.rodata.len().next_multiple_of(n), 0);
        self.rodata_align = self.rodata_align.max(n as u32);
        self.rodata.extend(bytes);
        (self.rodata.len() - n) as u32
    }
    pub fn load_constant(&mut self, d: Reg, bytes: &[u8], free: Reg) {
        let at = self.constant(bytes);
        self.load_from(if bytes.len() == 8 { FLD } else { FLW }, d, RelocTarget::Rodata(at), 0, free);
    }
    pub fn put_rodata(&mut self, bytes: &[u8], align: u32) {
        debug_assert!(self.rodata.is_empty());
        self.rodata.extend(bytes);
        self.rodata_align = self.rodata_align.max(align);
    }
    pub fn table(&mut self, targets: impl Iterator<Item = Label>) -> u32 {
        self.rodata.resize(self.rodata.len().next_multiple_of(4), 0);
        self.rodata_align = self.rodata_align.max(4);
        let table = self.rodata.len() as u32;
        for l in targets {
            self.entries.push(Entry { at: self.rodata.len() as u32, table, label: l.0 });
            self.rodata.extend([0; 4]);
        }
        table
    }
    pub fn jump_through(&mut self, table: u32, key: Reg, by_shift: bool) {
        let [a, b] = [Reg::T5, Reg::T6];
        self.address(b, RelocTarget::Rodata(table), 0);
        if by_shift {
            self.rrr(SH2ADD, a, key, b);
        } else {
            self.shift(SLLI, a, key, 2);
            self.rrr(ADD, a, a, b);
        }
        self.load(LW, a, a, 0);
        self.rrr(ADD, a, a, b);
        self.jr(a);
    }

    pub fn trap(&mut self, code: TrapCode, span: Span) {
        if !span.is_none() {
            self.line(span);
        }
        self.traps.push((self.pos(), code, span));
        if self.is_library {
            return self.pair(RelocKind::FarCall, Reg::RA, JALR.0 | Reg::RA.enc() << 7, RelocTarget::TrapOfLibrary, 0);
        }
        self.word(TRAPS);
    }
    pub fn put(&mut self, code: &[u8]) {
        let from = self.buf.len() as u32;
        self.buf.extend(code.as_chunks().0.iter().map(|w| u32::from_le_bytes(*w)));
        self.whole.push((from, self.buf.len() as u32));
    }
    #[inline]
    pub fn height(&mut self, height: Height) {
        let at = self.pos();
        put_height(&mut self.heights, at, height);
    }
    pub fn line(&mut self, span: Span) {
        let at = self.pos();
        match self.lines.last_mut() {
            Some(l) if l.1 == span => {}
            Some(l) if l.0 == at => l.1 = span,
            _ => self.lines.push((at, span)),
        }
    }

    fn thread_place(&mut self, free: Reg) {
        self.load_from(LD, free, RelocTarget::ThreadSlot, 0, free);
        self.rrr(ADD, free, free, Reg::TP);
    }
    pub fn find_thread(&mut self) {
        self.thread_place(Reg::T6);
        self.load(LD, THREAD, Reg::T6, 0);
    }
    pub fn set_thread_ptr(&mut self, block: Reg) {
        self.mov(THREAD, block);
        if self.has_thread_slot {
            self.thread_place(Reg::T6);
            self.store(SD, block, Reg::T6, 0);
        }
    }
    pub fn take_stack(&mut self, top: Reg) {
        self.store(SD, Reg::SP, top, -16);
        self.rri(ADDI, Reg::SP, top, -16);
    }
    pub fn give_stack_back(&mut self) {
        self.load(LD, Reg::SP, Reg::SP, 0);
    }
    pub fn add_far(&mut self, d: Reg, s: Reg, by: i64, free: Reg) {
        if imm::fits12(by) {
            if by != 0 || d != s {
                self.rri(ADDI, d, s, by as i32);
            }
        } else if (-4096..4095).contains(&by) {
            let first = if by < 0 { -2048 } else { 2047 };
            self.rri(ADDI, d, s, first);
            self.rri(ADDI, d, d, by as i32 - first);
        } else {
            self.mov_imm(free, by);
            self.rrr(ADD, d, s, free);
        }
    }
    pub fn grow_stack(&mut self, size: u32) {
        let pages = size / STACK_PAGE;
        if pages == 0 {
            return self.add_far(Reg::SP, Reg::SP, -(size as i64), Reg::T6);
        }
        self.lui(Reg::T6, (STACK_PAGE >> 12) as i32);
        if pages <= UNROLLED_PAGES {
            for _ in 0..pages {
                self.rrr(SUB, Reg::SP, Reg::SP, Reg::T6);
                self.store(SD, Reg::ZERO, Reg::SP, 0);
            }
        } else {
            self.lui(Reg::T5, pages as i32);
            self.rrr(SUB, Reg::T5, Reg::SP, Reg::T5);
            let again = self.label();
            self.bind(again);
            self.rrr(SUB, Reg::SP, Reg::SP, Reg::T6);
            self.store(SD, Reg::ZERO, Reg::SP, 0);
            self.branch(BNE, Reg::SP, Reg::T5, again);
        }
        self.add_far(Reg::SP, Reg::SP, -((size % STACK_PAGE) as i64), Reg::T6);
    }
    pub fn switch_stack(&mut self, save: Reg, to: Reg, block: Option<Reg>) {
        let resume = self.label();
        self.rri(ADDI, Reg::SP, Reg::SP, -SWITCH_IMAGE);
        self.address_of(Reg::T5, resume);
        self.image(true);
        self.store(SD, Reg::SP, save, 0);
        if let Some(block) = block {
            self.set_thread_ptr(block);
        }
        self.mov(Reg::SP, to);
        self.image(false);
        self.rri(ADDI, Reg::SP, Reg::SP, SWITCH_IMAGE);
        self.jr(Reg::T5);
        self.bind(resume);
    }
    fn image(&mut self, stores: bool) {
        let own = SWITCHED_INTS[1..].iter().chain(&SAVED_FLOATS);
        for (k, &r) in [FRAME, Reg::T5].iter().chain(own).enumerate() {
            let at = k as i32 * 8;
            match (stores, r.is_float()) {
                (true, false) => self.store(SD, r, Reg::SP, at),
                (true, true) => self.store(FSD, r, Reg::SP, at),
                (false, false) => self.load(LD, r, Reg::SP, at),
                (false, true) => self.load(FLD, r, Reg::SP, at),
            }
        }
    }

    pub fn mark(&self) -> (usize, usize) {
        (self.buf.len(), self.labels.len())
    }
    pub fn lead(&mut self, (from, labels): (usize, usize), room: usize) -> u32 {
        let to = room.checked_sub(self.buf.len() - from).expect("the start of a function has room");
        let by = (from - to) as u32;
        let at = from as u32;
        self.buf.copy_within(from.., to);
        self.buf.truncate(from);
        self.relocs.iter_mut().filter(|r| r.offset >= at * 4).for_each(|r| r.offset -= by * 4);
        self.jumps.iter_mut().filter(|j| j.at >= at).for_each(|j| j.at -= by);
        self.whole.iter_mut().filter(|w| w.0 >= at).for_each(|w| *w = (w.0 - by, w.1 - by));
        self.labels[labels..].iter_mut().for_each(|l| *l -= by);
        to as u32 * 4
    }
    pub fn place(&self, at: u32, skip: u32) -> u32 {
        self.places[(at.max(skip) / 4) as usize]
    }
    pub fn finish(&mut self) -> Code {
        self.finish_from(0)
    }
    pub fn finish_from(&mut self, skip: u32) -> Code {
        let skip = skip as usize / 4;
        self.measure(skip);
        let size = self.places[self.buf.len()] as usize;
        let mut bytes: Vec<u8> = Vec::with_capacity(size);
        let mut jumps = self.jumps.iter().peekable();
        for k in skip..self.buf.len() {
            let w = self.buf[k];
            if let Some(j) = jumps.next_if(|j| j.at as usize == k) {
                let distance = self.places[self.labels[j.label as usize] as usize] as i32 - self.places[k] as i32;
                put_jump(&mut bytes, w, self.sizes[k], distance);
            } else if self.sizes[k] == 2 {
                let c = if w == TRAPS { 0 } else { compress(w, self.more).expect("what was measured as short is short") };
                bytes.extend(c.to_le_bytes());
            } else {
                bytes.extend(w.to_le_bytes());
            }
        }
        debug_assert_eq!(bytes.len(), size);
        let places = &self.places;
        let place = |offset: u32| places[(offset as usize / 4).max(skip)];
        for &(reloc, label) in &self.addresses {
            self.relocs[reloc as usize].target = RelocTarget::Code(places[self.labels[label as usize] as usize]);
        }
        let entry = |e: &Entry| Reloc { offset: e.at, kind: RelocKind::Pc32, target: RelocTarget::Code(places[self.labels[e.label as usize] as usize]), addend: (e.at - e.table) as i64 };
        let code = Code {
            bytes,
            rodata: self.rodata.as_slice().into(),
            rodata_align: self.rodata_align.max(1),
            rodata_relocs: self.entries.iter().map(entry).collect(),
            relocs: self.relocs.iter().map(|r| Reloc { offset: place(r.offset), ..*r }).collect(),
            traps: self.traps.iter().map(|t| (place(t.0), t.1, t.2)).collect(),
            lines: self.lines.iter().map(|l| (place(l.0), l.1)).collect(),
            heights: self.heights.iter().map(|h| (place(h.0), h.1)).collect(),
            prologue: place(self.prologue),
            whole: self.whole.iter().map(|w| (places[(w.0 as usize).max(skip)], places[(w.1 as usize).max(skip)])).collect(),
            ..Code::default()
        };
        self.changes.iter_mut().for_each(|c| *c = place(*c));
        self.clear_but_changes();
        code
    }
    fn clear_but_changes(&mut self) {
        let changes = std::mem::take(&mut self.changes);
        self.clear();
        self.changes = changes;
    }
    fn measure(&mut self, skip: usize) {
        let n = self.buf.len();
        self.sizes.clear();
        self.sizes.extend(self.buf.iter().map(|w| if *w == TRAPS || compress(*w, self.more).is_some() { 2 } else { 4 }));
        for &(from, to) in &self.whole {
            self.sizes[from as usize..to as usize].fill(4);
        }
        for r in &self.relocs {
            let k = r.offset as usize / 4;
            self.sizes[k..k + 2].fill(4);
        }
        for j in &self.jumps {
            let w = self.buf[j.at as usize];
            self.sizes[j.at as usize] = if w == JAL.0 || is_near_branch(w) { 2 } else { 4 };
        }
        self.jumps.sort_unstable_by_key(|j| j.at);
        self.jumps.retain(|j| j.at as usize >= skip);
        self.places.clear();
        self.places.resize(n + 1, 0);
        loop {
            let mut at = 0;
            for k in skip..n {
                self.places[k] = at;
                at += self.sizes[k] as u32;
            }
            self.places[n] = at;
            let mut grows = false;
            for j in &self.jumps {
                let to = self.labels[j.label as usize];
                assert!(to != UNBOUND, "label {} was never bound", j.label);
                let distance = self.places[to as usize] as i64 - self.places[j.at as usize] as i64;
                let is_jump = self.buf[j.at as usize] & 0x7f == JAL.0;
                let size = &mut self.sizes[j.at as usize];
                let reach = |size: u8| match (is_jump, size) {
                    (true, 2) => 12,
                    (true, 4) => 21,
                    (false, 2) => 9,
                    (false, 4) => 13,
                    (false, 8) => 20,
                    _ => 31,
                };
                while !imm::fits(distance, reach(*size)) {
                    assert!(*size < if is_jump { 8 } else { 12 }, "a function is too large for its jumps");
                    *size += if *size == 2 { 2 } else { 4 };
                    grows = true;
                }
            }
            if !grows {
                return;
            }
        }
    }
}

fn put_jump(out: &mut Vec<u8>, w: u32, size: u8, distance: i32) {
    let is_jump = w & 0x7f == JAL.0;
    match (size, is_jump) {
        (2, true) => out.extend(jump(distance).expect("measured").to_le_bytes()),
        (2, false) => out.extend(branch(w, distance).expect("measured").to_le_bytes()),
        (4, true) => out.extend((w | imm::jump_field(distance)).to_le_bytes()),
        (4, false) => out.extend((w | imm::branch_field(distance)).to_le_bytes()),
        (8, true) => put_far_jump(out, w, distance),
        _ => {
            out.extend((Branch(w).negate().0 | imm::branch_field(size as i32)).to_le_bytes());
            put_jump(out, JAL.0, size - 4, distance - 4);
        }
    }
}
fn put_far_jump(out: &mut Vec<u8>, w: u32, distance: i32) {
    let link = w >> 7 & 31;
    let base = if link == 0 { Reg::T5.enc() } else { link };
    let (pages, low) = imm::high_and_low(distance as i64);
    out.extend((AUIPC.0 | base << 7 | (pages as u32) << 12).to_le_bytes());
    out.extend((JALR.0 | link << 7 | base << 15 | (low as u32) << 20).to_le_bytes());
}
