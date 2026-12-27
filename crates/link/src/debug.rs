use crate::lines::Position;
use dream_base::SourceMap;
use dream_obj::{Arch, Code, FRAME_FROM_S0, Height, extra_stack_of};

const LINE_BASE: i32 = -5;
const LINE_RANGE: i32 = 14;
const OPCODE_BASE: u8 = 13;
const LNS_COPY: u8 = 1;
const LNS_ADVANCE_PC: u8 = 2;
const LNS_ADVANCE_LINE: u8 = 3;
const LNS_SET_FILE: u8 = 4;
const LNS_SET_COLUMN: u8 = 5;
const LNE_END_SEQUENCE: u8 = 1;
const LNE_SET_ADDRESS: u8 = 2;

const CFA_ADVANCE_LOC: u8 = 0x40;
const CFA_ADVANCE_LOC1: u8 = 0x02;
const CFA_ADVANCE_LOC4: u8 = 0x04;
const CFA_OFFSET: u8 = 0x80;
const CFA_RESTORE: u8 = 0xc0;
const CFA_OFFSET_EXTENDED: u8 = 0x05;
const CFA_OFFSET_REGISTERS: u8 = 64;
const CFA_RESTORE_EXTENDED: u8 = 0x06;
const CFA_UNDEFINED: u8 = 0x07;
const CFA_DEF_CFA_EXPRESSION: u8 = 0x0f;
const CFA_EXPRESSION: u8 = 0x10;
const OP_DEREF: u8 = 0x06;
const OP_PLUS_UCONST: u8 = 0x23;
const OP_BREG0: u8 = 0x70;
const CFA_REMEMBER_STATE: u8 = 0x0a;
const CFA_RESTORE_STATE: u8 = 0x0b;
const CFA_DEF_CFA: u8 = 0x0c;
const CFA_DEF_CFA_REGISTER: u8 = 0x0d;
const CFA_DEF_CFA_OFFSET: u8 = 0x0e;
const DWARF_RBP: u8 = 6;
const DWARF_RSP: u8 = 7;
const DWARF_RETURN_ADDRESS: u8 = 16;
const DWARF_R15: u8 = 15;
const DWARF_X28: u8 = 28;
const DWARF_X29: u8 = 29;
const DWARF_X30: u8 = 30;
const DWARF_SP: u8 = 31;
const RISCV_RA: u8 = 1;
const RISCV_SP: u8 = 2;
const RISCV_S0: u8 = 8;
const DWARF_REGISTER: [u8; 16] = [0, 2, 1, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15];

fn uleb(out: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        out.push(v as u8 | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}
fn sleb(out: &mut Vec<u8>, mut v: i64) {
    loop {
        let byte = v as u8 & 0x7f;
        v >>= 7;
        if v == 0 && byte & 0x40 == 0 || v == -1 && byte & 0x40 != 0 {
            return out.push(byte);
        }
        out.push(byte | 0x80);
    }
}

pub fn line_header(sources: &SourceMap, files: &[u32], program_size: usize) -> Vec<u8> {
    let mut rest = vec![1, 1, 1, LINE_BASE as u8, LINE_RANGE as u8, OPCODE_BASE];
    rest.extend([0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]);
    rest.push(0);
    for f in files {
        rest.extend(sources.numbered(*f).path.as_os_str().as_encoded_bytes());
        rest.extend([0, 0, 0, 0]);
    }
    rest.push(0);
    let mut out = vec![];
    out.extend(((2 + 4 + rest.len() + program_size) as u32).to_le_bytes());
    out.extend(4u16.to_le_bytes());
    out.extend((rest.len() as u32).to_le_bytes());
    out.extend(rest);
    out
}

pub fn put_address(out: &mut Vec<u8>, address: u64) {
    out.extend([0, 9, LNE_SET_ADDRESS]);
    out.extend(address.to_le_bytes());
}

pub struct LineProgram {
    last: Option<Position>,
    file: u32,
    line: i32,
    column: u32,
    at: u32,
}
impl Default for LineProgram {
    fn default() -> LineProgram {
        LineProgram { last: None, file: 1, line: 1, column: 0, at: 0 }
    }
}
impl LineProgram {
    pub fn start_after(&mut self, offset: u32, at: Position) {
        *self = LineProgram { last: Some(at), file: at.file + 1, line: at.line as i32, column: at.column, at: offset };
    }
    pub fn put(&mut self, out: &mut Vec<u8>, offset: u32, at: Position) {
        if self.last == Some(at) {
            return;
        }
        if at.file + 1 != self.file {
            out.push(LNS_SET_FILE);
            uleb(out, at.file as u64 + 1);
        }
        if at.column != self.column {
            out.push(LNS_SET_COLUMN);
            uleb(out, at.column as u64);
        }
        let line_delta = at.line as i32 - self.line;
        let pc_delta = offset - self.at;
        let special = (line_delta - LINE_BASE) as i64 + LINE_RANGE as i64 * pc_delta as i64 + OPCODE_BASE as i64;
        if (LINE_BASE..LINE_BASE + LINE_RANGE).contains(&line_delta) && special <= 255 {
            out.push(special as u8);
        } else {
            out.push(LNS_ADVANCE_PC);
            uleb(out, pc_delta as u64);
            out.push(LNS_ADVANCE_LINE);
            sleb(out, line_delta as i64);
            out.push(LNS_COPY);
        }
        self.start_after(offset, at);
    }
    pub fn end(&self, out: &mut Vec<u8>, size: u32) {
        out.push(LNS_ADVANCE_PC);
        uleb(out, (size - self.at) as u64);
        out.extend([0, 1, LNE_END_SEQUENCE]);
    }
}

pub const FRAME_ADDRESS: usize = 8;
const LOOP_OF_PROBES: usize = 27;

pub fn put_frame(arch: Arch, code: &Code, out: &mut Vec<u8>) {
    let entry = match arch {
        Arch::X64 => frame_entry(code),
        Arch::A64 => frame_entry_a64(code),
        Arch::Rv64 => frame_entry_rv64(code),
        Arch::Wasm32 => vec![],
    };
    sized_entry(entry, out);
}

fn sized_entry(mut body: Vec<u8>, out: &mut Vec<u8>) {
    body.resize((body.len() + 4).next_multiple_of(8) - 4, 0);
    out.extend((body.len() as u32).to_le_bytes());
    out.extend(body);
}

pub fn common_frame_entry(arch: Arch) -> Vec<u8> {
    let mut body = u32::MAX.to_le_bytes().to_vec();
    body.extend([1, 0, 1]);
    sleb(&mut body, -8);
    match arch {
        Arch::X64 => body.extend([DWARF_RETURN_ADDRESS, CFA_DEF_CFA, DWARF_RSP, 8, CFA_OFFSET | DWARF_RETURN_ADDRESS, 1, CFA_UNDEFINED, DWARF_R15]),
        Arch::A64 => body.extend([DWARF_X30, CFA_DEF_CFA, DWARF_SP, 0, CFA_UNDEFINED, DWARF_X28]),
        Arch::Rv64 => body.extend([RISCV_RA, CFA_DEF_CFA, RISCV_SP, 0]),
        Arch::Wasm32 => {}
    }
    let mut out = vec![];
    sized_entry(body, &mut out);
    out
}

pub fn outermost_frame_entry(arch: Arch, start: u64, size: u64) -> Vec<u8> {
    let return_address = match arch {
        Arch::X64 => DWARF_RETURN_ADDRESS,
        Arch::A64 => DWARF_X30,
        Arch::Rv64 => RISCV_RA,
        Arch::Wasm32 => return vec![],
    };
    let mut body = 0u32.to_le_bytes().to_vec();
    body.extend([start, size].map(u64::to_le_bytes).concat());
    body.extend([CFA_UNDEFINED, return_address]);
    let mut out = vec![];
    sized_entry(body, &mut out);
    out
}

#[derive(Clone, Copy, PartialEq)]
pub enum PrologueStep {
    Push(u8),
    Reserve(u32),
    FramePointer,
    Probes,
}

pub fn prologue_step(code: &[u8]) -> Option<(usize, PrologueStep)> {
    match *code {
        [0x50, 0x48, 0xc7, 0xc0, ..] => Some((LOOP_OF_PROBES, PrologueStep::Probes)),
        [0x85, 0xa4, 0x24, ..] => Some((7, PrologueStep::Probes)),
        [op @ 0x50..=0x57, ..] => Some((1, PrologueStep::Push(op & 7))),
        [0x41, op @ 0x50..=0x57, ..] => Some((2, PrologueStep::Push(8 | op & 7))),
        [0x48, 0x83, 0xec, n, ..] => Some((4, PrologueStep::Reserve(n as i8 as u32))),
        [0x48, 0x81, 0xec, a, b, c, d, ..] => Some((7, PrologueStep::Reserve(u32::from_le_bytes([a, b, c, d])))),
        [0x48, 0x8b, 0xec, ..] | [0x48, 0x89, 0xe5, ..] => Some((3, PrologueStep::FramePointer)),
        _ => None,
    }
}

struct FrameRules {
    body: Vec<u8>,
    at: u32,
}

impl FrameRules {
    fn new(c: &Code) -> FrameRules {
        FrameRules { body: frame_entry_start(c), at: 0 }
    }
    fn advance(&mut self, to: u32) {
        let n = to - self.at;
        self.at = to;
        match n {
            0 => {}
            1..64 => self.body.push(CFA_ADVANCE_LOC | n as u8),
            64..256 => self.body.extend([CFA_ADVANCE_LOC1, n as u8]),
            _ => {
                self.body.push(CFA_ADVANCE_LOC4);
                self.body.extend(n.to_le_bytes());
            }
        }
    }
    fn save(&mut self, (register, depth): (u8, u32)) {
        if register < CFA_OFFSET_REGISTERS {
            self.body.push(CFA_OFFSET | register);
        } else {
            self.body.extend([CFA_OFFSET_EXTENDED, register]);
        }
        uleb(&mut self.body, depth as u64 / 8);
    }
    fn loses(&mut self, registers: impl Iterator<Item = u8>) {
        registers.for_each(|r| self.body.extend([CFA_UNDEFINED, r]));
    }
    fn restore(&mut self, register: u8) {
        if register < CFA_OFFSET_REGISTERS {
            self.body.push(CFA_RESTORE | register);
        } else {
            self.body.extend([CFA_RESTORE_EXTENDED, register]);
        }
    }
    fn expression(&mut self, rule: &[u8], expression: &[u8]) {
        self.body.extend(rule);
        uleb(&mut self.body, expression.len() as u64);
        self.body.extend(expression);
    }
    fn follow(&mut self, entered: Frame, body: Frame, places: &[(u32, Frame)], return_address: u8) {
        let returns = places.iter().rposition(|p| p.1 == body).unwrap_or(0);
        let (mut last, mut is_remembered) = (entered, false);
        for (k, &(at, now)) in places.iter().enumerate() {
            if now == last {
                continue;
            }
            self.advance(at);
            if is_remembered && now == body {
                self.body.push(CFA_RESTORE_STATE);
                is_remembered = false;
            } else {
                if last == body && k < returns && !body.saved.is_empty() {
                    self.body.push(CFA_REMEMBER_STATE);
                    is_remembered = true;
                }
                self.turn(&last, &now, return_address);
            }
            last = now;
        }
    }
    fn turn(&mut self, from: &Frame, to: &Frame, return_address: u8) {
        if to.is_unknown != from.is_unknown {
            self.body.extend(if to.is_unknown { [CFA_UNDEFINED, return_address] } else { [CFA_RESTORE_EXTENDED, return_address] });
        }
        let caller = |f: &Frame| (f.base, f.depth, f.own_stack);
        if caller(to) != caller(from) {
            if to.own_stack {
                let mut found = vec![OP_BREG0 + to.base];
                sleb(&mut found, to.depth as i64 - 8);
                found.extend([OP_DEREF, OP_PLUS_UCONST, 8]);
                self.expression(&[CFA_DEF_CFA_EXPRESSION], &found);
            } else if from.own_stack || from.base != to.base && from.depth != to.depth {
                self.body.extend([CFA_DEF_CFA, to.base]);
                uleb(&mut self.body, to.depth as u64);
            } else if from.base != to.base {
                self.body.extend([CFA_DEF_CFA_REGISTER, to.base]);
            } else {
                self.body.push(CFA_DEF_CFA_OFFSET);
                uleb(&mut self.body, to.depth as u64);
            }
        }
        for s in from.saved.iter().filter(|s| !to.saved.contains(s)) {
            self.restore(s.0);
        }
        for s in to.saved {
            if to.own_stack {
                let mut at = vec![OP_BREG0 + to.base];
                sleb(&mut at, to.depth as i64 - s.1 as i64);
                self.expression(&[CFA_EXPRESSION, s.0], &at);
            } else if from.own_stack || !from.saved.contains(s) || from.is_unknown && s.0 == return_address {
                self.save(*s);
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
struct Frame<'a> {
    base: u8,
    depth: u32,
    saved: &'a [(u8, u32)],
    own_stack: bool,
    is_unknown: bool,
}
impl<'a> Frame<'a> {
    fn new(base: u8, depth: u32, saved: &'a [(u8, u32)]) -> Frame<'a> {
        Frame { base, depth, saved, own_stack: false, is_unknown: false }
    }
}

fn frame_entry_start(c: &Code) -> Vec<u8> {
    let mut body = Vec::with_capacity(64);
    body.extend(0u32.to_le_bytes());
    body.extend(0u64.to_le_bytes());
    body.extend((c.bytes.len() as u64).to_le_bytes());
    body
}

const HAS_FRAME_RECORD: u32 = 0x0400_0000;
const SAVED_PAIRS: [(u32, u8); 9] = [(1, 19), (2, 21), (4, 23), (8, 25), (0x10, 27), (0x100, 72), (0x200, 74), (0x400, 76), (0x800, 78)];

const KEPT_ON_ARM: std::ops::Range<u8> = 19..27;

fn frame_entry_a64(c: &Code) -> Vec<u8> {
    let has_record = c.unwind & HAS_FRAME_RECORD != 0;
    let mut depth = 16;
    let mut save = |r| {
        depth += 8;
        (r, depth)
    };
    let pairs = SAVED_PAIRS.iter().filter(|p| c.unwind & p.0 != 0);
    let saved: Vec<(u8, u32)> = [(DWARF_X29, 16), (DWARF_X30, 8)].into_iter().chain(pairs.flat_map(|p| [save(p.1), save(p.1 + 1)])).collect();
    let bare = Frame::new(DWARF_SP, 0, &[]);
    let body = if has_record { Frame::new(DWARF_X29, 16, &saved) } else { Frame { depth: (c.unwind >> 12 & 0xfff) * 16, ..bare } };
    let built = c.heights.iter().find(|h| h.0 >= c.prologue && h.1 == Height::BODY).map_or(c.prologue, |h| h.0);
    let first = c.heights.iter().filter(|h| h.0 >= c.prologue).find_map(|h| h.1.bytes_from_caller().filter(|n| *n > 0));
    let pushes = first == Some(16);
    let mut places: Vec<u32> = c.unframed.iter().flat_map(|r| [r.0, r.1]).chain(c.heights.iter().map(|h| h.0)).chain([0]).collect();
    places.sort_unstable();
    places.dedup();
    let mut rules = FrameRules::new(c);
    rules.loses(KEPT_ON_ARM.filter(|r| c.clobbers >> r & 1 != 0 && saved.iter().all(|s| s.0 != *r)));
    let mut frames = Vec::with_capacity(places.len());
    let (mut unframed, mut heights, mut height) = (c.unframed.iter().peekable(), c.heights.iter().peekable(), Height::BODY);
    for at in places.into_iter().filter(|p| *p < c.bytes.len() as u32) {
        while let Some(h) = heights.next_if(|h| h.0 <= at) {
            height = h.1;
        }
        while unframed.next_if(|r| r.1 <= at).is_some() {}
        let is_bare = unframed.peek().is_some_and(|r| r.0 <= at);
        let now = match height {
            Height::BODY if is_bare => bare,
            Height::BODY => body,
            Height::UNKNOWN => Frame { is_unknown: true, ..if is_bare { bare } else { body } },
            height => {
                let depth = height.bytes_from_caller().expect("what is pushed on ARM is told from the caller");
                let kept = match depth {
                    _ if !has_record => &[][..],
                    _ if at < built && pushes => &saved[..saved.iter().take_while(|s| s.1 <= depth).count()],
                    _ if at < built || saved.iter().any(|s| s.1 > depth) => &[],
                    _ => &saved[..],
                };
                Frame { depth, saved: kept, ..bare }
            }
        };
        frames.push((at, now));
    }
    rules.follow(bare, body, &frames, DWARF_X30);
    rules.body
}

const SAVED_ON_RISCV: [u8; 25] = [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 40, 41, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59];

fn below_on_riscv(c: &Code) -> u32 {
    c.frame_size - extra_stack_of(c.unwind)
}

fn built_on_riscv(c: &Code) -> Option<u32> {
    const MV_S0_SP: u16 = 0x840a;
    const SUB_SP_T6: u32 = 0x41f1_0133;
    const BNE_SP_T5: u32 = 0x01e1_1063;
    const PAGE: u32 = 4096;
    let below = below_on_riscv(c);
    let mut pages = 1u32;
    let mut at = c.prologue as usize;
    let mut depth = 0u32;
    while let Some(half) = c.bytes.get(at..at + 2) {
        let half = u16::from_le_bytes(half.try_into().unwrap());
        let word = c.bytes.get(at..at + 4).map_or(0, |w| u32::from_le_bytes(w.try_into().unwrap()));
        at += if half & 3 == 3 { 4 } else { 2 };
        let bit = |from: u32, to: u32| (half as u32 >> from & 1) << to;
        depth = depth.wrapping_sub(match half {
            _ if half & 0xef83 == 0x6101 => (bit(12, 9) | bit(6, 4) | bit(5, 6) | bit(4, 8) | bit(3, 7) | bit(2, 5)).wrapping_sub(bit(12, 10)),
            _ if half & 0xef83 == 0x0101 => (half as u32 >> 2 & 31).wrapping_sub(bit(12, 5)),
            _ if word & 0xf_ffff == 0x1_0113 => (word as i32 >> 20) as u32,
            _ if word == SUB_SP_T6 => PAGE.wrapping_neg(),
            _ if word & 0x01ff_f07f == BNE_SP_T5 => (pages - 1).wrapping_mul(PAGE).wrapping_neg(),
            _ => 0,
        });
        if word & 0xfff == 0xf37 {
            pages = word >> 12;
        } else if half & 0xff83 == 0x6f01 {
            pages = half as u32 >> 2 & 31;
        }
        if c.unwind & FRAME_FROM_S0 != 0 && half == MV_S0_SP || c.unwind & FRAME_FROM_S0 == 0 && depth >= below {
            return Some(at as u32);
        }
    }
    None
}

fn frame_entry_rv64(c: &Code) -> Vec<u8> {
    let mut rules = FrameRules::new(c);
    let Some(built) = Some(c).filter(|c| c.unwind != 0 || c.frame_size != 0).and_then(built_on_riscv) else { return rules.body };
    let saved = SAVED_ON_RISCV.iter().enumerate().filter(|(k, _)| c.unwind >> k & 1 != 0);
    let saved: Vec<(u8, u32)> = saved.zip(1..).map(|((_, r), place)| (*r, place * 8)).collect();
    let end = c.bytes.len() as u32;
    let mut from = built;
    for &(start, until) in c.unframed.iter().filter(|r| r.1 > built).chain(&[(end, end)]) {
        if from < start {
            rules.advance(from);
            rules.body.push(CFA_REMEMBER_STATE);
            rules.body.extend(if c.unwind & FRAME_FROM_S0 != 0 { [CFA_DEF_CFA, RISCV_S0] } else { [CFA_DEF_CFA, RISCV_SP] });
            uleb(&mut rules.body, if c.unwind & FRAME_FROM_S0 != 0 { 16 } else { below_on_riscv(c) as u64 });
            saved.iter().for_each(|s| rules.save(*s));
            if start < end {
                rules.advance(start);
                rules.body.push(CFA_RESTORE_STATE);
            }
        }
        from = until;
    }
    rules.body
}

const KEPT_ON_X64: [u8; 5] = [3, 5, 12, 13, 14];
const TAKES_STACK: [u8; 8] = [0x48, 0x89, 0x66, 0xf8, 0x48, 0x8d, 0x66, 0xf8];

fn frame_entry(c: &Code) -> Vec<u8> {
    let takes_stack = c.bytes.starts_with(&TAKES_STACK);
    let entered = if takes_stack { TAKES_STACK.len() as u32 } else { 0 };
    let start = c.prologue.max(entered);
    let frameless = c.prologue == 0 && c.unframed.first().is_some_and(|r| r.0 == 0);
    let strays = &c.heights[c.heights.partition_point(|h| h.0 <= start)..];
    let limit = strays.first().map_or(c.bytes.len() as u32, |h| h.0);
    let (mut at, mut depth, mut saved, mut steps, mut record) = (start, 8u32, vec![], vec![], None);
    while !frameless && record.is_none() && let Some((len, step)) = prologue_step(&c.bytes[at as usize..]) {
        at += len as u32;
        if at >= limit {
            break;
        }
        match step {
            PrologueStep::Push(r) => {
                depth += 8;
                saved.push((DWARF_REGISTER[r as usize], depth));
            }
            PrologueStep::Reserve(n) => depth = depth.wrapping_add(n),
            PrologueStep::Probes => continue,
            PrologueStep::FramePointer => record = Some(depth),
        }
        steps.push((at, depth, saved.len()));
    }
    let built = steps.last().map_or(start, |s| s.0);
    let of_caller = Frame::new(DWARF_RSP, 8, &[]);
    let bare = Frame { own_stack: takes_stack, ..of_caller };
    let body = match record {
        Some(depth) => Frame { base: DWARF_RBP, depth, saved: &saved, ..bare },
        None => Frame { depth, saved: &saved, ..bare },
    };
    let mut places: Vec<u32> = steps.iter().map(|s| s.0).chain(c.unframed.iter().flat_map(|r| [r.0, r.1])).chain(c.heights.iter().map(|h| h.0)).chain([entered, start]).collect();
    places.sort_unstable();
    places.dedup();
    let mut rules = FrameRules::new(c);
    rules.loses(KEPT_ON_X64.iter().filter(|r| c.clobbers >> **r & 1 != 0).map(|r| DWARF_REGISTER[*r as usize]).filter(|r| saved.iter().all(|s| s.0 != *r)));
    let mut frames = Vec::with_capacity(places.len());
    let (mut unframed, mut heights, mut height) = (c.unframed.iter().peekable(), c.heights.iter().peekable(), Height::BODY);
    for at in places.into_iter().filter(|p| *p < c.bytes.len() as u32) {
        while let Some(h) = heights.next_if(|h| h.0 <= at) {
            height = h.1;
        }
        while unframed.next_if(|r| r.1 <= at).is_some() {}
        let is_bare = frameless || at < start || unframed.peek().is_some_and(|r| r.0 <= at);
        let around = if is_bare { bare } else { body };
        let now = match height {
            _ if at < entered => of_caller,
            _ if !is_bare && at < built => steps.iter().rfind(|s| s.0 <= at).map_or(bare, |s| Frame { depth: s.1, saved: &saved[..s.2], ..bare }),
            Height::CALLER => of_caller,
            Height::UNKNOWN => Frame { is_unknown: true, ..around },
            height => match height.bytes_from_caller() {
                Some(depth) => Frame { depth, saved: &saved[..saved.partition_point(|s| s.1 <= depth)], ..bare },
                None if around.base == DWARF_RSP => Frame { depth: around.depth + height.bytes_below(), ..around },
                None => around,
            },
        };
        frames.push((at, now));
    }
    rules.follow(of_caller, body, &frames, DWARF_RETURN_ADDRESS);
    rules.body
}

pub fn compile_unit(sources: &SourceMap, text_address: u64, text_size: u64) -> (Vec<u8>, Vec<u8>) {
    const TAG_COMPILE_UNIT: u8 = 0x11;
    const AT_NAME: u8 = 0x03;
    const AT_STMT_LIST: u8 = 0x10;
    const AT_LOW_PC: u8 = 0x11;
    const AT_HIGH_PC: u8 = 0x12;
    const AT_COMP_DIR: u8 = 0x1b;
    const AT_PRODUCER: u8 = 0x25;
    const FORM_ADDR: u8 = 0x01;
    const FORM_DATA8: u8 = 0x07;
    const FORM_STRING: u8 = 0x08;
    const FORM_SEC_OFFSET: u8 = 0x17;
    let mut abbreviations = vec![1, TAG_COMPILE_UNIT, 0];
    abbreviations.extend([AT_PRODUCER, FORM_STRING, AT_NAME, FORM_STRING, AT_COMP_DIR, FORM_STRING, AT_LOW_PC, FORM_ADDR, AT_HIGH_PC, FORM_DATA8, AT_STMT_LIST, FORM_SEC_OFFSET]);
    abbreviations.extend([0, 0, 0]);
    let mut unit = vec![];
    unit.extend(4u16.to_le_bytes());
    unit.extend(0u32.to_le_bytes());
    unit.extend([8, 1]);
    unit.extend(b"dream\0");
    unit.extend(sources.in_order().find(|f| !f.module.starts_with("std.")).or(sources.files.first()).map_or(&b"program"[..], |f| f.path.as_os_str().as_encoded_bytes()));
    unit.extend(b"\0.\0");
    unit.extend(text_address.to_le_bytes());
    unit.extend(text_size.to_le_bytes());
    unit.extend(0u32.to_le_bytes());
    let mut info = (unit.len() as u32).to_le_bytes().to_vec();
    info.extend(unit);
    (abbreviations, info)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_obj::extra_stack;

    fn rules(code: &[&[u8]], frame_size: u32, prologue: u32, unframed: &[(u32, u32)]) -> Vec<u8> {
        let c = Code { bytes: code.concat(), frame_size, prologue, unframed: unframed.to_vec(), ..Default::default() };
        frame_entry(&c)[20..].to_vec()
    }

    #[test]
    fn frames_follow_the_prologue_and_unframed_code() {
        let (push_rbx, reserve_16) = ([0x53], [0x48, 0x83, 0xec, 16]);
        let started = [0x41, CFA_DEF_CFA_OFFSET, 16, CFA_OFFSET | 3, 2, 0x44, CFA_DEF_CFA_OFFSET, 32];
        assert_eq!(rules(&[&push_rbx, &reserve_16, &[0x90; 9]], 24, 0, &[]), started);
        assert_eq!(rules(&[&[0x90; 9]], 0, 0, &[(0, 9)]), []);
        let late = rules(&[&[0x90; 3], &push_rbx, &reserve_16, &[0x90; 9], &[0x90; 200]], 24, 3, &[(0, 3), (17, 117)]);
        let after = [0x49, CFA_REMEMBER_STATE, CFA_DEF_CFA_OFFSET, 8, CFA_RESTORE | 3, CFA_ADVANCE_LOC1, 100, CFA_RESTORE_STATE];
        assert_eq!(late, [&[0x44][..], &started[1..], &after].concat());
    }

    #[test]
    fn frames_with_a_record_end_where_code_has_none() {
        let nop = 0xd503_201fu32.to_le_bytes();
        let rules = |unframed: &[(u32, u32)], more: &[(u32, Height)]| {
            let heights = [&[(4, Height::from_caller(0)), (8, Height::from_caller(16)), (12, Height::BODY)], more].concat();
            let c = Code { bytes: [nop; 8].concat(), frame_size: 16, prologue: 4, unwind: HAS_FRAME_RECORD | 1, unframed: unframed.to_vec(), heights, ..Default::default() };
            frame_entry_a64(&c)[20..].to_vec()
        };
        let record = [CFA_OFFSET | 29, 2, CFA_OFFSET | 30, 1];
        let started = [&[0x48, CFA_DEF_CFA_OFFSET, 16][..], &record, &[0x44, CFA_DEF_CFA_REGISTER, DWARF_X29]].concat();
        let pair = [CFA_OFFSET | 19, 3, CFA_OFFSET | 20, 4];
        let gone = [CFA_REMEMBER_STATE, CFA_DEF_CFA, DWARF_SP, 0, CFA_RESTORE | 29, CFA_RESTORE | 30, CFA_RESTORE | 19, CFA_RESTORE | 20];
        assert_eq!(rules(&[(0, 4)], &[]), [&started[..], &pair].concat());
        assert_eq!(rules(&[(0, 4), (16, 24)], &[]), [&started[..], &pair, &[0x44], &gone, &[0x48, CFA_RESTORE_STATE]].concat());
        assert_eq!(rules(&[(0, 4)], &[(20, Height::from_caller(0)), (24, Height::BODY)]), [&started[..], &pair, &[0x48], &gone, &[0x44, CFA_RESTORE_STATE]].concat());
    }

    #[test]
    fn frames_on_riscv_are_built_when_the_stack_pointer_has_moved_the_whole_way() {
        let rules = |words: &[&[u8]], frame_size: u32, unwind: u32| {
            let c = Code { bytes: [&words.concat()[..], &[0x01, 0, 0x01, 0]].concat(), frame_size, unwind, ..Default::default() };
            frame_entry_rv64(&c)[20..].to_vec()
        };
        let whole = |at: u8, size: &[u8]| [&[at, CFA_REMEMBER_STATE, CFA_DEF_CFA, RISCV_SP][..], size, &[CFA_OFFSET | 1, 1, CFA_OFFSET | 8, 2]].concat();
        let (addi16sp_48, lui_t6_1, sub_sp_t6) = ([0x79, 0x71], [0x85, 0x6f], 0x41f1_0133u32.to_le_bytes());
        assert_eq!(rules(&[&addi16sp_48], 48, 0b11), whole(0x42, &[48]));
        assert_eq!(rules(&[&addi16sp_48], 48 + 192, 0b11 | extra_stack(192).1), whole(0x42, &[48]));
        assert_eq!(rules(&[&addi16sp_48], 48 + 32768, 0b11 | extra_stack(32000).1), whole(0x42, &[48]));
        let two_pages = [&addi16sp_48[..], &lui_t6_1, &sub_sp_t6, &sub_sp_t6];
        assert_eq!(rules(&two_pages, 48 + 8192, 0b11), whole(0x4c, &[0xb0, 0x40]));
        let (lui_t5_5, bne_sp_t5) = ([0x15, 0x6f], 0xffe1_1be3u32.to_le_bytes());
        let five_pages = [&addi16sp_48[..], &lui_t6_1, &lui_t5_5, &sub_sp_t6, &bne_sp_t5];
        assert_eq!(rules(&five_pages, 48 + 5 * 4096, 0b11), whole(0x4e, &[0xb0, 0xa0, 0x01]));
    }

    #[test]
    fn realigned_frames_are_found_through_the_frame_pointer() {
        let (push_rbx, push_rbp, mov_rbp_rsp, realign, reserve) = ([0x53], [0x55], [0x48, 0x89, 0xe5], [0x48, 0x83, 0xe4, 0xe0], [0x48, 0x83, 0xec, 64]);
        let found = rules(&[&push_rbp, &mov_rbp_rsp, &realign, &reserve, &[0x90; 9]], 120, 0, &[]);
        assert_eq!(found, [0x41, CFA_DEF_CFA_OFFSET, 16, CFA_OFFSET | 6, 2, 0x43, CFA_DEF_CFA_REGISTER, DWARF_RBP]);
        let found = rules(&[&push_rbx, &push_rbp, &mov_rbp_rsp, &reserve, &realign, &[0x90; 9]], 120, 0, &[]);
        assert_eq!(found, [0x41, CFA_DEF_CFA_OFFSET, 16, CFA_OFFSET | 3, 2, 0x41, CFA_DEF_CFA_OFFSET, 24, CFA_OFFSET | 6, 3, 0x43, CFA_DEF_CFA_REGISTER, DWARF_RBP]);
    }

    #[test]
    fn frames_follow_what_is_pushed_and_what_is_given_back() {
        let bytes = [&[0x53, 0x48, 0x83, 0xec, 16][..], &[0x90; 20]].concat();
        let heights = vec![(8, Height::below(8)), (10, Height::BODY), (12, Height::from_caller(16)), (13, Height::from_caller(8)), (14, Height::BODY), (16, Height::UNKNOWN), (18, Height::BODY)];
        let c = Code { bytes, heights, clobbers: 1 << 12 | 1 << 3 | 1, ..Default::default() };
        let started = [CFA_UNDEFINED, 12, 0x41, CFA_DEF_CFA_OFFSET, 16, CFA_OFFSET | 3, 2, 0x44, CFA_DEF_CFA_OFFSET, 32];
        let pushed = [0x43, CFA_REMEMBER_STATE, CFA_DEF_CFA_OFFSET, 40, 0x42, CFA_RESTORE_STATE];
        let left = [0x42, CFA_REMEMBER_STATE, CFA_DEF_CFA_OFFSET, 16, 0x41, CFA_DEF_CFA_OFFSET, 8, CFA_RESTORE | 3, 0x41, CFA_RESTORE_STATE];
        let switched = [0x42, CFA_REMEMBER_STATE, CFA_UNDEFINED, DWARF_RETURN_ADDRESS, 0x42, CFA_RESTORE_STATE];
        assert_eq!(frame_entry(&c)[20..], [&started[..], &pushed, &left, &switched].concat());
    }
}
