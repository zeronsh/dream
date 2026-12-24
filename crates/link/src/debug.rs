use crate::lines::Position;
use dream_base::SourceMap;
use dream_obj::{Arch, Code, FRAME_FROM_S0, extra_stack_of};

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
const CFA_REMEMBER_STATE: u8 = 0x0a;
const CFA_RESTORE_STATE: u8 = 0x0b;
const CFA_DEF_CFA: u8 = 0x0c;
const CFA_DEF_CFA_REGISTER: u8 = 0x0d;
const CFA_DEF_CFA_OFFSET: u8 = 0x0e;
const DWARF_RBP: u8 = 6;
const DWARF_RSP: u8 = 7;
const DWARF_RETURN_ADDRESS: u8 = 16;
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
        Arch::X64 => body.extend([DWARF_RETURN_ADDRESS, CFA_DEF_CFA, DWARF_RSP, 8, CFA_OFFSET | DWARF_RETURN_ADDRESS, 1]),
        Arch::A64 => body.extend([DWARF_X30, CFA_DEF_CFA, DWARF_SP, 0]),
        Arch::Rv64 => body.extend([RISCV_RA, CFA_DEF_CFA, RISCV_SP, 0]),
        Arch::Wasm32 => {}
    }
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
    saved: Vec<(u8, u32)>,
    depth: u32,
}

impl FrameRules {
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
    fn define_depth(&mut self, depth: u32) {
        self.body.push(CFA_DEF_CFA_OFFSET);
        uleb(&mut self.body, depth as u64);
    }
    fn save(&mut self, (register, depth): (u8, u32)) {
        if register < CFA_OFFSET_REGISTERS {
            self.body.push(CFA_OFFSET | register);
        } else {
            self.body.extend([CFA_OFFSET_EXTENDED, register]);
        }
        uleb(&mut self.body, depth as u64 / 8);
    }
    fn leave(&mut self) {
        self.define_depth(8);
        self.body.extend(self.saved.iter().map(|s| CFA_RESTORE | s.0));
    }
    fn enter(&mut self) {
        self.define_depth(self.depth);
        for s in self.saved.clone() {
            self.save(s);
        }
    }
    fn follow(&mut self, steps: &[(u32, PrologueStep)]) {
        let mut depth = 8u32;
        for (end, step) in steps {
            self.advance(*end);
            match *step {
                PrologueStep::Push(r) => {
                    depth += 8;
                    self.save((DWARF_REGISTER[r as usize], depth));
                }
                PrologueStep::Reserve(n) => depth = depth.wrapping_add(n),
                PrologueStep::Probes => continue,
                PrologueStep::FramePointer => {
                    self.body.extend([CFA_DEF_CFA_REGISTER, DWARF_RBP]);
                    return;
                }
            }
            self.define_depth(depth);
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum FrameChange {
    Starts,
    Leaves,
    Enters,
}

fn frame_entry_start(c: &Code) -> Vec<u8> {
    let mut body = Vec::with_capacity(64);
    body.extend(0u32.to_le_bytes());
    body.extend(0u64.to_le_bytes());
    body.extend((c.bytes.len() as u64).to_le_bytes());
    body
}

const HAS_FRAME_RECORD: u32 = 0x0400_0000;
const MOV_X29_SP: u32 = 0x9100_03fd;
const ADDED_TO_SP: u32 = 0xfff << 10;
const SAVED_PAIRS: [(u32, u8); 9] = [(1, 19), (2, 21), (4, 23), (8, 25), (0x10, 27), (0x100, 72), (0x200, 74), (0x400, 76), (0x800, 78)];

fn frame_entry_a64(c: &Code) -> Vec<u8> {
    let mut rules = FrameRules { body: frame_entry_start(c), at: 0, saved: vec![], depth: 16 };
    let words = c.bytes[c.prologue as usize..].as_chunks::<4>().0;
    let sets_frame = words.iter().position(|w| u32::from_le_bytes(*w) & !ADDED_TO_SP == MOV_X29_SP);
    let Some(at) = sets_frame.filter(|_| c.unwind & HAS_FRAME_RECORD != 0) else { return rules.body };
    let mut depth = 16;
    let mut save = |r| {
        depth += 8;
        (r, depth)
    };
    let pairs = SAVED_PAIRS.iter().filter(|p| c.unwind & p.0 != 0);
    let saved: Vec<(u8, u32)> = [(DWARF_X29, 16), (DWARF_X30, 8)].into_iter().chain(pairs.flat_map(|p| [save(p.1), save(p.1 + 1)])).collect();
    let end = c.bytes.len() as u32;
    let built = c.prologue + at as u32 * 4 + 4;
    let mut from = built;
    for &(start, until) in c.unframed.iter().filter(|r| r.1 > built).chain(&[(end, end)]) {
        if from < start {
            rules.advance(from);
            rules.body.extend([CFA_REMEMBER_STATE, CFA_DEF_CFA, DWARF_X29, 16]);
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
    let mut rules = FrameRules { body: frame_entry_start(c), at: 0, saved: vec![], depth: 0 };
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

fn frame_entry(c: &Code) -> Vec<u8> {
    let bare_entry = c.unframed.first().is_some_and(|r| r.0 == 0);
    let frameless = bare_entry && c.prologue == 0;
    let mut steps = vec![];
    let (mut at, mut depth, mut saved) = (c.prologue, 8u32, vec![]);
    while !frameless && let Some((len, step)) = prologue_step(&c.bytes[at as usize..]) {
        at += len as u32;
        match step {
            PrologueStep::Push(r) => {
                depth += 8;
                saved.push((DWARF_REGISTER[r as usize], depth));
            }
            PrologueStep::Reserve(n) => depth = depth.wrapping_add(n),
            PrologueStep::FramePointer if at == c.prologue + 4 && saved == [(DWARF_RBP, 16)] => {
                steps.push((at, step));
                break;
            }
            PrologueStep::FramePointer => break,
            PrologueStep::Probes => continue,
        }
        steps.push((at, step));
    }
    let mut rules = FrameRules { body: frame_entry_start(c), at: 0, saved, depth };
    if frameless {
        return rules.body;
    }
    let mut changes = vec![(c.prologue, FrameChange::Starts)];
    for &(start, end) in &c.unframed {
        changes.push((start, FrameChange::Leaves));
        changes.push((end, FrameChange::Enters));
    }
    changes.retain(|x| x.1 == FrameChange::Starts || x.0 != c.prologue && x.0 != 0 && x.0 < c.bytes.len() as u32);
    changes.sort_by_key(|c| c.0);
    let mut inside = false;
    for (at, change) in changes {
        rules.advance(at);
        match change {
            FrameChange::Starts => {
                if inside {
                    rules.leave();
                }
                rules.follow(&steps);
            }
            FrameChange::Leaves => rules.leave(),
            FrameChange::Enters => rules.enter(),
        }
        inside = change != FrameChange::Leaves;
    }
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
        let started = [0x41, CFA_OFFSET | 3, 2, CFA_DEF_CFA_OFFSET, 16, 0x44, CFA_DEF_CFA_OFFSET, 32];
        assert_eq!(rules(&[&push_rbx, &reserve_16, &[0x90; 9]], 24, 0, &[]), started);
        assert_eq!(rules(&[&[0x90; 9]], 0, 0, &[(0, 9)]), []);
        let late = rules(&[&[0x90; 3], &push_rbx, &reserve_16, &[0x90; 9], &[0x90; 200]], 24, 3, &[(0, 3), (17, 117)]);
        let after = [0x49, CFA_DEF_CFA_OFFSET, 8, CFA_RESTORE | 3, CFA_ADVANCE_LOC1, 100, CFA_DEF_CFA_OFFSET, 32, CFA_OFFSET | 3, 2];
        assert_eq!(late, [&[0x43][..], &started, &after].concat());
    }

    #[test]
    fn frames_with_a_record_end_where_code_has_none() {
        let (nop, mov) = (0xd503_201fu32.to_le_bytes(), MOV_X29_SP.to_le_bytes());
        let words = [nop, nop, mov, nop, nop, nop, nop, nop];
        let rules = |unframed: &[(u32, u32)]| {
            let c = Code { bytes: words.concat(), frame_size: 16, prologue: 4, unwind: HAS_FRAME_RECORD | 1, unframed: unframed.to_vec(), ..Default::default() };
            frame_entry_a64(&c)[20..].to_vec()
        };
        let framed = [CFA_REMEMBER_STATE, CFA_DEF_CFA, DWARF_X29, 16, CFA_OFFSET | 29, 2, CFA_OFFSET | 30, 1, CFA_OFFSET | 19, 3, CFA_OFFSET | 20, 4];
        assert_eq!(rules(&[(0, 4)]), [&[0x4c][..], &framed].concat());
        assert_eq!(rules(&[(0, 4), (16, 24)]), [&[0x4c][..], &framed, &[0x44, CFA_RESTORE_STATE, 0x48], &framed].concat());
        assert_eq!(rules(&[(0, 4), (28, 32)]), [&[0x4c][..], &framed, &[0x50, CFA_RESTORE_STATE]].concat());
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
        let (push_rbp, mov_rbp_rsp, realign, reserve) = ([0x55], [0x48, 0x89, 0xe5], [0x48, 0x83, 0xe4, 0xe0], [0x48, 0x83, 0xec, 64]);
        let found = rules(&[&push_rbp, &mov_rbp_rsp, &realign, &reserve, &[0x90; 9]], 120, 0, &[]);
        assert_eq!(found, [0x41, CFA_OFFSET | 6, 2, CFA_DEF_CFA_OFFSET, 16, 0x43, CFA_DEF_CFA_REGISTER, DWARF_RBP]);
    }
}
