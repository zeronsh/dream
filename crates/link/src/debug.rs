use crate::CodeRef;
use crate::lines::LineIndex;
use dream_base::SourceMap;
use dream_base::par::par_map;
use std::ops::Range;

pub struct Function<'a> {
    pub address: u64,
    pub code: &'a CodeRef<'a>,
}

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
const CFA_DEF_CFA: u8 = 0x0c;
const CFA_DEF_CFA_REGISTER: u8 = 0x0d;
const CFA_DEF_CFA_OFFSET: u8 = 0x0e;
const DWARF_RBP: u8 = 6;
const DWARF_RSP: u8 = 7;
const DWARF_RETURN_ADDRESS: u8 = 16;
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

pub fn sections(functions: &[Function<'_>], chunks: &[Range<usize>], index: &LineIndex<'_>, sources: &SourceMap, text_address: u64, text_size: u64) -> Vec<(&'static str, Vec<Vec<u8>>)> {
    let mut programs: Vec<(Vec<u8>, Vec<u8>)> = par_map(chunks.len(), 1, |i| {
        let part = &functions[chunks[i].clone()];
        (line_program(part, index), frame_entries(part))
    });
    let mut lines = vec![line_header(sources, programs.iter().map(|p| p.0.len()).sum())];
    let mut frames = vec![common_frame_entry()];
    for (l, f) in programs.drain(..) {
        lines.push(l);
        frames.push(f);
    }
    let (abbreviations, info) = compile_unit(sources, text_address, text_size);
    vec![(".debug_line", lines), (".debug_frame", frames), (".debug_abbrev", vec![abbreviations]), (".debug_info", vec![info])]
}

fn line_header(sources: &SourceMap, program_size: usize) -> Vec<u8> {
    let mut rest = vec![1, 1, 1, LINE_BASE as u8, LINE_RANGE as u8, OPCODE_BASE];
    rest.extend([0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]);
    rest.push(0);
    for f in &sources.files {
        rest.extend(f.path.as_os_str().as_encoded_bytes());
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

fn line_program(functions: &[Function<'_>], index: &LineIndex<'_>) -> Vec<u8> {
    let mut out = vec![];
    let mut cursor = index.cursor();
    for f in functions {
        if f.code.lines.is_empty() {
            continue;
        }
        out.extend([0, 9, LNE_SET_ADDRESS]);
        out.extend(f.address.to_le_bytes());
        let (mut file, mut line, mut column, mut at) = (1, 1i32, 0, 0u32);
        let mut previous = None;
        for &(offset, span) in f.code.lines {
            let Some(pos) = cursor.position(span).filter(|p| previous != Some(*p)) else { continue };
            previous = Some(pos);
            if pos.file + 1 != file {
                file = pos.file + 1;
                out.push(LNS_SET_FILE);
                uleb(&mut out, file as u64);
            }
            if pos.column != column {
                column = pos.column;
                out.push(LNS_SET_COLUMN);
                uleb(&mut out, column as u64);
            }
            let line_delta = pos.line as i32 - line;
            let pc_delta = offset - at;
            line = pos.line as i32;
            at = offset;
            let special = (line_delta - LINE_BASE) as i64 + LINE_RANGE as i64 * pc_delta as i64 + OPCODE_BASE as i64;
            if (LINE_BASE..LINE_BASE + LINE_RANGE).contains(&line_delta) && special <= 255 {
                out.push(special as u8);
            } else {
                out.push(LNS_ADVANCE_PC);
                uleb(&mut out, pc_delta as u64);
                out.push(LNS_ADVANCE_LINE);
                sleb(&mut out, line_delta as i64);
                out.push(LNS_COPY);
            }
        }
        out.push(LNS_ADVANCE_PC);
        uleb(&mut out, f.code.bytes.len() as u64 - at as u64);
        out.extend([0, 1, LNE_END_SEQUENCE]);
    }
    out
}

fn sized_entry(mut body: Vec<u8>, out: &mut Vec<u8>) {
    body.resize((body.len() + 4).next_multiple_of(8) - 4, 0);
    out.extend((body.len() as u32).to_le_bytes());
    out.extend(body);
}

fn common_frame_entry() -> Vec<u8> {
    let mut body = u32::MAX.to_le_bytes().to_vec();
    body.extend([1, 0, 1]);
    sleb(&mut body, -8);
    body.push(DWARF_RETURN_ADDRESS);
    body.extend([CFA_DEF_CFA, DWARF_RSP, 8, CFA_OFFSET | DWARF_RETURN_ADDRESS, 1]);
    let mut out = vec![];
    sized_entry(body, &mut out);
    out
}

enum PrologueStep {
    Push(u8),
    Reserve(u32),
    FramePointer,
}

fn prologue_step(code: &[u8]) -> Option<(usize, PrologueStep)> {
    match *code {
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
        self.body.push(CFA_OFFSET | register);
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

fn frame_entry(f: &Function<'_>) -> Vec<u8> {
    let c = &f.code;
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
        }
        steps.push((at, step));
    }
    let mut body = 0u32.to_le_bytes().to_vec();
    body.extend(f.address.to_le_bytes());
    body.extend((c.bytes.len() as u64).to_le_bytes());
    let mut rules = FrameRules { body, at: 0, saved, depth };
    if frameless {
        return rules.body;
    }
    let mut changes = vec![(c.prologue, FrameChange::Starts)];
    for &(start, end) in c.unframed {
        changes.push((start, FrameChange::Leaves));
        changes.push((end, FrameChange::Enters));
    }
    changes.retain(|c| c.1 == FrameChange::Starts || c.0 != f.code.prologue && c.0 != 0 && c.0 < f.code.bytes.len() as u32);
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

fn frame_entries(functions: &[Function<'_>]) -> Vec<u8> {
    let mut out = vec![];
    for f in functions {
        sized_entry(frame_entry(f), &mut out);
    }
    out
}

fn compile_unit(sources: &SourceMap, text_address: u64, text_size: u64) -> (Vec<u8>, Vec<u8>) {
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
    unit.extend(sources.files.first().map_or(&b"program"[..], |f| f.path.as_os_str().as_encoded_bytes()));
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
    use dream_x64::obj::Code;

    fn rules(code: &[&[u8]], frame_size: u32, prologue: u32, unframed: &[(u32, u32)]) -> Vec<u8> {
        let c = Code { bytes: code.concat(), frame_size, prologue, unframed: unframed.to_vec(), ..Default::default() };
        frame_entry(&Function { address: 0, code: &CodeRef::from(&c) })[20..].to_vec()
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
    fn realigned_frames_are_found_through_the_frame_pointer() {
        let (push_rbp, mov_rbp_rsp, realign, reserve) = ([0x55], [0x48, 0x89, 0xe5], [0x48, 0x83, 0xe4, 0xe0], [0x48, 0x83, 0xec, 64]);
        let found = rules(&[&push_rbp, &mov_rbp_rsp, &realign, &reserve, &[0x90; 9]], 120, 0, &[]);
        assert_eq!(found, [0x41, CFA_OFFSET | 6, 2, CFA_DEF_CFA_OFFSET, 16, 0x43, CFA_DEF_CFA_REGISTER, DWARF_RBP]);
    }
}
