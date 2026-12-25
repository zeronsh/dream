use crate::compress::{branch, distance_of, expand, jump};
use crate::decode::instructions;
use crate::imm::{branch_field, jump_field};
use crate::op::AUIPC;
use dream_obj::{Code, Reloc, RelocKind, RelocTarget};

const SAVED: u32 = 4;
const PLACES_OF_A_JUMP: u32 = 0xffff_f000;
const PLACES_OF_A_BRANCH: u32 = 0xfe00_0f80;

struct Shorter {
    calls: Vec<u32>,
}
impl Shorter {
    fn place(&self, old: u32) -> u32 {
        old - SAVED * self.calls.partition_point(|c| *c < old) as u32
    }
    fn target(&self, t: RelocTarget) -> RelocTarget {
        if let RelocTarget::Code(o) = t { RelocTarget::Code(self.place(o)) } else { t }
    }
}

fn put_distance(out: &mut Vec<u8>, w: u32, size: u32, by: i32) {
    let is_jump = w & 0x7f == 0x6f;
    match (size, is_jump) {
        (2, true) => out.extend(jump(by).expect("distances only shrink").to_le_bytes()),
        (2, false) => out.extend(branch(w, by).expect("distances only shrink").to_le_bytes()),
        (_, true) => out.extend((w & !PLACES_OF_A_JUMP | jump_field(by)).to_le_bytes()),
        (_, false) => out.extend((w & !PLACES_OF_A_BRANCH | branch_field(by)).to_le_bytes()),
    }
}

#[must_use]
pub fn relax(code: &Code, is_near: impl Fn(&Reloc) -> bool) -> Option<Code> {
    let shorter: Vec<bool> = code.relocs.iter().map(|r| r.kind == RelocKind::FarCall && is_near(r)).collect();
    let mut calls: Vec<u32> = code.relocs.iter().zip(&shorter).filter(|r| *r.1).map(|r| r.0.offset).collect();
    if calls.is_empty() {
        return None;
    }
    calls.sort_unstable();
    let mut pairs: Vec<u32> = code.relocs.iter().map(|r| r.offset).collect();
    pairs.sort_unstable();
    let s = Shorter { calls };
    let mut bytes = Vec::with_capacity(code.bytes.len());
    let (mut pairs, mut calls, mut whole) = (pairs.iter().peekable(), s.calls.iter().peekable(), code.whole.iter().peekable());
    let mut at = 0;
    while at < code.bytes.len() {
        let here = at as u32;
        if let Some(&&(_, end)) = whole.peek().filter(|w| w.0 <= here) {
            whole.next();
            let end = end.max(here) as usize;
            bytes.extend(&code.bytes[at..end]);
            at = end;
            continue;
        }
        if pairs.next_if(|p| **p == here).is_some() {
            if calls.next_if(|c| **c == here).is_some() {
                let link = u32::from_le_bytes(code.bytes[at + 4..at + 8].try_into().unwrap()) & 0xf80;
                bytes.extend((0x6f | link).to_le_bytes());
            } else {
                bytes.extend(&code.bytes[at..at + 8]);
            }
            at += 8;
            continue;
        }
        let (_, w, size) = instructions(&code.bytes[at..]).next()?;
        if size == 4 && w & 0x7f == AUIPC.0 {
            return None;
        }
        let wide = if size == 2 { expand(w as u16).unwrap_or(0) } else { w };
        match distance_of(wide) {
            Some(by) => {
                let to = s.place(here.wrapping_add_signed(by));
                put_distance(&mut bytes, wide, size, to.wrapping_sub(s.place(here)) as i32);
            }
            None => bytes.extend(&code.bytes[at..at + size as usize]),
        }
        at += size as usize;
    }
    let near = |r: &Reloc, short: bool| Reloc { offset: s.place(r.offset), kind: if short { RelocKind::Jump21 } else { r.kind }, target: s.target(r.target), addend: r.addend };
    let span = |r: &(u32, u32)| (s.place(r.0), s.place(r.1));
    Some(Code {
        relocs: code.relocs.iter().zip(&shorter).map(|(r, short)| near(r, *short)).collect(),
        rodata: code.rodata.clone(),
        rodata_relocs: code.rodata_relocs.iter().map(|r| Reloc { target: s.target(r.target), ..*r }).collect(),
        traps: code.traps.iter().map(|t| (s.place(t.0), t.1, t.2)).collect(),
        lines: code.lines.iter().map(|l| (s.place(l.0), l.1)).collect(),
        heights: code.heights.iter().map(|h| (s.place(h.0), h.1)).collect(),
        prologue: s.place(code.prologue),
        unframed: code.unframed.iter().map(span).collect(),
        whole: code.whole.iter().map(span).collect(),
        callees: code.callees.clone(),
        slots: code.slots.clone(),
        bytes,
        endings: None,
        ..*code
    })
}
