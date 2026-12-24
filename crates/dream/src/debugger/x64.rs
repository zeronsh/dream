use super::system::Memory;
use super::tables::{Back, Layout};

pub const BREAK: &[u8] = &[0xcc];
pub const TRAP_SIGNAL: i32 = 4;
pub const PAST_BREAK: u64 = 1;
pub const SLOTS_BELOW_CFA: u64 = 8;
pub const LONGEST_PROLOGUE: usize = 48;

const SP: usize = 4;
const FP: usize = 5;
const PC: usize = if cfg!(target_os = "freebsd") { 17 } else { 16 };
const ORDER: [usize; 16] = if cfg!(target_os = "freebsd") { [14, 13, 12, 11, 20, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] } else { [10, 11, 12, 5, 19, 4, 13, 14, 9, 8, 7, 6, 3, 2, 1, 0] };

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Registers([u64; 27]);

impl Registers {
    pub fn get(&self, r: u8) -> u64 {
        self.0[ORDER[r as usize]]
    }
    pub fn set(&mut self, r: u8, v: u64) {
        self.0[ORDER[r as usize]] = v;
    }
    pub fn sp(&self) -> u64 {
        self.0[ORDER[SP]]
    }
    pub fn go_back(&mut self, to: u64, sp: u64) {
        self.0[ORDER[SP]] = sp;
        self.set_pc(to);
    }
    pub fn pc(&self) -> u64 {
        self.0[PC]
    }
    pub fn set_pc(&mut self, at: u64) {
        self.0[PC] = at;
    }
}

pub fn return_address(r: &Registers, memory: &Memory) -> Option<u64> {
    memory.word(r.sp())
}

pub fn raises(_: &[u8]) -> bool {
    false
}

pub fn layout(r: &Registers, code: &[u8], offset: usize, inside: bool) -> Layout {
    let (mut at, mut depth, mut saved, mut aligned) = (0usize, 8u64, vec![], false);
    while inside
        && at < offset
        && let Some((len, step)) = prologue_step(&code[at..])
    {
        at += len;
        match step {
            Step::Push(reg) => {
                depth += 8;
                saved.push((reg, depth));
            }
            Step::Reserve(n) => {
                depth += n;
                break;
            }
            Step::FramePointer => {
                aligned = true;
                break;
            }
        }
    }
    let cfa = if aligned { r.get(FP as u8) } else { r.sp() }.wrapping_add(depth);
    Layout { cfa, back: Back::At(cfa.wrapping_sub(8)), saved: saved.into_iter().map(|(reg, depth)| (reg, cfa.wrapping_sub(depth))).collect() }
}

enum Step {
    Push(u8),
    Reserve(u64),
    FramePointer,
}

fn prologue_step(code: &[u8]) -> Option<(usize, Step)> {
    Some(match *code {
        [op @ 0x50..=0x57, ..] => (1, Step::Push(op & 7)),
        [0x41, op @ 0x50..=0x57, ..] => (2, Step::Push(8 | op & 7)),
        [0x48, 0x83, 0xec, n, ..] => (4, Step::Reserve(n as i8 as u32 as u64)),
        [0x48, 0x81, 0xec, a, b, c, d, ..] => (7, Step::Reserve(u32::from_le_bytes([a, b, c, d]) as u64)),
        [0x48, 0x8b, 0xec, ..] | [0x48, 0x89, 0xe5, ..] => (3, Step::FramePointer),
        _ => return None,
    })
}
