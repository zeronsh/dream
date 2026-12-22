use super::system::Memory;
use super::tables::{Back, Layout};

pub const BREAK: &[u8] = &(0xd420_0000u32 | 0x5ca2 << 5).to_le_bytes();
pub const TRAP_SIGNAL: i32 = 5;
pub const PAST_BREAK: u64 = 0;
pub const SLOTS_BELOW_CFA: u64 = 0;
pub const LONGEST_PROLOGUE: usize = 48;

const FP: u8 = 29;
const LR: u8 = 30;
const SP: usize = 31;
const PC: usize = 32;
const ANY_BREAK: u32 = 0xd420_0000;
const SAVE_FRAME: u32 = 0xa9bf_7bfd;
const SET_FRAME: u32 = 0x9100_03fd;
const LEAVE_FRAME: u32 = 0xa8c1_7bfd;
const LOWER_SP: u32 = 0xd100_03ff;
const PAGES: u32 = 1 << 22;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Registers(pub [u64; 34]);

impl Default for Registers {
    fn default() -> Registers {
        Registers([0; 34])
    }
}

impl Registers {
    pub fn get(&self, r: u8) -> u64 {
        self.0[r as usize]
    }
    pub fn set(&mut self, r: u8, v: u64) {
        self.0[r as usize] = v;
    }
    pub fn sp(&self) -> u64 {
        self.0[SP]
    }
    pub fn go_back(&mut self, to: u64, sp: u64) {
        self.0[SP] = sp;
        self.set_pc(to);
        self.0[LR as usize] = 0;
    }
    pub fn pc(&self) -> u64 {
        self.0[PC]
    }
    pub fn set_pc(&mut self, at: u64) {
        self.0[PC] = at;
    }
}

pub fn return_address(r: &Registers, _: &Memory) -> Option<u64> {
    Some(r.get(LR))
}

pub fn raises(instruction: &[u8]) -> bool {
    instruction.first_chunk().is_some_and(|b| u32::from_le_bytes(*b) & 0xffe0_001f == ANY_BREAK)
}

pub fn layout(r: &Registers, code: &[u8], offset: usize, _: bool) -> Layout {
    let words = code.as_chunks::<4>().0;
    let word = |i: usize| words.get(i).map_or(0, |b| u32::from_le_bytes(*b));
    let now = offset / 4;
    let is_framed = now > 0 && word(0) == SAVE_FRAME && word(now - 1) != LEAVE_FRAME;
    if is_framed {
        let record = if now > 1 && word(1) == SET_FRAME { r.get(FP) } else { r.sp() };
        return Layout { cfa: record.wrapping_add(16), back: Back::At(record.wrapping_add(8)), saved: vec![(FP, record)] };
    }
    let lowered = (0..now).map(word).take_while(|w| w & !(0xfff << 10 | PAGES) == LOWER_SP);
    let depth: u64 = lowered.map(|w| ((w >> 10 & 0xfff) as u64) << if w & PAGES != 0 { 12 } else { 0 }).sum();
    Layout { cfa: r.sp().wrapping_add(depth), back: Back::In(LR), saved: vec![] }
}
