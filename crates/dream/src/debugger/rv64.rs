use super::system::Memory;
use super::tables::{Back, Layout};

pub const BREAK: &[u8] = &0x9002u16.to_le_bytes();
pub const TRAP_SIGNAL: i32 = 5;
pub const PAST_BREAK: u64 = 0;
pub const SLOTS_BELOW_CFA: u64 = 0;
pub const LONGEST_PROLOGUE: usize = 48;

const PC: usize = 0;
const RA: u8 = 1;
const SP: usize = 2;
const FP: u8 = 8;
const SET_FRAME: [u8; 2] = 0x840au16.to_le_bytes();

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Registers(pub [u64; 32]);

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
        self.0[RA as usize] = 0;
    }
    pub fn pc(&self) -> u64 {
        self.0[PC]
    }
    pub fn set_pc(&mut self, at: u64) {
        self.0[PC] = at;
    }
}

pub fn return_address(r: &Registers, _: &Memory) -> Option<u64> {
    Some(r.get(RA))
}

pub fn raises(instruction: &[u8]) -> bool {
    instruction.starts_with(&[0, 0])
}

pub fn layout(r: &Registers, code: &[u8], offset: usize, _: bool) -> Layout {
    let is_framed = code[..offset.min(LONGEST_PROLOGUE)].as_chunks::<2>().0.contains(&SET_FRAME);
    if is_framed {
        let record = r.get(FP);
        return Layout { cfa: record.wrapping_add(16), back: Back::At(record.wrapping_add(8)), saved: vec![(FP, record)] };
    }
    Layout { cfa: r.sp(), back: Back::In(RA), saved: vec![] }
}
