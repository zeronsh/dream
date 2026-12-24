use super::system::Memory;
use super::tables::{Back, Layout};
use dream_link::{PrologueStep, prologue_step};

pub const BREAK: &[u8] = &[0xcc];
pub const TRAP_SIGNAL: i32 = 4;
pub const PAST_BREAK: u64 = 1;
pub const SLOTS_BELOW_CFA: u64 = 8;
pub const LONGEST_PROLOGUE: usize = 96;

const SP: usize = 4;
const FP: usize = 5;
const PUSH: u8 = 0x50;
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
        let is_a_loop = step == PrologueStep::Probes && code[at] == PUSH;
        at += len;
        match step {
            PrologueStep::Push(reg) => {
                depth += 8;
                saved.push((reg, depth));
            }
            PrologueStep::Reserve(n) => {
                depth += n as u64;
                break;
            }
            PrologueStep::FramePointer => {
                aligned = true;
                break;
            }
            PrologueStep::Probes => depth += if is_a_loop && offset < at { 8 } else { 0 },
        }
    }
    let cfa = if aligned { r.get(FP as u8) } else { r.sp() }.wrapping_add(depth);
    Layout { cfa, back: Back::At(cfa.wrapping_sub(8)), saved: saved.into_iter().map(|(reg, depth)| (reg, cfa.wrapping_sub(depth))).collect() }
}
