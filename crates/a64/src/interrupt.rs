use crate::abi::{CALLER_SAVED, SCRATCH, THREAD};
use crate::asm::Asm;
use crate::insts::Encode;
use crate::obj::Code;
use crate::op::{ADD, LDP_Q, LDP_X, LDR_X, Mem, STP_Q, STP_X, Width};
use crate::{Reg, RegSet};
use dream_ir::{InterruptAnswer, BLOCK_OF_INTERRUPTS_WORD, Sym};

const PLACE_OF_RETURN: u32 = 0x4201;
const STATE_OF_RETURN: u32 = 0x4200;
const PUSHED_BY_THE_TABLE: u32 = 16;

fn pairs(all: impl Iterator<Item = Reg>) -> Vec<(Reg, Reg)> {
    let all: Vec<Reg> = all.collect();
    all.chunks(2).map(|c| (c[0], c.get(1).copied().unwrap_or(if c[0].is_vec() { Reg(c[0].0 ^ 1) } else { Reg::ZR }))).collect()
}

fn last_entry(target: dream_ir::FuncId, line: u32) -> Code {
    let [place, state] = SCRATCH;
    let mut a = Asm::new();
    a.system_into(place, PLACE_OF_RETURN);
    a.system_into(state, STATE_OF_RETURN);
    a.pair(STP_X, place, state, Mem::Pre(Reg::SP, -16));
    a.load(LDR_X, THREAD, Mem::Off(THREAD, 8 * BLOCK_OF_INTERRUPTS_WORD as i32));
    a.alu_imm12(ADD, Width::X, Reg::X0, Reg::SP, 0);
    a.mov_imm(Reg::X1, line as u64);
    a.bl_sym(Sym::Func(target));
    let mut c = a.finish();
    c.frame_size = PUSHED_BY_THE_TABLE + 16;
    c.callees = vec![target];
    c.align_log2 = 4;
    c
}

pub fn entry(answer: InterruptAnswer, clobbers: u64) -> Code {
    let target = answer.target;
    if let Some(line) = answer.line {
        return last_entry(target, line);
    }
    let changed = RegSet(clobbers & CALLER_SAVED.0);
    let words = pairs((0..16).map(Reg).filter(|r| r.0 < 2 || changed.has(*r)));
    let vectors = pairs((0..32).map(Reg::v).filter(|r| changed.has(*r)));
    let (push, pop) = (Mem::Pre(Reg::SP, -16), Mem::Post(Reg::SP, 16));
    let [place, state] = SCRATCH;
    let mut a = Asm::new();
    a.pair(STP_X, Reg::FP, Reg::LR, push);
    a.mov_sp(Reg::FP, Reg::SP);
    words.iter().for_each(|(x, y)| a.pair(STP_X, *x, *y, push));
    vectors.iter().for_each(|(x, y)| a.pair(STP_Q, *x, *y, Mem::Pre(Reg::SP, -32)));
    a.system_into(place, PLACE_OF_RETURN);
    a.system_into(state, STATE_OF_RETURN);
    a.pair(STP_X, THREAD, Reg::ZR, push);
    a.pair(STP_X, place, state, push);
    a.load(LDR_X, THREAD, Mem::Off(THREAD, 8 * BLOCK_OF_INTERRUPTS_WORD as i32));
    a.alu_imm12(ADD, Width::X, Reg::X0, Reg::SP, 0);
    a.bl_sym(Sym::Func(target));
    a.pair(LDP_X, place, state, pop);
    a.pair(LDP_X, THREAD, Reg::ZR, pop);
    a.system_from(place, PLACE_OF_RETURN);
    a.system_from(state, STATE_OF_RETURN);
    vectors.iter().rev().for_each(|(x, y)| a.pair(LDP_Q, *x, *y, Mem::Post(Reg::SP, 32)));
    words.iter().rev().for_each(|(x, y)| a.pair(LDP_X, *x, *y, pop));
    a.pair(LDP_X, Reg::FP, Reg::LR, pop);
    a.pair(LDP_X, place, state, pop);
    a.eret();
    let mut c = a.finish();
    c.frame_size = PUSHED_BY_THE_TABLE + 16 * (words.len() as u32 + 3) + 32 * vectors.len() as u32;
    c.callees = vec![target];
    c.align_log2 = 4;
    c
}
