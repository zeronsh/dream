use crate::abi::CALLER_SAVED;
use crate::asm::{Alu, Asm, L, Mem, Sz, vop};
use crate::obj::Code;
use crate::{Reg, RegSet};
use dream_ir::{InterruptAnswer, BLOCK_OF_INTERRUPTS_WORD, Sym};

const PUSHED_BY_THE_CPU: u32 = 40;
const LOST_TO_ALIGNMENT: u32 = 8;

fn enter(a: &mut Asm) {
    a.mov(Sz::Q, Reg::RAX, Mem::base(Reg::RAX, 8 * BLOCK_OF_INTERRUPTS_WORD as i32));
    a.set_thread_ptr(Reg::RAX, Reg::RAX);
}

fn finished(mut a: Asm, target: dream_ir::FuncId, below: u32) -> Code {
    let mut c = a.finish(false);
    c.frame_size = LOST_TO_ALIGNMENT + PUSHED_BY_THE_CPU + below;
    c.callees = vec![target];
    c.align_log2 = 4;
    c
}

fn last_entry(target: dream_ir::FuncId, gets_code: bool, line: u32) -> Code {
    let code = gets_code as u32 * 8;
    let room = (PUSHED_BY_THE_CPU + code).next_multiple_of(16) - PUSHED_BY_THE_CPU - code;
    let mut a = Asm::new();
    a.thread_ptr(Reg::RAX);
    enter(&mut a);
    a.lea(Sz::Q, Reg::RDI, Mem::base(Reg::RSP, code as i32));
    if gets_code {
        a.mov(Sz::Q, Reg::RSI, Mem::base(Reg::RSP, 0));
    }
    a.mov_imm(if gets_code { Reg::RDX } else { Reg::RSI }, line as i64);
    if room > 0 {
        a.alu_imm(Alu::Sub, Sz::Q, Reg::RSP, room as i32);
    }
    a.call(Sym::Func(target));
    a.ud2();
    finished(a, target, code + room)
}

pub fn entry(answer: InterruptAnswer, clobbers: u64, l: L) -> Code {
    let InterruptAnswer { target, code: gets_code, line } = answer;
    if let Some(line) = line {
        return last_entry(target, gets_code, line);
    }
    let needed = RegSet::of(if gets_code { &[Reg::RAX, Reg::RDI, Reg::RSI] } else { &[Reg::RAX, Reg::RDI] });
    let changed = RegSet::from_bits(clobbers).inter(CALLER_SAVED).union(needed);
    let (wide, vector) = (l == L::Z, 16 << l as u32);
    let words: Vec<Reg> = changed.iter().filter(|r| r.0 < 16).collect();
    let masks: Vec<Reg> = changed.iter().filter(|r| r.is_mask() && wide).collect();
    let vectors: Vec<Reg> = changed.iter().filter(|r| r.is_vec() && (wide || !r.is_high())).collect();
    let code = gets_code as u32 * 8;
    let pushed = 8 * (words.len() as u32 + 1);
    let kept = 8 * masks.len() as u32 + vector * vectors.len() as u32;
    let room = (PUSHED_BY_THE_CPU + code + pushed + kept).next_multiple_of(16) - PUSHED_BY_THE_CPU - code - pushed;
    let place = |k: usize| Mem::base(Reg::RSP, (8 * masks.len() as u32 + vector * k as u32) as i32);
    let mut a = Asm::new();
    a.before_avx = (l == L::X).then_some(Reg::v(15));
    words.iter().for_each(|r| a.push(*r));
    a.thread_ptr(Reg::RAX);
    a.push(Reg::RAX);
    enter(&mut a);
    if room > 0 {
        a.alu_imm(Alu::Sub, Sz::Q, Reg::RSP, room as i32);
    }
    masks.iter().enumerate().for_each(|(k, r)| a.v_st(vop::KMOVQ_ST, L::X, Mem::base(Reg::RSP, 8 * k as i32), *r));
    vectors.iter().enumerate().for_each(|(k, r)| a.v_st(vop::VMOVUPS_ST, l, place(k), *r));
    a.lea(Sz::Q, Reg::RDI, Mem::base(Reg::RSP, (room + pushed + code) as i32));
    if gets_code {
        a.mov(Sz::Q, Reg::RSI, Mem::base(Reg::RDI, -8));
    }
    a.call(Sym::Func(target));
    vectors.iter().enumerate().for_each(|(k, r)| a.v2(vop::VMOVUPS, l, *r, place(k)));
    masks.iter().enumerate().for_each(|(k, r)| a.v2(vop::KMOVQ, L::X, *r, Mem::base(Reg::RSP, 8 * k as i32)));
    if room > 0 {
        a.alu_imm(Alu::Add, Sz::Q, Reg::RSP, room as i32);
    }
    a.pop(Reg::RAX);
    a.set_thread_ptr(Reg::RAX, Reg::RAX);
    words.iter().rev().for_each(|r| a.pop(*r));
    if gets_code {
        a.lea(Sz::Q, Reg::RSP, Mem::base(Reg::RSP, 8));
    }
    a.iretq();
    finished(a, target, code + pushed + room)
}
