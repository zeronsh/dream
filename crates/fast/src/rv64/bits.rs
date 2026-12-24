use crate::rv64::*;

const FIRST: usize = memory::EMITTERS.len();
const ONES: usize = FIRST;
const LEADING: usize = FIRST + 1;
const TRAILING: usize = FIRST + 2;
const BYTES: usize = FIRST + 3;
const TURNED: usize = FIRST + 4;
pub const EMITTERS: &[fn(&mut Asm)] = &[ones, leading, trailing, bytes, turned];
const KEPT: Reg = Reg::A0;

impl CompilerRv<'_> {
    pub fn count_or_turn(&mut self, op: UnOp, ty: Type, x: Reg) {
        let bits = ty.scalar_bits();
        match op {
            UnOp::Popcnt => {
                self.extend(T, x, ty, false);
                self.helper(ONES);
            }
            UnOp::Clz => {
                if bits < 64 {
                    self.a.shift(SLLI, T, x, 64 - bits);
                    self.a.rri(ADDI, U, ZERO, 1);
                    self.a.shift(SLLI, U, U, 63 - bits);
                    self.a.rrr(OR, T, T, U);
                } else {
                    self.a.mov(T, x);
                }
                self.helper(LEADING);
            }
            UnOp::Ctz => {
                if bits < 64 {
                    self.a.rri(ADDI, U, ZERO, 1);
                    self.a.shift(SLLI, U, U, bits);
                    self.a.rrr(OR, T, x, U);
                } else {
                    self.a.mov(T, x);
                }
                self.helper(TRAILING);
            }
            _ => {
                self.a.mov(T, x);
                self.helper(if op == UnOp::Bswap { BYTES } else { TURNED });
                if bits < 64 {
                    self.a.shift(SRAI, T, T, 64 - bits);
                }
            }
        }
    }
}

fn keep(a: &mut Asm) {
    a.rr(FMV_D_X, F31, KEPT);
}
fn leave(a: &mut Asm) {
    a.rr(FMV_X_D, KEPT, F31);
    a.ret();
}
fn count(a: &mut Asm) {
    a.mov_imm(KEPT, 0x5555_5555_5555_5555);
    a.shift(SRLI, U, T, 1);
    a.rrr(AND, U, U, KEPT);
    a.rrr(SUB, T, T, U);
    a.mov_imm(KEPT, 0x3333_3333_3333_3333);
    a.shift(SRLI, U, T, 2);
    a.rrr(AND, U, U, KEPT);
    a.rrr(AND, T, T, KEPT);
    a.rrr(ADD, T, T, U);
    a.shift(SRLI, U, T, 4);
    a.rrr(ADD, T, T, U);
    a.mov_imm(KEPT, 0x0f0f_0f0f_0f0f_0f0f);
    a.rrr(AND, T, T, KEPT);
    a.mov_imm(KEPT, 0x0101_0101_0101_0101);
    a.rrr(MUL, T, T, KEPT);
    a.shift(SRLI, T, T, 56);
}
fn ones(a: &mut Asm) {
    keep(a);
    count(a);
    leave(a);
}
fn leading(a: &mut Asm) {
    keep(a);
    for by in [1, 2, 4, 8, 16, 32] {
        a.shift(SRLI, U, T, by);
        a.rrr(OR, T, T, U);
    }
    a.rri(XORI, T, T, -1);
    count(a);
    leave(a);
}
fn trailing(a: &mut Asm) {
    keep(a);
    a.rri(ADDI, U, T, -1);
    a.rri(XORI, T, T, -1);
    a.rrr(AND, T, T, U);
    count(a);
    leave(a);
}
fn exchange(a: &mut Asm, mask: i64, by: u32) {
    a.mov_imm(KEPT, mask);
    a.shift(SRLI, U, T, by);
    a.rrr(AND, U, U, KEPT);
    a.rrr(AND, T, T, KEPT);
    a.shift(SLLI, T, T, by);
    a.rrr(OR, T, T, U);
}
fn turn_bytes(a: &mut Asm) {
    exchange(a, 0x00ff_00ff_00ff_00ff, 8);
    exchange(a, 0x0000_ffff_0000_ffff, 16);
    a.shift(SRLI, U, T, 32);
    a.shift(SLLI, T, T, 32);
    a.rrr(OR, T, T, U);
}
fn bytes(a: &mut Asm) {
    keep(a);
    turn_bytes(a);
    leave(a);
}
fn turned(a: &mut Asm) {
    keep(a);
    turn_bytes(a);
    exchange(a, 0x0f0f_0f0f_0f0f_0f0f, 4);
    exchange(a, 0x3333_3333_3333_3333, 2);
    exchange(a, 0x5555_5555_5555_5555, 1);
    leave(a);
}
