use super::decode::{Code, GenericOp, Opc};
use super::*;
use crate::pure::{active_lanes, eval};
use crate::sem::{self, r32, r64};
use super::vector::{self, V};

const BYTES_IN_A_STEP: u64 = 8;

impl Vm<'_> {
    pub(super) fn execute(&mut self, code: *const Code, at: &mut Span) -> Res<Result<Vec<Val>, Vec<Val>>> {
        let mut here = std::ptr::null::<Op>();
        let mut owner = code;
        let r = unsafe { self.dispatch(code, &mut here, &mut owner) };
        if r.is_err() {
            let c = unsafe { &*owner };
            let pc = unsafe { here.offset_from(c.ops.as_ptr()) };
            *at = c.span(pc as u32);
        }
        r
    }

    #[inline(never)]
    unsafe fn dispatch(&mut self, start: *const Code, here: &mut *const Op, owner: &mut *const Code) -> Res<Result<Vec<Val>, Vec<Val>>> {
        let mut pc: *const Op = std::ptr::null();
        let mut code = start;
        let mut fuel = self.fuel;
        let r = unsafe { self.steps(&mut pc, &mut code, &mut fuel) };
        self.fuel = fuel;
        *here = pc;
        *owner = code;
        r
    }

    #[inline(always)]
    unsafe fn steps(&mut self, pc_out: &mut *const Op, code_out: &mut *const Code, fuel: &mut u64) -> Res<Result<Vec<Val>, Vec<Val>>> {
        unsafe {
            let (reg_words, stack_bytes) = (self.reg_words(), self.limits.stack);
            let mut code = *code_out;
            let mut pc = (*code).ops.as_ptr();
            let mut r = self.stacks[0].regs.start().cast::<u64>();
            let mut limit = r.add(reg_words);
            let mut sp = self.stacks[0].region;
            if r.wrapping_add((*code).regs as usize) > limit || (*code).frame > stack_bytes {
                return Err(Stop::Trap(TrapCode::StackOverflow));
            }
            let depth = self.limits.depth as usize;
            *pc_out = pc;
            loop {
                let i = *pc;
                macro_rules! reg {
                    ($k:expr) => {
                        *r.add($k as usize)
                    };
                }
                macro_rules! vec {
                    ($k:expr) => {
                        *(r.add($k as usize) as *mut V)
                    };
                }
                macro_rules! stop {
                    ($e:expr) => {{
                        *pc_out = pc;
                        *code_out = code;
                        return Err($e);
                    }};
                }
                macro_rules! tri {
                    ($e:expr) => {
                        match $e {
                            Ok(v) => v,
                            Err(e) => stop!(e),
                        }
                    };
                }
                macro_rules! set {
                    ($e:expr) => {{
                        let v = $e;
                        reg!(i.a) = v;
                    }};
                }
                macro_rules! ck {
                    ($e:expr) => {
                        match $e {
                            (v, false) => reg!(i.a) = v as u64,
                            _ => stop!(Stop::Trap(TrapCode::Overflow)),
                        }
                    };
                }
                macro_rules! two {
                    ($e:expr) => {{
                        let (first, second) = $e;
                        reg!(i.a) = first;
                        reg!((*pc.add(1)).a) = second as u64;
                        pc = pc.add(2);
                        continue;
                    }};
                }
                macro_rules! bin32 {
                    ($f:expr) => {
                        set!($f(reg!(i.b) as u32, reg!(i.c) as u32) as u64)
                    };
                }
                macro_rules! vbin {
                    ($f:expr) => {
                        vec!(i.a) = $f(i.x, vec!(i.b), vec!(i.c))
                    };
                }
                macro_rules! f64op {
                    ($o:tt) => { set!(r64(f64::from_bits(reg!(i.b)) $o f64::from_bits(reg!(i.c)))) };
                }
                macro_rules! f32op {
                    ($o:tt) => { set!(r32(f32::from_bits(reg!(i.b) as u32) $o f32::from_bits(reg!(i.c) as u32))) };
                }
                macro_rules! take {
                    ($cond:expr) => {
                        if $cond {
                            pc = (*code).ops.as_ptr().add(i.c as usize);
                            continue;
                        }
                    };
                }
                macro_rules! load {
                    ($t:ty, $addr:expr) => {{
                        let addr: u64 = $addr;
                        match self.mem.at(addr, std::mem::size_of::<$t>() as u64, false) {
                            Some(p) => reg!(i.a) = (p as *const $t).read_unaligned() as u64,
                            None => stop!(self.mem.fault::<()>(addr, std::mem::size_of::<$t>() as u64, false).unwrap_err()),
                        }
                    }};
                }
                macro_rules! store {
                    ($t:ty, $addr:expr) => {{
                        let addr: u64 = $addr;
                        match self.mem.at(addr, std::mem::size_of::<$t>() as u64, true) {
                            Some(p) => (p as *mut $t).write_unaligned(reg!(i.a) as $t),
                            None => stop!(self.mem.fault::<()>(addr, std::mem::size_of::<$t>() as u64, true).unwrap_err()),
                        }
                    }};
                }
                macro_rules! at_disp {
                    () => {
                        reg!(i.b).wrapping_add(i.c as i32 as i64 as u64)
                    };
                }
                macro_rules! at_index {
                    () => {
                        reg!(i.b).wrapping_add(reg!(i.c).wrapping_mul(i.x as u64))
                    };
                }
                macro_rules! burn {
                    ($n:expr) => {
                        match fuel.checked_sub($n) {
                            Some(f) => *fuel = f,
                            None => {
                                *fuel = 0;
                                stop!(Stop::Fuel)
                            }
                        }
                    };
                }
                macro_rules! signed {
                    ($v:expr, $x:expr) => {
                        (($v << $x) as i64)
                    };
                }
                match i.op {
                    Opc::Ext | Opc::ErrEdge => {}
                    Opc::Const => set!(i.b as u64 | (i.c as u64) << 32),
                    Opc::Const4 => vec!(i.a) = *(*code).words.as_ptr().add(i.b as usize),
                    Opc::Mov => set!(reg!(i.b)),
                    Opc::Mov4 => {
                        let v = vec!(i.b);
                        vec!(i.a) = v
                    }
                    Opc::Generic => {
                        let g: &GenericOp = &*(*code).generic.as_ptr().add(i.a as usize);
                        tri!(self.generic(g, r, i.b, code));
                    }
                    Opc::Add64 => set!(reg!(i.b).wrapping_add(reg!(i.c))),
                    Opc::Add32 => bin32!(u32::wrapping_add),
                    Opc::AddM => set!(reg!(i.b).wrapping_add(reg!(i.c)) << (i.x & 63) >> (i.x & 63)),
                    Opc::AddI64 => set!(reg!(i.b).wrapping_add(i.c as i32 as i64 as u64)),
                    Opc::AddI32 => set!((reg!(i.b) as u32).wrapping_add(i.c) as u64),
                    Opc::AddIM => set!(reg!(i.b).wrapping_add(i.c as u64) << (i.x & 63) >> (i.x & 63)),
                    Opc::Sub64 => set!(reg!(i.b).wrapping_sub(reg!(i.c))),
                    Opc::Sub32 => bin32!(u32::wrapping_sub),
                    Opc::SubM => set!(reg!(i.b).wrapping_sub(reg!(i.c)) << (i.x & 63) >> (i.x & 63)),
                    Opc::Mul64 => set!(reg!(i.b).wrapping_mul(reg!(i.c))),
                    Opc::Mul32 => bin32!(u32::wrapping_mul),
                    Opc::MulM => set!(reg!(i.b).wrapping_mul(reg!(i.c)) << (i.x & 63) >> (i.x & 63)),
                    Opc::MulI64 => set!(reg!(i.b).wrapping_mul(i.c as i32 as i64 as u64)),
                    Opc::MulI32 => set!((reg!(i.b) as u32).wrapping_mul(i.c) as u64),
                    Opc::And => set!(reg!(i.b) & reg!(i.c)),
                    Opc::Or => set!(reg!(i.b) | reg!(i.c)),
                    Opc::Xor => set!(reg!(i.b) ^ reg!(i.c)),
                    Opc::AndNot => set!(reg!(i.b) & !reg!(i.c)),
                    Opc::AndI => set!(reg!(i.b) & i.c as i32 as i64 as u64),
                    Opc::OrI => set!(reg!(i.b) | i.c as i32 as i64 as u64),
                    Opc::XorI => set!(reg!(i.b) ^ i.c as i32 as i64 as u64),
                    Opc::Shl64 => set!(reg!(i.b) << (reg!(i.c) & 63)),
                    Opc::Shl32 => set!(((reg!(i.b) as u32) << (reg!(i.c) & 31)) as u64),
                    Opc::LShr64 => set!(reg!(i.b) >> (reg!(i.c) & 63)),
                    Opc::LShr32 => set!(reg!(i.b) >> (reg!(i.c) & 31)),
                    Opc::AShr64 => set!((reg!(i.b) as i64 >> (reg!(i.c) & 63)) as u64),
                    Opc::AShr32 => set!((reg!(i.b) as i32 >> (reg!(i.c) & 31)) as u32 as u64),
                    Opc::ShlI64 => set!(reg!(i.b) << (i.c & 63)),
                    Opc::ShlI32 => set!(((reg!(i.b) as u32) << (i.c & 31)) as u64),
                    Opc::LShrI => set!(reg!(i.b) >> (i.c & 63)),
                    Opc::AShrI64 => set!((reg!(i.b) as i64 >> (i.c & 63)) as u64),
                    Opc::AShrI32 => set!((reg!(i.b) as i32 >> (i.c & 31)) as u32 as u64),
                    Opc::UMin => set!(reg!(i.b).min(reg!(i.c))),
                    Opc::UMax => set!(reg!(i.b).max(reg!(i.c))),
                    Opc::SMin64 => set!((reg!(i.b) as i64).min(reg!(i.c) as i64) as u64),
                    Opc::SMax64 => set!((reg!(i.b) as i64).max(reg!(i.c) as i64) as u64),
                    Opc::UDiv => match reg!(i.b).checked_div(reg!(i.c)) {
                        Some(v) => reg!(i.a) = v,
                        None => stop!(Stop::Ub("division by zero".into())),
                    },
                    Opc::URem => match reg!(i.b).checked_rem(reg!(i.c)) {
                        Some(v) => reg!(i.a) = v,
                        None => stop!(Stop::Ub("division by zero".into())),
                    },
                    Opc::SDiv64 | Opc::SRem64 => {
                        let (a, b) = (reg!(i.b) as i64, reg!(i.c) as i64);
                        match if i.op == Opc::SDiv64 { a.checked_div(b) } else { a.checked_rem(b) } {
                            Some(v) => reg!(i.a) = v as u64,
                            None => stop!(Stop::Ub("undefined division".into())),
                        }
                    }
                    Opc::SDiv32 | Opc::SRem32 => {
                        let (a, b) = (reg!(i.b) as i32, reg!(i.c) as i32);
                        match if i.op == Opc::SDiv32 { a.checked_div(b) } else { a.checked_rem(b) } {
                            Some(v) => reg!(i.a) = v as u32 as u64,
                            None => stop!(Stop::Ub("undefined division".into())),
                        }
                    }
                    Opc::Scalar => match sem::bin(BinOp::ALL[(i.x & 255) as usize], Type((i.x >> 8) as u8), reg!(i.b), reg!(i.c)) {
                        Some(v) => reg!(i.a) = v,
                        None => stop!(Stop::Ub("undefined division".into())),
                    },
                    Opc::Unary => set!(sem::un(UnOp::ALL[(i.x & 255) as usize], Type((i.x >> 8) as u8), reg!(i.b))),
                    Opc::Sext => {
                        let v = ((reg!(i.b) << (i.x & 63)) as i64 >> (i.x & 63)) as u64;
                        reg!(i.a) = v << (i.c & 63) >> (i.c & 63)
                    }
                    Opc::Trunc32 => set!(reg!(i.b) as u32 as u64),
                    Opc::Cast => set!(sem::cast(CastOp::ALL[i.x as usize], Type(i.c as u8), Type((i.c >> 8) as u8), reg!(i.b))),
                    Opc::FAdd64 => f64op!(+),
                    Opc::FSub64 => f64op!(-),
                    Opc::FMul64 => f64op!(*),
                    Opc::FDiv64 => f64op!(/),
                    Opc::FAdd32 => f32op!(+),
                    Opc::FSub32 => f32op!(-),
                    Opc::FMul32 => f32op!(*),
                    Opc::FDiv32 => f32op!(/),
                    Opc::Fcmp => set!(sem::fcmp(Fcc::ALL[(i.x & 255) as usize], Type((i.x >> 8) as u8), reg!(i.b), reg!(i.c)) as u64),
                    Opc::SetEq => set!((reg!(i.b) == reg!(i.c)) as u64),
                    Opc::SetNe => set!((reg!(i.b) != reg!(i.c)) as u64),
                    Opc::SetUlt => set!((reg!(i.b) < reg!(i.c)) as u64),
                    Opc::SetUle => set!((reg!(i.b) <= reg!(i.c)) as u64),
                    Opc::SetSlt => set!((signed!(reg!(i.b), i.x & 63) < signed!(reg!(i.c), i.x & 63)) as u64),
                    Opc::SetSle => set!((signed!(reg!(i.b), i.x & 63) <= signed!(reg!(i.c), i.x & 63)) as u64),
                    Opc::SetEqI => set!((reg!(i.b) == i.c as i32 as i64 as u64) as u64),
                    Opc::SetNeI => set!((reg!(i.b) != i.c as i32 as i64 as u64) as u64),
                    Opc::SetUltI => set!((reg!(i.b) < i.c as u64) as u64),
                    Opc::SetUgtI => set!((reg!(i.b) > i.c as u64) as u64),
                    Opc::SetSltI => set!((signed!(reg!(i.b), i.x & 63) >> (i.x & 63) < i.c as i32 as i64) as u64),
                    Opc::SetSgtI => set!((signed!(reg!(i.b), i.x & 63) >> (i.x & 63) > i.c as i32 as i64) as u64),
                    Opc::Sel => {
                        let e = *pc.add(1);
                        set!(if reg!(i.b) != 0 { reg!(i.c) } else { reg!(e.a) });
                        pc = pc.add(2);
                        continue;
                    }
                    Opc::Sel4 => {
                        let e = *pc.add(1);
                        let v = if reg!(i.b) != 0 { vec!(i.c) } else { vec!(e.a) };
                        vec!(i.a) = v;
                        pc = pc.add(2);
                        continue;
                    }
                    Opc::CkSAdd64 => ck!((reg!(i.b) as i64).overflowing_add(reg!(i.c) as i64)),
                    Opc::CkUAdd64 => ck!(reg!(i.b).overflowing_add(reg!(i.c))),
                    Opc::CkSSub64 => ck!((reg!(i.b) as i64).overflowing_sub(reg!(i.c) as i64)),
                    Opc::CkUSub64 => ck!(reg!(i.b).overflowing_sub(reg!(i.c))),
                    Opc::CkSMul64 => ck!((reg!(i.b) as i64).overflowing_mul(reg!(i.c) as i64)),
                    Opc::CkUMul64 => ck!(reg!(i.b).overflowing_mul(reg!(i.c))),
                    Opc::CkSAddI64 => ck!((reg!(i.b) as i64).overflowing_add(i.c as i32 as i64)),
                    Opc::CkUAddI64 => ck!(reg!(i.b).overflowing_add(i.c as u64)),
                    Opc::CkSAdd32 => ck!({
                        let (v, o) = (reg!(i.b) as i32).overflowing_add(reg!(i.c) as i32);
                        (v as u32, o)
                    }),
                    Opc::CkSSub32 => ck!({
                        let (v, o) = (reg!(i.b) as i32).overflowing_sub(reg!(i.c) as i32);
                        (v as u32, o)
                    }),
                    Opc::CkGeneric => ck!(sem::ovf(CkOp::ALL[(i.x & 255) as usize], Type((i.x >> 8) as u8).scalar_bits(), reg!(i.b), reg!(i.c))),
                    Opc::Ovf => two!(sem::ovf(CkOp::ALL[(i.x & 255) as usize], Type((i.x >> 8) as u8).scalar_bits(), reg!(i.b), reg!(i.c))),
                    Opc::MulWide => two!(sem::mul_wide(i.x != 0, reg!(i.b), reg!(i.c))),
                    Opc::Carry => two!(sem::carry(i.x != 0, reg!(i.b), reg!(i.c), reg!((*pc.add(1)).b) & 1 != 0)),
                    Opc::SlotAddr => set!(sp.wrapping_add(i.b as i32 as i64 as u64)),
                    Opc::ThreadPtr => set!(tri!(self.thread_block())),
                    Opc::AddrX => set!(at_index!()),
                    Opc::Ld8 => load!(u8, at_disp!()),
                    Opc::Ld16 => load!(u16, at_disp!()),
                    Opc::Ld32 => load!(u32, at_disp!()),
                    Opc::Ld64 => load!(u64, at_disp!()),
                    Opc::Ldx8 => load!(u8, at_index!()),
                    Opc::Ldx32 => load!(u32, at_index!()),
                    Opc::Ldx64 => load!(u64, at_index!()),
                    Opc::St8 => store!(u8, at_disp!()),
                    Opc::St16 => store!(u16, at_disp!()),
                    Opc::St32 => store!(u32, at_disp!()),
                    Opc::St64 => store!(u64, at_disp!()),
                    Opc::Stx8 => store!(u8, at_index!()),
                    Opc::Stx32 => store!(u32, at_index!()),
                    Opc::Stx64 => store!(u64, at_index!()),
                    Opc::LdN => {
                        let (a, n) = (at_disp!(), i.x as u64);
                        match self.mem.at(a, n, false) {
                            Some(p) => std::ptr::copy_nonoverlapping(p, r.add(i.a as usize) as *mut u8, n as usize),
                            None => stop!(self.mem.fault::<()>(a, n, false).unwrap_err()),
                        }
                    }
                    Opc::StN => {
                        let (a, n) = (at_disp!(), i.x as u64);
                        match self.mem.at(a, n, true) {
                            Some(p) => std::ptr::copy_nonoverlapping(r.add(i.a as usize) as *const u8, p, n as usize),
                            None => stop!(self.mem.fault::<()>(a, n, true).unwrap_err()),
                        }
                    }
                    Opc::MaskLd => {
                        tri!(self.masked_load(Type(i.x as u8), at_disp!(), r.add(i.a as usize), r.add((*pc.add(1)).a as usize)));
                        pc = pc.add(2);
                        continue;
                    }
                    Opc::MaskSt => {
                        tri!(self.masked_store(Type(i.x as u8), at_disp!(), r.add(i.a as usize), r.add((*pc.add(1)).a as usize)));
                        pc = pc.add(2);
                        continue;
                    }
                    Opc::MemCopy | Opc::MemMove => {
                        let (d, s, n) = (reg!(i.a), reg!(i.b), reg!(i.c));
                        burn!(n / BYTES_IN_A_STEP);
                        let from = tri!(self.mem.slice(s, n)).as_ptr();
                        let to = tri!(self.mem.slice_mut(d, n)).as_mut_ptr();
                        std::ptr::copy(from, to, n as usize);
                    }
                    Opc::MemSet => {
                        let n = reg!(i.c);
                        burn!(n / BYTES_IN_A_STEP);
                        tri!(self.mem.slice_mut(reg!(i.a), n)).fill(reg!(i.b) as u8);
                    }
                    Opc::MemEq | Opc::MemCmp => {
                        let n = reg!((*pc.add(1)).a);
                        burn!(n / BYTES_IN_A_STEP);
                        let o = tri!(self.mem.slice(reg!(i.b), n)).cmp(tri!(self.mem.slice(reg!(i.c), n)));
                        reg!(i.a) = if i.op == Opc::MemEq { o.is_eq() as u64 } else { o as i32 as u32 as u64 };
                    }
                    Opc::Rmw => {
                        let (op, ty) = (RmwOp::ALL[(i.x & 255) as usize], Type((i.x >> 8) as u8));
                        let v = reg!(i.c);
                        let mem = tri!(self.mem.slice_mut(reg!(i.b), ty.bytes() as u64));
                        let mut w = [0; 8];
                        w[..mem.len()].copy_from_slice(mem);
                        let old = u64::from_le_bytes(w);
                        mem.copy_from_slice(&sem::rmw(op, ty.scalar_bits(), old, v).to_le_bytes()[..mem.len()]);
                        reg!(i.a) = old;
                    }
                    Opc::CmpXchg => {
                        let e = *pc.add(1);
                        let ty = Type(i.x as u8);
                        let (want, new) = (reg!(e.a), reg!(e.b));
                        let mem = tri!(self.mem.slice_mut(reg!(i.c), ty.bytes() as u64));
                        let mut w = [0; 8];
                        w[..mem.len()].copy_from_slice(mem);
                        let old = u64::from_le_bytes(w);
                        if old == want {
                            mem.copy_from_slice(&new.to_le_bytes()[..mem.len()]);
                        }
                        reg!(i.a) = old;
                        reg!(i.b) = (old == want) as u64;
                    }
                    Opc::Syscall => {
                        let args: Vec<i64> = self.gather(code, i.b, r).iter().map(|v| *v as i64).collect();
                        let v = tri!(self.host.syscall(&mut self.mem, &args));
                        reg!(i.a) = v as u64;
                    }
                    Opc::Privileged => stop!(Stop::Ub("an instruction that only a program without an operating system may use".into())),
                    Opc::CycleCount => set!(self.limits.fuel - *fuel),
                    Opc::VAdd => vbin!(vector::add),
                    Opc::VSub => vbin!(vector::sub),
                    Opc::VAnd => vec!(i.a) = vector::bits(vec!(i.b), vec!(i.c), |a, b| a & b),
                    Opc::VOr => vec!(i.a) = vector::bits(vec!(i.b), vec!(i.c), |a, b| a | b),
                    Opc::VXor => vec!(i.a) = vector::bits(vec!(i.b), vec!(i.c), |a, b| a ^ b),
                    Opc::VAndNot => vec!(i.a) = vector::bits(vec!(i.b), vec!(i.c), |a, b| a & !b),
                    Opc::VEq => vbin!(vector::eq),
                    Opc::VSgt => vbin!(vector::sgt),
                    Opc::VUgt => vbin!(vector::ugt),
                    Opc::VUMin => vbin!(vector::umin),
                    Opc::VUMax => vbin!(vector::umax),
                    Opc::VFAdd => vbin!(vector::fadd),
                    Opc::VFSub => vbin!(vector::fsub),
                    Opc::VFMul => vbin!(vector::fmul),
                    Opc::VShuf => vec!(i.a) = vector::shuffle_bytes(vec!(i.b), vec!(i.c)),
                    Opc::VMask => set!(vector::byte_mask(vec!(i.b), i.x as u32)),
                    Opc::VSplat => vec!(i.a) = vector::splat(i.x, reg!(i.b)),
                    Opc::Jmp => {
                        pc = (*code).ops.as_ptr().add(i.c as usize);
                        continue;
                    }
                    Opc::Back => {
                        burn!(i.a as u64);
                        pc = (*code).ops.as_ptr().add(i.c as usize);
                        continue;
                    }
                    Opc::Jnz => take!(reg!(i.a) != 0),
                    Opc::Jz => take!(reg!(i.a) == 0),
                    Opc::JEq => take!(reg!(i.a) == reg!(i.b)),
                    Opc::JNe => take!(reg!(i.a) != reg!(i.b)),
                    Opc::JUlt => take!(reg!(i.a) < reg!(i.b)),
                    Opc::JUle => take!(reg!(i.a) <= reg!(i.b)),
                    Opc::JEqI => take!(reg!(i.a) == i.b as i32 as i64 as u64),
                    Opc::JNeI => take!(reg!(i.a) != i.b as i32 as i64 as u64),
                    Opc::JUltI => take!(reg!(i.a) < i.b as u64),
                    Opc::JUgtI => take!(reg!(i.a) > i.b as u64),
                    Opc::JSlt => take!(signed!(reg!(i.a), i.x & 63) < signed!(reg!(i.b), i.x & 63)),
                    Opc::JSle => take!(signed!(reg!(i.a), i.x & 63) <= signed!(reg!(i.b), i.x & 63)),
                    Opc::JSltI => take!(signed!(reg!(i.a), i.x & 63) >> (i.x & 63) < i.b as i32 as i64),
                    Opc::JSgtI => take!(signed!(reg!(i.a), i.x & 63) >> (i.x & 63) > i.b as i32 as i64),
                    Opc::Table => {
                        let p = (*code).pool.as_ptr().add(i.b as usize);
                        let k = reg!(i.a).wrapping_sub(*p as u64);
                        let to = if k < *p.add(1) as u64 { *p.add(2 + k as usize) } else { i.c };
                        pc = (*code).ops.as_ptr().add(to as usize);
                        continue;
                    }
                    Opc::Switch => {
                        let p = (*code).pool.as_ptr().add(i.b as usize);
                        let v = reg!(i.a);
                        let (mut lo, mut hi, mut to) = (0, *p as usize, i.c);
                        while lo < hi {
                            let mid = (lo + hi) / 2;
                            let e = p.add(1 + mid * 3);
                            let key = *e as u64 | (*e.add(1) as u64) << 32;
                            if key == v {
                                to = *e.add(2);
                                break;
                            }
                            if key < v { lo = mid + 1 } else { hi = mid }
                        }
                        pc = (*code).ops.as_ptr().add(to as usize);
                        continue;
                    }
                    Opc::Call | Opc::CallI | Opc::TailCall | Opc::TailCallI => {
                        let indirect = matches!(i.op, Opc::CallI | Opc::TailCallI);
                        let tail = matches!(i.op, Opc::TailCall | Opc::TailCallI);
                        let f = if indirect { tri!(self.indirect(reg!(i.a), SigId((*pc.add(1)).a))) } else { FuncId(i.a) };
                        let next = pc.add(1 + indirect as usize);
                        burn!(8);
                        let mut callee = *self.table.as_ptr().add(f.0 as usize);
                        if callee.is_null() {
                            if self.is_external(f) {
                                let args = self.gather(code, i.b, r);
                                let (failed, vals) = tri!(self.external(f, &args));
                                if tail {
                                    let k = self.stack;
                                    let Some(fr) = self.stacks[k].frames.pop() else { return self.outermost(failed, &vals, &self.m.decls[f].sig) };
                                    (r, sp, code) = (fr.r, fr.sp, fr.code);
                                    pc = Self::scatter(&fr, failed, &vals);
                                    continue;
                                }
                                let fr = Frame { pc: next, r, sp, code, dst: i.c, invoke: i.x != 0 };
                                pc = Self::scatter(&fr, failed, &vals);
                                continue;
                            }
                            callee = tri!(self.prepare(f));
                        }
                        let list = (*code).pool.as_ptr().add(i.b as usize);
                        let n = *list as usize;
                        let (base, top) = if tail {
                            let args = self.gather(code, i.b, r);
                            std::ptr::copy_nonoverlapping(args.as_ptr(), r, n);
                            (r, sp)
                        } else {
                            let base = r.wrapping_add((*code).regs as usize);
                            if base.wrapping_add(n) > limit {
                                stop!(Stop::Trap(TrapCode::StackOverflow));
                            }
                            for k in 0..n {
                                *base.add(k) = reg!(*list.add(k + 1));
                            }
                            (base, sp + (*code).frame)
                        };
                        let c = &*callee;
                        let top = (top + c.frame_align - 1) & !(c.frame_align - 1);
                        let stack = self.stacks.as_mut_ptr().add(self.stack);
                        let used = top - (*stack).region;
                        if base.wrapping_add(c.regs as usize) > limit || used + c.frame > stack_bytes || (*stack).frames.len() + 1 >= depth {
                            stop!(Stop::Trap(TrapCode::StackOverflow));
                        }
                        if !tail {
                            (*stack).frames.push(Frame { pc: next, r, sp, code, dst: i.c, invoke: i.x != 0 });
                        }
                        code = callee;
                        r = base;
                        sp = top;
                        pc = c.ops.as_ptr();
                        continue;
                    }
                    Opc::Ret | Opc::Fail => {
                        let failed = i.op == Opc::Fail;
                        let stack = self.stacks.as_mut_ptr().add(self.stack);
                        let Some(fr) = (*stack).frames.pop() else {
                            let vals = self.gather(code, i.b, r);
                            *pc_out = pc;
                            *code_out = code;
                            return self.outermost(failed, &vals, &self.m.decls[(*code).id].sig);
                        };
                        let from = (*code).pool.as_ptr().add(i.b as usize);
                        let mut to = fr.dst;
                        let mut next = fr.pc;
                        if fr.invoke {
                            if failed {
                                to = (*next).a;
                                next = (*fr.code).ops.as_ptr().add((*next).c as usize);
                            } else {
                                next = next.add(1);
                            }
                        }
                        let to = (*fr.code).pool.as_ptr().add(to as usize);
                        for k in 1..=*from as usize {
                            *fr.r.add(*to.add(k) as usize) = reg!(*from.add(k));
                        }
                        (r, sp, code, pc) = (fr.r, fr.sp, fr.code, next);
                        continue;
                    }
                    Opc::SwitchStack => {
                        let more = *pc.add(1);
                        let arg = reg!(more.a);
                        if more.x != 0 {
                            self.thread = reg!(more.b);
                        }
                        let to = reg!(i.c);
                        if to == 0 && self.m.narrow {
                            reg!(i.a) = 0;
                            pc = pc.add(2);
                            continue;
                        }
                        let save = reg!(i.b);
                        let token = self.park(Parked { pc: pc.add(2), r, sp, code, dst: i.a });
                        tri!(self.mem.write_word(save, token));
                        match tri!(self.find_stack(to)) {
                            Ok(k) => {
                                let p = self.stacks[k].parked.take().unwrap();
                                self.stack = k;
                                (pc, r, sp, code) = (p.pc, p.r, p.sp, p.code);
                                reg!(p.dst) = arg;
                            }
                            Err(f) => {
                                let callee = tri!(self.prepare(f));
                                let k = tri!(self.new_stack());
                                self.stack = k;
                                code = callee;
                                r = self.stacks[k].regs.start().cast::<u64>();
                                sp = self.stacks[k].region;
                                pc = (*code).ops.as_ptr();
                                reg!(0) = arg;
                            }
                        }
                        limit = self.stacks[self.stack].regs.start().cast::<u64>().add(reg_words);
                        continue;
                    }
                    Opc::Trap => stop!(Stop::Trap(TrapCode::ALL[i.x as usize])),
                    Opc::Unreachable => stop!(Stop::Ub("reached `unreachable`".into())),
                }
                pc = pc.add(1);
            }
        }
    }

    unsafe fn gather(&self, code: *const Code, list: u32, r: *mut u64) -> Vec<u64> {
        unsafe {
            let p = &(&(*code).pool)[list as usize..];
            p[1..=p[0] as usize].iter().map(|k| *r.add(*k as usize)).collect()
        }
    }
    unsafe fn scatter(fr: &Frame, failed: bool, vals: &[u64]) -> *const Op {
        unsafe {
            let (dst, next) = match (fr.invoke, failed) {
                (true, true) => ((*fr.pc).a, (*fr.code).ops.as_ptr().add((*fr.pc).c as usize)),
                (true, false) => (fr.dst, fr.pc.add(1)),
                _ => (fr.dst, fr.pc),
            };
            let to = &(&(*fr.code).pool)[dst as usize..];
            for (k, v) in vals.iter().enumerate() {
                *fr.r.add(to[k + 1] as usize) = *v;
            }
            next
        }
    }
    fn outermost(&self, failed: bool, vals: &[u64], sig: &Sig) -> Res<Result<Vec<Val>, Vec<Val>>> {
        if self.stack != 0 {
            return ub("the entry function of a switched stack returned");
        }
        let tys = if failed { sig.errs.as_ref().unwrap() } else { &sig.rets };
        let mut at = 0;
        let v = tys
            .iter()
            .map(|t| {
                let n = words(*t) as usize;
                at += n;
                val_of(*t, &vals[at - n..at])
            })
            .collect();
        Ok(if failed { Err(v) } else { Ok(v) })
    }
    fn indirect(&self, p: u64, s: SigId) -> Res<FuncId> {
        let Some(f) = addr_func(self.m.narrow, p).filter(|f| (f.0 as usize) < self.m.decls.len()) else { return ub("call through a pointer that is not a function") };
        let (d, s) = (&self.m.decls[f].sig, &self.m.sigs[s]);
        if !std::ptr::eq(d, s) && !can_be_called_as(d, s) {
            return ub("indirect call with a signature that differs from the callee's");
        }
        Ok(f)
    }
    #[inline(never)]
    unsafe fn masked_load(&mut self, ty: Type, at: u64, to: *mut u64, mask: *const u64) -> Res<()> {
        let n = ty.scalar_bytes() as u64;
        let active = active_lanes(&val_of(ty.mask(), unsafe { std::slice::from_raw_parts(mask, words(ty) as usize) }))?;
        let mut bytes = [0u8; MAX_VALUE_BYTES as usize];
        for k in (0..ty.lanes() as u64).filter(|k| active >> k & 1 != 0) {
            bytes[(k * n) as usize..][..n as usize].copy_from_slice(self.mem.slice(at.wrapping_add(k * n), n)?);
        }
        unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), to as *mut u8, words(ty) as usize * 8) };
        Ok(())
    }
    #[inline(never)]
    unsafe fn masked_store(&mut self, ty: Type, at: u64, from: *const u64, mask: *const u64) -> Res<()> {
        let n = ty.scalar_bytes() as u64;
        let active = active_lanes(&val_of(ty.mask(), unsafe { std::slice::from_raw_parts(mask, words(ty) as usize) }))?;
        for k in (0..ty.lanes() as u64).filter(|k| active >> k & 1 != 0) {
            let lane = unsafe { std::slice::from_raw_parts((from as *const u8).add((k * n) as usize), n as usize) };
            self.mem.slice_mut(at.wrapping_add(k * n), n)?.copy_from_slice(lane);
        }
        Ok(())
    }
    #[inline(never)]
    unsafe fn generic(&mut self, g: &GenericOp, r: *mut u64, second: u32, code: *const Code) -> Res<()> {
        let f = self.m.bodies[unsafe { (*code).id }].as_ref().unwrap();
        let read = |v: Value| {
            let (_, ty, k) = g.operands.iter().find(|o| o.0 == v).unwrap();
            val_of(*ty, unsafe { std::slice::from_raw_parts(r.add(*k as usize), words(*ty) as usize) })
        };
        let (a, b) = eval(f, &g.inst, g.ty, read)?;
        unsafe {
            std::ptr::copy_nonoverlapping(a.w.as_ptr(), r.add(g.dst as usize), words(g.ty) as usize);
            if g.count == 2 {
                *r.add(second as usize) = b.w[0];
            }
        }
        Ok(())
    }
}
