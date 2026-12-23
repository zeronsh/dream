use dream_base::Span;
use dream_ir::TrapCode;
use dream_x64::abi::Reg;
use dream_x64::asm::{Asm, Cond, Label, Mem, Sz, Tail};
use dream_x64::obj::Code;

const JOIN: u32 = 7;

fn step(a: &mut Asm, k: i32) {
    a.lea(Sz::Q, Reg::RAX, Mem::base(Reg::R8, k));
}

fn steps(a: &mut Asm, all: &[i32]) {
    all.iter().for_each(|k| step(a, *k));
}

fn joined(first: impl Fn(&mut Asm, Label), second: impl Fn(&mut Asm), rare: bool) -> Code {
    let mut a = Asm::default();
    a.knows_starts = true;
    let (other, join) = (a.label(), a.label());
    a.jcc(Cond::E, other);
    first(&mut a, join);
    let end = a.pos();
    a.jmp(join);
    a.bind(other);
    second(&mut a);
    let mut tails = vec![Tail { target: JOIN, end, jumps: true, rare }, Tail { target: JOIN, end: a.pos(), jumps: false, rare: false }];
    a.bind(join);
    a.ret();
    a.join_tails(&mut tails);
    a.finish(true)
}

fn by_hand(first: &[i32], second: &[i32], shared: &[i32]) -> Vec<u8> {
    let mut a = Asm::default();
    let (other, tail) = (a.label(), a.label());
    a.jcc(Cond::E, other);
    steps(&mut a, first);
    a.jmp(tail);
    a.bind(other);
    steps(&mut a, second);
    a.bind(tail);
    steps(&mut a, shared);
    a.ret();
    a.finish(true).bytes
}

#[test]
fn an_equal_ending_is_there_once() {
    for rare in [false, true] {
        let c = joined(|a, _| steps(a, &[1, 2, 3]), |a| steps(a, &[4, 2, 3]), rare);
        assert_eq!(c.bytes, by_hand(&[1], &[4], &[2, 3]));
        let c = joined(|a, _| steps(a, &[1, 2, 3]), |a| steps(a, &[1, 2, 3]), rare);
        assert_eq!(c.bytes, by_hand(&[], &[], &[1, 2, 3]));
        let c = joined(|a, _| steps(a, &[1, 2]), |a| steps(a, &[1, 3]), rare);
        assert_eq!(c.bytes, by_hand(&[1, 2], &[1, 3], &[]));
    }
}

#[test]
fn a_tail_begins_with_a_whole_instruction() {
    let c = joined(|a, _| steps(a, &[0x1122_0304, 5]), |a| steps(a, &[0x3344_0304, 5]), true);
    assert_eq!(c.bytes, by_hand(&[0x1122_0304], &[0x3344_0304], &[5]));
}

#[test]
fn a_prefix_stays_with_its_instruction() {
    let field = Mem::base(Reg::RBX, 8);
    let locked = |a: &mut Asm| {
        step(a, 1);
        a.lock();
        a.xadd(Sz::Q, field, Reg::RAX);
        step(a, 2);
    };
    let plain = |a: &mut Asm| {
        step(a, 1);
        a.xadd(Sz::Q, field, Reg::RAX);
        step(a, 2);
    };
    let c = joined(|a, _| locked(a), plain, true);
    let mut a = Asm::default();
    let (other, tail) = (a.label(), a.label());
    a.jcc(Cond::E, other);
    step(&mut a, 1);
    a.lock();
    a.xadd(Sz::Q, field, Reg::RAX);
    a.jmp(tail);
    a.bind(other);
    step(&mut a, 1);
    a.xadd(Sz::Q, field, Reg::RAX);
    a.bind(tail);
    step(&mut a, 2);
    a.ret();
    assert_eq!(c.bytes, a.finish(true).bytes);

    let c = joined(|a, _| locked(a), locked, true);
    let whole = c.bytes.iter().filter(|b| **b == 0xf0).count();
    assert_eq!(whole, 1);
}

#[test]
fn what_others_enter_or_what_may_trap_stays() {
    let entered = joined(
        |a, _| {
            let inside = a.label();
            a.jcc(Cond::Ne, inside);
            steps(a, &[1, 2]);
            a.bind(inside);
            step(a, 3);
        },
        |a| steps(a, &[1, 2, 3]),
        true,
    );
    let mut a = Asm::default();
    let (other, inside, tail) = (a.label(), a.label(), a.label());
    a.jcc(Cond::E, other);
    a.jcc(Cond::Ne, inside);
    steps(&mut a, &[1, 2]);
    a.bind(inside);
    a.jmp(tail);
    a.bind(other);
    steps(&mut a, &[1, 2]);
    a.bind(tail);
    step(&mut a, 3);
    a.ret();
    assert_eq!(entered.bytes, a.finish(true).bytes);

    let code = TrapCode::Overflow;
    let trapping = |a: &mut Asm| {
        step(a, 1);
        a.trap(code, Span::NONE);
        step(a, 2);
    };
    let c = joined(|a, _| trapping(a), trapping, true);
    assert_eq!(c.traps.len(), 2);
    assert!(c.traps.iter().all(|t| (t.0 as usize) < c.bytes.len()));
}

#[test]
fn what_is_entered_at_its_very_end_does_not_run_the_tail() {
    let c = joined(
        |a, _| {
            let end = a.label();
            a.jcc(Cond::Ne, end);
            steps(a, &[1, 2]);
            a.bind(end);
        },
        |a| steps(a, &[1, 2]),
        true,
    );
    let mut a = Asm::default();
    let (other, join) = (a.label(), a.label());
    a.jcc(Cond::E, other);
    a.jcc(Cond::Ne, join);
    steps(&mut a, &[1, 2]);
    a.jmp(join);
    a.bind(other);
    steps(&mut a, &[1, 2]);
    a.bind(join);
    a.ret();
    assert_eq!(c.bytes.len(), a.finish(true).bytes.len());
}

#[test]
fn two_that_jump_are_joined_only_where_seldom_run() {
    let both_jump = |rare: bool| {
        let mut a = Asm::default();
        a.knows_starts = true;
        let (other, join) = (a.label(), a.label());
        let mut tails = vec![];
        a.jcc(Cond::E, other);
        for at in [None, Some(other)] {
            at.into_iter().for_each(|l| a.bind(l));
            steps(&mut a, &[1, 2, 3]);
            tails.push(Tail { target: JOIN, end: a.pos(), jumps: true, rare });
            a.jmp(join);
        }
        a.ret();
        a.bind(join);
        a.ret();
        a.join_tails(&mut tails);
        a.finish(true).bytes.len()
    };
    assert_eq!(both_jump(false) - both_jump(true), 12);
}
