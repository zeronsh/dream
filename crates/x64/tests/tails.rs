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
    let mut tails = vec![Tail { alone: None, target: JOIN, end, jumps: true, rare }, Tail { alone: None, target: JOIN, end: a.pos(), jumps: false, rare: false }];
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
            tails.push(Tail { alone: None, target: JOIN, end: a.pos(), jumps: true, rare });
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

fn ways(all: &[&[i32]], jumps_on: &[(usize, usize)], rare: bool) -> Vec<u8> {
    let mut a = Asm::default();
    a.knows_starts = true;
    let blocks: Vec<Label> = all.iter().map(|_| a.label()).collect();
    blocks.iter().skip(1).for_each(|l| a.jcc(Cond::E, *l));
    a.ret();
    let mut tails = vec![];
    for (k, steps_of) in all.iter().enumerate() {
        a.bind(blocks[k]);
        steps(&mut a, steps_of);
        match jumps_on.iter().find(|x| x.0 == k) {
            Some((_, to)) => {
                tails.push(Tail { alone: Some(blocks[k]), target: *to as u32, end: a.pos(), jumps: true, rare });
                a.jmp(blocks[*to]);
            }
            None => a.ret(),
        }
    }
    a.join_tails(&mut tails);
    a.go_straight(true);
    a.finish(true).bytes
}
fn branches(to: &[usize], blocks: &[(&[i32], Option<usize>)]) -> Vec<u8> {
    let mut a = Asm::default();
    let labels: Vec<Label> = blocks.iter().map(|_| a.label()).collect();
    to.iter().for_each(|k| a.jcc(Cond::E, labels[*k]));
    a.ret();
    for (k, (own, on)) in blocks.iter().enumerate() {
        a.bind(labels[k]);
        steps(&mut a, own);
        match on {
            Some(to) => a.jmp(labels[*to]),
            None => a.ret(),
        }
    }
    a.finish(true).bytes
}

#[test]
fn a_block_that_is_somewhere_else_as_a_whole_is_entered_there() {
    let found = ways(&[&[9], &[1, 2, 3], &[2, 3], &[4]], &[(1, 3), (2, 3)], true);
    let mut a = Asm::default();
    let (one, part, join) = (a.label(), a.label(), a.label());
    a.jcc(Cond::E, one);
    a.jcc(Cond::E, part);
    a.jcc(Cond::E, join);
    a.ret();
    step(&mut a, 9);
    a.ret();
    a.bind(one);
    step(&mut a, 1);
    a.bind(part);
    steps(&mut a, &[2, 3]);
    a.jmp(join);
    a.bind(join);
    step(&mut a, 4);
    a.ret();
    assert_eq!(found, a.finish(true).bytes);
}

#[test]
fn an_empty_block_is_not_there() {
    let wished = branches(&[2, 2, 2], &[(&[9], None), (&[8], None), (&[7], None)]);
    assert_eq!(ways(&[&[9], &[], &[8], &[7]], &[(1, 3)], false), branches(&[2, 1, 2], &[(&[9], None), (&[8], None), (&[7], None)]));
    assert_eq!(ways(&[&[9], &[], &[8], &[], &[7]], &[(1, 3), (3, 4)], false), branches(&[2, 1, 2, 2], &[(&[9], None), (&[8], None), (&[7], None)]));
    assert_ne!(ways(&[&[9], &[], &[8], &[7]], &[(1, 3)], false), wished);
}

#[test]
fn blocks_that_jump_around_in_a_circle_stay_a_circle() {
    let found = ways(&[&[9], &[], &[], &[]], &[(1, 2), (2, 3), (3, 1)], false);
    assert_eq!(found, branches(&[1, 1, 1], &[(&[9], None), (&[], Some(1))]));
}

fn beside(entered: bool, jump_back: bool) -> Vec<u8> {
    let mut a = Asm::default();
    a.knows_starts = true;
    let (far, on, jump) = (a.label(), a.label(), a.label());
    if jump_back {
        a.bind(far);
        steps(&mut a, &[5, 6]);
    }
    if entered {
        a.jcc(Cond::S, jump);
    }
    a.jcc(Cond::E, on);
    a.bind(jump);
    a.jmp(far);
    a.bind(on);
    step(&mut a, 1);
    a.ret();
    if !jump_back {
        a.bind(far);
        a.ret();
    }
    a.finish(true).bytes
}

#[test]
fn a_branch_over_a_jump_is_the_other_branch() {
    for jump_back in [false, true] {
        let mut a = Asm::default();
        let far = a.label();
        if jump_back {
            a.bind(far);
            steps(&mut a, &[5, 6]);
        }
        a.jcc(Cond::Ne, far);
        step(&mut a, 1);
        a.ret();
        if !jump_back {
            a.bind(far);
            a.ret();
        }
        assert_eq!(beside(false, jump_back), a.finish(true).bytes);
        assert!(beside(true, jump_back).contains(&0xeb));
    }
}

#[test]
fn a_branch_goes_past_a_jump_that_others_fall_into() {
    for far in [false, true] {
        let mut a = Asm::default();
        a.knows_starts = true;
        let (jump, end) = (a.label(), a.label());
        a.jcc(Cond::E, jump);
        step(&mut a, 1);
        a.bind(jump);
        a.jmp(end);
        steps(&mut a, &[2; 60]);
        a.bind(end);
        a.ret();
        a.go_straight(far);
        let bytes = a.finish(true).bytes;
        assert_eq!(bytes[0] == 0x0f, far, "{bytes:02x?}");
    }
}

fn ways_out(second: &[i32], alone: bool) -> Vec<u8> {
    let mut a = Asm::default();
    a.knows_starts = true;
    let (first, other) = (a.label(), a.label());
    a.jcc(Cond::E, other);
    for (own, all, alone) in [(first, &[1, 2, 3][..], false), (other, second, alone)] {
        a.bind(own);
        steps(&mut a, all);
        a.ret();
        a.share_end(own, alone, own);
    }
    a.finish(true).bytes
}

#[test]
fn a_way_out_that_another_one_ends_with_is_there_once() {
    let mut once = Asm::default();
    steps(&mut once, &[1, 2, 3]);
    once.ret();
    assert_eq!(ways_out(&[1, 2, 3], true), once.finish(true).bytes);
    let part = ways_out(&[2, 3], true);
    assert_eq!((part.len(), part[1]), (15, 4));
    assert_eq!(ways_out(&[7, 3], true).len(), 15 + 9);
    assert_eq!(ways_out(&[2, 3], false).len(), 15 + 2);
}
