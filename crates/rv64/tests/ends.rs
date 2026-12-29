use dream_obj::{Height, Label};
use dream_rv64::decode::instructions;
use dream_rv64::op::*;
use dream_rv64::{Asm, Encode, Reg};

const RET: u32 = 0x8067;

fn step(k: u32) -> u32 {
    0x13 | 10 << 7 | 11 << 15 | k << 20
}
fn way(a: &mut Asm, own: Label, alone: bool, steps: &[u32]) {
    a.bind(own);
    steps.iter().for_each(|k| a.word(step(*k)));
    a.word(RET);
    a.share_end(own, alone, own);
}
fn count(a: &mut Asm) -> usize {
    instructions(&a.finish().bytes).count()
}

#[test]
fn an_equal_way_out_is_there_once() {
    let mut a = Asm::default();
    let [first, second, third] = [a.label(), a.label(), a.label()];
    a.branch(BNE, Reg::A0, Reg::ZERO, second);
    a.branch(BNE, Reg::A1, Reg::ZERO, third);
    way(&mut a, first, false, &[1, 2]);
    way(&mut a, second, true, &[1, 2]);
    way(&mut a, third, true, &[2]);
    assert_eq!(count(&mut a), 5);
}

#[test]
fn ways_out_that_end_alike_share_the_end() {
    let mut a = Asm::default();
    let [first, second, third] = [a.label(), a.label(), a.label()];
    a.branch(BNE, Reg::A0, Reg::ZERO, second);
    a.branch(BNE, Reg::A1, Reg::ZERO, third);
    way(&mut a, first, false, &[1, 2, 3]);
    way(&mut a, second, true, &[7, 2, 3]);
    way(&mut a, third, true, &[7, 2, 3]);
    assert_eq!(count(&mut a), 8);
}

#[test]
fn whoever_leads_to_a_way_out_that_is_gone_leads_to_the_one_before() {
    let mut a = Asm::default();
    let [first, empty, own, next] = [a.label(), a.label(), a.label(), a.label()];
    a.branch(BNE, Reg::A0, Reg::ZERO, empty);
    way(&mut a, first, false, &[1, 2]);
    a.branch(BNE, Reg::A1, Reg::ZERO, next);
    a.bind(empty);
    a.bind(own);
    [1, 2, RET].iter().for_each(|k| a.word(if *k == RET { RET } else { step(*k) }));
    assert!(a.share_end(own, false, next));
    a.bind(next);
    a.word(step(9));
    let code = a.finish();
    let lines = dream_rv64::decode::disassemble(&code.bytes);
    let leads: Vec<&str> = lines.iter().filter(|l| l.1.starts_with('b')).map(|l| l.1.rsplit(' ').next().unwrap()).collect();
    assert_eq!((lines.len(), &*leads), (6, &["0x2", "0x2"][..]), "{lines:?}");
}

#[test]
fn heights_end_where_the_code_ends() {
    let mut a = Asm::default();
    let [first, second, _] = [a.label(), a.label(), a.label()];
    a.branch(BNE, Reg::A0, Reg::ZERO, second);
    for own in [first, second] {
        a.bind(own);
        a.word(step(own.0 + 20));
        a.word(step(1));
        a.height(Height::CALLER);
        a.word(RET);
        a.height(Height::BODY);
        a.share_end(own, true, own);
    }
    assert_eq!(a.heights, [(12, Height::CALLER), (16, Height::BODY)]);
    assert_eq!(count(&mut a), 6);
}
