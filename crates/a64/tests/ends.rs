use dream_a64::obj::{Code, Height, Label};
use dream_a64::op::{Cond, Width};
use dream_a64::{Asm, Encode, Reg};
use dream_base::Span;

const RET: u32 = 0xd65f_03c0;

fn words(c: &Code) -> Vec<u32> {
    c.bytes.as_chunks::<4>().0.iter().map(|w| u32::from_le_bytes(*w)).collect()
}
fn step(k: u32) -> u32 {
    0x9100_0000 | k << 10
}
fn way(a: &mut Asm, own: Label, alone: bool, steps: &[u32]) {
    a.bind(own);
    steps.iter().for_each(|k| a.word(step(*k)));
    a.ret();
    a.share_end(own, alone, own);
}

#[test]
fn an_equal_way_out_is_there_once() {
    let mut a = Asm::default();
    let [first, second, third] = [a.label(), a.label(), a.label()];
    a.b_if(Cond::Ne, first);
    a.cbz(Width::W, Reg::X3, second);
    a.tbnz(Reg::X4, 5, third);
    a.ret();
    way(&mut a, first, true, &[1, 2]);
    way(&mut a, second, true, &[1, 2]);
    way(&mut a, third, true, &[2]);
    let all = words(&a.finish());
    assert_eq!(all[3..], [RET, step(1), step(2), RET]);
    assert_eq!((all[0] >> 5 & 0x7ffff, all[1] >> 5 & 0x7ffff, all[2] >> 5 & 0x3fff), (4, 3, 3));
}

#[test]
fn ways_out_that_end_alike_share_the_end() {
    let mut a = Asm::default();
    let [first, second, third] = [a.label(), a.label(), a.label()];
    a.b_if(Cond::Ne, second);
    a.b_if(Cond::Eq, third);
    way(&mut a, first, false, &[1, 2, 3]);
    way(&mut a, second, true, &[7, 2, 3]);
    way(&mut a, third, true, &[7, 2, 3]);
    let all = words(&a.finish());
    assert_eq!(all[2..], [step(1), step(2), step(3), RET, step(7), 0x1400_0000 | -4i32 as u32 & 0x3ff_ffff]);
    assert_eq!((all[0] >> 5 & 0x7ffff, all[1] >> 5 & 0x7ffff), (6, 5));
}

#[test]
fn whoever_leads_to_a_way_out_that_is_gone_leads_to_the_one_before() {
    let mut a = Asm::default();
    let [first, empty, own, next] = [a.label(), a.label(), a.label(), a.label()];
    a.b_if(Cond::Eq, empty);
    way(&mut a, first, false, &[1, 2]);
    a.b_if(Cond::Ne, next);
    a.bind(empty);
    a.bind(own);
    [1, 2].iter().for_each(|k| a.word(step(*k)));
    a.ret();
    assert!(a.share_end(own, false, next));
    a.bind(next);
    a.word(step(9));
    let all = words(&a.finish());
    assert_eq!(all[1..], [step(1), step(2), RET, 0x5400_0000 | (-3i32 as u32 & 0x7ffff) << 5 | Cond::Eq as u32, step(9)]);
    assert_eq!(all[0], 0x5400_0000 | 1 << 5 | Cond::Eq as u32);
}

#[test]
fn a_way_out_that_is_fallen_into_keeps_a_jump() {
    let mut a = Asm::default();
    let [first, second, _] = [a.label(), a.label(), a.label()];
    a.b_if(Cond::Ne, second);
    way(&mut a, first, true, &[1, 2]);
    a.word(step(9));
    way(&mut a, second, false, &[1, 2]);
    assert_eq!(words(&a.finish())[1..], [step(1), step(2), RET, step(9), 0x1400_0000 | -4i32 as u32 & 0x3ff_ffff]);
}

#[test]
fn a_branch_that_would_not_reach_keeps_its_way_out() {
    let mut a = Asm::default();
    let [first, second, _] = [a.label(), a.label(), a.label()];
    way(&mut a, first, false, &[1]);
    (0..9000).for_each(|_| a.word(step(5)));
    a.tbz(Reg::X1, 0, second);
    a.word(step(6));
    a.b(first);
    way(&mut a, second, true, &[1]);
    let all = words(&a.finish());
    assert_eq!(all.len(), 9006, "the way out became a jump");
    assert_eq!(all[9002] >> 5 & 0x3fff, 3);
}

#[test]
fn what_is_called_or_traps_is_no_part_of_an_end() {
    let mut a = Asm::default();
    let [first, second, _] = [a.label(), a.label(), a.label()];
    a.b_if(Cond::Ne, second);
    let calling = |a: &mut Asm, own: Label, alone: bool| {
        a.bind(own);
        a.word(0xd63f_0000);
        a.wall();
        a.word(step(1));
        a.ret();
        a.share_end(own, alone, own);
    };
    calling(&mut a, first, false);
    calling(&mut a, second, true);
    let all = words(&a.finish());
    assert_eq!(all[1..], [0xd63f_0000, step(1), RET, 0xd63f_0000, 0x1400_0000 | -3i32 as u32 & 0x3ff_ffff]);
}

#[test]
fn lines_heights_and_frames_end_where_the_code_ends() {
    let mut a = Asm::default();
    let [first, second, third] = [a.label(), a.label(), a.label()];
    a.b_if(Cond::Ne, second);
    let framed = |a: &mut Asm, own: Label, line: u32| {
        a.bind(own);
        a.line(Span::new(line, line + 1));
        a.word(step(line));
        a.word(step(1));
        a.height(Height::below(16));
        a.word(step(2));
        a.height(Height::CALLER);
        a.ret();
        a.height(Height::BODY);
        a.share_end(own, true, own);
    };
    framed(&mut a, first, 20);
    framed(&mut a, second, 30);
    a.bind(third);
    a.line(Span::new(40, 41));
    a.word(step(4));
    a.ret();
    let c = a.finish();
    assert_eq!(c.bytes.len(), 4 * 9);
    assert_eq!(c.heights, [(12, Height::below(16)), (16, Height::CALLER), (20, Height::BODY)]);
    assert_eq!(c.lines.iter().map(|l| l.0).collect::<Vec<_>>(), [4, 20, 28]);
}

#[test]
fn a_table_leads_back_to_an_equal_way_out() {
    let mut a = Asm::default();
    let [first, second, last] = [a.label(), a.label(), a.label()];
    a.b_if(Cond::Ne, first);
    way(&mut a, first, true, &[1, 2]);
    a.jump_table(2, [second, last].into_iter());
    a.bind(last);
    a.word(step(9));
    way(&mut a, second, true, &[1, 2]);
    let all = words(&a.finish());
    assert_eq!(all[1..], [step(1), step(2), RET, -12i32 as u32, 8, step(9)]);
}
