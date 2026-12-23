use dream_x64::abi::Reg;
use dream_x64::asm::{Asm, Cond, Mem, Sz};

fn loop_of(log2: u8, before: usize, body: usize, wide_jump: bool) -> (usize, usize, u8) {
    let mut a = Asm::default();
    let (top, end, out) = (a.label(), a.label(), a.label());
    (0..before).for_each(|_| a.ret());
    a.align_loop(log2, end);
    a.bind(top);
    a.prologue = Some(top);
    if wide_jump {
        a.jcc(Cond::E, out);
    }
    (0..body).for_each(|_| a.ret());
    a.jcc(Cond::Ne, top);
    a.bind(end);
    a.ret();
    a.bind(out);
    a.ret();
    let c = a.finish(true);
    let at = c.prologue as usize;
    let size = c.bytes.len() - 2 - at;
    assert!(size >= body + 2 && size <= body + 12, "{before} {body}");
    (at, size, c.align_log2)
}

#[test]
fn a_loop_stays_in_one_cache_line_or_fills_the_last_one() {
    for before in 0..130 {
        for body in [1, 20, 29, 30, 31, 32, 45, 60, 61, 62, 63, 64, 70, 78, 79, 90, 94, 95, 126, 127, 140, 238, 254, 255, 300] {
            for wide in [false, true] {
                let (at, size, log2) = loop_of(5, before, body, wide);
                assert_eq!(at % 32, 0, "{before} {body} {wide}");
                assert!(at >= before && at < before + 64, "{before} {body} {wide}: at {at}");
                if size <= 64 {
                    assert_eq!(at / 64, (at + size - 1) / 64, "{before} {body} {wide}: {at} + {size}");
                }
                if (65..=256).contains(&size) {
                    assert!(!(1..=16).contains(&((at + size) % 64)), "{before} {body} {wide}: {at} + {size}");
                }
                let matters = (33..=64).contains(&size) || (65..=256).contains(&size) && (1..=16).contains(&(size % 32));
                assert_eq!(log2, if matters { 6 } else { 5 }, "{before} {body} {wide}");
            }
        }
    }
}

#[test]
fn a_brief_loop_that_need_not_be_aligned_moves_only_out_of_two_lines() {
    for before in 0..130 {
        for body in [1, 5, 13, 14, 15, 20, 26, 29, 30, 31, 45, 62, 63, 90, 140, 300] {
            for wide in [false, true] {
                let (at, size, log2) = loop_of(0, before, body, wide);
                let line = 1 << log2.max(4);
                assert!(log2 <= 5, "{before} {body} {wide}");
                if size <= 32 {
                    assert!(size <= line, "{before} {body} {wide}");
                    assert_eq!(at / line, (at + size - 1) / line, "{before} {body} {wide}: {at} + {size}");
                    assert!(at == before || at % line == 0 && at < before + size, "{before} {body} {wide}: at {at}");
                } else {
                    assert_eq!((at, log2), (before, 0), "{before} {body} {wide}");
                }
            }
        }
    }
}

#[test]
fn a_line_of_a_loop_holds_no_more_instructions_than_are_read_at_once() {
    for before in 0..130 {
        for (count, starts) in [(12, [true, false]), (14, [true, false]), (20, [false, true]), (24, [false, true])] {
            let mut a = Asm::default();
            let (top, end) = (a.label(), a.label());
            (0..before).for_each(|_| a.ret());
            a.align_loop(5, end);
            a.bind(top);
            a.prologue = Some(top);
            (0..count).for_each(|_| a.lea(Sz::Q, Reg::RAX, Mem::base(Reg::R8, 64)));
            a.jcc(Cond::Ne, top);
            a.bind(end);
            let at = a.finish(true).prologue as usize;
            assert_eq!(at % 32, 0);
            assert!(starts[at % 64 / 32], "{before} {count}: at {at}");
        }
    }
}

#[test]
fn the_padding_of_a_loop_is_not_on_the_way_into_it() {
    for before in 0..70 {
        for (log2, body) in [(5, 1), (5, 40), (5, 61), (5, 79), (5, 300), (0, 13), (0, 29), (0, 90)] {
            for lead in [1, 9, 40] {
                for jumps in [false, true] {
                    let mut a = Asm::default();
                    let (first, top, end, out) = (a.label(), a.label(), a.label(), a.label());
                    (0..before).for_each(|_| a.int3());
                    a.jmp(out);
                    a.align_ahead();
                    a.bind(first);
                    if jumps {
                        a.jcc(Cond::E, out);
                    }
                    (0..lead).for_each(|_| a.ret());
                    a.align_loop(log2, end);
                    a.bind(top);
                    a.prologue = Some(top);
                    (0..body).for_each(|_| a.ret());
                    a.jcc(Cond::Ne, top);
                    a.bind(end);
                    a.jcc(Cond::E, first);
                    a.bind(out);
                    a.ret();
                    let c = a.finish(true);
                    let at = c.prologue as usize;
                    let what = format!("{before} {log2} {body} {lead} {jumps}: at {at}");
                    assert!(c.bytes[at - lead..at].iter().all(|b| *b == 0xc3), "{what}");
                    let size = body + if body + 2 <= 128 { 2 } else { 6 };
                    let line = if log2 == 0 { 1 << c.align_log2.max(4) } else { 64 };
                    assert!(log2 == 0 || at % 32 == 0, "{what}");
                    assert!(size > if log2 == 0 { 32 } else { 64 } || at / line == (at + size - 1) / line, "{what}");
                    let back = at + size;
                    let to = if c.bytes[back] == 0x74 { back as i64 + 2 + c.bytes[back + 1] as i8 as i64 } else { back as i64 + 6 + i32::from_le_bytes(c.bytes[back + 2..back + 6].try_into().unwrap()) as i64 };
                    let entry = at - lead - if !jumps { 0 } else if c.bytes[at - lead - 2] == 0x74 { 2 } else { 6 };
                    assert!(to <= entry as i64 && c.bytes[to as usize..entry].iter().all(|b| *b != 0xcc), "{what}: {to} {entry}");
                }
            }
        }
    }
}
