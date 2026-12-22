use dream_x64::asm::{Asm, Cond};

fn loop_of(before: usize, body: usize, wide_jump: bool) -> (usize, usize, u8) {
    let mut a = Asm::default();
    let (top, end, out) = (a.label(), a.label(), a.label());
    (0..before).for_each(|_| a.ret());
    a.align_loop(5, end);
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
    let size = body + 2 + if wide_jump { 2 } else { 0 };
    assert_eq!(c.bytes[at + size - 2], 0x75, "{before} {body}");
    (at, size, c.align_log2)
}

#[test]
fn a_loop_that_fits_a_cache_line_stays_in_one() {
    for before in 0..130 {
        for body in [1, 20, 29, 30, 31, 32, 45, 60, 61, 62, 63, 64, 90] {
            for wide in [false, true] {
                let (at, size, log2) = loop_of(before, body, wide);
                assert_eq!(at % 32, 0, "{before} {body} {wide}");
                assert!(at >= before && at < before + 64, "{before} {body} {wide}: at {at}");
                if size <= 64 {
                    assert_eq!(at / 64, (at + size - 1) / 64, "{before} {body} {wide}: {at} + {size}");
                }
                assert_eq!(log2, if (33..=64).contains(&size) { 6 } else { 5 }, "{before} {body} {wide}");
            }
        }
    }
}
