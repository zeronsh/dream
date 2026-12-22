use dream_x64::asm::{Alu, Asm, Cond};
use dream_x64::decode::{Arg, Op, decode};
use dream_x64::Reg;

const PAGE: i64 = 4096;
const SAVED: i64 = 0x1234_5678_9abc;

fn touched(reserved: i32, below: i32) -> Vec<i64> {
    let mut a = Asm::default();
    a.probe_stack(reserved, below);
    a.ret();
    let code = a.finish(false).bytes;
    let (mut rax, mut saved, mut flags, mut at) = (SAVED, None, (0, 0), 0);
    let mut out = vec![];
    for _ in 0..10_000 {
        let d = decode(&code, at).unwrap();
        at = d.end();
        let place = d.address().map(|(m, _)| {
            assert_eq!(m.base, Some(Reg::RSP));
            assert!(m.index.is_none_or(|i| i == (Reg::RAX, 1)));
            m.disp as i64 + if m.index.is_some() { rax } else { 0 }
        });
        match (d.op, d.args().get(1).map(|a| a.0)) {
            (Op::Test, _) => out.push(place.unwrap()),
            (Op::Mov | Op::MovAbs, Some(Arg::I(c))) => rax = c,
            (Op::Mov, Some(Arg::R(_))) => {
                out.push(place.unwrap());
                saved = Some((place.unwrap(), rax));
            }
            (Op::Mov, Some(Arg::M(_))) => {
                assert_eq!(saved.unwrap().0, place.unwrap());
                rax = saved.unwrap().1;
            }
            (Op::Alu(Alu::Sub), Some(Arg::I(c))) => rax -= c,
            (Op::Alu(Alu::Cmp), Some(Arg::I(c))) => flags = (rax, c),
            (Op::Jcc(Cond::Ge), _) => {
                let Arg::Code(to) = d.arg(0) else { panic!() };
                if flags.0 >= flags.1 {
                    at = to as u32;
                }
            }
            (Op::Ret, _) => {
                assert_eq!(rax, SAVED);
                return out;
            }
            o => panic!("{o:?}"),
        }
    }
    panic!("{reserved} {below}: never ends");
}

#[test]
fn every_page_of_a_frame_is_touched_in_order() {
    for pages in 0..40 {
        for (more, below) in [(0, 0), (8, 0), (4088, 0), (0, 32), (4080, 64), (16, 4096), (4000, 9000)] {
            let reserved = pages * PAGE as i32 + more;
            let mut end = reserved as i64;
            for at in touched(reserved, below) {
                assert!(at >= end - PAGE && at >= -below as i64, "{reserved} {below}: {at} after {end}");
                end = end.min(at);
            }
            assert!(end - PAGE < -below as i64, "{reserved} {below}: ends at {end}");
        }
    }
}
