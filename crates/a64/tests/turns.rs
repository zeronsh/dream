use dream_a64::op::*;
use dream_a64::{Asm, Encode, Reg};

const NOP: u32 = 0xd503_201f;

#[test]
fn ways_back_to_one_place_differ_in_where_they_leave() {
    for gap in 0..70usize {
        for (calls, elsewhere) in [(false, false), (true, false), (false, true)] {
            let mut a = Asm::new();
            let (head, other) = (a.label(), a.label());
            a.bind(other);
            a.mov(Width::X, Reg::X1, Reg::X2);
            a.bind(head);
            a.mov(Width::X, Reg::X0, Reg::X1);
            a.b_if(Cond::Ne, head);
            let first = a.pos() - 4;
            for _ in 0..gap {
                a.mov(Width::X, Reg::X0, Reg::X1);
            }
            let to = if elsewhere { other } else { head };
            if calls {
                a.bl(to)
            } else {
                a.b(to)
            }
            let last = a.pos() - 4;
            let nops = a.buf.iter().filter(|&&w| w == NOP).count();
            let same = (gap + 1) % 16 == 0 && !calls && !elsewhere;
            assert_eq!(nops, same as usize, "{gap}");
            assert_eq!((last - first) % 64 == 0, (gap + 1) % 16 == 0 && !same, "{gap}");
            assert_eq!(a.finish().bytes.len() as u32, last + 4);
        }
    }
}
