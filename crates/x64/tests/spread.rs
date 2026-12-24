use dream_x64::abi::Reg;
use dream_x64::asm::{Alu, Asm, Mem, Sz, vop};

fn starts(steps: &[&dyn Fn(&mut Asm)]) -> (Vec<u32>, Vec<u8>) {
    let mut a = Asm::default();
    a.knows_starts = true;
    let mut odd = false;
    let mut at = vec![];
    for step in steps {
        step(&mut a);
        if a.starts_in_half(odd) {
            odd = !odd;
        }
        at.push(a.pos());
        a.mov(Sz::Q, Reg::RAX, Mem::base_index(Reg::RBX, Reg::RAX, 8, 0));
    }
    (at, a.finish(true).bytes)
}

#[test]
fn loads_start_in_both_halves_by_turns() {
    let add = |a: &mut Asm| a.alu(Alu::Add, Sz::Q, Reg::RCX, Reg::RAX);
    let narrow = |a: &mut Asm| a.alu(Alu::Add, Sz::D, Reg::RCX, Reg::RAX);
    let none = |_: &mut Asm| {};
    let (at, bytes) = starts(&[&none, &add, &none, &narrow, &none, &none, &add]);
    let halves: Vec<u32> = at.iter().map(|at| (at ^ at >> 1) & 1).collect();
    assert_eq!(halves, [0, 1, 0, 1, 0, 1, 0], "{bytes:02x?}");
    let mut rest = &bytes[..];
    while let Some((first, more)) = rest.split_first() {
        if *first == 0x3e {
            rest = more;
            continue;
        }
        let size = [&[0x48, 0x8b, 0x04, 0xc3][..], &[0x48, 0x03, 0xc8], &[0x03, 0xc8]].iter().find(|i| rest.starts_with(i)).unwrap_or_else(|| panic!("{bytes:02x?}")).len();
        rest = &rest[size..];
    }
}

#[test]
fn what_is_named_from_elsewhere_and_what_has_a_prefix_stays() {
    let mut a = Asm::default();
    a.knows_starts = true;
    a.ret();
    let l = a.label();
    a.bind(l);
    assert!(!a.starts_in_half(false));
    a.v2(vop::VMOVAPS, dream_x64::asm::L::X, Reg(1), Reg(2));
    assert!(a.starts_in_half(false));
    assert_eq!(a.pos(), 7);
    a.mov(Sz::W, Reg::RAX, Mem::base(Reg::RBX, 0));
    let at = a.pos();
    let odd = (at ^ at >> 1) & 1 == 0;
    assert!(!a.starts_in_half(odd));
    a.jcc(dream_x64::asm::Cond::E, l);
    assert!(!a.starts_in_half(a.pos() & 1 == a.pos() >> 1 & 1));
    a.ret();
    let c = a.finish(true);
    assert_eq!(c.bytes.iter().filter(|b| **b == 0x3e).count(), 2, "{:02x?}", c.bytes);
}
