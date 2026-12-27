use dream_a64::obj::Label;
use dream_a64::op::{Cond, Width};
use dream_a64::{Asm, Encode, Reg};
use dream_ir::{FuncId, Sym};
use dream_obj::{Reloc, RelocKind, RelocTarget};

const OTHER: Sym = Sym::Func(FuncId(3));
const RET: u32 = 0xd65f_03c0;

fn made(goes_straight: bool, write: impl Fn(&mut Asm, [Label; 3])) -> (Vec<u32>, Vec<Reloc>) {
    let mut a = Asm::default();
    a.goes_straight = goes_straight;
    let labels = [a.label(), a.label(), a.label()];
    write(&mut a, labels);
    let c = a.finish();
    (c.bytes.as_chunks::<4>().0.iter().map(|w| u32::from_le_bytes(*w)).collect(), c.relocs.to_vec())
}

#[test]
fn a_branch_to_a_jump_that_leaves_asks_to_go_there_itself() {
    let write = |a: &mut Asm, [away, ..]: [Label; 3]| {
        a.b_if(Cond::Ne, away);
        a.cbz(Width::W, Reg::X3, away);
        a.tbnz(Reg::X4, 5, away);
        a.ret();
        a.bind(away);
        a.b_sym(OTHER);
    };
    let (plain, one) = made(false, write);
    assert_eq!(one.len(), 1);
    let (words, relocs) = made(true, write);
    assert_eq!(words, plain, "out of reach the branches go through the jump");
    let found: Vec<(u32, RelocKind)> = relocs.iter().map(|r| (r.offset, r.kind)).collect();
    assert_eq!(found, [(0, RelocKind::Shortcut19), (4, RelocKind::Shortcut19), (8, RelocKind::Shortcut14), (16, RelocKind::Branch26)]);
    assert!(relocs.iter().all(|r| r.target == RelocTarget::Sym(OTHER) && r.addend == 0));
}

#[test]
fn a_branch_to_a_jump_within_the_function_goes_where_it_leads() {
    let write = |a: &mut Asm, [first, second, end]: [Label; 3]| {
        a.b_if(Cond::Eq, first);
        a.ret();
        a.bind(first);
        a.b(second);
        a.ret();
        a.bind(second);
        a.b(end);
        a.ret();
        a.bind(end);
        a.ret();
    };
    let (words, _) = made(true, write);
    assert_eq!(words, [0x5400_00c0, RET, 0x1400_0002, RET, 0x1400_0002, RET, RET]);
    assert_eq!(made(false, write).0[0], 0x5400_0040);
}

#[test]
fn a_branch_that_does_not_reach_and_a_jump_to_itself_stay() {
    let far = |a: &mut Asm, [near, end, _]: [Label; 3]| {
        a.tbz(Reg::X1, 0, near);
        a.ret();
        a.bind(near);
        a.b(end);
        (0..9000).for_each(|_| a.ret());
        a.bind(end);
        a.ret();
    };
    assert_eq!(made(true, far).0[0], made(false, far).0[0]);
    let circle = |a: &mut Asm, [around, ..]: [Label; 3]| {
        a.b_if(Cond::Eq, around);
        a.bind(around);
        a.b(around);
    };
    assert_eq!(made(true, circle).0, [0x5400_0020, 0x1400_0000]);
}
