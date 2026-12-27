#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

#[path = "../../dream/tests/common/skipped.rs"]
mod told;

use dream_x64::shape::{G, Order, shape};
use dream_x64::*;

unsafe extern "C" {
    fn mmap(at: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut u8;
    fn munmap(at: *mut u8, len: usize) -> i32;
}

const SPARE: Reg = Reg::v(15);
const FROM: Reg = Reg::RDI;
const TO: Reg = Reg::RSI;
const NUMBER: Reg = Reg::RCX;
const CELL: i32 = 16 * 16;
const SLOTS: usize = 20;

type State = [[u8; 16]; SLOTS];

fn call(code: &[u8], from: &State) -> State {
    let mut to = *from;
    unsafe {
        let at = mmap(std::ptr::null_mut(), code.len(), 7, 0x22, -1, 0);
        assert!(at as isize != -1);
        std::ptr::copy_nonoverlapping(code.as_ptr(), at, code.len());
        let run: extern "sysv64" fn(*const State, *mut State) = std::mem::transmute(at);
        run(from, &mut to);
        munmap(at, code.len());
    }
    to
}

fn around(old: bool, body: &dyn Fn(&mut Asm)) -> Vec<u8> {
    let mut a = Asm::new();
    for k in 0..16 {
        a.v2(vop::VMOVUPS, L::X, Reg::v(k), Mem::base(FROM, k as i32 * 16));
    }
    a.mov(Sz::Q, NUMBER, Mem::base(FROM, CELL + 32));
    a.alu(Alu::Cmp, Sz::Q, NUMBER, NUMBER);
    a.before_avx = old.then_some(SPARE);
    body(&mut a);
    a.before_avx = None;
    a.setcc(Cond::B, Mem::base(TO, CELL + 48));
    a.setcc(Cond::E, Mem::base(TO, CELL + 49));
    a.setcc(Cond::P, Mem::base(TO, CELL + 50));
    a.mov_store(Sz::Q, Mem::base(TO, CELL + 32), NUMBER);
    for k in 0..16 {
        a.v_st(vop::VMOVUPS_ST, L::X, Mem::base(TO, k as i32 * 16), Reg::v(k));
    }
    a.ret();
    a.buf
}

fn states() -> Vec<State> {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let floats = [0.0f32, -0.0, 1.0, -1.5, 3.25, f32::MAX, f32::INFINITY, f32::NEG_INFINITY, f32::NAN, 1e-42, 7.0e9, -2.0e9];
    let doubles = [0.0f64, -0.0, 1.0, -1.5, 3.25, f64::MAX, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, 1e-310, 7.0e19, -2.0e9];
    (0..30)
        .map(|round| {
            let mut s = [[0; 16]; SLOTS];
            for slot in &mut s {
                let word = match round % 3 {
                    0 => [next(), next()],
                    1 => [0; 2].map(|_: u64| (0..2).fold(0, |w, _| w << 32 | floats[next() as usize % floats.len()].to_bits() as u64)),
                    _ => [0; 2].map(|_: u64| doubles[next() as usize % doubles.len()].to_bits()),
                };
                slot[..8].copy_from_slice(&word[0].to_le_bytes());
                slot[8..].copy_from_slice(&word[1].to_le_bytes());
            }
            s
        })
        .collect()
}

fn immediates(o: Vop) -> Vec<Option<u8>> {
    use vop::*;
    match o {
        VCMPPS | VCMPPD | VCMPSS | VCMPSD => [0, 1, 2, 3, 4, 5, 6, 7, 17, 18, 29, 30].map(Some).to_vec(),
        VROUNDPS | VROUNDPD | VROUNDSS | VROUNDSD => [8, 9, 10, 11].map(Some).to_vec(),
        _ if decode::has_immediate(o) => [0, 1, 2, 3, 0x1b, 0xe4, 0xff, 0x96].map(Some).to_vec(),
        _ => vec![None],
    }
}

fn is_one_number(o: Vop, imm: Option<u8>, twice: bool) -> Option<usize> {
    use vop::*;
    match o {
        VCMPSS if imm > Some(18) => Some(4),
        VCMPSD if imm > Some(18) => Some(8),
        _ if !twice => None,
        VSQRTSS | VCVTSD2SS | VROUNDSS => Some(4),
        VSQRTSD | VCVTSS2SD | VROUNDSD => Some(8),
        _ => None,
    }
}

fn agree(what: &str, one_number: Option<(Reg, usize)>, all: &[State], wrong: &mut Vec<String>, body: &dyn Fn(&mut Asm)) {
    let (new, old) = (around(false, body), around(true, body));
    for s in all {
        let (mut want, mut got) = (call(&new, s), call(&old, s));
        want[SPARE.enc() as usize] = [0; 16];
        got[SPARE.enc() as usize] = [0; 16];
        if let Some((r, bytes)) = one_number {
            want[r.enc() as usize][bytes..].fill(0);
            got[r.enc() as usize][bytes..].fill(0);
        }
        if let Some(at) = (0..SLOTS).find(|k| want[*k] != got[*k]) {
            return wrong.push(format!("{what}: slot {at} is {:02x?} and not {:02x?}", got[at], want[at]));
        }
    }
}

#[test]
fn an_instruction_does_the_same_in_its_old_form() {
    use vop::*;
    if !std::arch::is_x86_feature_detected!("avx2") {
        return told::skipped("the old forms of instructions", "this processor lacks AVX2");
    }
    let all = states();
    let rewritten = [VPBROADCASTB, VPBROADCASTW, VPBROADCASTD, VPBROADCASTQ, VBROADCASTSS, VPERMILPS, VPERMILPD, VPBLENDD];
    let behind_a_question = [VPCLMULQDQ, VAESENC, VAESENCLAST, VAESDEC, VAESDECLAST];
    let lacks_galois_fields = !std::arch::is_x86_feature_detected!("gfni");
    if lacks_galois_fields {
        told::skipped(&format!("the old form of {}", VGF2P8AFFINEQB.name().unwrap()), "this processor lacks GFNI");
    }
    let (mut seen, mut wrong) = (0, vec![]);
    for o in Vop::ALL.iter().copied().filter(|o| !(lacks_galois_fields && *o == VGF2P8AFFINEQB)) {
        let Some(name) = o.name() else { continue };
        if !o.is_before_avx() && !rewritten.contains(&o) || matches!(o, VMOVAPS_ST | VMOVAPD_ST | VMOVDQA_ST | VMOVNTPS_ST | VMOVNTDQ_ST | VMOVAPS | VMOVAPD | VMOVDQA) || behind_a_question.contains(&o) {
            continue;
        }
        let v = Reg::v;
        for imm in immediates(o) {
            for (a, b, c) in [(1, 2, 3), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 1, 1), (9, 12, 10), (9, 10, 9)] {
                let Some((order, widths)) = shape(o, L::X, false) else { continue };
                let general = |w: i8, r: Reg| if w == G || w < 0 { NUMBER } else { r };
                let (a, b, c) = (general(widths[0], v(a)), v(b), general(widths[2], v(c)));
                let part = is_one_number(o, imm, b == c).map(|n| (a, n));
                agree(&format!("{name} {a:?} {b:?} {c:?} {imm:?}"), part, &all, &mut wrong, &|x| match (order, imm) {
                    (Order::RegRm, None) => x.v2(o, L::X, a, c),
                    (Order::RegRm, Some(i)) => x.v2i(o, L::X, a, c, i),
                    (Order::RmReg, None) => x.v_st(o, L::X, c, a),
                    (Order::RmReg, Some(i)) => x.v_st_imm(o, L::X, c, a, i),
                    (Order::RegVRm, None) => x.v3(o, L::X, a, b, c),
                    (Order::RegVRm, Some(i)) => x.v3i(o, L::X, a, b, c, i),
                    _ => unreachable!("{name}"),
                });
                seen += 1;
            }
            for (a, b) in [(1, 2), (1, 1), (9, 12)] {
                let Some((order, widths)) = shape(o, L::X, true) else { continue };
                let a = if widths[0] == G || widths[0] < 0 { NUMBER } else { v(a) };
                for at in [CELL, CELL + 5] {
                    let (read, write) = (Mem::base(FROM, at), Mem::base(TO, at));
                    agree(&format!("{name} {a:?} {b:?} memory {imm:?}"), is_one_number(o, imm, false).map(|n| (a, n)), &all, &mut wrong, &|x| match (order, imm) {
                        (Order::RegRm, None) => x.v2(o, L::X, a, read),
                        (Order::RegRm, Some(i)) => x.v2i(o, L::X, a, read, i),
                        (Order::RmReg, None) => x.v_st(o, L::X, write, a),
                        (Order::RmReg, Some(i)) => x.v_st_imm(o, L::X, write, a, i),
                        (Order::RegVRm, None) => x.v3(o, L::X, a, v(b), read),
                        (Order::RegVRm, Some(i)) => x.v3i(o, L::X, a, v(b), read, i),
                        _ => unreachable!("{name}"),
                    });
                    seen += 1;
                }
            }
        }
    }
    for s in VShift::ALL.into_iter().filter(|s| !s.needs_evex()) {
        for (a, b) in [(1, 2), (1, 1), (9, 12)] {
            for by in [0, 1, 7, 15, 31, 63] {
                agree(&format!("{s:?} {a} {b} {by}"), None, &all, &mut wrong, &|x| x.v_shift(s, L::X, Reg::v(a), Reg::v(b), by));
                seen += 1;
            }
        }
    }
    for o in [VPBLENDVB, VBLENDVPS, VBLENDVPD] {
        for (a, b) in [(1, 2), (3, 0), (9, 12)] {
            let (a, b, mask) = (Reg::v(a), Reg::v(b), Reg::v(0));
            agree(&format!("{o:?} {a:?} {b:?}"), None, &all, &mut wrong, &|x| if x.before_avx.is_some() { x.blend_by_first(o, a, b) } else { x.v4(o, L::X, a, a, b, mask) });
            seen += 1;
        }
    }
    assert!(wrong.is_empty(), "{} of {seen} differ\n{}", wrong.len(), wrong.join("\n"));
    assert!(seen > 2000, "only {seen} forms were compared");
}
