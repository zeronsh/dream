mod common;
use common::Rng;
use dream_a64::decode::{Arg, Decoded, Offset, decode};
use dream_a64::obj::{Code, Label};
use dream_a64::op::*;
use dream_a64::{Asm, Encode, Reg};
use dream_a64::abi::TRAP;
use dream_base::Span;
use dream_ir::TrapCode;
use std::collections::HashMap;

const END: u32 = 0xffff;
const NOP: u32 = 0xd503_201f;
const BRK: u32 = 0xd420_0000;

struct Machine<'a> {
    code: &'a Code,
    x: [u64; 32],
    q: [u128; 32],
    flag_zero: bool,
    flag_ge: bool,
    seen: Vec<u32>,
    touched: Vec<u64>,
}
impl Machine<'_> {
    fn word(&self, at: u64) -> u32 {
        u32::from_le_bytes(self.code.bytes[at as usize..at as usize + 4].try_into().unwrap())
    }
    fn set(&mut self, r: Arg, v: u64) {
        match r {
            Arg::Gp(_, 31) => {}
            Arg::Gp(Width::X, n) | Arg::GpOrSp(Width::X, n) => self.x[n as usize] = v,
            Arg::Gp(Width::W, n) | Arg::GpOrSp(Width::W, n) => self.x[n as usize] = v as u32 as u64,
            _ => panic!(),
        }
    }
    fn get(&self, r: Arg) -> u64 {
        match r {
            Arg::Gp(_, 31) => 0,
            Arg::Gp(_, n) | Arg::GpOrSp(_, n) => self.x[n as usize],
            Arg::Hex(v) => v as u64,
            _ => panic!("{r:?}"),
        }
    }
    fn load(&mut self, d: &Decoded, at: u64) {
        let size = match d.args[0] {
            Arg::Gp(Width::W, _) => 4,
            Arg::Gp(Width::X, _) => 8,
            Arg::Fp(log2, _) => 1 << log2,
            _ => panic!(),
        };
        assert_eq!(at % size, 0, "a literal is not aligned");
        let mut b = [0; 16];
        b[..size as usize].copy_from_slice(&self.code.bytes[at as usize..(at + size) as usize]);
        match d.args[0] {
            Arg::Fp(_, n) => self.q[n as usize] = u128::from_le_bytes(b),
            r => self.set(r, u128::from_le_bytes(b) as u64),
        }
    }
    fn run(&mut self) {
        let mut at = 0u64;
        for _ in 0..3_000_000 {
            let w = self.word(at);
            let d = decode(w).unwrap_or_else(|| panic!("{w:08x} at {at:#x}"));
            let mut next = at + 4;
            let jump = |v: i64| at.wrapping_add(v as u64);
            match (d.name, &d.args[..]) {
                ("nop", _) => {}
                ("brk", [Arg::Code(v)]) if *v == END => return,
                ("brk", [Arg::Code(v)]) => self.seen.push(*v),
                ("b", [Arg::Target(t)]) => next = jump(*t),
                ("b", [Arg::Cond(c), Arg::Target(t)]) => {
                    let yes = match c {
                        Cond::Eq => self.flag_zero,
                        Cond::Ne => !self.flag_zero,
                        Cond::Ge => self.flag_ge,
                        _ => !self.flag_ge,
                    };
                    if yes {
                        next = jump(*t);
                    }
                }
                ("cbz" | "cbnz", [r, Arg::Target(t)]) => {
                    if (self.get(*r) == 0) == (d.name == "cbz") {
                        next = jump(*t);
                    }
                }
                ("tbz" | "tbnz", [r, _, Arg::Target(t)]) => {
                    let bit = (w >> 31) << 5 | w >> 19 & 31;
                    if (self.get(*r) >> bit & 1 == 0) == (d.name == "tbz") {
                        next = jump(*t);
                    }
                }
                ("ldr", [_, Arg::Target(t)]) => self.load(&d, jump(*t)),
                ("adr", [r, Arg::Target(t)]) => self.set(*r, jump(*t)),
                ("movz", [r, v, Arg::Shift(_, by)]) => self.set(*r, self.get(*v) << by),
                ("movk", [r, v, Arg::Shift(_, by)]) => self.set(*r, self.get(*r) & !(0xffff << by) | self.get(*v) << by),
                ("ldrsw", [r, Arg::Mem { base, offset: Offset::Reg { index, .. } }]) => {
                    let v = self.word(self.x[*base as usize] + self.x[*index as usize] * 4) as i32;
                    self.set(*r, v as i64 as u64);
                }
                ("orr", [r, _, Arg::Bits(v)]) => self.set(*r, *v),
                ("add", [r, a, b, ..]) => self.set(*r, self.get(*a).wrapping_add(self.get(*b))),
                ("br", [r]) => next = self.get(*r),
                ("ldr", [Arg::Gp(_, 31), Arg::Mem { offset, .. }]) => match offset {
                    Offset::Imm(v) => self.touched.push(*v as u64),
                    Offset::Reg { index, .. } => self.touched.push(self.x[*index as usize]),
                    _ => panic!(),
                },
                ("sub", [r, a, v, Arg::Shift(_, by)]) => self.set(*r, self.get(*a).wrapping_sub(self.get(*v) << by)),
                ("subs", [_, a, b, ..]) => self.flag_ge = self.get(*a) as i64 >= self.get(*b) as i64,
                _ => panic!("{d}"),
            }
            at = next;
        }
        panic!("the code does not end");
    }
}
fn run(code: &Code) -> Machine<'_> {
    let mut m = Machine { code, x: [0x5555_5555_5555; 32], q: [0; 32], flag_zero: true, flag_ge: true, seen: vec![], touched: vec![] };
    (m.x[0], m.x[1]) = (0, u64::MAX);
    m.run();
    m
}

fn lands(m: &Machine, mut at: u64) -> u64 {
    while let Some(Arg::Target(t)) = decode(m.word(at)).unwrap().args.last() {
        at = at.wrapping_add_signed(*t as i64);
    }
    at
}

#[test]
fn branches_and_literals_reach_across_islands() {
    for seed in 0..60 {
        let mut r = Rng(seed);
        let mut a = Asm::new();
        let blocks = 3 + r.below(40);
        let longest = [50, 3000, 12_000, 60_000][r.below(4) as usize];
        let mut order: Vec<u32> = (0..blocks).collect();
        for k in 1..blocks as usize {
            order.swap(k, r.below(k as u32 + 1) as usize);
        }
        let labels = a.labels(blocks as usize + 1);
        let label = |k: u32| Label(labels.0 + k);
        let mut constants: HashMap<u32, (Reg, u128)> = HashMap::new();
        a.b(label(0));
        for &k in &order {
            a.bind(label(k));
            a.brk(k);
            for _ in 0..r.below(4) {
                let far = label(r.below(blocks));
                match r.below(6) {
                    0 => a.b_if([Cond::Ne, Cond::Lt][r.below(2) as usize], far),
                    1 => a.cbnz(Width::X, Reg::X0, far),
                    2 => a.cbz(Width::W, Reg::X1, far),
                    3 => a.tbnz(Reg::X0, r.below(64), far),
                    _ => a.tbz(Reg::X1, r.below(64), far),
                }
            }
            let filler = r.below(longest);
            let at = r.below(filler + 1);
            for n in 0..filler {
                if n == at {
                    let v = (r.next() as u128) << 64 | r.next() as u128;
                    let (reg, size) = [(Reg::X5, 4), (Reg::X5, 8), (Reg::v(5), 4), (Reg::v(5), 8), (Reg::v(5), 16)][r.below(5) as usize];
                    a.load_literal(reg, &v.to_le_bytes()[..size]);
                    constants.insert(a.pos() - 4, (reg, v & u128::MAX >> (128 - 8 * size)));
                } else {
                    a.nop();
                }
            }
            let next = label(k + 1);
            match r.below(6) {
                0 => a.b(next),
                1 => a.b_if(Cond::Eq, next),
                2 => a.cbz(Width::X, Reg::X0, next),
                3 => a.cbnz(Width::W, Reg::X1, next),
                4 => a.tbz(Reg::X0, r.below(64), next),
                _ => a.tbnz(Reg::X1, r.below(64), next),
            }
            a.b(label(blocks));
        }
        a.bind(label(blocks));
        a.brk(END);
        let code = a.finish();
        let mut m = run(&code);
        assert_eq!(m.seen, (0..blocks).collect::<Vec<_>>(), "seed {seed}");
        for (at, (reg, v)) in constants {
            let w = m.word(at as u64);
            let d = decode(w).unwrap();
            let Arg::Target(t) = d.args[1] else { panic!("{d}") };
            m.load(&d, at as u64 + t as u64);
            let got = if reg.is_vec() { m.q[5] } else { m.x[5] as u128 };
            assert_eq!(got, v, "seed {seed}");
        }
    }
}

#[test]
fn jump_tables_reach_all_targets() {
    for (count, filler) in [(3, 1), (300, 5), (4096, 3), (4096, 200)] {
        for pick in [0, 1, count / 2, count - 1] {
            let mut a = Asm::new();
            let labels = a.labels(count as usize);
            let (table, pending, end) = (a.label(), a.label(), a.label());
            a.tbnz(Reg::X0, 3, pending);
            a.mov_imm(Reg::X9, pick as u64);
            a.adr(Reg::X16, table);
            a.load(LDRSW, Reg::X17, Mem::Index(Reg::X16, Reg::X9, Extend::Uxtx, true));
            a.alu(ADD, Width::X, Reg::X16, Reg::X16, Reg::X17);
            a.br(Reg::X16);
            a.room(count as usize + 4);
            a.bind(table);
            a.jump_table(count as usize, (0..count).map(|k| Label(labels.0 + k)));
            a.bind(pending);
            a.nop();
            for k in 0..count {
                a.bind(Label(labels.0 + k));
                a.brk(k);
                (0..filler).for_each(|_| a.nop());
                a.b(end);
            }
            a.bind(end);
            a.brk(END);
            assert_eq!(run(&a.finish()).seen, [pick]);
        }
    }
}

#[test]
fn addresses_reach_across_islands() {
    let far = 1 << 18;
    for (before, after) in [(0, 0), (far - 1, 0), (far, 0), (far + 1, 0), (far + 1023, far), (far + 1024, 3 * far), (17 * far, 230_000), (0, far)] {
        let mut a = Asm::new();
        let (start, skip, first, later) = (a.label(), a.label(), a.label(), a.label());
        a.b(start);
        a.bind(first);
        a.brk(1);
        a.b(skip);
        (0..before).for_each(|_| a.nop());
        a.bind(start);
        a.tbnz(Reg::X0, 3, later);
        a.adr(Reg::X9, later);
        a.adr(Reg::X10, first);
        a.br(Reg::X10);
        a.bind(skip);
        (0..after).for_each(|_| a.nop());
        a.br(Reg::X9);
        a.brk(2);
        a.bind(later);
        a.brk(3);
        a.brk(END);
        assert_eq!(run(&a.finish()).seen, [1, 3], "{before} {after}");
    }
}

#[test]
fn probes_touch_every_page() {
    for size in [4096, 4112, 8192, 16_384, 20_464, 20_480, 100_000, 65_536, 1 << 20, (1 << 24) + 48] {
        let mut a = Asm::new();
        a.probe_stack(size);
        a.brk(END);
        let mut touched = run(&a.finish()).touched;
        let pages: Vec<u64> = (1..=size as u64 / 4096).map(|k| size as u64 - k * 4096).collect();
        touched.sort_unstable_by(|a, b| b.cmp(a));
        assert_eq!(touched, pages, "{size}");
    }
}

#[test]
fn skipped_words_leave_no_trace() {
    let mut a = Asm::new();
    (0..3).for_each(|_| a.word(0));
    a.load_literal(Reg::v(0), &[7; 16]);
    a.load_literal(Reg::v(1), &[9; 16]);
    a.brk(END);
    let code = a.finish_from(12);
    let m = run(&code);
    assert_eq!((m.q[0], m.q[1]), (u128::from_le_bytes([7; 16]), u128::from_le_bytes([9; 16])));
}

#[test]
fn pools_larger_than_the_reach_of_a_load() {
    let mut a = Asm::new();
    let mut constants = vec![];
    for k in 0..70_000u64 {
        let v = (k as u128 * 0x9e37_79b9_7f4a_7c15) << 40 | k as u128;
        let size = [4, 8, 16][k as usize % 3];
        a.load_literal(Reg::v(5), &v.to_le_bytes()[..size]);
        constants.push((a.pos() - 4, v & u128::MAX >> (128 - 8 * size)));
    }
    a.brk(END);
    let code = a.finish();
    let mut m = run(&code);
    for (at, v) in constants {
        let d = decode(m.word(at as u64)).unwrap();
        let Arg::Target(t) = d.args[1] else { panic!("{d}") };
        m.load(&d, at as u64 + t as u64);
        assert_eq!(m.q[5], v);
    }
}

#[test]
fn dense_constants_and_rows_of_short_branches_in_long_code() {
    for (size, filler, tests) in [(4, 1, 0), (8, 1, 0), (16, 0, 0), (16, 1, 0), (16, 3, 0), (16, 40, 7), (8, 3, 2)] {
        let mut a = Asm::new();
        let (mut constants, mut later) = (vec![], vec![]);
        let words = if size == 16 && filler == 1 { 700_000 } else { 330_000 };
        let mut k = 0u64;
        while (a.pos() as usize) < 4 * words {
            k += 1;
            let v = (k as u128 * 0x9e37_79b9_7f4a_7c15) << 40 | k as u128;
            a.load_literal(Reg::v(5), &v.to_le_bytes()[..size]);
            constants.push((a.pos() - 4, v & u128::MAX >> (128 - 8 * size)));
            (0..filler).for_each(|_| a.nop());
            for _ in 0..if k.is_multiple_of(50) { tests } else { 0 } {
                let l = a.label();
                a.tbnz(Reg::X0, 3, l);
                later.push((a.pos() - 4, l));
            }
        }
        for (k, l) in later.iter().enumerate() {
            a.bind(l.1);
            a.brk(k as u32 % END);
        }
        a.brk(END);
        let code = a.finish();
        let mut m = run(&code);
        assert!(code.bytes.len() < 4 * words + 5 * constants.len() * size + 400_000);
        for (at, v) in constants {
            let d = decode(m.word(at as u64)).unwrap();
            let Arg::Target(t) = d.args[1] else { panic!("{d}") };
            m.load(&d, at as u64 + t as u64);
            assert_eq!(m.q[5], v);
        }
        for (k, (at, _)) in later.iter().enumerate() {
            assert_eq!(m.word(lands(&m, *at as u64)), BRK | (k as u32 % END) << 5);
        }
    }
    let mut a = Asm::new();
    let out: Vec<Label> = (0..3000).map(|_| a.label()).collect();
    out.iter().for_each(|l| a.tbnz(Reg::X0, 3, *l));
    (0..9000).for_each(|_| a.nop());
    a.b(out[0]);
    for (k, l) in out.iter().enumerate() {
        a.bind(*l);
        a.brk(k as u32);
    }
    a.brk(END);
    let code = a.finish();
    let m = run(&code);
    for k in 0..out.len() {
        assert_eq!(m.word(lands(&m, 4 * k as u64)), BRK | (k as u32) << 5);
    }
}

#[test]
fn a_trap_lies_where_it_says_behind_an_island_too() {
    for far in 0..6 {
        let mut a = Asm::new();
        let out = a.label();
        a.tbz(Reg::X0, 3, out);
        (0..far).for_each(|_| a.word(NOP));
        let traps = 9000;
        (0..traps).for_each(|k| a.trap(TrapCode::ALL[k % TrapCode::ALL.len()], Span { lo: k as u32, hi: k as u32 + 1 }));
        a.bind(out);
        a.brk(END);
        let code = a.finish();
        assert_eq!(code.traps.len(), traps);
        assert!(code.bytes.len() / 4 > traps + far + 2, "no island");
        for (k, (at, trap, span)) in code.traps.iter().enumerate() {
            let word = u32::from_le_bytes(code.bytes[*at as usize..][..4].try_into().unwrap());
            assert_eq!((word, *trap, span.lo), (BRK | (TRAP + *trap as u32) << 5, TrapCode::ALL[k % TrapCode::ALL.len()], k as u32));
        }
    }
}

#[test]
fn numbers_between_instructions_change_no_flags() {
    const LOOKS_LIKE_A_COMPARISON: u64 = 0x7100_001f_7100_001f;
    let mut a = Asm::new();
    let mut islands = 0;
    for k in 0..30_000u64 {
        let before = a.pos();
        a.load_literal(Reg::X0, &(LOOKS_LIKE_A_COMPARISON + k % 32 * 32 + (k << 42 & 0x1f_fc00_0000_0000)).to_le_bytes());
        islands += (a.pos() > before + 4) as u32;
        assert!(!a.has_changed_flags(before), "after {k} numbers");
    }
    assert!(islands > 2, "{islands} islands");
    let before = a.pos();
    a.word(LOOKS_LIKE_A_COMPARISON as u32);
    assert!(a.has_changed_flags(before));
}

#[test]
fn lines_and_traps_do_not_count_skipped_words() {
    let mut a = Asm::new();
    let place = |lo: u32| Span { lo, hi: lo + 1 };
    a.line(place(1));
    (0..3).for_each(|_| a.word(NOP));
    a.line(place(2));
    a.word(NOP);
    a.line(place(3));
    a.trap(TrapCode::Bounds, place(3));
    let code = a.finish_from(8);
    assert_eq!(&*code.lines, [(0, place(1)), (4, place(2)), (8, place(3))]);
    assert_eq!(&*code.traps, [(8, TrapCode::Bounds, place(3))]);
}
