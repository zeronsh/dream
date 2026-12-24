mod common;
use common::{Rng, objdump};
use dream_a64::decode::{Arg, decode};
use dream_a64::op::*;
use dream_a64::{Asm, Encode, Reg, imm};

struct Bench {
    a: Asm,
    r: Rng,
    want: Vec<String>,
}

const TIMES: usize = 40;
const WIDTHS: [Width; 2] = [Width::W, Width::X];
const ARRS: [Arr; 8] = [Arr::B8, Arr::B16, Arr::H4, Arr::H8, Arr::S2, Arr::S4, Arr::D1, Arr::D2];
const CONDS: [(Cond, &str); 15] = [
    (Cond::Eq, "eq"), (Cond::Ne, "ne"), (Cond::Hs, "hs"), (Cond::Lo, "lo"), (Cond::Mi, "mi"), (Cond::Pl, "pl"), (Cond::Vs, "vs"), (Cond::Vc, "vc"),
    (Cond::Hi, "hi"), (Cond::Ls, "ls"), (Cond::Ge, "ge"), (Cond::Lt, "lt"), (Cond::Gt, "gt"), (Cond::Le, "le"), (Cond::Al, "al"),
];
const EXTENDS: [(Extend, &str, char); 8] = [
    (Extend::Uxtb, "uxtb", 'w'), (Extend::Uxth, "uxth", 'w'), (Extend::Uxtw, "uxtw", 'w'), (Extend::Uxtx, "uxtx", 'x'),
    (Extend::Sxtb, "sxtb", 'w'), (Extend::Sxth, "sxth", 'w'), (Extend::Sxtw, "sxtw", 'w'), (Extend::Sxtx, "sxtx", 'x'),
];
const SHIFTS: [(Shift, &str); 4] = [(Shift::Lsl, "lsl"), (Shift::Lsr, "lsr"), (Shift::Asr, "asr"), (Shift::Ror, "ror")];

macro_rules! ops { ($($n:ident)*) => { [$((stem(stringify!($n)), $n)),*] }; }
fn stem(name: &str) -> String {
    name.split('_').next().unwrap().to_lowercase()
}
fn arr(a: Arr) -> &'static str {
    ["8b", "16b", "4h", "8h", "2s", "4s", "1d", "2d"][a as usize]
}
fn lane(log2: u32) -> &'static str {
    ["b", "h", "s", "d"][log2 as usize]
}
fn hex(v: i64) -> String {
    if v < 0 { format!("-{:#x}", -v) } else { format!("{v:#x}") }
}
fn g(w: Width, r: Reg) -> String {
    let c = if w == Width::X { 'x' } else { 'w' };
    if r.enc() == 31 { format!("{c}zr") } else { format!("{c}{}", r.enc()) }
}
fn sp(w: Width, r: Reg) -> String {
    match (w, r.enc()) {
        (Width::X, 31) => "sp".into(),
        (Width::W, 31) => "wsp".into(),
        _ => g(w, r),
    }
}
fn f(log2: u32, r: Reg) -> String {
    format!("{}{}", ["b", "h", "s", "d", "q"][log2 as usize], r.enc())
}
fn v(r: Reg, a: Arr) -> String {
    format!("v{}.{}", r.enc(), arr(a))
}

impl Bench {
    fn new(seed: u64) -> Bench {
        Bench { a: Asm::new(), r: Rng(seed), want: vec![] }
    }
    fn int(&mut self) -> Reg {
        Reg(self.r.below(32) as u8)
    }
    fn vec(&mut self) -> Reg {
        Reg::v(self.r.below(32) as u8)
    }
    fn ints(&mut self) -> [Reg; 4] {
        std::array::from_fn(|_| self.int())
    }
    fn vecs(&mut self) -> [Reg; 4] {
        std::array::from_fn(|_| self.vec())
    }
    fn is(&mut self, text: String) {
        self.want.push(text);
        assert_eq!(self.a.buf.len(), self.want.len(), "{}", self.want.last().unwrap());
    }
    fn done(self, name: &str) {
        for (k, (w, want)) in self.a.buf.iter().zip(&self.want).enumerate() {
            let got = decode(*w).map(|d| d.plain(k as u64 * 4)).unwrap_or_default();
            assert_eq!(got.trim_end(), want.trim_end(), "{w:08x}");
        }
        if let Some(lines) = objdump(name, &self.a.buf) {
            for (k, (w, line)) in self.a.buf.iter().zip(lines).enumerate() {
                assert_eq!(decode(*w).unwrap().text(k as u64 * 4), line, "{w:08x}");
            }
        }
    }
}

#[test]
fn integers() {
    let mut b = Bench::new(1);
    for _ in 0..TIMES {
        for w in WIDTHS {
            for (name, o) in ops!(ADD ADDS SUB SUBS AND BIC ORR ORN EOR EON ANDS BICS) {
                let [d, n, m, _] = b.ints();
                b.a.alu(o, w, d, n, m);
                b.is(format!("{name} {}, {}, {}", g(w, d), g(w, n), g(w, m)));
                let kinds = if o.0 & 0x1f00_0000 == 0x0b00_0000 { 3 } else { 4 };
                let ((s, sn), by) = (SHIFTS[b.r.below(kinds) as usize], 1 + b.r.below(w.bits() - 1));
                b.a.alu_shift(o, w, d, n, m, s, by);
                b.is(format!("{name} {}, {}, {}, {sn} #{by}", g(w, d), g(w, n), g(w, m)));
            }
            for (name, o) in ops!(ADC ADCS SBC SBCS UDIV SDIV LSLV LSRV ASRV RORV) {
                let [d, n, m, _] = b.ints();
                b.a.alu(o, w, d, n, m);
                b.is(format!("{name} {}, {}, {}", g(w, d), g(w, n), g(w, m)));
            }
            for (name, o) in [("madd", MUL), ("msub", MNEG)] {
                let [d, n, m, _] = b.ints();
                b.a.alu(o, w, d, n, m);
                b.is(format!("{name} {}, {}, {}, {}", g(w, d), g(w, n), g(w, m), g(w, Reg::ZR)));
            }
            for (name, o) in ops!(ADD ADDS SUB SUBS) {
                let [d, n, m, _] = b.ints();
                let ((e, en, c), by) = (EXTENDS[b.r.below(8) as usize], b.r.below(5));
                if (w == Width::X || c == 'w') && d.enc() != 31 && n.enc() != 31 {
                    b.a.alu_extend(o, w, d, n, m, e, by);
                    let amount = if by == 0 { String::new() } else { format!(" #{by}") };
                    b.is(format!("{name} {}, {}, {}, {en}{amount}", g(w, d), g(w, n), g(if c == 'x' { Width::X } else { Width::W }, m)));
                }
                let (v, high) = (b.r.below(4096), b.r.below(2));
                let to = if stem(&name).ends_with('s') { g(w, d) } else { sp(w, d) };
                b.a.alu_imm12(o, w, d, n, high << 12 | v);
                b.is(format!("{name} {to}, {}, #{v:#x}{}", sp(w, n), if high != 0 { ", lsl #12" } else { "" }));
            }
            for (name, o) in ops!(AND ORR EOR ANDS) {
                let [d, n, ..] = b.ints();
                let (field, value) = loop {
                    let k = b.r.below(1 << 13);
                    if let Some(v) = imm::logical_value(k, w.bits()) {
                        break (imm::logical(v, w.bits()).unwrap(), v);
                    }
                };
                b.a.logic_field(o, w, d, n, field);
                b.is(format!("{name} {}, {}, #{value:#x}", if o == ANDS { g(w, d) } else { sp(w, d) }, g(w, n)));
            }
            for (name, k) in [("movz", 0), ("movn", 1), ("movk", 2)] {
                let (d, v, at) = (b.int(), b.r.next() as u16, 16 * b.r.below(w.bits() / 16));
                [Asm::movz, Asm::movn, Asm::movk][k](&mut b.a, w, d, v, at);
                b.is(format!("{name} {}, #{v:#x}{}", g(w, d), if at != 0 { format!(", lsl #{at}") } else { String::new() }));
            }
            let [d, n, m, a] = b.ints();
            b.a.mov(w, d, n);
            b.is(format!("orr {}, {}, {}", g(w, d), g(w, Reg::ZR), g(w, n)));
            for (name, o) in ops!(MADD MSUB) {
                b.a.mul4(o, w, d, n, m, a);
                b.is(format!("{name} {}, {}, {}, {}", g(w, d), g(w, n), g(w, m), g(w, a)));
            }
            for (name, o) in ops!(RBIT REV16 CLZ CLS) {
                b.a.alu2(o, w, d, n);
                b.is(format!("{name} {}, {}", g(w, d), g(w, n)));
            }
            b.a.rev(w, d, n);
            b.is(format!("rev {}, {}", g(w, d), g(w, n)));
            let bits = w.bits();
            for (name, o) in ops!(SBFM BFM UBFM) {
                let (r, s) = (b.r.below(bits), b.r.below(bits));
                b.a.bits(o, w, d, n, r, s);
                b.is(format!("{name} {}, {}, #{r:#x}, #{s:#x}", g(w, d), g(w, n)));
                let at = b.r.below(bits);
                let len = 1 + b.r.below(bits - at);
                b.a.field(o, w, d, n, at, len);
                b.is(format!("{name} {}, {}, #{at:#x}, #{:#x}", g(w, d), g(w, n), at + len - 1));
                if o == BFM {
                    b.a.insert_bits(w, d, n, at, len);
                    b.is(format!("bfm {}, {}, #{:#x}, #{:#x}", g(w, d), g(w, n), (bits - at) % bits, len - 1));
                }
            }
            let by = b.r.below(bits);
            b.a.lsl(w, d, n, by);
            b.is(format!("ubfm {}, {}, #{:#x}, #{:#x}", g(w, d), g(w, n), (bits - by) % bits, bits - 1 - by));
            b.a.lsr(w, d, n, by);
            b.is(format!("ubfm {}, {}, #{by:#x}, #{:#x}", g(w, d), g(w, n), bits - 1));
            b.a.asr(w, d, n, by);
            b.is(format!("sbfm {}, {}, #{by:#x}, #{:#x}", g(w, d), g(w, n), bits - 1));
            b.a.extr(w, d, n, m, by);
            b.is(format!("extr {}, {}, {}, #{by:#x}", g(w, d), g(w, n), g(w, m)));
            let (c, cn) = CONDS[b.r.below(15) as usize];
            for (name, o) in ops!(CSEL CSINC CSINV CSNEG) {
                b.a.sel(o, w, d, n, m, c);
                b.is(format!("{name} {}, {}, {}, {cn}", g(w, d), g(w, n), g(w, m)));
            }
            let (flags, small) = (b.r.below(16), b.r.below(32));
            for (name, o) in ops!(CCMN CCMP) {
                b.a.ccmp(o, w, n, m, flags, c);
                b.is(format!("{name} {}, {}, #{flags:#x}, {cn}", g(w, n), g(w, m)));
                b.a.ccmp_imm(o, w, n, small, flags, c);
                b.is(format!("{name} {}, #{small:#x}, #{flags:#x}, {cn}", g(w, n)));
            }
        }
        let [d, n, m, a] = b.ints();
        let (x, w) = (Width::X, Width::W);
        for (name, o) in ops!(SMADDL SMSUBL UMADDL UMSUBL) {
            b.a.mul4(o, w, d, n, m, a);
            b.is(format!("{name} {}, {}, {}, {}", g(x, d), g(w, n), g(w, m), g(x, a)));
        }
        for (name, o) in ops!(SMULH UMULH) {
            b.a.wide3(o, d, n, m);
            b.is(format!("{name} {}, {}, {}", g(x, d), g(x, n), g(x, m)));
        }
        for (name, o) in [("smaddl", SMULL), ("umaddl", UMULL)] {
            b.a.wide3(o, d, n, m);
            b.is(format!("{name} {}, {}, {}, xzr", g(x, d), g(w, n), g(w, m)));
        }
        for (name, o) in ops!(CRC32B CRC32H CRC32W CRC32X CRC32CB CRC32CH CRC32CW CRC32CX) {
            b.a.wide3(o, d, n, m);
            let from = if name.ends_with('x') { x } else { w };
            b.is(format!("{name} {}, {}, {}", g(w, d), g(w, n), g(from, m)));
        }
        b.a.alu2(REV32, w, d, n);
        b.is(format!("rev32 {}, {}", g(x, d), g(x, n)));
        b.a.mov_sp(Reg::SP, n);
        b.is(format!("add sp, {}, #0x0", sp(x, n)));
        let (c, cn) = CONDS[(b.r.below(14) ^ 1) as usize];
        b.a.cset(d, CONDS[c as usize ^ 1].0);
        b.is(format!("csinc {}, wzr, wzr, {cn}", g(w, d)));
        b.a.br(n);
        b.is(format!("br {}", g(x, n)));
        b.a.blr(n);
        b.is(format!("blr {}", g(x, n)));
        let v = b.r.below(1 << 16) | 1;
        b.a.brk(v);
        b.is(format!("brk #{v:#x}"));
        b.a.svc(v);
        b.is(format!("svc #{v:#x}"));
        for (name, s) in [("NZCV", NZCV), ("FPCR", FPCR), ("FPSR", FPSR), ("TPIDR_EL0", TPIDR_EL0)] {
            b.a.mrs(d, s);
            b.is(format!("mrs {}, {name}", g(x, d)));
            b.a.msr(s, d);
            b.is(format!("msr {name}, {}", g(x, d)));
        }
    }
    b.a.ret();
    b.is("ret x30".into());
    b.a.nop();
    b.is("nop".into());
    b.a.yield_();
    b.is("yield".into());
    for (text, o) in [("dmb ishld", DMB_ISHLD), ("dmb ishst", DMB_ISHST), ("dmb ish", DMB_ISH), ("dsb ish", DSB_ISH), ("isb", ISB)] {
        b.a.barrier(o);
        b.is(text.into());
    }
    b.done("integers");
}

#[test]
fn memory() {
    let mut b = Bench::new(2);
    type Show = fn(Reg) -> String;
    let (x, w): (Show, Show) = (|r| g(Width::X, r), |r| g(Width::W, r));
    let accesses: [(&str, &str, Access, Show); 24] = [
        ("strb", "sturb", STRB, w), ("ldrb", "ldurb", LDRB, w), ("ldrsb", "ldursb", LDRSB_X, x), ("ldrsb", "ldursb", LDRSB_W, w),
        ("strh", "sturh", STRH, w), ("ldrh", "ldurh", LDRH, w), ("ldrsh", "ldursh", LDRSH_X, x), ("ldrsh", "ldursh", LDRSH_W, w),
        ("str", "stur", STR_W, w), ("ldr", "ldur", LDR_W, w), ("ldrsw", "ldursw", LDRSW, x), ("str", "stur", STR_X, x), ("ldr", "ldur", LDR_X, x),
        ("str", "stur", STR_B, |r| f(0, r)), ("ldr", "ldur", LDR_B, |r| f(0, r)), ("str", "stur", STR_H, |r| f(1, r)), ("ldr", "ldur", LDR_H, |r| f(1, r)),
        ("str", "stur", STR_S, |r| f(2, r)), ("ldr", "ldur", LDR_S, |r| f(2, r)), ("str", "stur", STR_D, |r| f(3, r)), ("ldr", "ldur", LDR_D, |r| f(3, r)),
        ("str", "stur", STR_Q, |r| f(4, r)), ("ldr", "ldur", LDR_Q, |r| f(4, r)), ("ldr", "ldur", LDR_X, x),
    ];
    let pairs: [(&str, Pair, Show); 11] = [
        ("stp", STP_W, w), ("stp", STP_X, x), ("stp", STP_S, |r| f(2, r)), ("stp", STP_D, |r| f(3, r)), ("stp", STP_Q, |r| f(4, r)),
        ("ldp", LDP_W, w), ("ldp", LDP_X, x), ("ldpsw", LDPSW, x), ("ldp", LDP_S, |r| f(2, r)), ("ldp", LDP_D, |r| f(3, r)), ("ldp", LDP_Q, |r| f(4, r)),
    ];
    let at = |base: Reg, off: i32| if off == 0 { format!("[{}]", sp(Width::X, base)) } else { format!("[{}, #{}]", sp(Width::X, base), hex(off as i64)) };
    for _ in 0..TIMES {
        for (name, near, a, show) in accesses {
            let [t, base, i, _] = b.ints();
            let own = sp(Width::X, base);
            let off = (b.r.below(4096) as i32) << a.log2();
            b.a.load(a, t, Mem::Off(base, off));
            b.is(format!("{name} {}, {}", show(t), at(base, off)));
            let off = b.r.below(512) as i32 - 256;
            assert!(a.reaches(off as i64));
            b.a.store(a, t, Mem::Off(base, off));
            b.is(format!("{} {}, {}", if a.scaled(off as i64) { name } else { near }, show(t), at(base, off)));
            b.a.load(a, t, Mem::Post(base, off));
            b.is(format!("{name} {}, [{own}], #{}", show(t), hex(off as i64)));
            b.a.load(a, t, Mem::Pre(base, off));
            b.is(format!("{name} {}, [{own}, #{}]!", show(t), hex(off as i64)));
            for scaled in [false, true] {
                let by = a.log2();
                b.a.load(a, t, Mem::Index(base, i, Extend::Uxtx, scaled));
                b.is(format!("{name} {}, [{own}, {}{}]", show(t), x(i), if scaled { format!(", lsl #{by}") } else { String::new() }));
                for (e, en) in [(Extend::Uxtw, "uxtw"), (Extend::Sxtw, "sxtw"), (Extend::Sxtx, "sxtx")] {
                    b.a.load(a, t, Mem::Index(base, i, e, scaled));
                    let index = if e == Extend::Sxtx { x(i) } else { w(i) };
                    b.is(format!("{name} {}, [{own}, {index}, {en}{}]", show(t), if scaled { format!(" #{by}") } else { String::new() }));
                }
            }
        }
        for (name, p, show) in pairs {
            let [t, u, base, _] = b.ints();
            let own = sp(Width::X, base);
            let off = (b.r.below(128) as i32 - 64) << p.log2();
            b.a.pair(p, t, u, Mem::Off(base, off));
            b.is(format!("{name} {}, {}, {}", show(t), show(u), at(base, off)));
            b.a.pair(p, t, u, Mem::Post(base, off));
            b.is(format!("{name} {}, {}, [{own}], #{}", show(t), show(u), hex(off as i64)));
            b.a.pair(p, t, u, Mem::Pre(base, off));
            b.is(format!("{name} {}, {}, [{own}, #{}]!", show(t), show(u), hex(off as i64)));
        }
        let [_, base, ..] = b.ints();
        b.a.prefetch(17, Mem::Off(base, 64));
        b.is(format!("prfm pstl1strm, {}", at(base, 64)));
    }
    b.done("memory");
}

#[test]
fn atomics() {
    let mut b = Bench::new(3);
    let size = |l: u32| ["b", "h", "", ""][l as usize];
    for _ in 0..TIMES {
        for log2 in 0..4 {
            let w = Width::of_bits(8 << log2);
            for (acquire, release) in [(false, false), (true, false), (false, true), (true, true)] {
                let order = format!("{}{}", if acquire { "a" } else { "" }, if release { "l" } else { "" });
                for (name, o) in ops!(LDADD LDCLR LDEOR LDSET LDSMAX LDSMIN LDUMAX LDUMIN SWP) {
                    let [s, t, at, _] = b.ints();
                    b.a.rmw(o, log2, acquire, release, s, t, at);
                    b.is(format!("{name}{order}{} {}, {}, [{}]", size(log2), g(w, s), g(w, t), sp(Width::X, at)));
                }
                let [s, t, at, _] = b.ints();
                b.a.cas(log2, acquire, release, s, t, at);
                b.is(format!("cas{order}{} {}, {}, [{}]", size(log2), g(w, s), g(w, t), sp(Width::X, at)));
                if log2 > 1 {
                    let (s, t) = (Reg(b.r.below(15) as u8 * 2), Reg(b.r.below(15) as u8 * 2));
                    b.a.casp(w, acquire, release, s, t, at);
                    b.is(format!("casp{order} {}, {}, {}, {}, [{}]", g(w, s), g(w, Reg(s.0 + 1)), g(w, t), g(w, Reg(t.0 + 1)), sp(Width::X, at)));
                }
            }
            for (name, o) in ops!(LDAR STLR LDAPR LDXR LDAXR) {
                let [t, at, ..] = b.ints();
                b.a.sync(o, log2, t, at);
                b.is(format!("{name}{} {}, [{}]", size(log2), g(w, t), sp(Width::X, at)));
            }
            for (name, o) in ops!(STXR STLXR) {
                let (s, t, at) = (Reg(b.r.below(8) as u8), Reg(8 + b.r.below(8) as u8), Reg(16 + b.r.below(8) as u8));
                b.a.store_exclusive(o, log2, s, t, at);
                b.is(format!("{name}{} {}, {}, [{}]", size(log2), g(Width::W, s), g(w, t), sp(Width::X, at)));
            }
        }
    }
    b.done("atomics");
}

#[test]
fn scalar_floats() {
    let mut b = Bench::new(4);
    for _ in 0..TIMES {
        for double in [false, true] {
            let k = 2 + double as u32;
            let [d, n, m, a] = b.vecs();
            for (name, o) in ops!(FMUL_S FDIV_S FADD_S FSUB_S FMAX_S FMIN_S FMAXNM_S FMINNM_S FNMUL_S) {
                b.a.fp3(o, double, d, n, m);
                b.is(format!("{name} {}, {}, {}", f(k, d), f(k, n), f(k, m)));
            }
            for (name, o) in ops!(FMOV_S FABS_S FNEG_S FSQRT_S FRINTN_S FRINTP_S FRINTM_S FRINTZ_S FRINTA_S FRINTX_S FRINTI_S) {
                b.a.fp2(o, double, d, n);
                b.is(format!("{name} {}, {}", f(k, d), f(k, n)));
            }
            let (other, o) = if double { (2, FCVT_TO_S) } else { (3, FCVT_TO_D) };
            b.a.fp2(o, double, d, n);
            b.is(format!("fcvt {}, {}", f(other, d), f(k, n)));
            b.a.fp2(FCVT_TO_H, double, d, n);
            b.is(format!("fcvt {}, {}", f(1, d), f(k, n)));
            b.a.fcvt_from_half(double, d, n);
            b.is(format!("fcvt {}, {}", f(k, d), f(1, n)));
            for (name, o) in ops!(FMADD FMSUB FNMADD FNMSUB) {
                b.a.fp4(o, double, d, n, m, a);
                b.is(format!("{name} {}, {}, {}, {}", f(k, d), f(k, n), f(k, m), f(k, a)));
            }
            b.a.fcmp(double, n, m);
            b.is(format!("fcmp {}, {}", f(k, n), f(k, m)));
            b.a.fcmp_zero(double, n);
            b.is(format!("fcmp {}, #0.0", f(k, n)));
            let ((c, cn), flags) = (CONDS[b.r.below(15) as usize], b.r.below(16));
            b.a.fccmp(double, n, m, flags, c);
            b.is(format!("fccmp {}, {}, #{flags:#x}, {cn}", f(k, n), f(k, m)));
            b.a.fcsel(double, d, n, m, c);
            b.is(format!("fcsel {}, {}, {}, {cn}", f(k, d), f(k, n), f(k, m)));
            let e = b.r.below(256);
            b.a.fmov_imm(double, d, e);
            b.is(format!("fmov {}, #{:.8}", f(k, d), imm::float_value(e)));
            for w in WIDTHS {
                let i = b.int();
                for (name, o) in ops!(FCVTNS_G FCVTNU_G FCVTAS_G FCVTAU_G FCVTPS_G FCVTPU_G FCVTMS_G FCVTMU_G FCVTZS_G FCVTZU_G) {
                    b.a.to_int(o, w, double, i, n);
                    b.is(format!("{name} {}, {}", g(w, i), f(k, n)));
                }
                for (name, o) in ops!(SCVTF_G UCVTF_G) {
                    b.a.from_int(o, w, double, d, i);
                    b.is(format!("{name} {}, {}", f(k, d), g(w, i)));
                }
            }
            let (w, i) = (WIDTHS[double as usize], b.int());
            b.a.fmov(w, d, i);
            b.is(format!("fmov {}, {}", f(k, d), g(w, i)));
            b.a.fmov(w, i, n);
            b.is(format!("fmov {}, {}", g(w, i), f(k, n)));
            b.a.fmov(w, d, n);
            b.is(format!("fmov {}, {}", f(k, d), f(k, n)));
        }
    }
    b.done("scalar-floats");
}

#[test]
fn vectors() {
    let mut b = Bench::new(5);
    let ints = ops!(SHADD SQADD SRHADD SHSUB SQSUB CMGT CMGE SSHL SQSHL_V SRSHL SQRSHL SMAX SMIN SABD SABA ADD_V CMTST MLA MUL_V SMAXP SMINP SQDMULH ADDP
        UHADD UQADD URHADD UHSUB UQSUB CMHI CMHS USHL UQSHL_V URSHL UQRSHL UMAX UMIN UABD UABA SUB_V CMEQ MLS PMUL UMAXP UMINP SQRDMULH);
    let floats = ops!(FMAXNM FMLA FADD FMULX FCMEQ FMAX FRECPS FMINNM FMLS FSUB FMIN FRSQRTS FMAXNMP FADDP FMUL FCMGE FACGE FMAXP FDIV FMINNMP FABD FCMGT FACGT FMINP);
    let float_pairs = ops!(FRINTN FRINTM FCVTNS FCVTMS FCVTAS SCVTF FABS FRINTP FRINTZ FCVTPS FCVTZS FRECPE FRINTA FRINTX FCVTNU FCVTMU FCVTAU UCVTF FNEG FRINTI FCVTPU FCVTZU FRSQRTE FSQRT);
    for _ in 0..TIMES {
        for &a in ARRS.iter().filter(|a| **a != Arr::D1) {
            let [d, n, m, _] = b.vecs();
            let size = a.size();
            for (name, o) in &ints {
                let fits = match name.as_str() {
                    "pmul" => size == 0,
                    "sqdmulh" | "sqrdmulh" => size == 1 || size == 2,
                    "shadd" | "srhadd" | "shsub" | "uhadd" | "urhadd" | "uhsub" | "smax" | "smin" | "umax" | "umin" | "sabd" | "saba" | "uabd" | "uaba" | "mla" | "mls" | "mul" | "smaxp" | "sminp" | "umaxp" | "uminp" => size < 3,
                    _ => true,
                };
                if fits {
                    b.a.v3(*o, a, d, n, m);
                    b.is(format!("{name} {}, {}, {}", v(d, a), v(n, a), v(m, a)));
                }
            }
            if size > 0 {
                for (name, o) in &floats {
                    b.a.v3(*o, a, d, n, m);
                    b.is(format!("{name} {}, {}, {}", v(d, a), v(n, a), v(m, a)));
                }
                for (name, o) in &float_pairs {
                    b.a.v2(*o, a, d, n);
                    b.is(format!("{name} {}, {}", v(d, a), v(n, a)));
                }
                for (name, o) in [("fcmgt", FCMGT0), ("fcmeq", FCMEQ0), ("fcmlt", FCMLT0), ("fcmge", FCMGE0), ("fcmle", FCMLE0)] {
                    b.a.v2(o, a, d, n);
                    b.is(format!("{name} {}, {}, #0.0", v(d, a), v(n, a)));
                }
                let e = b.r.below(256);
                if size > 1 {
                    b.a.v_fmov_imm(a, d, e);
                    b.is(format!("fmov {}, #{:.8}", v(d, a), imm::float_value(e)));
                }
            }
            for (name, o) in [("cmgt", CMGT0), ("cmeq", CMEQ0), ("cmlt", CMLT0), ("cmge", CMGE0), ("cmle", CMLE0)] {
                b.a.v2(o, a, d, n);
                b.is(format!("{name} {}, {}, #0", v(d, a), v(n, a)));
            }
            for (name, o) in ops!(ABS NEG SQABS SQNEG SUQADD USQADD) {
                b.a.v2(o, a, d, n);
                b.is(format!("{name} {}, {}", v(d, a), v(n, a)));
            }
            for (name, o, largest) in [("rev64", REV64, 2), ("rev16", REV16_V, 0), ("rev32", REV32_V, 1), ("cls", CLS_V, 2), ("clz", CLZ_V, 2), ("cnt", CNT, 0)] {
                if size <= largest {
                    b.a.v2(o, a, d, n);
                    b.is(format!("{name} {}, {}", v(d, a), v(n, a)));
                }
            }
            if size == 0 {
                for (name, o) in ops!(AND_V BIC_V ORR_V ORN_V EOR_V BSL BIT BIF) {
                    b.a.v3(o, a, d, n, m);
                    b.is(format!("{name} {}, {}, {}", v(d, a), v(n, a), v(m, a)));
                }
                for (name, o) in ops!(NOT RBIT_V) {
                    b.a.v2(o, a, d, n);
                    b.is(format!("{name} {}, {}", v(d, a), v(n, a)));
                }
                let full = a == Arr::B16;
                for (name, o) in ops!(SDOT UDOT) {
                    b.a.v3(o, a, d, n, m);
                    b.is(format!("{name} {}, {}, {}", v(d, Arr::new(2, full)), v(n, a), v(m, a)));
                }
                let first = b.r.below(if full { 16 } else { 8 });
                b.a.ext(full, d, n, m, first);
                b.is(format!("ext {}, {}, {}, #{first:#x}", v(d, a), v(n, a), v(m, a)));
                for tables in 1..=4 {
                    for (keep, name) in [(false, "tbl"), (true, "tbx")] {
                        b.a.tbl(full, keep, d, n, tables, m);
                        let list: Vec<String> = (0..tables).map(|k| format!("v{}.16b", (n.enc() + k) % 32)).collect();
                        b.is(format!("{name} {}, {{ {} }}, {}", v(d, a), list.join(", "), v(m, a)));
                    }
                }
            }
            b.a.ld3(a, d, n);
            let list: Vec<String> = (0..3).map(|k| v(Reg::v((d.enc() as u8 + k) % 32), a)).collect();
            b.is(format!("ld3 {{ {} }}, [{}]", list.join(", "), sp(Width::X, Reg(n.enc() as u8))));
            for (name, o) in ops!(UZP1 TRN1 ZIP1 UZP2 TRN2 ZIP2) {
                b.a.permute(o, a, d, n, m);
                b.is(format!("{name} {}, {}, {}", v(d, a), v(n, a), v(m, a)));
            }
            let bits = 8 << size;
            for (name, o) in ops!(SHL SQSHL SLI SQSHLU UQSHL) {
                let by = b.r.below(bits);
                b.a.v_shl(o, a, d, n, by);
                b.is(format!("{name} {}, {}, #{by:#x}", v(d, a), v(n, a)));
            }
            for (name, o) in ops!(SSHR SSRA SRSHR SRSRA USHR USRA URSHR URSRA SRI) {
                let by = 1 + b.r.below(bits);
                b.a.v_shr(o, a, d, n, by);
                b.is(format!("{name} {}, {}, #{by:#x}", v(d, a), v(n, a)));
            }
            if size < 3 {
                let two = if a as u32 & 1 != 0 { "2" } else { "" };
                let wide = a.wider();
                for (name, o) in ops!(SSHLL USHLL) {
                    let by = b.r.below(bits);
                    b.a.v_shl(o, a, d, n, by);
                    b.is(format!("{name}{two} {}, {}, #{by:#x}", v(d, wide), v(n, a)));
                }
                for (name, o) in ops!(SHRN RSHRN SQSHRN SQRSHRN SQSHRUN SQRSHRUN UQSHRN UQRSHRN) {
                    let by = 1 + b.r.below(bits);
                    b.a.v_shr(o, a, d, n, by);
                    b.is(format!("{name}{two} {}, {}, #{by:#x}", v(d, a), v(n, wide)));
                }
                for (name, o) in ops!(XTN SQXTN SQXTUN UQXTN) {
                    b.a.v2(o, a, d, n);
                    b.is(format!("{name}{two} {}, {}", v(d, a), v(n, wide)));
                }
                b.a.v2(SHLL, a, d, n);
                b.is(format!("shll{two} {}, {}, #{bits}", v(d, wide), v(n, a)));
                let half = Arr::new(size + 1, a as u32 & 1 != 0);
                for (name, o) in ops!(SADDLP SADALP UADDLP UADALP) {
                    b.a.v2(o, a, d, n);
                    b.is(format!("{name} {}, {}", v(d, half), v(n, a)));
                }
                for (name, o) in ops!(SADDL SSUBL SABAL SABDL SMLAL SMLSL SMULL_V UADDL USUBL UABAL UABDL UMLAL UMLSL UMULL_V) {
                    b.a.long3(o, a, d, n, m);
                    b.is(format!("{name}{two} {}, {}, {}", v(d, wide), v(n, a), v(m, a)));
                }
                for (name, o) in ops!(SADDW SSUBW UADDW USUBW) {
                    b.a.long3(o, a, d, n, m);
                    b.is(format!("{name}{two} {}, {}, {}", v(d, wide), v(n, wide), v(m, a)));
                }
                for (name, o) in ops!(ADDHN SUBHN RADDHN RSUBHN) {
                    b.a.long3(o, a, d, n, m);
                    b.is(format!("{name}{two} {}, {}, {}", v(d, a), v(n, wide), v(m, wide)));
                }
                if a != Arr::S2 {
                    for (name, o) in ops!(SMAXV SMINV ADDV UMAXV UMINV) {
                        b.a.across(o, a, d, n);
                        b.is(format!("{name} {}, {}", f(size, d), v(n, a)));
                    }
                    for (name, o) in ops!(SADDLV UADDLV) {
                        b.a.across(o, a, d, n);
                        b.is(format!("{name} {}, {}", f(size + 1, d), v(n, a)));
                    }
                }
            }
            if size == 1 || size == 2 {
                let (two, wide) = (if a as u32 & 1 != 0 { "2" } else { "" }, a.wider());
                b.a.v2(FCVTN, a, d, n);
                b.is(format!("fcvtn{two} {}, {}", v(d, a), v(n, wide)));
                b.a.v2(FCVTL, a, d, n);
                b.is(format!("fcvtl{two} {}, {}", v(d, wide), v(n, a)));
            }
            let (l, i) = (b.r.below(16 >> size), b.int());
            let w = if size == 3 { Width::X } else { Width::W };
            b.a.dup_lane(a, d, n, l);
            b.is(format!("dup {}, v{}.{}[{l}]", v(d, a), n.enc(), lane(size)));
            b.a.dup(a, d, i);
            b.is(format!("dup {}, {}", v(d, a), g(w, i)));
            b.a.dup(a, d, n);
            b.is(format!("dup {}, v{}.{}[0]", v(d, a), n.enc(), lane(size)));
        }
        b.scalars();
        b.lanes();
        b.immediates();
        b.lists();
    }
    b.done("vectors");
}

impl Bench {
    fn scalars(&mut self) {
        let [d, n, m, a] = self.vecs();
        for (name, o) in ops!(ADD_V SUB_V CMEQ CMGT CMGE CMHI CMHS CMTST SSHL USHL) {
            self.a.s3(o, 3, d, n, m);
            self.is(format!("{name} {}, {}, {}", f(3, d), f(3, n), f(3, m)));
        }
        for (name, o) in ops!(SQADD UQADD SQSUB UQSUB) {
            let k = self.r.below(4);
            self.a.s3(o, k, d, n, m);
            self.is(format!("{name} {}, {}, {}", f(k, d), f(k, n), f(k, m)));
        }
        for k in [2, 3] {
            for (name, o) in ops!(FCMEQ FCMGE FCMGT FACGE FACGT FABD FMULX) {
                self.a.s3(o, k, d, n, m);
                self.is(format!("{name} {}, {}, {}", f(k, d), f(k, n), f(k, m)));
            }
            for (name, o) in ops!(SCVTF UCVTF FCVTZS FCVTZU) {
                self.a.s2(o, k, d, n);
                self.is(format!("{name} {}, {}", f(k, d), f(k, n)));
            }
        }
        for (name, o) in ops!(ABS NEG) {
            self.a.s2(o, 3, d, n);
            self.is(format!("{name} {}, {}", f(3, d), f(3, n)));
        }
        self.a.vmov(d, n);
        self.is(format!("orr {}, {}, {}", v(d, Arr::B16), v(n, Arr::B16), v(n, Arr::B16)));
        for (name, o) in ops!(FMAXNMV FMAXV FMINNMV FMINV) {
            self.a.across_float(o, d, n);
            self.is(format!("{name} {}, {}", f(2, d), v(n, Arr::S4)));
        }
        for (name, o) in ops!(AESE AESD AESMC AESIMC) {
            self.a.crypto2(o, d, n);
            self.is(format!("{name} {}, {}", v(d, Arr::B16), v(n, Arr::B16)));
        }
        for (name, o) in ops!(EOR3 BCAX) {
            self.a.logic4(o, d, n, m, a);
            self.is(format!("{name} {}, {}, {}, {}", v(d, Arr::B16), v(n, Arr::B16), v(m, Arr::B16), v(a, Arr::B16)));
        }
        for (name, o) in ops!(SHA1SU1 SHA256SU0) {
            self.a.crypto2(o, d, n);
            self.is(format!("{name} {}, {}", v(d, Arr::S4), v(n, Arr::S4)));
        }
        self.a.crypto2(SHA512SU0, d, n);
        self.is(format!("sha512su0 {}, {}", v(d, Arr::D2), v(n, Arr::D2)));
        self.a.crypto3(SHA512SU1, d, n, m);
        self.is(format!("sha512su1 {}, {}, {}", v(d, Arr::D2), v(n, Arr::D2), v(m, Arr::D2)));
        for (name, o) in ops!(SHA512H SHA512H2) {
            self.a.crypto3(o, d, n, m);
            self.is(format!("{name} {}, {}, {}", f(4, d), f(4, n), v(m, Arr::D2)));
        }
        self.a.crypto2(SHA1H, d, n);
        self.is(format!("sha1h {}, {}", f(2, d), f(2, n)));
        for (name, o) in ops!(SHA1C SHA1P SHA1M) {
            self.a.crypto3(o, d, n, m);
            self.is(format!("{name} {}, {}, {}", f(4, d), f(2, n), v(m, Arr::S4)));
        }
        for (name, o) in ops!(SHA256H SHA256H2) {
            self.a.crypto3(o, d, n, m);
            self.is(format!("{name} {}, {}, {}", f(4, d), f(4, n), v(m, Arr::S4)));
        }
        for (name, o) in ops!(SHA1SU0 SHA256SU1) {
            self.a.crypto3(o, d, n, m);
            self.is(format!("{name} {}, {}, {}", v(d, Arr::S4), v(n, Arr::S4), v(m, Arr::S4)));
        }
        for (two, from) in [("", Arr::D1), ("2", Arr::D2)] {
            self.a.long3(PMULL, from, d, n, m);
            self.is(format!("pmull{two} v{}.1q, {}, {}", d.enc(), v(n, from), v(m, from)));
        }
    }
    fn lanes(&mut self) {
        for size in 0..4 {
            let ([d, n, m, _], i) = (self.vecs(), self.int());
            let (l, k, c) = (self.r.below(16 >> size), self.r.below(16 >> size), lane(size));
            let w = if size == 3 { Width::X } else { Width::W };
            self.a.umov(size, i, n, l);
            self.is(format!("umov {}, v{}.{c}[{l}]", g(w, i), n.enc()));
            for w in WIDTHS.into_iter().filter(|w| 8 << size < w.bits()) {
                self.a.smov(w, size, i, n, l);
                self.is(format!("smov {}, v{}.{c}[{l}]", g(w, i), n.enc()));
            }
            self.a.ins(size, d, l, i);
            self.is(format!("ins v{}.{c}[{l}], {}", d.enc(), g(w, i)));
            self.a.ins_lane(size, d, l, n, k);
            self.is(format!("ins v{}.{c}[{l}], v{}.{c}[{k}]", d.enc(), n.enc()));
            self.a.s_dup_lane(size, d, n, l);
            self.is(format!("dup {}, v{}.{c}[{l}]", f(size, d), n.enc()));
            for full in [false, true] {
                let (a, m) = (Arr::new(size, full), if size == 1 { Reg::v(m.enc() as u8 & 15) } else { m });
                let two = if full { "2" } else { "" };
                if size == 1 || size == 2 {
                    for (name, o) in ops!(MLA_LANE MLS_LANE MUL_LANE SQDMULH_LANE SQRDMULH_LANE) {
                        self.a.by_lane(o, a, d, n, m, l);
                        self.is(format!("{name} {}, {}, v{}.{c}[{l}]", v(d, a), v(n, a), m.enc()));
                    }
                    for (name, o) in ops!(SMLAL_LANE SMLSL_LANE SMULL_LANE UMLAL_LANE UMLSL_LANE UMULL_LANE) {
                        self.a.by_lane(o, a, d, n, m, l);
                        self.is(format!("{name}{two} {}, {}, v{}.{c}[{l}]", v(d, a.wider()), v(n, a), m.enc()));
                    }
                }
                if size >= 2 && full {
                    for (name, o) in ops!(FMLA_LANE FMLS_LANE FMUL_LANE FMULX_LANE) {
                        self.a.s_by_lane(o, size == 3, d, n, m, l);
                        self.is(format!("{name} {}, {}, v{}.{c}[{l}]", f(size, d), f(size, n), m.enc()));
                    }
                }
                if size == 2 || size == 3 && full {
                    for (name, o) in ops!(FMLA_LANE FMLS_LANE FMUL_LANE FMULX_LANE) {
                        self.a.by_lane(o, a, d, n, m, l);
                        self.is(format!("{name} {}, {}, v{}.{c}[{l}]", v(d, a), v(n, a), m.enc()));
                    }
                }
            }
        }
    }
    fn immediates(&mut self) {
        let (byte, k, mask) = (self.r.below(256) as u64, self.r.below(4), self.r.below(256));
        let word = |v: u64| (v & 0xffff_ffff) * 0x1_0000_0001;
        let half = |v: u64| (v & 0xffff) * 0x1_0001_0001_0001;
        let ones = byte << (8 + 8 * (k & 1)) | 0xffff >> (8 * (1 - (k & 1)));
        let mixed = (0..8).fold(0u64, |v, k| v | if mask >> k & 1 != 0 { 0xff << (8 * k) } else { 0 });
        for lane in [word(byte << (8 * k)), word(!(byte << (8 * k))), half(byte << (8 * (k & 1))), half(!(byte << (8 * (k & 1)))), word(ones), word(!ones), byte * 0x0101_0101_0101_0101, mixed] {
            let (d, full) = (self.vec(), self.r.below(2) != 0);
            self.a.movi(full, d, imm::modified(lane).unwrap());
            let got = decode(*self.a.buf.last().unwrap()).unwrap();
            self.is(got.plain(self.a.buf.len() as u64 * 4 - 4));
            let v = match got.args[1] {
                Arg::Hex(v) => v as u64,
                Arg::Mask(v) => v,
                _ => panic!(),
            };
            let v = match got.args.get(2) {
                Some(Arg::Shift(_, by)) => v << by,
                Some(Arg::Name("msl #8")) => v << 8 | 0xff,
                Some(Arg::Name("msl #16")) => v << 16 | 0xffff,
                _ => v,
            };
            let v = if got.name == "mvni" { !v } else { v };
            let bits = match got.args[0] {
                Arg::Vec(r, a) if r == d.enc() && a as u32 & 1 == full as u32 => 8 << a.size(),
                Arg::Fp(3, r) if r == d.enc() && !full => 64,
                _ => panic!(),
            };
            let v = (0..64 / bits).fold(0, |all, k| all | (v & u64::MAX >> (64 - bits)) << (bits * k));
            assert_eq!(v, lane, "{}", got.text(0));
        }
    }
    fn lists(&mut self) {
        for a in ARRS {
            let (t, base, post) = (self.vec(), self.int(), Reg(self.r.below(31) as u8));
            let own = sp(Width::X, base);
            let group = |n: u32, end: &str| (0..n).map(|k| format!("v{}.{end}", (t.enc() + k) % 32)).collect::<Vec<_>>().join(", ");
            let whole = [
                ("ld1", LD1_1, 1), ("ld1", LD1_2, 2), ("ld1", LD1_3, 3), ("ld1", LD1_4, 4), ("st1", ST1_1, 1), ("st1", ST1_2, 2), ("st1", ST1_3, 3), ("st1", ST1_4, 4),
                ("ld2", LD2, 2), ("ld3", LD3, 3), ("ld4", LD4, 4), ("st2", ST2, 2), ("st3", ST3, 3), ("st4", ST4, 4), ("ld1r", LD1R, 1), ("ld2r", LD2R, 2), ("ld3r", LD3R, 3), ("ld4r", LD4R, 4),
            ];
            for (name, o, n) in whole {
                if a == Arr::D1 && matches!(o, LD2 | LD3 | LD4 | ST2 | ST3 | ST4) {
                    continue;
                }
                self.a.multi(o, a, t, base, None);
                self.is(format!("{name} {{ {} }}, [{own}]", group(n, arr(a))));
                self.a.multi(o, a, t, base, Some(post));
                self.is(format!("{name} {{ {} }}, [{own}], x{}", group(n, arr(a)), post.enc()));
            }
            let (size, l) = (a.size(), self.r.below(16 >> a.size()));
            for (name, o) in ops!(ST1_LANE LD1_LANE) {
                self.a.one_lane(o, size, t, l, base, None);
                self.is(format!("{name} {{ {} }}[{l}], [{own}]", group(1, lane(size))));
                self.a.one_lane(o, size, t, l, base, Some(post));
                self.is(format!("{name} {{ {} }}[{l}], [{own}], x{}", group(1, lane(size)), post.enc()));
            }
        }
    }
}

#[test]
fn constants_are_built_right() {
    let mut r = Rng(6);
    for k in 0..200_000 {
        let v = match k % 5 {
            0 => r.next(),
            1 => r.next() >> r.below(64),
            2 => (r.next() as i64 >> r.below(64)) as u64,
            3 => (0..4).fold(0, |v, k| v | [0, 0xffff, r.next() & 0xffff][r.below(3) as usize] << (16 * k)),
            _ => loop {
                if let Some(v) = imm::logical_value(r.below(1 << 13), 32 << r.below(2)) {
                    break v;
                }
            },
        };
        let mut a = Asm::new();
        a.mov_imm(Reg::X9, v);
        let mut x = 0u64;
        for w in &a.buf {
            let (imm, at) = ((w >> 5 & 0xffff) as u64, (w >> 21 & 3) * 16);
            let wide = w >> 31 != 0;
            x = match w >> 23 & 0xff {
                0xa5 => imm << at,
                0x25 => !(imm << at),
                0xe5 => x & !(0xffff << at) | imm << at,
                0x64 => imm::logical_value(w >> 10 & 0x1fff, if wide { 64 } else { 32 }).unwrap(),
                _ => panic!("{w:08x} in the constant {v:#x}"),
            };
            if !wide {
                x &= 0xffff_ffff;
            }
        }
        assert_eq!(x, v);
        assert!(a.buf.len() <= 4);
    }
}
