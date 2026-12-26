#![cfg(target_os = "linux")]

#[path = "../../dream/tests/common/skipped.rs"]
mod told;

use dream_x64::*;
use std::process::Command;
use told::skipped;

struct Case {
    at: u32,
    want: String,
}
struct T {
    a: Asm,
    cases: Vec<Case>,
}
impl T {
    fn new() -> T {
        T { a: Asm::new(), cases: vec![] }
    }
    fn t(&mut self, want: impl Into<String>, f: impl FnOnce(&mut Asm)) {
        self.cases.push(Case { at: self.a.pos(), want: want.into() });
        f(&mut self.a);
    }
    fn check(self, name: &str) {
        let Some(got) = disassemble(name, &self.a.buf) else { return };
        let end = self.a.pos();
        let mut bad = 0;
        for (i, c) in self.cases.iter().enumerate() {
            let next = self.cases.get(i + 1).map_or(end, |n| n.at);
            let text: Vec<&str> = got.iter().filter(|g| g.0 >= c.at && g.0 < next).map(|g| g.1.as_str()).collect();
            if text != [c.want.as_str()] {
                bad += 1;
                if bad <= 40 {
                    eprintln!("want `{}`\n got {text:?} {:02x?}", c.want, &self.a.buf[c.at as usize..next as usize]);
                }
            }
        }
        assert_eq!(bad, 0, "{bad} of {} encodings are wrong", self.cases.len());
        check_decoder(&self.a.buf, &got);
    }
}

fn with_segments(text: &str) -> String {
    let is_of_strings = text.split(' ').any(|w| ["movs", "stos", "lods", "scas", "cmps", "ins", "outs"].contains(&w));
    if is_of_strings { text.replace("PTR [rdi]", "PTR es:[rdi]").replace("PTR [rsi]", "PTR ds:[rsi]") } else { text.to_owned() }
}

fn disassemble(name: &str, bytes: &[u8]) -> Option<Vec<(u32, String)>> {
    let path = std::env::temp_dir().join(format!("dream-x64-{name}-{}", std::process::id()));
    std::fs::write(&path, bytes).unwrap();
    let out = Command::new("objdump").args(["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", "--no-show-raw-insn"]).arg(&path).output();
    std::fs::remove_file(&path).unwrap();
    let Ok(out) = out else {
        skipped("the reading of instructions", "this system has no objdump");
        return None;
    };
    let text = String::from_utf8(out.stdout).unwrap();
    let mut v = vec![];
    for l in text.lines() {
        let Some((addr, ins)) = l.split_once(":\t") else { continue };
        let Ok(addr) = u32::from_str_radix(addr.trim(), 16) else { continue };
        let ins = ins.split('#').next().unwrap();
        v.push((addr, with_segments(&ins.split_whitespace().collect::<Vec<_>>().join(" "))));
    }
    Some(v)
}

fn check_decoder(bytes: &[u8], want: &[(u32, String)]) {
    let mut bad = 0;
    for (i, (at, text)) in want.iter().enumerate().filter(|(_, w)| !w.1.contains("gather")) {
        let next = want.get(i + 1).map_or(bytes.len() as u32, |n| n.0);
        let got = decode::decode(bytes, *at);
        if got.as_ref().map(|d| (d.end(), d.to_string())) != Ok((next, text.replace("data16 ", ""))) {
            bad += 1;
            if bad <= 40 {
                eprintln!("want `{text}` until {next:#x}\n got {:?}", got.map(|d| (d.end(), d.to_string())));
            }
        }
    }
    assert_eq!(bad, 0, "{bad} of {} instructions are decoded wrong", want.len());
}

const SZ: [Sz; 4] = [Sz::B, Sz::W, Sz::D, Sz::Q];
const WDQ: [Sz; 3] = [Sz::W, Sz::D, Sz::Q];
const DQ: [Sz; 2] = [Sz::D, Sz::Q];
const LS: [L; 2] = [L::X, L::Y];

fn r(sz: Sz, r: Reg) -> String {
    let n = r.enc() as usize;
    if n >= 8 {
        return format!("r{n}{}", ["b", "w", "d", ""][sz as usize]);
    }
    let base = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"][n];
    match sz {
        Sz::B => ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"][n].into(),
        Sz::W => base.into(),
        Sz::D => format!("e{base}"),
        Sz::Q => format!("r{base}"),
    }
}
fn v(l: L, x: Reg) -> String {
    format!("{}{}", ["xmm", "ymm", "zmm"][l as usize], x.enc())
}
fn size(bytes: u32) -> &'static str {
    match bytes {
        0 => "",
        1 => "BYTE PTR ",
        2 => "WORD PTR ",
        4 => "DWORD PTR ",
        8 => "QWORD PTR ",
        16 => "XMMWORD PTR ",
        32 => "YMMWORD PTR ",
        _ => "ZMMWORD PTR ",
    }
}
fn hex(i: i64, sz: Sz) -> String {
    match sz {
        Sz::B => format!("{:#x}", i as u8),
        Sz::W => format!("{:#x}", i as u16),
        Sz::D => format!("{:#x}", i as u32),
        Sz::Q => format!("{i:#x}"),
    }
}
fn disp(d: i32) -> String {
    if d < 0 { format!("-{:#x}", d.unsigned_abs()) } else { format!("+{d:#x}") }
}
fn mems() -> Vec<(Mem, String)> {
    let mut o = vec![];
    for b in 0..16 {
        let b = Reg(b);
        let bn = r(Sz::Q, b);
        for d in [0, 1, -128, 127, 128, -129, 0x12345678] {
            let ds = if d == 0 && b.0 & 7 != 5 { String::new() } else { disp(d) };
            o.push((Mem::base(b, d), format!("[{bn}{ds}]")));
        }
        for i in (0..16).filter(|i| *i != 4) {
            let s = 1 << (i & 3);
            for d in [0, 64, 0x1000] {
                let ds = if d == 0 && b.0 & 7 != 5 { String::new() } else { disp(d) };
                o.push((Mem::base_index(b, Reg(i), s, d), format!("[{bn}+{}*{s}{ds}]", r(Sz::Q, Reg(i)))));
            }
        }
    }
    for i in (0..16).filter(|i| *i != 4) {
        o.push((Mem::index(Reg(i), 8, 0x40), format!("[{}*8+0x40]", r(Sz::Q, Reg(i)))));
    }
    o.push((Mem::abs(0x1234), "ds:0x1234".into()));
    o.push((Mem::rodata(0), "[rip+0x0]".into()));
    o.push((Mem::sym(dream_ir::Sym::Func(dream_ir::FuncId(1)), 0), "[rip+0x0]".into()));
    o
}
fn some_mems() -> Vec<(Mem, String)> {
    let all = mems();
    all.iter().step_by(37).chain(&all[all.len() - 4..]).cloned().collect()
}
fn regs() -> impl Iterator<Item = Reg> {
    (0..16).map(Reg)
}
fn pairs() -> impl Iterator<Item = (Reg, Reg)> {
    (0..16).flat_map(|a| (0..16).map(move |b| (Reg(a), Reg(b))))
}
fn vecs() -> impl Iterator<Item = (Reg, Reg, Reg)> {
    [(0, 1, 2), (7, 8, 9), (15, 0, 7), (8, 15, 8), (3, 3, 12), (12, 4, 3)].into_iter().map(|(a, b, c)| (Reg::v(a), Reg::v(b), Reg::v(c)))
}

#[test]
fn addressing_modes() {
    let mut t = T::new();
    for (m, s) in mems() {
        for d in [Reg::RAX, Reg::R9] {
            t.t(format!("mov {},QWORD PTR {s}", r(Sz::Q, d)), |a| a.mov(Sz::Q, d, m));
            t.t(format!("mov {},{s}", r(Sz::B, Reg::RSI)).replace(',', ",BYTE PTR "), |a| a.mov(Sz::B, Reg::RSI, m));
        }
        t.t(format!("vaddps ymm9,ymm1,YMMWORD PTR {s}"), |a| a.v3(vop::VADDPS, L::Y, Reg::v(9), Reg::v(1), m));
        t.t(format!("vpaddd xmm2,xmm11,XMMWORD PTR {s}"), |a| a.v3(vop::VPADDD, L::X, Reg::v(2), Reg::v(11), m));
    }
    t.check("addr");
}

#[test]
fn integer_alu() {
    let mut t = T::new();
    let alus = [Alu::Add, Alu::Or, Alu::Adc, Alu::Sbb, Alu::And, Alu::Sub, Alu::Xor, Alu::Cmp];
    let ms = some_mems();
    for o in alus {
        let n = format!("{o:?}").to_lowercase();
        for sz in SZ {
            for (a, b) in pairs() {
                t.t(format!("{n} {},{}", r(sz, a), r(sz, b)), |x| x.alu(o, sz, a, b));
                t.t(format!("{n} {},{}", r(sz, a), r(sz, b)), |x| x.alu_mr(o, sz, a, b));
            }
            for a in regs() {
                for i in [0, 1, -1, 127, -128, 128, 0x7fff, 0x12345678, i32::MIN] {
                    if (sz == Sz::B && i != i as i8 as i32) || (sz == Sz::W && i != i as i16 as i32) {
                        continue;
                    }
                    let h = hex(i as i64, sz);
                    t.t(format!("{n} {},{h}", r(sz, a)), |x| x.alu_imm(o, sz, a, i));
                }
            }
            for (m, s) in &ms {
                let p = size(sz.bytes());
                t.t(format!("{n} {},{p}{s}", r(sz, Reg::R13)), |x| x.alu(o, sz, Reg::R13, *m));
                t.t(format!("{n} {p}{s},{}", r(sz, Reg::RDI)), |x| x.alu_mr(o, sz, *m, Reg::RDI));
                t.t(format!("{n} {p}{s},0x7"), |x| x.alu_imm(o, sz, *m, 7));
                if sz != Sz::B {
                    t.t(format!("{n} {p}{s},0x1234"), |x| x.alu_imm(o, sz, *m, 0x1234));
                }
            }
        }
    }
    for sz in SZ {
        let p = size(sz.bytes());
        for (a, b) in pairs() {
            t.t(format!("test {},{}", r(sz, a), r(sz, b)), |x| x.test(sz, a, b));
            t.t(format!("mov {},{}", r(sz, a), r(sz, b)), |x| x.mov(sz, a, b));
            if sz != Sz::B {
                t.t(format!("imul {},{}", r(sz, a), r(sz, b)), |x| x.imul(sz, a, b));
                t.t(format!("imul {},{},0x5", r(sz, a), r(sz, b)), |x| x.imul_imm(sz, a, b, 5));
                t.t(format!("imul {},{},0x1234", r(sz, a), r(sz, b)), |x| x.imul_imm(sz, a, b, 0x1234));
                t.t(format!("popcnt {},{}", r(sz, a), r(sz, b)), |x| x.popcnt(sz, a, b));
                t.t(format!("lzcnt {},{}", r(sz, a), r(sz, b)), |x| x.lzcnt(sz, a, b));
                t.t(format!("tzcnt {},{}", r(sz, a), r(sz, b)), |x| x.tzcnt(sz, a, b));
                for (o, n) in [(Bt::Test, "bt"), (Bt::Set, "bts"), (Bt::Reset, "btr"), (Bt::Flip, "btc")] {
                    t.t(format!("{n} {},{}", r(sz, a), r(sz, b)), |x| x.bt(o, sz, a, b));
                }
                t.t(format!("shld {},{},0x9", r(sz, a), r(sz, b)), |x| x.shld_imm(sz, a, b, 9));
                t.t(format!("shrd {},{},0x9", r(sz, a), r(sz, b)), |x| x.shrd_imm(sz, a, b, 9));
                t.t(format!("shld {},{},cl", r(sz, a), r(sz, b)), |x| x.shld_cl(sz, a, b));
                t.t(format!("shrd {},{},cl", r(sz, a), r(sz, b)), |x| x.shrd_cl(sz, a, b));
            }
        }
        for a in regs() {
            t.t(format!("test {},0x5", r(sz, a)), |x| x.test_imm(sz, a, 5));
            for (o, n) in [(Un1::Not, "not"), (Un1::Neg, "neg"), (Un1::Mul, "mul"), (Un1::Imul, "imul"), (Un1::Div, "div"), (Un1::Idiv, "idiv")] {
                t.t(format!("{n} {}", r(sz, a)), |x| x.unary(o, sz, a));
            }
            t.t(format!("inc {}", r(sz, a)), |x| x.inc(sz, a));
            t.t(format!("dec {}", r(sz, a)), |x| x.dec(sz, a));
            for o in [Shift::Rol, Shift::Ror, Shift::Rcl, Shift::Rcr, Shift::Shl, Shift::Shr, Shift::Sar] {
                let n = format!("{o:?}").to_lowercase();
                t.t(format!("{n} {},1", r(sz, a)), |x| x.shift_imm(o, sz, a, 1));
                t.t(format!("{n} {},0x5", r(sz, a)), |x| x.shift_imm(o, sz, a, 5));
                t.t(format!("{n} {},cl", r(sz, a)), |x| x.shift_cl(o, sz, a));
            }
        }
        for (m, s) in &ms {
            t.t(format!("test {p}{s},{}", r(sz, Reg::RBP)), |x| x.test(sz, *m, Reg::RBP));
            t.t(format!("test {p}{s},0x9"), |x| x.test_imm(sz, *m, 9));
            t.t(format!("mov {p}{s},{}", r(sz, Reg::RSI)), |x| x.mov_store(sz, *m, Reg::RSI));
            t.t(format!("mov {p}{s},0x9"), |x| x.mov_store_imm(sz, *m, 9));
            t.t(format!("neg {p}{s}"), |x| x.unary(Un1::Neg, sz, *m));
            t.t(format!("inc {p}{s}"), |x| x.inc(sz, *m));
            t.t(format!("shl {p}{s},0x3"), |x| x.shift_imm(Shift::Shl, sz, *m, 3));
            t.t(format!("xchg {p}{s},{}", r(sz, Reg::R10)), |x| x.xchg(sz, *m, Reg::R10));
            t.t(format!("lock cmpxchg {p}{s},{}", r(sz, Reg::RDI)), |x| {
                x.lock();
                x.cmpxchg(sz, *m, Reg::RDI)
            });
            t.t(format!("lock xadd {p}{s},{}", r(sz, Reg::RSI)), |x| {
                x.lock();
                x.xadd(sz, *m, Reg::RSI)
            });
            t.t(format!("lock add {p}{s},{}", r(sz, Reg::RSI)), |x| {
                x.lock();
                x.alu_mr(Alu::Add, sz, *m, Reg::RSI)
            });
            if sz != Sz::B {
                t.t(format!("imul {},{p}{s}", r(sz, Reg::RDX)), |x| x.imul(sz, Reg::RDX, *m));
                t.t(format!("imul {},{p}{s},0x5", r(sz, Reg::RDX)), |x| x.imul_imm(sz, Reg::RDX, *m, 5));
                t.t(format!("bt {p}{s},0x5"), |x| x.bt_imm(Bt::Test, sz, *m, 5));
                t.t(format!("movbe {},{p}{s}", r(sz, Reg::RDX)), |x| x.movbe(sz, Reg::RDX, *m));
                t.t(format!("movbe {p}{s},{}", r(sz, Reg::RDX)), |x| x.movbe_store(sz, *m, Reg::RDX));
            }
        }
    }
    t.check("alu");
}

#[test]
fn integer_moves() {
    let mut t = T::new();
    let ms = some_mems();
    for a in regs() {
        for i in [0i64, 5, 0x7fff_ffff, 0xffff_ffff] {
            t.t(format!("mov {},{i:#x}", r(Sz::D, a)), |x| x.mov_imm(a, i));
        }
        for i in [-1i64, i32::MIN as i64] {
            t.t(format!("mov {},{i:#x}", r(Sz::Q, a)), |x| x.mov_imm(a, i));
        }
        for i in [0x1_0000_0000i64, i64::MIN, 0x1234_5678_9abc_def0] {
            t.t(format!("movabs {},{i:#x}", r(Sz::Q, a)), |x| x.mov_imm(a, i));
        }
        t.t(format!("mov {},0x0", r(Sz::D, a)), |x| x.mov_addr(a, obj::RelocTarget::Rodata(0), 0));
        t.t(format!("bswap {}", r(Sz::D, a)), |x| x.bswap(Sz::D, a));
        t.t(format!("bswap {}", r(Sz::Q, a)), |x| x.bswap(Sz::Q, a));
        t.t(format!("push {}", r(Sz::Q, a)), |x| x.push(a));
        t.t(format!("pop {}", r(Sz::Q, a)), |x| x.pop(a));
        t.t(format!("call {}", r(Sz::Q, a)), |x| x.call_rm(a));
        t.t(format!("jmp {}", r(Sz::Q, a)), |x| x.jmp_rm(a));
        t.t(format!("mov {},QWORD PTR fs:0x8", r(Sz::Q, a)), |x| x.mov_fs(a, 8));
        t.t(format!("wrfsbase {}", r(Sz::Q, a)), |x| x.wrfsbase(a));
    }
    let ccs = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"];
    for (a, b) in pairs() {
        for from in [Sz::B, Sz::W] {
            t.t(format!("movzx {},{}", r(Sz::D, a), r(from, b)), |x| x.movzx(from, a, b));
            for to in DQ {
                t.t(format!("movsx {},{}", r(to, a), r(from, b)), |x| x.movsx(from, to, a, b));
            }
        }
        if a.0 < 8 && b.0 < 4 {
            t.t(format!("movzx {},{}", r(Sz::D, a), ["ah", "ch", "dh", "bh"][b.0 as usize]), |x| x.movzx_second_byte(a, b));
        }
        t.t(format!("movsxd {},{}", r(Sz::Q, a), r(Sz::D, b)), |x| x.movsx(Sz::D, Sz::Q, a, b));
        t.t(format!("mov {},{}", r(Sz::D, a), r(Sz::D, b)), |x| x.movzx(Sz::D, a, b));
        for sz in DQ {
            let (ra, rb) = (r(sz, a), r(sz, b));
            let cc = Cond::ALL[(a.0 ^ b.0) as usize];
            t.t(format!("cmov{} {ra},{rb}", ccs[cc as usize]), |x| x.cmov(cc, sz, a, b));
            t.t(format!("adcx {ra},{rb}"), |x| x.adcx(sz, a, b));
            t.t(format!("adox {ra},{rb}"), |x| x.adox(sz, a, b));
            for (o, n) in [(vop::SHLX, "shlx"), (vop::SHRX, "shrx"), (vop::SARX, "sarx"), (vop::BZHI, "bzhi"), (vop::BEXTR, "bextr")] {
                t.t(format!("{n} {ra},{rb},{}", r(sz, Reg::R11)), |x| x.bmi_shift(o, sz, a, b, Reg::R11));
            }
            for (o, n) in [(vop::ANDN, "andn"), (vop::PDEP, "pdep"), (vop::PEXT, "pext"), (vop::MULX, "mulx")] {
                t.t(format!("{n} {ra},{},{rb}", r(sz, Reg::RBX)), |x| x.bmi3(o, sz, a, Reg::RBX, b));
            }
            t.t(format!("rorx {ra},{rb},0x7"), |x| x.rorx(sz, a, b, 7));
            for (o, n) in [(Bls::R, "blsr"), (Bls::Msk, "blsmsk"), (Bls::I, "blsi")] {
                t.t(format!("{n} {ra},{rb}"), |x| x.bls(o, sz, a, b));
            }
        }
        for sz in SZ {
            t.t(format!("crc32 {},{}", r(if sz == Sz::Q { Sz::Q } else { Sz::D }, a), r(sz, b)), |x| x.crc32(sz, a, b));
        }
    }
    for cc in Cond::ALL {
        for a in regs() {
            t.t(format!("set{} {}", ccs[cc as usize], r(Sz::B, a)), |x| x.setcc(cc, a));
        }
        t.t(format!("set{} BYTE PTR [rsp+0x8]", ccs[cc as usize]), |x| x.setcc(cc, Mem::base(Reg::RSP, 8)));
        assert_eq!(cc.negate().negate(), cc);
        assert_eq!(cc as u8 ^ 1, cc.negate() as u8);
    }
    for (m, s) in &ms {
        t.t(format!("movzx ecx,BYTE PTR {s}"), |x| x.movzx(Sz::B, Reg::RCX, *m));
        t.t(format!("movzx ecx,WORD PTR {s}"), |x| x.movzx(Sz::W, Reg::RCX, *m));
        t.t(format!("movsx r9,BYTE PTR {s}"), |x| x.movsx(Sz::B, Sz::Q, Reg::R9, *m));
        t.t(format!("movsxd r9,DWORD PTR {s}"), |x| x.movsx(Sz::D, Sz::Q, Reg::R9, *m));
        t.t(format!("lea r9,{s}"), |x| x.lea(Sz::Q, Reg::R9, *m));
        t.t(format!("lea esi,{s}"), |x| x.lea(Sz::D, Reg::RSI, *m));
        t.t(format!("cmovg r9,QWORD PTR {s}"), |x| x.cmov(Cond::G, Sz::Q, Reg::R9, *m));
        t.t(format!("call QWORD PTR {s}"), |x| x.call_rm(*m));
        t.t(format!("jmp QWORD PTR {s}"), |x| x.jmp_rm(*m));
        t.t(format!("push QWORD PTR {s}"), |x| x.push_rm(*m));
        t.t(format!("pop QWORD PTR {s}"), |x| x.pop_rm(*m));
        t.t(format!("movnti QWORD PTR {s},rax"), |x| x.movnti(Sz::Q, *m, Reg::RAX));
        t.t(format!("lock cmpxchg16b OWORD PTR {s}"), |x| {
            x.lock();
            x.cmpxchg16b(*m)
        });
        for (k, n) in [(Prefetch::Nta, "prefetchnta"), (Prefetch::T0, "prefetcht0"), (Prefetch::T1, "prefetcht1"), (Prefetch::T2, "prefetcht2")] {
            t.t(format!("{n} BYTE PTR {s}"), |x| x.prefetch(k, *m));
        }
        t.t(format!("prefetchw BYTE PTR {s}"), |x| x.prefetchw(*m));
        t.t(format!("shlx rax,QWORD PTR {s},rcx"), |x| x.bmi_shift(vop::SHLX, Sz::Q, Reg::RAX, *m, Reg::RCX));
        t.t(format!("andn r8d,ecx,DWORD PTR {s}"), |x| x.bmi3(vop::ANDN, Sz::D, Reg::R8, Reg::RCX, *m));
        t.t(format!("rorx rax,QWORD PTR {s},0x3"), |x| x.rorx(Sz::Q, Reg::RAX, *m, 3));
    }
    for sz in WDQ {
        t.t(["", "cwd", "cdq", "cqo"][sz as usize], |x| x.sign_extend_acc(sz));
    }
    t.t("push 0x5", |x| x.push_imm(5));
    t.t("push 0x500", |x| x.push_imm(0x500));
    t.t("ret", |x| x.ret());
    t.t("ud2", |x| x.ud2());
    t.t("int3", |x| x.int3());
    t.t("stc", |x| x.stc());
    t.t("clc", |x| x.clc());
    t.t("cmc", |x| x.cmc());
    t.t("syscall", |x| x.syscall());
    t.t("mfence", |x| x.mfence());
    t.t("lfence", |x| x.lfence());
    t.t("sfence", |x| x.sfence());
    t.t("pause", |x| x.pause());
    t.t("rdtsc", |x| x.rdtsc());
    t.t("rdtscp", |x| x.rdtscp());
    t.t("cpuid", |x| x.cpuid());
    for (sz, n, p) in [(Sz::B, "b", "al"), (Sz::D, "d", "eax"), (Sz::Q, "q", "rax")] {
        let _ = n;
        t.t(format!("rep movs {}es:[rdi],{}ds:[rsi]", size(sz.bytes()), size(sz.bytes())), |x| x.rep_movs(sz));
        t.t(format!("rep stos {}es:[rdi],{p}", size(sz.bytes())), |x| x.rep_stos(sz));
    }
    for (n, s) in [(1, "nop"), (2, "xchg ax,ax"), (3, "nop DWORD PTR [rax]"), (5, "nop DWORD PTR [rax+rax*1+0x0]"), (9, "nop WORD PTR [rax+rax*1+0x0]"), (11, "data16 data16 nop WORD PTR [rax+rax*1+0x0]")] {
        t.t(s, |x| x.nops(n));
    }
    t.check("moves");
}

macro_rules! ops {
    ($($n:ident)*) => { [$((stringify!($n).trim_end_matches("_ST").trim_end_matches("_GPR").to_lowercase(), vop::$n)),*] };
}

#[test]
fn vector_three_operand() {
    let mut t = T::new();
    let ms = some_mems();
    for (n, o) in ops!(VADDPS VADDPD VMULPS VMULPD VSUBPS VSUBPD VMINPS VMINPD VDIVPS VDIVPD VMAXPS VMAXPD VANDPS VANDPD VANDNPS VANDNPD VORPS VORPD
        VXORPS VXORPD VHADDPS VHADDPD VADDSUBPS VADDSUBPD VPADDB VPADDW VPADDD VPADDQ VPSUBB VPSUBW VPSUBD VPSUBQ VPADDSB VPADDSW VPADDUSB VPADDUSW
        VPSUBSB VPSUBSW VPSUBUSB VPSUBUSW VPHADDW VPHADDD VPMULLW VPMULLD VPMULHW VPMULHUW VPMULUDQ VPMULDQ VPMADDWD VPMADDUBSW VPMULHRSW VPAVGB
        VPAVGW VPSADBW VPMINUB VPMINSW VPMAXUB VPMAXSW VPMINSB VPMINSD VPMINUW VPMINUD VPMAXSB VPMAXSD VPMAXUW VPMAXUD VPSIGNB VPSIGNW VPSIGND
        VPAND VPANDN VPOR VPXOR VPCMPEQB VPCMPEQW VPCMPEQD VPCMPEQQ VPCMPGTB VPCMPGTW VPCMPGTD VPCMPGTQ VPSLLVD VPSLLVQ VPSRLVD VPSRLVQ VPSRAVD
        VAESENC VAESENCLAST VAESDEC VAESDECLAST VPSHUFB VUNPCKLPS VUNPCKLPD VUNPCKHPS VUNPCKHPD VPUNPCKLBW VPUNPCKLWD VPUNPCKLDQ VPUNPCKLQDQ VPUNPCKHBW VPUNPCKHWD VPUNPCKHDQ VPUNPCKHQDQ
        VPACKSSWB VPACKSSDW VPACKUSWB VPACKUSDW
        VFMADD132PS VFMADD132PD VFMADD213PS VFMADD213PD VFMADD231PS VFMADD231PD VFMSUB132PS VFMSUB132PD VFMSUB213PS VFMSUB213PD VFMSUB231PS VFMSUB231PD
        VFNMADD132PS VFNMADD132PD VFNMADD213PS VFNMADD213PD VFNMADD231PS VFNMADD231PD VFNMSUB132PS VFNMSUB132PD VFNMSUB213PS VFNMSUB213PD
        VFNMSUB231PS VFNMSUB231PD VFMADDSUB213PS VFMADDSUB213PD VFMSUBADD213PS VFMSUBADD213PD)
    {
        for l in LS {
            for (a, b, c) in vecs() {
                t.t(format!("{n} {},{},{}", v(l, a), v(l, b), v(l, c)), |x| x.v3(o, l, a, b, c));
            }
            let p = size(16 << l as u32);
            for (m, s) in &ms {
                t.t(format!("{n} {},{},{p}{s}", v(l, Reg::v(3)), v(l, Reg::v(14))), |x| x.v3(o, l, Reg::v(3), Reg::v(14), *m));
            }
        }
    }
    for (a, b, c) in vecs() {
        for l in LS {
            for (n, k) in [("vpclmullqlqdq", 0x00), ("vpclmulhqhqdq", 0x11)] {
                t.t(format!("{n} {},{},{}", v(l, a), v(l, b), v(l, c)), |x| x.v3i(vop::VPCLMULQDQ, l, a, b, c, k));
            }
        }
        let (to, from) = (v(L::X, a), v(L::X, b));
        t.t(format!("sha256rnds2 {to},{from},xmm0"), |x| x.sha256rnds2(a, b));
        t.t(format!("sha256msg1 {to},{from}"), |x| x.sha256msg1(a, b));
        t.t(format!("sha256msg2 {to},{from}"), |x| x.sha256msg2(a, b));
    }
    for (n, o) in ops!(VPERMILPSV VPERMILPDV) {
        let n = n.trim_end_matches('v');
        for l in LS {
            t.t(format!("{n} {},{},{}", v(l, Reg::v(1)), v(l, Reg::v(2)), v(l, Reg::v(9))), |x| x.v3(o, l, Reg::v(1), Reg::v(2), Reg::v(9)));
        }
    }
    for (n, o) in ops!(VPERMD VPERMPS) {
        t.t(format!("{n} ymm1,ymm2,ymm9"), |x| x.v3(o, L::Y, Reg::v(1), Reg::v(2), Reg::v(9)));
    }
    for (n, o) in ops!(VMOVHLPS VMOVLHPS) {
        t.t(format!("{n} xmm1,xmm2,xmm9"), |x| x.v3(o, L::X, Reg::v(1), Reg::v(2), Reg::v(9)));
    }
    for (n, o) in ops!(VMOVHPD VMOVLPD) {
        t.t(format!("{n} xmm1,xmm2,QWORD PTR [rax]"), |x| x.v3(o, L::X, Reg::v(1), Reg::v(2), Mem::base(Reg::RAX, 0)));
        let st = if o == vop::VMOVHPD { vop::VMOVHPD_ST } else { vop::VMOVLPD_ST };
        t.t(format!("{n} QWORD PTR [rax],xmm12"), |x| x.v_st(st, L::X, Mem::base(Reg::RAX, 0), Reg::v(12)));
    }
    for (n, o) in ops!(VPSLLW VPSLLD VPSLLQ VPSRLW VPSRLD VPSRLQ VPSRAW VPSRAD) {
        for l in LS {
            for (a, b, c) in vecs() {
                t.t(format!("{n} {},{},{}", v(l, a), v(l, b), v(L::X, c)), |x| x.v3(o, l, a, b, c));
            }
        }
    }
    for (n, o) in ops!(VPANDQ VPANDNQ VPORQ VPXORQ VPMULLQ VPSRAVQ VPMINSQ VPMAXSQ VPMINUQ VPMAXUQ VPSLLVW VPSRLVW VPSRAVW VPROLVD VPROLVQ VPRORVD VPRORVQ) {
        for l in LS {
            for (a, b, c) in vecs() {
                t.t(format!("{n} {},{},{}", v(l, a), v(l, b), v(l, c)), |x| x.v3(o, l, a, b, c));
            }
        }
    }
    for l in LS {
        for (a, b, c) in vecs() {
            t.t(format!("vpternlogd {},{},{},0x96", v(l, a), v(l, b), v(l, c)), |x| x.v3i(vop::VPTERNLOGD, l, a, b, c, 0x96));
            for (n, o) in ops!(VPABSQ VPOPCNTB VPOPCNTW VPOPCNTD VPOPCNTQ) {
                t.t(format!("{n} {},{}", v(l, a), v(l, b)), |x| x.v2(o, l, a, b));
            }
        }
    }
    let shifts = [
        ("vprold", VShift::RotateD),
        ("vprolq", VShift::RotateQ),
        ("vpsraq", VShift::Qra),
        ("vpsrlw", VShift::Wrl),
        ("vpsraw", VShift::Wra),
        ("vpsllw", VShift::Wll),
        ("vpsrld", VShift::Drl),
        ("vpsrad", VShift::Dra),
        ("vpslld", VShift::Dll),
        ("vpsrlq", VShift::Qrl),
        ("vpsllq", VShift::Qll),
        ("vpsrldq", VShift::BytesRight),
        ("vpslldq", VShift::BytesLeft),
    ];
    for (n, o) in shifts {
        for l in LS {
            for (a, b, _) in vecs() {
                t.t(format!("{n} {},{},0x5", v(l, a), v(l, b)), |x| x.v_shift(o, l, a, b, 5));
            }
        }
    }
    t.check("vec3");
}

#[test]
fn vector_scalar() {
    let mut t = T::new();
    let ms = some_mems();
    let mut three = |ops: &[(String, Vop)], bytes: u32| {
        for (n, o) in ops {
            for (a, b, c) in vecs() {
                t.t(format!("{n} {},{},{}", v(L::X, a), v(L::X, b), v(L::X, c)), |x| x.v3(*o, L::X, a, b, c));
            }
            for (m, s) in &ms {
                t.t(format!("{n} xmm3,xmm14,{}{s}", size(bytes)), |x| x.v3(*o, L::X, Reg::v(3), Reg::v(14), *m));
            }
        }
    };
    three(
        &ops!(VADDSS VMULSS VSUBSS VMINSS VDIVSS VMAXSS VSQRTSS VCVTSS2SD VFMADD132SS VFMADD213SS VFMADD231SS VFMSUB132SS VFMSUB213SS VFMSUB231SS
            VFNMADD132SS VFNMADD213SS VFNMADD231SS VFNMSUB132SS VFNMSUB213SS VFNMSUB231SS),
        4,
    );
    three(
        &ops!(VADDSD VMULSD VSUBSD VMINSD VDIVSD VMAXSD VSQRTSD VCVTSD2SS VFMADD132SD VFMADD213SD VFMADD231SD VFMSUB132SD VFMSUB213SD VFMSUB231SD
            VFNMADD132SD VFNMADD213SD VFNMADD231SD VFNMSUB132SD VFNMSUB213SD VFNMSUB231SD),
        8,
    );
    for (n, o) in ops!(VMOVSS VMOVSD) {
        let (st, p) = if n == "vmovss" { (vop::VMOVSS_ST, "DWORD PTR ") } else { (vop::VMOVSD_ST, "QWORD PTR ") };
        t.t(format!("{n} xmm1,xmm2,xmm9"), |x| x.v3(o, L::X, Reg::v(1), Reg::v(2), Reg::v(9)));
        for (m, s) in &ms {
            t.t(format!("{n} xmm9,{p}{s}"), |x| x.v2(o, L::X, Reg::v(9), *m));
            t.t(format!("{n} {p}{s},xmm9"), |x| x.v_st(st, L::X, *m, Reg::v(9)));
        }
    }
    for (n, o, p) in [("vucomiss", vop::VUCOMISS, 4), ("vucomisd", vop::VUCOMISD, 8), ("vcomiss", vop::VCOMISS, 4), ("vcomisd", vop::VCOMISD, 8)] {
        t.t(format!("{n} xmm3,xmm12"), |x| x.v2(o, L::X, Reg::v(3), Reg::v(12)));
        t.t(format!("{n} xmm3,{}[rax]", size(p)), |x| x.v2(o, L::X, Reg::v(3), Mem::base(Reg::RAX, 0)));
    }
    let preds = ["eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord"];
    for (i, c) in preds.iter().enumerate() {
        for (s, o) in [("ss", vop::VCMPSS), ("sd", vop::VCMPSD)] {
            t.t(format!("vcmp{c}{s} xmm3,xmm4,xmm12"), |x| x.v3i(o, L::X, Reg::v(3), Reg::v(4), Reg::v(12), i as u8));
        }
        for (s, o) in [("ps", vop::VCMPPS), ("pd", vop::VCMPPD)] {
            t.t(format!("vcmp{c}{s} ymm3,ymm4,ymm12"), |x| x.v3i(o, L::Y, Reg::v(3), Reg::v(4), Reg::v(12), i as u8));
        }
    }
    for g in regs() {
        let x9 = Reg::v(9);
        for sz in DQ {
            let q = sz == Sz::Q;
            let gn = r(sz, g);
            for (n, o) in ops!(VCVTSI2SS VCVTSI2SD) {
                t.t(format!("{n} xmm9,xmm9,{gn}"), |x| x.v3(o.wide_if(q), L::X, x9, x9, g));
            }
            for (n, o) in ops!(VCVTTSS2SI VCVTTSD2SI VCVTSS2SI VCVTSD2SI) {
                t.t(format!("{n} {gn},xmm9"), |x| x.v2(o.wide_if(q), L::X, g, x9));
            }
        }
        t.t(format!("vmovd xmm9,{}", r(Sz::D, g)), |x| x.v2(vop::VMOVD, L::X, x9, g));
        t.t(format!("vmovd {},xmm9", r(Sz::D, g)), |x| x.v_st(vop::VMOVD_ST, L::X, g, x9));
        t.t(format!("vmovq xmm9,{}", r(Sz::Q, g)), |x| x.v2(vop::VMOVQ_GPR, L::X, x9, g));
        t.t(format!("vmovq {},xmm9", r(Sz::Q, g)), |x| x.v_st(vop::VMOVQ_GPR_ST, L::X, g, x9));
        t.t(format!("vpinsrb xmm9,xmm1,{},0x3", r(Sz::D, g)), |x| x.v3i(vop::VPINSRB, L::X, x9, Reg::v(1), g, 3));
        t.t(format!("vpinsrw xmm9,xmm1,{},0x3", r(Sz::D, g)), |x| x.v3i(vop::VPINSRW, L::X, x9, Reg::v(1), g, 3));
        t.t(format!("vpinsrd xmm9,xmm1,{},0x3", r(Sz::D, g)), |x| x.v3i(vop::VPINSRD, L::X, x9, Reg::v(1), g, 3));
        t.t(format!("vpinsrq xmm9,xmm1,{},0x1", r(Sz::Q, g)), |x| x.v3i(vop::VPINSRQ, L::X, x9, Reg::v(1), g, 1));
        t.t(format!("vpextrb {},xmm9,0x3", r(Sz::D, g)), |x| x.v_st_imm(vop::VPEXTRB_ST, L::X, g, x9, 3));
        t.t(format!("vpextrw {},xmm9,0x3", r(Sz::D, g)), |x| x.v_st_imm(vop::VPEXTRW_ST, L::X, g, x9, 3));
        t.t(format!("vpextrd {},xmm9,0x3", r(Sz::D, g)), |x| x.v_st_imm(vop::VPEXTRD_ST, L::X, g, x9, 3));
        t.t(format!("vpextrq {},xmm9,0x1", r(Sz::Q, g)), |x| x.v_st_imm(vop::VPEXTRQ_ST, L::X, g, x9, 1));
        t.t(format!("vextractps {},xmm9,0x1", r(Sz::D, g)), |x| x.v_st_imm(vop::VEXTRACTPS_ST, L::X, g, x9, 1));
        for (n, o) in ops!(VPMOVMSKB VMOVMSKPS VMOVMSKPD) {
            for l in LS {
                t.t(format!("{n} {},{}", r(Sz::D, g), v(l, x9)), |x| x.v2(o, l, g, x9));
            }
        }
    }
    let m = Mem::base(Reg::R12, 0);
    for (n, o, p) in [("vpinsrb", vop::VPINSRB, "BYTE"), ("vpinsrw", vop::VPINSRW, "WORD"), ("vpinsrd", vop::VPINSRD, "DWORD"), ("vpinsrq", vop::VPINSRQ, "QWORD")] {
        t.t(format!("{n} xmm9,xmm1,{p} PTR [r12],0x1"), |x| x.v3i(o, L::X, Reg::v(9), Reg::v(1), m, 1));
    }
    for (n, o, p) in [("vpextrb", vop::VPEXTRB_ST, "BYTE"), ("vpextrw", vop::VPEXTRW_ST, "WORD"), ("vpextrd", vop::VPEXTRD_ST, "DWORD"), ("vpextrq", vop::VPEXTRQ_ST, "QWORD")] {
        t.t(format!("{n} {p} PTR [r12],xmm9,0x1"), |x| x.v_st_imm(o, L::X, m, Reg::v(9), 1));
    }
    t.t("vmovd xmm1,DWORD PTR [r12]", |x| x.v2(vop::VMOVD, L::X, Reg::v(1), m));
    t.t("vmovq xmm1,QWORD PTR [r12]", |x| x.v2(vop::VMOVQ, L::X, Reg::v(1), m));
    t.t("vmovq xmm1,xmm12", |x| x.v2(vop::VMOVQ, L::X, Reg::v(1), Reg::v(12)));
    t.t("vmovq QWORD PTR [r12],xmm1", |x| x.v_st(vop::VMOVQ_ST, L::X, m, Reg::v(1)));
    t.t("vroundss xmm1,xmm2,xmm12,0x9", |x| x.v3i(vop::VROUNDSS, L::X, Reg::v(1), Reg::v(2), Reg::v(12), 9));
    t.t("vroundsd xmm1,xmm2,xmm12,0xa", |x| x.v3i(vop::VROUNDSD, L::X, Reg::v(1), Reg::v(2), Reg::v(12), 10));
    t.t("vinsertps xmm1,xmm2,xmm12,0x10", |x| x.v3i(vop::VINSERTPS, L::X, Reg::v(1), Reg::v(2), Reg::v(12), 16));
    t.t("vphminposuw xmm1,xmm12", |x| x.v2(vop::VPHMINPOSUW, L::X, Reg::v(1), Reg::v(12)));
    t.check("scalar");
}

#[test]
fn vector_two_operand() {
    let mut t = T::new();
    let ms = some_mems();
    for l in LS {
        let p = size(16 << l as u32);
        let half = size(8 << l as u32);
        let hl = L::X;
        let (a, b) = (Reg::v(3), Reg::v(12));
        for (n, o) in ops!(VMOVUPS VMOVUPD VMOVAPS VMOVAPD VMOVDQU VMOVDQA VSQRTPS VSQRTPD VRSQRTPS VRCPPS VPABSB VPABSW VPABSD VPTEST VTESTPS VTESTPD
            VCVTDQ2PS VCVTTPS2DQ VCVTPS2DQ VMOVSHDUP VMOVSLDUP)
        {
            t.t(format!("{n} {},{}", v(l, a), v(l, b)), |x| x.v2(o, l, a, b));
            t.t(format!("{n} {},{}", v(l, b), v(l, a)), |x| x.v2(o, l, b, a));
            for (m, s) in &ms {
                t.t(format!("{n} {},{p}{s}", v(l, b)), |x| x.v2(o, l, b, *m));
            }
        }
        for (n, o) in ops!(VMOVUPS_ST VMOVUPD_ST VMOVAPS_ST VMOVAPD_ST VMOVDQU_ST VMOVDQA_ST VMOVNTPS_ST VMOVNTDQ_ST) {
            for (m, s) in &ms {
                t.t(format!("{n} {p}{s},{}", v(l, b)), |x| x.v_st(o, l, *m, b));
            }
        }
        for (d, s) in [(1, 2), (1, 12), (12, 1), (12, 13)] {
            t.t(format!("vmovaps {},{}", v(l, Reg::v(d)), v(l, Reg::v(s))), |x| x.vmov(l, Reg::v(d), Reg::v(s)));
        }
        t.t(format!("vmovddup {},{}", v(l, a), v(l, b)), |x| x.v2(vop::VMOVDDUP, l, a, b));
        for (n, o) in ops!(VCVTPS2PD VCVTDQ2PD VCVTPH2PS VPMOVSXBW VPMOVSXWD VPMOVSXDQ VPMOVZXBW VPMOVZXWD VPMOVZXDQ) {
            t.t(format!("{n} {},{}", v(l, a), v(hl, b)), |x| x.v2(o, l, a, b));
            t.t(format!("{n} {},{half}[rax]", v(l, a)), |x| x.v2(o, l, a, Mem::base(Reg::RAX, 0)));
        }
        for (n, o) in ops!(VPMOVSXBD VPMOVSXBQ VPMOVSXWQ VPMOVZXBD VPMOVZXBQ VPMOVZXWQ VPBROADCASTB VPBROADCASTW VPBROADCASTD VPBROADCASTQ VBROADCASTSS) {
            t.t(format!("{n} {},{}", v(l, a), v(hl, b)), |x| x.v2(o, l, a, b));
        }
        for (n, o) in ops!(VCVTPD2PS VCVTTPD2DQ VCVTPD2DQ) {
            t.t(format!("{n} {},{}", v(hl, a), v(l, b)), |x| x.v2(o, l, a, b));
        }
        for (n, o) in ops!(VPSHUFD VPSHUFHW VPSHUFLW VPERMILPS VPERMILPD VROUNDPS VROUNDPD) {
            t.t(format!("{n} {},{},0x9", v(l, a), v(l, b)), |x| x.v2i(o, l, a, b, 9));
            t.t(format!("{n} {},{p}[rip+0x0],0x9", v(l, a)), |x| x.v2i(o, l, a, Mem::rodata(0), 9));
        }
        for (n, o) in ops!(VSHUFPS VSHUFPD VPALIGNR VGF2P8AFFINEQB VBLENDPS VBLENDPD VPBLENDW VPBLENDD) {
            t.t(format!("{n} {},{},{},0x9", v(l, a), v(l, a), v(l, b)), |x| x.v3i(o, l, a, a, b, 9));
            t.t(format!("{n} {},{},{p}[rip+0x0],0x9", v(l, a), v(l, a)), |x| x.v3i(o, l, a, a, Mem::rodata(0), 9));
        }
        for (n, o) in ops!(VBLENDVPS VBLENDVPD VPBLENDVB) {
            for m in [Reg::v(5), Reg::v(15)] {
                t.t(format!("{n} {},{},{},{}", v(l, a), v(l, a), v(l, b), v(l, m)), |x| x.v4(o, l, a, a, b, m));
            }
        }
        for (n, o) in ops!(VPMASKMOVD VPMASKMOVQ VMASKMOVPS VMASKMOVPD) {
            t.t(format!("{n} {},{},{p}[r9]", v(l, a), v(l, b)), |x| x.v3(o, l, a, b, Mem::base(Reg::R9, 0)));
        }
        for (n, o) in ops!(VPMASKMOVD_ST VPMASKMOVQ_ST VMASKMOVPS_ST VMASKMOVPD_ST) {
            t.t(format!("{n} {p}[r9],{},{}", v(l, a), v(l, b)), |x| x.v_mask_st(o, l, Mem::base(Reg::R9, 0), a, b));
        }
    }
    let (a, b) = (Reg::v(3), Reg::v(12));
    t.t("vcvtps2ph xmm12,ymm3,0x0", |x| x.v_st_imm(vop::VCVTPS2PH_ST, L::Y, b, a, 0));
    t.t("vbroadcastsd ymm3,xmm12", |x| x.v2(vop::VBROADCASTSD, L::Y, a, b));
    t.t("vbroadcastf128 ymm3,XMMWORD PTR [rax]", |x| x.v2(vop::VBROADCASTF128, L::Y, a, Mem::base(Reg::RAX, 0)));
    t.t("vbroadcasti128 ymm3,XMMWORD PTR [rax]", |x| x.v2(vop::VBROADCASTI128, L::Y, a, Mem::base(Reg::RAX, 0)));
    t.t("vpbroadcastb ymm3,BYTE PTR [rax]", |x| x.v2(vop::VPBROADCASTB, L::Y, a, Mem::base(Reg::RAX, 0)));
    t.t("vpermq ymm3,ymm12,0x1b", |x| x.v2i(vop::VPERMQ, L::Y, a, b, 0x1b));
    t.t("vpermpd ymm3,ymm12,0x1b", |x| x.v2i(vop::VPERMPD, L::Y, a, b, 0x1b));
    t.t("vperm2f128 ymm3,ymm3,ymm12,0x1", |x| x.v3i(vop::VPERM2F128, L::Y, a, a, b, 1));
    t.t("vperm2i128 ymm3,ymm3,ymm12,0x1", |x| x.v3i(vop::VPERM2I128, L::Y, a, a, b, 1));
    t.t("vinsertf128 ymm3,ymm3,xmm12,0x1", |x| x.v3i(vop::VINSERTF128, L::Y, a, a, b, 1));
    t.t("vinserti128 ymm3,ymm3,xmm12,0x1", |x| x.v3i(vop::VINSERTI128, L::Y, a, a, b, 1));
    t.t("vextractf128 xmm3,ymm12,0x1", |x| x.v_st_imm(vop::VEXTRACTF128_ST, L::Y, a, b, 1));
    t.t("vextracti128 xmm3,ymm12,0x1", |x| x.v_st_imm(vop::VEXTRACTI128_ST, L::Y, a, b, 1));
    let g = |x: u8, s| Mem::base_index(Reg::RSI, Reg::v(x), s, 8);
    t.t("vpgatherdd ymm3,DWORD PTR [rsi+ymm4*4+0x8],ymm12", |x| x.v_gather(vop::VPGATHERDD, L::Y, a, g(4, 4), b));
    t.t("vpgatherdq ymm3,QWORD PTR [rsi+xmm14*8+0x8],ymm12", |x| x.v_gather(vop::VPGATHERDQ, L::Y, a, g(14, 8), b));
    t.t("vpgatherqd xmm3,DWORD PTR [rsi+ymm4*4+0x8],xmm12", |x| x.v_gather(vop::VPGATHERQD, L::Y, a, g(4, 4), b));
    t.t("vpgatherqq ymm3,QWORD PTR [rsi+ymm4*8+0x8],ymm12", |x| x.v_gather(vop::VPGATHERQQ, L::Y, a, g(4, 8), b));
    t.t("vgatherdps xmm3,DWORD PTR [rsi+xmm4*4+0x8],xmm12", |x| x.v_gather(vop::VGATHERDPS, L::X, a, g(4, 4), b));
    t.t("vgatherdpd ymm3,QWORD PTR [rsi+xmm4*8+0x8],ymm12", |x| x.v_gather(vop::VGATHERDPD, L::Y, a, g(4, 8), b));
    t.t("vgatherqps xmm3,DWORD PTR [rsi+xmm4*4+0x8],xmm12", |x| x.v_gather(vop::VGATHERQPS, L::X, a, g(4, 4), b));
    t.t("vgatherqpd ymm3,QWORD PTR [rsi+ymm4*8+0x8],ymm12", |x| x.v_gather(vop::VGATHERQPD, L::Y, a, g(4, 8), b));
    t.t("vzeroupper", |x| x.vzeroupper());
    t.t("vzeroall", |x| x.vzeroall());
    t.check("vec2");
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
}

fn decode_branch(b: &[u8], at: usize) -> (usize, i64) {
    let i32_at = |p: usize| i32::from_le_bytes(b[p..p + 4].try_into().unwrap()) as i64;
    match b[at] {
        0xeb | 0x70..=0x7f => (2, at as i64 + 2 + b[at + 1] as i8 as i64),
        0xe9 => (5, at as i64 + 5 + i32_at(at + 1)),
        0x0f => (6, at as i64 + 6 + i32_at(at + 2)),
        x => panic!("not a branch: {x:#x} at {at}"),
    }
}

const ALL_LS: [L; 3] = [L::X, L::Y, L::Z];

fn high_vecs() -> impl Iterator<Item = (Reg, Reg, Reg)> {
    [(0, 1, 16), (7, 24, 9), (31, 0, 7), (17, 30, 8), (23, 23, 28), (3, 15, 31)].into_iter().map(|(a, b, c)| (Reg::v(a), Reg::v(b), Reg::v(c)))
}
fn near_mems(n: i32) -> Vec<(Mem, String)> {
    let mut out = vec![];
    for (b, x) in [(Reg::RAX, Reg::R9), (Reg::RBP, Reg::RCX), (Reg::RSP, Reg::RBP), (Reg::R12, Reg::R13), (Reg::R13, Reg::RAX)] {
        for d in [0, 1, n, -n, 127 * n, 128 * n, -128 * n, -129 * n, 64, 8] {
            let ds = if d == 0 && b.0 & 7 != 5 { String::new() } else { disp(d) };
            out.push((Mem::base(b, d), format!("[{}{ds}]", r(Sz::Q, b))));
            out.push((Mem::base_index(b, x, 4, d), format!("[{}+{}*4{ds}]", r(Sz::Q, b), r(Sz::Q, x))));
        }
    }
    out.push((Mem::index(Reg::R9, 8, 0x40), "[r9*8+0x40]".into()));
    out.push((Mem::abs(0x1234), "ds:0x1234".into()));
    out.push((Mem::rodata(0), "[rip+0x0]".into()));
    out
}

#[test]
fn vectors_of_64_bytes_and_high_registers() {
    let mut t = T::new();
    let same = ops!(VADDPS VMULPD VSUBPS VMINPD VDIVPS VMAXPD VANDPS VANDNPD VORPS VXORPS VXORPD VPADDB VPADDW VPADDD VPADDQ VPSUBB VPSUBW VPSUBD VPSUBQ VPADDSB VPADDSW VPADDUSB VPADDUSW VPSUBSB
        VPSUBSW VPSUBUSB VPSUBUSW VPMULLW VPMULLD VPMULLQ VPMULHW VPMULHUW VPMULUDQ VPMULDQ VPMADDWD VPMADDUBSW VPSADBW VPMINUB VPMINSW VPMAXUB VPMAXSW VPMINSB VPMINSD VPMINUW VPMINUD VPMAXSB
        VPMAXSD VPMAXUW VPMAXUD VPMINSQ VPMAXUQ VPSLLVD VPSLLVQ VPSRLVD VPSRLVQ VPSRAVD VPSRAVQ VPSLLVW VPSRLVW VPSRAVW VPROLVD VPRORVQ VPSHUFB VUNPCKLPD VPUNPCKLBW VPUNPCKLWD VPUNPCKLDQ
        VPUNPCKLQDQ VPUNPCKHBW VPUNPCKHWD VPUNPCKHDQ VPUNPCKHQDQ VPACKSSWB VPACKSSDW VPACKUSWB VPACKUSDW VFMADD132PS VFMADD213PD VFMADD231PS VFNMADD231PD VFMSUB213PS VFNMSUB132PD VPBLENDMB VPBLENDMW
        VPBLENDMD VPBLENDMQ VPERMB VPERMW VPERMT2B VPERMT2W VPERMT2D VPERMT2Q VAESENC VAESENCLAST VAESDEC VAESDECLAST VPMADD52LUQ VPMADD52HUQ);
    let renamed = [("vpandd", vop::VPAND), ("vpandnd", vop::VPANDN), ("vpord", vop::VPOR), ("vpxord", vop::VPXOR)];
    for (n, o) in same.into_iter().chain(renamed.map(|(n, o)| (n.to_string(), o))) {
        for l in ALL_LS {
            for (a, b, c) in high_vecs() {
                t.t(format!("{n} {},{},{}", v(l, a), v(l, b), v(l, c)), |x| x.v3(o, l, a, b, c));
            }
            let (a, b) = (Reg::v(17), Reg::v(9));
            for (m, s) in near_mems(16 << l as i32).iter().step_by(7) {
                t.t(format!("{n} {},{},{}{s}", v(l, a), v(l, b), size(16 << l as u32)), |x| x.v3(o, l, a, b, *m));
            }
        }
    }
    for l in ALL_LS {
        let whole = 16 << l as i32;
        for (a, b, c) in high_vecs() {
            for (n, k) in [("vpclmullqlqdq", 0x00), ("vpclmulhqhqdq", 0x11)] {
                t.t(format!("{n} {},{},{}", v(l, a), v(l, b), v(l, c)), |x| x.v3i(vop::VPCLMULQDQ, l, a, b, c, k));
            }
        }
        for (m, s) in near_mems(whole) {
            t.t(format!("vpaddd {},{},{}{s}", v(l, Reg::v(18)), v(l, Reg::v(1)), size(whole as u32)), |x| x.v3(vop::VPADDD, l, Reg::v(18), Reg::v(1), m));
            t.t(format!("vmovups {}{s},{}", size(whole as u32), v(l, Reg::v(30))), |x| x.v_st(vop::VMOVUPS_ST, l, m, Reg::v(30)));
            t.t(format!("vmovups {},{}{s}", v(l, Reg::v(30)), size(whole as u32)), |x| x.v2(vop::VMOVUPS, l, Reg::v(30), m));
        }
        for (m, s) in near_mems(4) {
            let how = Masking { k: 3, zero: true };
            let to = Reg::v(18);
            t.t(format!("vaddss {}{{k3}}{{z}},{},DWORD PTR {s}", v(L::X, to), v(L::X, Reg::v(1))), |x| x.v_masked(vop::VADDSS, L::X, Rm::R(to), Some(Reg::v(1)), Rm::M(m), None, how));
        }
        for (m, s) in near_mems(8) {
            let to = Reg::v(18);
            t.t(format!("vpbroadcastq {},QWORD PTR {s}", v(l, to)), |x| x.v2(vop::VPBROADCASTQ, l, to, m));
        }
        for (a, b, _) in high_vecs() {
            for (n, o) in ops!(VPABSB VPABSW VPABSD VPABSQ VSQRTPS VSQRTPD VCVTDQ2PS VCVTTPS2DQ VPOPCNTB VPOPCNTW VPOPCNTD VPOPCNTQ VPLZCNTD VPLZCNTQ VMOVDQU8 VMOVDQU16 VMOVDQU32 VMOVDQU64 VMOVSHDUP VCVTUDQ2PS VCVTQQ2PD VCVTUQQ2PD) {
                t.t(format!("{n} {},{}", v(l, a), v(l, b)), |x| x.v2(o, l, a, b));
            }
            for (n, o) in [("vrndscaleps", vop::VROUNDPS), ("vrndscalepd", vop::VROUNDPD), ("vpshufd", vop::VPSHUFD), ("vpermilps", vop::VPERMILPS), ("vpermilpd", vop::VPERMILPD)] {
                let n = if l == L::Z || a.is_high() || b.is_high() { n.to_string() } else { n.replace("rndscale", "round") };
                t.t(format!("{n} {},{},0x9", v(l, a), v(l, b)), |x| x.v2i(o, l, a, b, 9));
            }
            for (n, o, k) in [("vpmovzxbw", vop::VPMOVZXBW, 2), ("vpmovsxbd", vop::VPMOVSXBD, 4), ("vpmovzxbq", vop::VPMOVZXBQ, 8), ("vpmovsxdq", vop::VPMOVSXDQ, 2), ("vcvtps2pd", vop::VCVTPS2PD, 2), ("vcvtudq2pd", vop::VCVTUDQ2PD, 2)] {
                let half = [L::X, L::Y, L::Z][((16 << l as usize) / k / 16usize).max(1).ilog2() as usize];
                t.t(format!("{n} {},{}", v(l, a), v(half, b)), |x| x.v2(o, l, a, b));
                for (m, s) in near_mems(whole / k as i32).iter().step_by(9) {
                    t.t(format!("{n} {},{}{s}", v(l, a), size(whole as u32 / k as u32)), |x| x.v2(o, l, a, *m));
                }
            }
            for (n, o) in [("vpcompressd", vop::VPCOMPRESSD_ST), ("vpcompressq", vop::VPCOMPRESSQ_ST)] {
                t.t(format!("{n} {},{}", v(l, a), v(l, b)), |x| x.v_st(o, l, a, b));
            }
            for (n, o, k) in [("vpmovwb", vop::VPMOVWB_ST, 2), ("vpmovdb", vop::VPMOVDB_ST, 4), ("vpmovqb", vop::VPMOVQB_ST, 8), ("vpmovdw", vop::VPMOVDW_ST, 2), ("vpmovqw", vop::VPMOVQW_ST, 4), ("vpmovqd", vop::VPMOVQD_ST, 2), ("vpmovuswb", vop::VPMOVUSWB_ST, 2), ("vpmovusdb", vop::VPMOVUSDB_ST, 4), ("vpmovusdw", vop::VPMOVUSDW_ST, 2), ("vpmovusqd", vop::VPMOVUSQD_ST, 2), ("vpmovswb", vop::VPMOVSWB_ST, 2), ("vpmovsdb", vop::VPMOVSDB_ST, 4), ("vpmovsdw", vop::VPMOVSDW_ST, 2), ("vpmovsqd", vop::VPMOVSQD_ST, 2)] {
                let half = [L::X, L::Y, L::Z][((16 << l as usize) / k / 16usize).max(1).ilog2() as usize];
                t.t(format!("{n} {},{}", v(half, a), v(l, b)), |x| x.v_st(o, l, a, b));
                for (m, s) in near_mems(whole / k as i32).iter().step_by(9) {
                    t.t(format!("{n} {}{s},{}", size(whole as u32 / k as u32), v(l, b)), |x| x.v_st(o, l, *m, b));
                }
            }
            for (n, s) in [("vpsrlw", VShift::Wrl), ("vpsraw", VShift::Wra), ("vpsllw", VShift::Wll), ("vpsrld", VShift::Drl), ("vpsrad", VShift::Dra), ("vpslld", VShift::Dll), ("vpsrlq", VShift::Qrl), ("vpsllq", VShift::Qll), ("vpsrldq", VShift::BytesRight), ("vprold", VShift::RotateD), ("vprolq", VShift::RotateQ), ("vpsraq", VShift::Qra)] {
                t.t(format!("{n} {},{},0x5", v(l, a), v(l, b)), |x| x.v_shift(s, l, a, b, 5));
            }
            for (n, o, g) in [("vpbroadcastb", vop::VPBROADCASTB_GPR, "ecx"), ("vpbroadcastw", vop::VPBROADCASTW_GPR, "ecx"), ("vpbroadcastd", vop::VPBROADCASTD_GPR, "ecx"), ("vpbroadcastq", vop::VPBROADCASTQ_GPR, "rcx")] {
                t.t(format!("{n} {},{g}", v(l, a)), |x| x.v2(o, l, a, Reg::RCX));
            }
            for (n, o) in ops!(VPBROADCASTB VPBROADCASTW VPBROADCASTD VPBROADCASTQ VBROADCASTSS) {
                t.t(format!("{n} {},{}", v(l, a), v(L::X, b)), |x| x.v2(o, l, a, b));
            }
        }
        for (a, b, c) in high_vecs() {
            for (n, o) in ops!(VPTERNLOGD VPTERNLOGQ VPALIGNR VALIGND VALIGNQ VSHUFPS VSHUFPD) {
                t.t(format!("{n} {},{},{},0x3", v(l, a), v(l, b), v(l, c)), |x| x.v3i(o, l, a, b, c, 3));
            }
            if l != L::X {
                for (n, o) in ops!(VSHUFI32X4 VSHUFI64X2) {
                    t.t(format!("{n} {},{},{},0x3", v(l, a), v(l, b), v(l, c)), |x| x.v3i(o, l, a, b, c, 3));
                }
                for (n, o) in [("vpermd", vop::VPERMD), ("vpermps", vop::VPERMPS), ("vpermq", vop::VPERMQV)] {
                    t.t(format!("{n} {},{},{}", v(l, a), v(l, b), v(l, c)), |x| x.v3(o, l, a, b, c));
                }
                t.t(format!("vpermq {},{},0x1b", v(l, a), v(l, b)), |x| x.v2i(vop::VPERMQ, l, a, b, 0x1b));
                t.t(format!("vinserti32x4 {},{},{},0x1", v(l, a), v(l, b), v(L::X, c)), |x| x.v3i(vop::VINSERTI128, l, a, b, c, 1));
                let n = if l == L::Z || a.is_high() || b.is_high() { "vextracti32x4" } else { "vextracti128" };
                t.t(format!("{n} {},{},0x1", v(L::X, a), v(l, b)), |x| x.v_st_imm(vop::VEXTRACTI128_ST, l, a, b, 1));
                t.t(format!("vbroadcastsd {},{}", v(l, a), v(L::X, b)), |x| x.v2(vop::VBROADCASTSD, l, a, b));
            }
            if l == L::Z {
                t.t(format!("vinserti64x4 {},{},{},0x1", v(l, a), v(l, b), v(L::Y, c)), |x| x.v3i(vop::VINSERTI64X4, l, a, b, c, 1));
                t.t(format!("vextracti64x4 {},{},0x1", v(L::Y, a), v(l, b)), |x| x.v_st_imm(vop::VEXTRACTI64X4_ST, l, a, b, 1));
                t.t(format!("vcvtpd2ps {},{}", v(L::Y, a), v(l, b)), |x| x.v2(vop::VCVTPD2PS, l, a, b));
                t.t(format!("vcvttpd2dq {},{}", v(L::Y, a), v(l, b)), |x| x.v2(vop::VCVTTPD2DQ, l, a, b));
            }
        }
    }
    let (a, b, c) = (Reg::v(16), Reg::v(3), Reg::v(29));
    for (n, o) in ops!(VADDSS VMULSD VSUBSS VDIVSD VMINSS VMAXSD VSQRTSS VSQRTSD VCVTSS2SD VCVTSD2SS VFMADD213SD VFNMADD231SS VMOVSS VMOVSD) {
        t.t(format!("{n} xmm16,xmm3,xmm29"), |x| x.v3(o, L::X, a, b, c));
    }
    t.t("vrndscalesd xmm16,xmm3,xmm29,0x9", |x| x.v3i(vop::VROUNDSD, L::X, a, b, c, 9));
    for q in [false, true] {
        let g = if q { "rdx" } else { "edx" };
        t.t(format!("vcvtsi2sd xmm16,xmm3,{g}"), |x| x.v3(vop::VCVTSI2SD.wide_if(q), L::X, a, b, Reg::RDX));
        t.t(format!("vcvttss2si {g},xmm29"), |x| x.v2(vop::VCVTTSS2SI.wide_if(q), L::X, Reg::RDX, c));
    }
    for (q, size) in [(false, "DWORD"), (true, "QWORD")] {
        for (n, o) in [("vcvtsi2sd", vop::VCVTSI2SD), ("vcvtsi2ss", vop::VCVTSI2SS)] {
            for at in [0x80, 0x100, 0x204, 0x208, 0x7f8] {
                t.t(format!("{n} xmm16,xmm3,{size} PTR [rax+{at:#x}]"), |x| x.v3(o.wide_if(q), L::X, a, b, Mem::base(Reg::RAX, at)));
            }
        }
    }
    t.t("vmovd xmm16,DWORD PTR [rax+0x80]", |x| x.v2(vop::VMOVD, L::X, a, Mem::base(Reg::RAX, 128)));
    t.t("vmovq QWORD PTR [rax+0x80],xmm16", |x| x.v_st(vop::VMOVQ_ST, L::X, Mem::base(Reg::RAX, 128), a));
    t.t("vpinsrw xmm16,xmm3,WORD PTR [rax+0x80],0x3", |x| x.v3i(vop::VPINSRW, L::X, a, b, Mem::base(Reg::RAX, 128), 3));
    t.t("vpextrb BYTE PTR [rax+0x7f],xmm16,0x3", |x| x.v_st_imm(vop::VPEXTRB_ST, L::X, Mem::base(Reg::RAX, 127), a, 3));
    t.t("vmovd xmm16,edx", |x| x.v2(vop::VMOVD, L::X, a, Reg::RDX));
    t.t("vmovd edx,xmm16", |x| x.v_st(vop::VMOVD_ST, L::X, Reg::RDX, a));
    t.t("vmovq xmm16,rdx", |x| x.v2(vop::VMOVQ_GPR, L::X, a, Reg::RDX));
    t.t("vmovq rdx,xmm16", |x| x.v_st(vop::VMOVQ_GPR_ST, L::X, Reg::RDX, a));
    t.t("vpinsrb xmm16,xmm3,edx,0x3", |x| x.v3i(vop::VPINSRB, L::X, a, b, Reg::RDX, 3));
    t.t("vpinsrq xmm16,xmm3,rdx,0x1", |x| x.v3i(vop::VPINSRQ, L::X, a, b, Reg::RDX, 1));
    t.t("vpextrw edx,xmm16,0x3", |x| x.v_st_imm(vop::VPEXTRW_ST, L::X, Reg::RDX, a, 3));
    t.t("vinsertps xmm16,xmm3,xmm29,0x10", |x| x.v3i(vop::VINSERTPS, L::X, a, b, c, 16));
    t.t("vmovss xmm16,DWORD PTR [rax+0x40]", |x| x.v2(vop::VMOVSS, L::X, a, Mem::base(Reg::RAX, 64)));
    t.t("vmovsd QWORD PTR [rax+0x41],xmm16", |x| x.v_st(vop::VMOVSD_ST, L::X, Mem::base(Reg::RAX, 65), a));
    t.t("vucomiss xmm16,xmm3", |x| x.v2(vop::VUCOMISS, L::X, a, b));
    t.t("vucomisd xmm16,QWORD PTR [rax+0x8]", |x| x.v2(vop::VUCOMISD, L::X, a, Mem::base(Reg::RAX, 8)));
    t.check("wide");
}

#[test]
fn masks() {
    let mut t = T::new();
    let ks = [(1u8, 2u8, 7u8), (7, 7, 0), (3, 0, 5)].map(|(a, b, c)| (Reg::k(a), Reg::k(b), Reg::k(c)));
    for (a, b, c) in ks {
        let (x, y, z) = (a.enc(), b.enc(), c.enc());
        for (n, o) in ops!(KANDB KANDW KANDD KANDQ KANDNB KANDNW KANDND KANDNQ KORB KORW KORD KORQ KXNORB KXNORW KXNORD KXNORQ KXORB KXORW KXORD KXORQ KUNPCKBW KUNPCKWD KUNPCKDQ) {
            t.t(format!("{n} k{x},k{y},k{z}"), |s| s.v3(o, L::Y, a, b, c));
        }
        for (n, o) in ops!(KNOTB KNOTW KNOTD KNOTQ KMOVB KMOVW KMOVD KMOVQ KORTESTB KORTESTW KORTESTD KORTESTQ) {
            t.t(format!("{n} k{x},k{y}"), |s| s.v2(o, L::X, a, b));
        }
        for (n, o) in ops!(KSHIFTRB KSHIFTRW KSHIFTRD KSHIFTRQ KSHIFTLB KSHIFTLW KSHIFTLD KSHIFTLQ) {
            t.t(format!("{n} k{x},k{y},0x9"), |s| s.v2i(o, L::X, a, b, 9));
        }
        for g in regs() {
            for (n, to, from, sz) in [
                ("kmovb", vop::KMOVB_GPR, vop::KMOVB_TO_GPR, Sz::D),
                ("kmovw", vop::KMOVW_GPR, vop::KMOVW_TO_GPR, Sz::D),
                ("kmovd", vop::KMOVD_GPR, vop::KMOVD_TO_GPR, Sz::D),
                ("kmovq", vop::KMOVQ_GPR, vop::KMOVQ_TO_GPR, Sz::Q),
            ] {
                t.t(format!("{n} k{x},{}", r(sz, g)), |s| s.v2(to, L::X, a, g));
                t.t(format!("{n} {},k{x}", r(sz, g)), |s| s.v2(from, L::X, g, a));
            }
        }
        for (m, text) in some_mems() {
            for (n, to, from, bytes) in [("kmovb", vop::KMOVB, vop::KMOVB_ST, 1), ("kmovw", vop::KMOVW, vop::KMOVW_ST, 2), ("kmovd", vop::KMOVD, vop::KMOVD_ST, 4), ("kmovq", vop::KMOVQ, vop::KMOVQ_ST, 8)] {
                t.t(format!("{n} k{x},{}{text}", size(bytes)), |s| s.v2(to, L::X, a, m));
                t.t(format!("{n} {}{text},k{x}", size(bytes)), |s| s.v_st(from, L::X, m, a));
            }
        }
    }
    let kind = ["b", "w", "d", "q"];
    let signed = [vop::VPCMPB_K, vop::VPCMPW_K, vop::VPCMPD_K, vop::VPCMPQ_K];
    let unsigned = [vop::VPCMPUB_K, vop::VPCMPUW_K, vop::VPCMPUD_K, vop::VPCMPUQ_K];
    for l in ALL_LS {
        let whole = 16 << l as i32;
        for (a, b, _) in high_vecs() {
            for e in 0..4 {
                for (p, i) in [("eq", 0), ("lt", 1), ("le", 2), ("neq", 4), ("nlt", 5), ("nle", 6)] {
                    t.t(format!("vpcmp{p}{} k5,{},{}", kind[e], v(l, a), v(l, b)), |x| x.v3i(signed[e], l, Reg::k(5), a, b, i));
                    t.t(format!("vpcmp{p}u{} k5,{},{}", kind[e], v(l, a), v(l, b)), |x| x.v3i(unsigned[e], l, Reg::k(5), a, b, i));
                }
                let (to, from) = ([vop::VPMOVM2B, vop::VPMOVM2W, vop::VPMOVM2D, vop::VPMOVM2Q][e], [vop::VPMOVB2M, vop::VPMOVW2M, vop::VPMOVD2M, vop::VPMOVQ2M][e]);
                t.t(format!("vpmovm2{} {},k5", kind[e], v(l, a)), |x| x.v2(to, l, a, Reg::k(5)));
                t.t(format!("vpmov{}2m k5,{}", kind[e], v(l, a)), |x| x.v2(from, l, Reg::k(5), a));
            }
            for (n, o) in ops!(VPTESTMB VPTESTMW VPTESTMD VPTESTMQ VPTESTNMB VPTESTNMW VPTESTNMD VPTESTNMQ) {
                t.t(format!("{n} k5,{},{}", v(l, a), v(l, b)), |x| x.v3(o, l, Reg::k(5), a, b));
            }
            for (p, i) in [("eq", 0), ("lt", 1), ("neq", 4), ("ord", 7)] {
                t.t(format!("vcmp{p}ps k5{{k2}},{},{}", v(l, a), v(l, b)), |x| {
                    x.v_masked(vop::VCMPPS_K, l, Rm::R(Reg::k(5)), Some(a), Rm::R(b), Some(i), Masking { k: 2, ..Masking::NONE })
                });
                t.t(format!("vcmp{p}pd k5,{},{}", v(l, a), v(l, b)), |x| x.v3i(vop::VCMPPD_K, l, Reg::k(5), a, b, i));
            }
        }
        for (m, s) in near_mems(whole) {
            let p = size(whole as u32);
            for (e, (load, store)) in [(vop::VMOVDQU8, vop::VMOVDQU8_ST), (vop::VMOVDQU16, vop::VMOVDQU16_ST), (vop::VMOVDQU32, vop::VMOVDQU32_ST), (vop::VMOVDQU64, vop::VMOVDQU64_ST)].into_iter().enumerate() {
                let bits = 8 << e;
                let a = Reg::v(19);
                t.t(format!("vmovdqu{bits} {}{{k7}}{{z}},{p}{s}", v(l, a)), |x| x.v_masked(load, l, Rm::R(a), None, Rm::M(m), None, Masking { k: 7, zero: true }));
                t.t(format!("vmovdqu{bits} {p}{s}{{k1}},{}", v(l, a)), |x| x.v_masked(store, l, Rm::M(m), None, Rm::R(a), None, Masking { k: 1, ..Masking::NONE }));
            }
            t.t(format!("vpcmpltd k5,{},{p}{s}", v(l, Reg::v(4))), |x| x.v3i(vop::VPCMPD_K, l, Reg::k(5), Reg::v(4), m, 1));
        }
        for (n, o) in ops!(VADDPS VADDPD VSUBPS VMULPD VDIVPS VMINPS VMAXPD VANDPS VANDNPD VORPS VXORPD VPADDD VPADDQ VPSUBD VPMULLD VPMULLQ VPMULDQ VPMULUDQ VPMINSD VPMAXUQ VPANDQ VPORQ VPSLLVD VPSRLVQ VPSRAVD VPROLVD VPRORVQ
            VPBLENDMD VPBLENDMQ VFMADD132PS VFMADD213PD VFMADD231PS VFNMADD231PD VFMSUB213PS VFNMSUB132PD).into_iter().chain([("vpandd", vop::VPAND), ("vpandnd", vop::VPANDN), ("vpord", vop::VPOR), ("vpxord", vop::VPXOR)].map(|(n, o)| (n.to_string(), o)))
        {
            let lane = o.lane_for_each().unwrap();
            let word = if lane == 8 { "QWORD" } else { "DWORD" };
            for (m, s) in near_mems(lane as i32).into_iter().step_by(3) {
                let (a, b) = (Reg::v(18), Reg::v(5));
                t.t(format!("{n} {},{},{word} BCST {s}", v(l, a), v(l, b)), |x| x.v3(o, l, a, b, m.to_each_lane()));
                t.t(format!("{n} {}{{k4}}{{z}},{},{word} BCST {s}", v(l, a), v(l, b)), |x| x.v_masked(o, l, Rm::R(a), Some(b), Rm::M(m.to_each_lane()), None, Masking { k: 4, zero: true }));
            }
        }
        for (m, s) in near_mems(4).into_iter().step_by(2) {
            t.t(format!("vpcmpltd k5,{},DWORD BCST {s}", v(l, Reg::v(4))), |x| x.v3i(vop::VPCMPD_K, l, Reg::k(5), Reg::v(4), m.to_each_lane(), 1));
            t.t(format!("vcmpltps k5,{},DWORD BCST {s}", v(l, Reg::v(4))), |x| x.v3i(vop::VCMPPS_K, l, Reg::k(5), Reg::v(4), m.to_each_lane(), 1));
            t.t(format!("vptestnmd k5,{},DWORD BCST {s}", v(l, Reg::v(4))), |x| x.v3(vop::VPTESTNMD, l, Reg::k(5), Reg::v(4), m.to_each_lane()));
            t.t(format!("vpternlogd {},{},DWORD BCST {s},0x3", v(l, Reg::v(4)), v(l, Reg::v(20))), |x| x.v3i(vop::VPTERNLOGD, l, Reg::v(4), Reg::v(20), m.to_each_lane(), 3));
            t.t(format!("vsqrtps {},DWORD BCST {s}", v(l, Reg::v(4))), |x| x.v2(vop::VSQRTPS, l, Reg::v(4), m.to_each_lane()));
            t.t(format!("vcvtudq2ps {},DWORD BCST {s}", v(l, Reg::v(4))), |x| x.v2(vop::VCVTUDQ2PS, l, Reg::v(4), m.to_each_lane()));
        }
        for (m, s) in near_mems(8).into_iter().step_by(2) {
            t.t(format!("vpcmpnleuq k5,{},QWORD BCST {s}", v(l, Reg::v(4))), |x| x.v3i(vop::VPCMPUQ_K, l, Reg::k(5), Reg::v(4), m.to_each_lane(), 6));
            t.t(format!("vptestmq k5,{},QWORD BCST {s}", v(l, Reg::v(4))), |x| x.v3(vop::VPTESTMQ, l, Reg::k(5), Reg::v(4), m.to_each_lane()));
            t.t(format!("vcvtqq2pd {},QWORD BCST {s}", v(l, Reg::v(4))), |x| x.v2(vop::VCVTQQ2PD, l, Reg::v(4), m.to_each_lane()));
        }
        for (a, b, c) in high_vecs() {
            t.t(format!("vaddps {}{{k6}},{},{}", v(l, a), v(l, b), v(l, c)), |x| x.v_masked(vop::VADDPS, l, Rm::R(a), Some(b), Rm::R(c), None, Masking { k: 6, ..Masking::NONE }));
        }
    }
    t.check("masks");
}

#[test]
fn relaxation_keeps_targets() {
    for seed in 1..400u64 {
        for relax in [false, true] {
            let mut rng = Rng(seed.wrapping_mul(0x9e3779b97f4a7c15));
            let mut a = Asm::new();
            let n = 40;
            let first = a.labels(n);
            let l = |i: usize| Label(first.0 + i as u32);
            let span = [3, 30, 90, 200][rng.below(4) as usize];
            let mut branches = vec![];
            for i in 0..n {
                match rng.below(8) {
                    0 | 1 => a.align(rng.below(6) as u8),
                    2 => a.align_loop([0, 5][rng.below(2) as usize], l(rng.below(n as u64) as usize)),
                    _ => {}
                }
                a.bind(l(i));
                a.mov_imm(Reg::RAX, 0x1000_0000 + i as i64);
                for _ in 0..rng.below(3) {
                    a.bytes(&vec![0x90; rng.below(span) as usize]);
                    let to = rng.below(n as u64) as usize;
                    let id = 0x2000_0000 + branches.len() as i64;
                    a.mov_imm(Reg::RCX, id);
                    if rng.below(2) == 0 { a.jmp(l(to)) } else { a.jcc(Cond::Ne, l(to)) }
                    a.mov_imm(Reg::RDX, id);
                    branches.push(to);
                }
                a.lea(Sz::Q, Reg::RBX, Mem::label(l(i)));
                a.mov_store_imm(Sz::D, Mem::label(l(i)), 0x3000_0000 + i as i32);
                a.trap(dream_ir::TrapCode::Panic, dream_base::Span::NONE);
                a.call(dream_ir::Sym::Func(dream_ir::FuncId(i as u32)));
            }
            let table = a.jump_table((0..n).map(l));
            let c = a.finish(relax);
            let find = |op: u8, v: i64| {
                let mut pat = vec![op];
                pat.extend_from_slice(&(v as u32).to_le_bytes());
                c.bytes.windows(5).position(|w| w == pat).unwrap()
            };
            let place = |i: usize| find(0xb8, 0x1000_0000 + i as i64) as i64;
            for (k, &to) in branches.iter().enumerate() {
                let at = find(0xb9, 0x2000_0000 + k as i64) + 5;
                let after = find(0xba, 0x2000_0000 + k as i64);
                if at == after {
                    assert_eq!(place(to), after as i64);
                    continue;
                }
                let (len, dest) = decode_branch(&c.bytes, at);
                assert_eq!(at + len, after, "seed {seed}");
                assert_eq!(dest, place(to), "seed {seed} branch {k}");
            }
            for i in 0..n {
                assert_eq!(c.rodata_relocs[i].target, obj::RelocTarget::Code(place(i) as u32));
                assert_eq!(c.rodata_relocs[i].offset, table + 8 * i as u32);
                assert_eq!(&c.bytes[c.traps[i].0 as usize..][..2], [0x0f, 0x0b]);
                assert_eq!(c.bytes[c.relocs[i].offset as usize - 1], 0xe8);
                let st = c.bytes.windows(4).position(|w| w == (0x3000_0000 + i as u32).to_le_bytes()).unwrap();
                let rel = i32::from_le_bytes(c.bytes[st - 4..st].try_into().unwrap()) as i64;
                assert_eq!(st as i64 + 4 + rel, place(i));
            }
        }
    }
}

#[test]
fn a_scalar_move_of_32_bytes_is_not_an_instruction() {
    let mut a = Asm::new();
    a.v_st(vop::VMOVQ_GPR_ST, L::X, Reg::RBP, Reg::v(5));
    a.bmi3(vop::ANDN, Sz::Q, Reg::RAX, Reg::RCX, Reg::RDX);
    a.bls(Bls::R, Sz::Q, Reg::RAX, Reg::RCX);
    let mut at = 0;
    while at < a.buf.len() {
        let d = decode::decode(&a.buf, at as u32).unwrap();
        let mut wide = a.buf.clone();
        wide[at + 2] |= 4;
        assert!(decode::decode(&wide, at as u32).is_err(), "{d}");
        at = d.end() as usize;
    }
}

#[test]
fn relaxation_shrinks() {
    let mut a = Asm::new();
    let (top, mid, end) = (a.label(), a.label(), a.label());
    a.bind(top);
    a.jcc(Cond::E, end);
    a.jmp(mid);
    a.bind(mid);
    a.bytes(&[0x90; 100]);
    a.jmp(top);
    a.bind(end);
    a.ret();
    let c = a.finish(true);
    assert_eq!(c.bytes.len(), 2 + 100 + 2 + 1);
    assert_eq!(c.bytes[..2], [0x74, 102]);
}

fn without_prefixes(text: &str) -> String {
    text.split(' ').filter(|w| !w.starts_with("rex") && !matches!(*w, "{evex}" | "data16" | "ds")).collect::<Vec<_>>().join(" ")
}

fn accepted(starts: impl Iterator<Item = Vec<u8>>, fields: impl Fn(u8) -> std::ops::Range<u8>) -> (Vec<u8>, Vec<u32>) {
    let (mut all, mut places) = (vec![], vec![]);
    for start in starts {
        for op in 0..=255 {
            for modrm in fields(op).flat_map(|k| [k * 8 | 1, k * 8 | 0xc1]) {
                let mut code = start.clone();
                code.extend([op, modrm, 0, 0, 0, 0, 0, 0, 0, 0]);
                if let Ok(d) = decode::decode(&code, 0) {
                    places.push(all.len() as u32);
                    all.extend(&code[..d.end() as usize]);
                    all.extend([0x90; 16]);
                }
            }
        }
    }
    (all, places)
}

#[test]
fn only_encodings_that_exist_are_decoded() {
    let some = |op: u8| if matches!(op, 0x71..=0x73 | 0xf3) { 0..8 } else { 1..2 };
    let vex = (0..32).flat_map(|map| (0..=255).filter(|b| matches!(b >> 3 & 15, 14 | 15)).map(move |b| vec![0xc4, 0xe0 | map, b]));
    let evex = (0..16).flat_map(|map| {
        let second = (0..=255).filter(|b| matches!(b >> 3 & 15, 14 | 15));
        second.flat_map(move |b| (0..=255).filter(|c| c & 14 == 8).map(move |c| vec![0x62, 0xf0 | map, b, c]))
    });
    let prefixes: &[&[u8]] = &[&[], &[0x66], &[0xf2], &[0xf3], &[0xf0], &[0x66, 0xf0]];
    let maps: &[&[u8]] = &[&[], &[0x0f], &[0x0f, 0x38], &[0x0f, 0x3a]];
    let old = prefixes.iter().flat_map(|p| [&[][..], &[0x40], &[0x41], &[0x48]].into_iter().flat_map(move |rex| maps.iter().map(move |m| [p, rex, m].concat())));
    for (name, (all, places)) in [("old", accepted(old, |_| 0..8)), ("vex", accepted(vex, some)), ("evex", accepted(evex, some))] {
        let Some(got) = disassemble(name, &all) else { return };
        let texts: std::collections::HashMap<u32, String> = got.iter().map(|g| (g.0, without_prefixes(&g.1))).collect();
        let mut bad = 0;
        for at in &places {
            let d = decode::decode(&all, *at).unwrap();
            if texts.get(at) != Some(&d.to_string()) {
                bad += 1;
                if bad <= 40 {
                    eprintln!("want {:?}\n got `{d}` {:02x?}", texts.get(at), &all[*at as usize..d.end() as usize]);
                }
            }
        }
        assert_eq!(bad, 0, "{bad} of {} instructions with {name} do not exist or are others", places.len());
    }
}

#[test]
fn instructions_before_avx() {
    let mut t = T::new();
    t.a.before_avx = Some(Reg::v(15));
    let ms = some_mems();
    let three = [(1, 9), (12, 3), (9, 14)].map(|(a, b)| (Reg::v(a), Reg::v(b)));
    for (n, o) in ops!(VADDPS VADDPD VMULPS VMULPD VSUBPS VSUBPD VMINPS VMINPD VDIVPS VDIVPD VMAXPS VMAXPD VANDPS VANDPD VANDNPS VANDNPD VORPS VORPD
        VXORPS VXORPD VHADDPS VHADDPD VADDSUBPS VADDSUBPD VPADDB VPADDW VPADDD VPADDQ VPSUBB VPSUBW VPSUBD VPSUBQ VPADDSB VPADDSW VPADDUSB VPADDUSW
        VPSUBSB VPSUBSW VPSUBUSB VPSUBUSW VPHADDW VPHADDD VPMULLW VPMULLD VPMULHW VPMULHUW VPMULUDQ VPMULDQ VPMADDWD VPMADDUBSW VPMULHRSW VPAVGB
        VPAVGW VPSADBW VPMINUB VPMINSW VPMAXUB VPMAXSW VPMINSB VPMINSD VPMINUW VPMINUD VPMAXSB VPMAXSD VPMAXUW VPMAXUD VPSIGNB VPSIGNW VPSIGND
        VPAND VPANDN VPOR VPXOR VPCMPEQB VPCMPEQW VPCMPEQD VPCMPEQQ VPCMPGTB VPCMPGTW VPCMPGTD VPCMPGTQ
        VAESENC VAESENCLAST VAESDEC VAESDECLAST VPSHUFB VUNPCKLPS VUNPCKLPD VUNPCKHPS VUNPCKHPD VPUNPCKLBW VPUNPCKLWD VPUNPCKLDQ VPUNPCKLQDQ VPUNPCKHBW VPUNPCKHWD VPUNPCKHDQ VPUNPCKHQDQ
        VPACKSSWB VPACKSSDW VPACKUSWB VPACKUSDW VPSLLW VPSLLD VPSLLQ VPSRLW VPSRLD VPSRLQ VPSRAW VPSRAD VMOVHLPS VMOVLHPS
        VADDSS VMULSS VSUBSS VMINSS VDIVSS VMAXSS VSQRTSS VCVTSS2SD VADDSD VMULSD VSUBSD VMINSD VDIVSD VMAXSD VSQRTSD VCVTSD2SS VMOVSS VMOVSD)
    {
        for (a, b) in three {
            t.t(format!("{} {},{}", &n[1..], v(L::X, a), v(L::X, b)), |x| x.v3(o, L::X, a, a, b));
        }
    }
    for (n, o, bytes) in [("addss", vop::VADDSS, 4), ("divsd", vop::VDIVSD, 8), ("cvtss2sd", vop::VCVTSS2SD, 4)] {
        for (m, s) in &ms {
            t.t(format!("{n} xmm3,{}{s}", size(bytes)), |x| x.v3(o, L::X, Reg::v(3), Reg::v(3), *m));
        }
    }
    for (n, o) in ops!(VMOVUPS VMOVUPD VMOVAPS VMOVDQU VMOVDQA VSQRTPS VSQRTPD VPABSB VPABSW VPABSD VPTEST VCVTDQ2PS VCVTTPS2DQ VCVTPS2DQ VMOVSHDUP VMOVSLDUP VMOVDDUP
        VCVTPS2PD VCVTDQ2PD VPMOVSXBW VPMOVSXWD VPMOVSXDQ VPMOVZXBW VPMOVZXWD VPMOVZXDQ VPMOVSXBD VPMOVSXBQ VPMOVSXWQ VPMOVZXBD VPMOVZXBQ VPMOVZXWQ VCVTPD2PS VCVTTPD2DQ VCVTPD2DQ
        VUCOMISS VUCOMISD VCOMISS VCOMISD VPHMINPOSUW VMOVQ)
    {
        for (a, b) in three {
            t.t(format!("{} {},{}", &n[1..], v(L::X, a), v(L::X, b)), |x| x.v2(o, L::X, a, b));
        }
    }
    for (m, s) in &ms {
        for (n, o, st, bytes) in [
            ("movups", vop::VMOVUPS, vop::VMOVUPS_ST, 16),
            ("movdqu", vop::VMOVDQU, vop::VMOVDQU_ST, 16),
            ("movss", vop::VMOVSS, vop::VMOVSS_ST, 4),
            ("movsd", vop::VMOVSD, vop::VMOVSD_ST, 8),
            ("movq", vop::VMOVQ, vop::VMOVQ_ST, 8),
            ("movd", vop::VMOVD, vop::VMOVD_ST, 4),
        ] {
            t.t(format!("{n} xmm12,{}{s}", size(bytes)), |x| x.v2(o, L::X, Reg::v(12), *m));
            t.t(format!("{n} {}{s},xmm12", size(bytes)), |x| x.v_st(st, L::X, *m, Reg::v(12)));
        }
    }
    for (n, o) in ops!(VPSHUFD VPSHUFHW VPSHUFLW VROUNDPS VROUNDPD) {
        for (a, b) in three {
            t.t(format!("{} {},{},0x9", &n[1..], v(L::X, a), v(L::X, b)), |x| x.v2i(o, L::X, a, b, 9));
        }
    }
    for (n, o) in ops!(VSHUFPS VSHUFPD VPALIGNR VBLENDPS VBLENDPD VPBLENDW VROUNDSS VROUNDSD VINSERTPS) {
        for (a, b) in three {
            t.t(format!("{} {},{},0x9", &n[1..], v(L::X, a), v(L::X, b)), |x| x.v3i(o, L::X, a, a, b, 9));
        }
    }
    for (i, c) in ["eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord"].iter().enumerate() {
        for (s, o) in [("ss", vop::VCMPSS), ("sd", vop::VCMPSD), ("ps", vop::VCMPPS), ("pd", vop::VCMPPD)] {
            t.t(format!("cmp{c}{s} xmm3,xmm12"), |x| x.v3i(o, L::X, Reg::v(3), Reg::v(3), Reg::v(12), i as u8));
        }
    }
    for g in regs() {
        let x9 = Reg::v(9);
        for sz in DQ {
            let (q, gn) = (sz == Sz::Q, r(sz, g));
            for (n, o) in ops!(VCVTSI2SS VCVTSI2SD) {
                t.t(format!("{} xmm9,{gn}", &n[1..]), |x| x.v3(o.wide_if(q), L::X, x9, x9, g));
            }
            for (n, o) in ops!(VCVTTSS2SI VCVTTSD2SI VCVTSS2SI VCVTSD2SI) {
                t.t(format!("{} {gn},xmm9", &n[1..]), |x| x.v2(o.wide_if(q), L::X, g, x9));
            }
        }
        t.t(format!("movd xmm9,{}", r(Sz::D, g)), |x| x.v2(vop::VMOVD, L::X, x9, g));
        t.t(format!("movd {},xmm9", r(Sz::D, g)), |x| x.v_st(vop::VMOVD_ST, L::X, g, x9));
        t.t(format!("movq xmm9,{}", r(Sz::Q, g)), |x| x.v2(vop::VMOVQ_GPR, L::X, x9, g));
        t.t(format!("movq {},xmm9", r(Sz::Q, g)), |x| x.v_st(vop::VMOVQ_GPR_ST, L::X, g, x9));
        for (n, o, sz) in [("pinsrb", vop::VPINSRB, Sz::D), ("pinsrw", vop::VPINSRW, Sz::D), ("pinsrd", vop::VPINSRD, Sz::D), ("pinsrq", vop::VPINSRQ, Sz::Q)] {
            t.t(format!("{n} xmm9,{},0x1", r(sz, g)), |x| x.v3i(o, L::X, x9, x9, g, 1));
        }
        for (n, o, sz) in [("pextrb", vop::VPEXTRB_ST, Sz::D), ("pextrw", vop::VPEXTRW_ST, Sz::D), ("pextrd", vop::VPEXTRD_ST, Sz::D), ("pextrq", vop::VPEXTRQ_ST, Sz::Q), ("extractps", vop::VEXTRACTPS_ST, Sz::D)] {
            t.t(format!("{n} {},xmm9,0x1", r(sz, g)), |x| x.v_st_imm(o, L::X, g, x9, 1));
        }
        for (n, o) in ops!(VPMOVMSKB VMOVMSKPS VMOVMSKPD) {
            t.t(format!("{} {},xmm9", &n[1..], r(Sz::D, g)), |x| x.v2(o, L::X, g, x9));
        }
    }
    for (a, b) in three {
        for (n, s) in [("psrlw", VShift::Wrl), ("psraw", VShift::Wra), ("psllw", VShift::Wll), ("psrld", VShift::Drl), ("psrad", VShift::Dra), ("pslld", VShift::Dll), ("psrlq", VShift::Qrl), ("psllq", VShift::Qll), ("psrldq", VShift::BytesRight), ("pslldq", VShift::BytesLeft)] {
            t.t(format!("{n} {},0x5", v(L::X, a)), |x| x.v_shift(s, L::X, a, a, 5));
        }
        for (n, o) in ops!(VPBLENDVB VBLENDVPS VBLENDVPD) {
            t.t(format!("{} {},{},xmm0", &n[1..], v(L::X, a), v(L::X, b)), |x| x.blend_by_first(o, a, b));
        }
    }
    t.check("before_avx");
}
