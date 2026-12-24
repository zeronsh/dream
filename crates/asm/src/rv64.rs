use crate::text::{Bad, Line, R, Tok, bad, lines};
use crate::x64::Seen;
use crate::{File, Operand, Reg};
use std::collections::HashMap;
use std::sync::OnceLock;

const TABLE: &str = include_str!("rv64.table");
const GENERAL: [&str; 32] = [
    "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4", "t5", "t6",
];
const FLOATS: [&str; 32] = [
    "ft0", "ft1", "ft2", "ft3", "ft4", "ft5", "ft6", "ft7", "fs0", "fs1", "fa0", "fa1", "fa2", "fa3", "fa4", "fa5", "fa6", "fa7", "fs2", "fs3", "fs4", "fs5", "fs6", "fs7", "fs8", "fs9", "fs10", "fs11", "ft8", "ft9", "ft10", "ft11",
];
const ROUNDINGS: [&str; 8] = ["rne", "rtz", "rdn", "rup", "rmm", "", "", "dyn"];
const CONTROLS: [(&str, u32); 29] = [
    ("fflags", 0x001), ("frm", 0x002), ("fcsr", 0x003), ("vstart", 0x008), ("vxsat", 0x009), ("vxrm", 0x00a), ("vcsr", 0x00f), ("seed", 0x015),
    ("cycle", 0xc00), ("time", 0xc01), ("instret", 0xc02), ("vl", 0xc20), ("vtype", 0xc21), ("vlenb", 0xc22),
    ("sstatus", 0x100), ("sie", 0x104), ("stvec", 0x105), ("sscratch", 0x140), ("sepc", 0x141), ("scause", 0x142), ("stval", 0x143), ("sip", 0x144), ("satp", 0x180),
    ("mstatus", 0x300), ("mtvec", 0x305), ("mscratch", 0x340), ("mepc", 0x341), ("mcause", 0x342), ("mhartid", 0xf14),
];
const RA: Reg = Reg::general(1);
const SP: Reg = Reg::general(2);
const A0: Reg = Reg::general(10);
const ADDI: u32 = 0x13;
const ADDIW: u32 = 0x1b;
const SLLI: u32 = 0x1013;
const LUI: u32 = 0x37;
const AUIPC: u32 = 0x17;

struct Form {
    operands: &'static str,
    word: u32,
}

fn table() -> &'static HashMap<&'static str, Vec<Form>> {
    static T: OnceLock<HashMap<&'static str, Vec<Form>>> = OnceLock::new();
    T.get_or_init(|| {
        let mut all: HashMap<&'static str, Vec<Form>> = HashMap::new();
        for l in TABLE.lines() {
            let mut parts = l.split(' ');
            let mut next = || parts.next().expect("a line has a name, operands and a word");
            let (name, operands, word) = (next(), next(), next());
            all.entry(name).or_default().push(Form { operands: operands.trim_matches('-'), word: u32::from_str_radix(word, 16).unwrap() });
        }
        all
    })
}
pub(crate) fn mnemonics() -> impl Iterator<Item = &'static str> {
    TABLE.lines().filter_map(|l| l.split(' ').next()).chain(["li", "lla"])
}

pub(crate) fn register(name: &str) -> Option<Reg> {
    if name == "fp" {
        return Some(Reg::general(8));
    }
    let numbered = |c: char| name.strip_prefix(c).and_then(|r| r.parse::<u8>().ok().filter(|n| *n < 32 && n.to_string() == r));
    let of = |all: &[&str; 32]| all.iter().position(|n| *n == name).map(|n| n as u8);
    of(&GENERAL).or(numbered('x')).map(Reg::general).or_else(|| of(&FLOATS).or(numbered('f')).map(Reg::vector))
}
pub(crate) fn name_of(r: Reg) -> &'static str {
    if r.file == File::General { GENERAL[r.n as usize] } else { FLOATS[r.n as usize] }
}

enum Piece {
    Label(String),
    Word(u32),
    Branch { word: u32, to: String, at: u32 },
    Jump { word: u32, to: String, at: u32 },
    Address { reg: u32, to: String },
}

struct Reader<'a> {
    operands: &'a [Operand],
    regs: &'a [Reg],
    labels: Vec<String>,
    seen: Seen,
}
impl Reader<'_> {
    fn reg(&mut self, l: &mut Line, file: File) -> R<u32> {
        let at = l.at();
        let what = if file == File::General { "a general register such as `t0`" } else { "a register for floats such as `ft0`" };
        let Some(w) = l.word() else { return bad(at, format!("expected {what}")) };
        l.bump();
        let r = match self.operands.iter().position(|o| o.name == w) {
            Some(k) => {
                self.seen.names.push((w.to_string(), at, false));
                self.regs[k]
            }
            None => {
                let Some(r) = register(w) else { return bad(at, format!("`{w}` is not a register; expected {what}")) };
                self.seen.regs.push((r, at));
                r
            }
        };
        if r.file == file { Ok(r.n as u32) } else { bad(at, format!("`{w}` is in the other kind of register; expected {what}")) }
    }
    fn written(&mut self, l: &mut Line, file: File) -> R<u32> {
        let at = l.at();
        let n = self.reg(l, file)?;
        if (file, n) != (File::General, 0) {
            self.seen.changed.push((Reg { file, n: n as u8 }, at));
        }
        Ok(n)
    }
    fn number(&self, l: &mut Line, from: i64, to: i64) -> R<u32> {
        let at = l.at();
        let n = l.number()?;
        if (from..=to).contains(&n) { Ok(n as u32) } else { bad(at, format!("this number is between {from} and {to}")) }
    }
    fn label(&mut self, l: &mut Line) -> R<String> {
        let at = l.at();
        let Some(w) = l.word().filter(|w| self.labels.iter().any(|l| l == w)) else { return bad(at, "a jump goes to a label of the same text") };
        l.bump();
        self.seen.jumps = true;
        Ok(w.to_string())
    }
    fn place(&mut self, l: &mut Line) -> R<(u32, u32)> {
        let far = if l.is('(') && matches!(l.after(2), Tok::Sign(')')) && !matches!(l.after(1), Tok::Int(_)) { 0 } else { self.number(l, -2048, 2047)? };
        l.expect('(')?;
        let base = self.reg(l, File::General)?;
        l.expect(')')?;
        Ok((far, base))
    }
    fn control(&self, l: &mut Line) -> R<u32> {
        let at = l.at();
        if let Some(c) = l.word().and_then(|w| CONTROLS.iter().find(|c| c.0 == w)) {
            l.bump();
            return Ok(c.1);
        }
        if l.at_number() { self.number(l, 0, 0xfff) } else { bad(at, "expected a control register such as `fcsr`, or its number") }
    }
    fn order(&self, l: &mut Line) -> R<u32> {
        let at = l.at();
        let set = l.word().and_then(|w| w.chars().try_fold(0, |all, c| "wroi".find(c).map(|k| all | 1 << k)));
        l.bump();
        set.ok_or_else(|| Bad { at, message: "expected which accesses are ordered: some of `i`, `o`, `r` and `w`".into() })
    }
    fn form(&mut self, l: &mut Line, f: &Form, at: u32) -> R<Piece> {
        let mut word = f.word;
        let mut to = None;
        for (k, c) in f.operands.chars().enumerate() {
            if c == 'q' {
                continue;
            }
            if c == 'r' && l.over() {
                word |= 7 << 12;
                continue;
            }
            if k > 0 {
                l.expect(',')?;
            }
            word |= match c {
                'd' => self.written(l, File::General)? << 7,
                's' => self.reg(l, File::General)? << 15,
                't' => self.reg(l, File::General)? << 20,
                'D' => self.written(l, File::Vector)? << 7,
                'S' => self.reg(l, File::Vector)? << 15,
                'T' => self.reg(l, File::Vector)? << 20,
                'R' => self.reg(l, File::Vector)? << 27,
                'E' => self.reg(l, File::Vector)? * (1 << 15 | 1 << 20),
                'i' => self.number(l, -2048, 2047)? << 20,
                '6' => self.number(l, 0, 63)? << 20,
                '5' => self.number(l, 0, 31)? << 20,
                'u' => self.number(l, 0, 0xf_ffff)? << 12,
                'n' => self.number(l, 0, 10)? << 20,
                'k' => self.number(l, 0, 3)? << 30,
                'z' => self.number(l, 0, 31)? << 15,
                'c' => self.control(l)? << 20,
                'p' => self.order(l)? << 24,
                'w' => self.order(l)? << 20,
                'l' => {
                    let (far, base) = self.place(l)?;
                    far << 20 | base << 15
                }
                'm' | 'P' => {
                    let far_at = l.at();
                    let (far, base) = self.place(l)?;
                    if c == 'P' && far & 31 != 0 {
                        return bad(far_at, "this distance is a multiple of 32");
                    }
                    (far >> 5 & 127) << 25 | (far & 31) << 7 | base << 15
                }
                'a' => {
                    let far_at = l.at();
                    let (far, base) = self.place(l)?;
                    if far != 0 {
                        return bad(far_at, "this instruction takes an address without a distance");
                    }
                    base << 15
                }
                'b' | 'j' => {
                    to = Some((c, self.label(l)?));
                    0
                }
                'r' => {
                    let at = l.at();
                    let Some(k) = l.word().and_then(|w| ROUNDINGS.iter().position(|r| *r == w && !w.is_empty())) else { return bad(at, "expected how to round: `rne`, `rtz`, `rdn`, `rup`, `rmm` or `dyn`") };
                    l.bump();
                    (k as u32) << 12
                }
                _ => unreachable!("a form of operands without a meaning"),
            };
        }
        Ok(match to {
            None => Piece::Word(word),
            Some(('b', to)) => Piece::Branch { word, to, at },
            Some((_, to)) => Piece::Jump { word, to, at },
        })
    }
}

fn beyond_registers(name: &str) -> bool {
    ["csr", "fence", "rd", "sfence", "cbo", "wrs", "frrm", "frflags", "frcsr", "fscsr", "fsrm", "fsflags"].iter().any(|p| name.starts_with(p)) || matches!(name, "ecall" | "ebreak" | "wfi" | "jal" | "jalr" | "pause")
}

fn put_number(out: &mut Vec<u32>, d: u32, n: i64) {
    let low = (n << 52 >> 52) as u32 & 0xfff;
    if (-2048..2048).contains(&n) {
        out.push(ADDI | d << 7 | low << 20);
        return;
    }
    let rest = n.wrapping_sub(n << 52 >> 52);
    if n == n as i32 as i64 {
        out.push(LUI | d << 7 | rest as u32);
        if low != 0 {
            out.push(ADDIW | d << 7 | d << 15 | low << 20);
        }
        return;
    }
    let by = rest.trailing_zeros();
    put_number(out, d, rest >> by);
    out.push(SLLI | d << 7 | d << 15 | by << 20);
    if low != 0 {
        out.push(ADDI | d << 7 | d << 15 | low << 20);
    }
}

fn branch(by: i64) -> u32 {
    let n = by as u32;
    (n >> 12 & 1) << 31 | (n >> 5 & 63) << 25 | (n >> 1 & 15) << 8 | (n >> 11 & 1) << 7
}
fn jump(by: i64) -> u32 {
    let n = by as u32;
    (n >> 20 & 1) << 31 | (n >> 1 & 1023) << 21 | (n >> 11 & 1) << 20 | (n >> 12 & 255) << 12
}

pub(crate) fn assemble(text: &str, operands: &[Operand], regs: &[Reg], consts: &[(String, i64)]) -> R<(Vec<u8>, Seen)> {
    let lines = lines(text)?;
    let labels: Vec<String> = lines.iter().filter_map(|l| if let [(Tok::Word(w), _), (Tok::Sign(':'), _), ..] = &l[..] { Some(w.clone()) } else { None }).collect();
    let mut p = Reader { operands, regs, labels, seen: Seen::new() };
    let mut out: Vec<Piece> = vec![];
    for toks in &lines {
        let mut l = Line::new(toks, consts);
        while let (Tok::Word(w), Tok::Sign(':')) = (l.peek(), l.after(1)) {
            if out.iter().any(|p| matches!(p, Piece::Label(o) if o == w)) {
                return bad(l.at(), format!("the label `{w}` is set twice"));
            }
            out.push(Piece::Label(w.clone()));
            l.bump();
            l.bump();
            p.seen.jumps = true;
        }
        if l.over() {
            continue;
        }
        let at = l.at();
        let Some(name) = l.word() else { return bad(at, "expected an instruction") };
        l.bump();
        match name {
            ".word" | ".long" | ".insn" => {
                p.seen.raw = true;
                loop {
                    let at = l.at();
                    let n = l.number()? as u32;
                    if n & 3 != 3 {
                        return bad(at, "an instruction of 32 bits ends in the bits 11");
                    }
                    out.push(Piece::Word(n));
                    if !l.eat(',') {
                        break;
                    }
                }
            }
            "ret" | "jr" | "tail" | "mret" | "sret" => return bad(at, format!("`{name}` would leave the function around the assembly; end at the last line instead")),
            "li" => {
                let d = p.written(&mut l, File::General)?;
                l.expect(',')?;
                let mut words = vec![];
                put_number(&mut words, d, l.number()?);
                out.extend(words.into_iter().map(Piece::Word));
            }
            "lla" => {
                let reg = p.written(&mut l, File::General)?;
                l.expect(',')?;
                let to = p.label(&mut l)?;
                out.push(Piece::Address { reg, to });
            }
            _ => {
                let bare = [".aqrl", ".aq", ".rl"].iter().zip([3u32, 2, 1]).find_map(|(s, bits)| Some((name.strip_suffix(s)?, bits)));
                let (known, order) = match bare.and_then(|(n, bits)| Some((table().get(n)?, bits))) {
                    Some((forms, bits)) if forms[0].operands.ends_with('q') => (Some(forms), bits),
                    _ => (table().get(name), 0),
                };
                let Some(forms) = known else { return bad(at, format!("`{name}` is not an instruction known here")) };
                let given = if l.over() { 0 } else { 1 + toks.iter().skip(1).filter(|t| t.0 == Tok::Sign(',')).count() };
                let takes = |f: &Form| f.operands.chars().filter(|c| *c != 'q').count();
                let Some(f) = forms.iter().find(|f| takes(f) == given || f.operands.ends_with('r') && takes(f) == given + 1) else {
                    let n = takes(&forms[0]);
                    return bad(at, format!("`{name}` takes {n} operand{}", if n == 1 { "" } else { "s" }));
                };
                let mut piece = p.form(&mut l, f, at)?;
                if let Piece::Word(w) = &mut piece {
                    *w |= order << 25;
                    if matches!(name, "jal" | "jalr") && *w >> 7 & 31 == 0 {
                        return bad(at, format!("`{name}` would leave the function around the assembly; end at the last line instead"));
                    }
                }
                if matches!(name, "jal" | "jalr") {
                    if given == 1 {
                        p.seen.changed.push((RA, at));
                        p.seen.implied.push((if name == "jal" { "jal" } else { "jalr" }, RA, at));
                    }
                    p.seen.stack.get_or_insert(at);
                }
                if name == "ecall" {
                    p.seen.changed.push((A0, at));
                    p.seen.implied.push(("ecall", A0, at));
                }
                let of = |all: &str| f.operands.chars().any(|c| all.contains(c));
                if of("lmaq") && !matches!(name, "jalr") {
                    p.seen.memory.get_or_insert(at);
                    if of("ma") && !name.starts_with("lr.") {
                        p.seen.writes.get_or_insert(at);
                    }
                }
                p.seen.apart |= name.starts_with("sc.") || name.starts_with("amocas");
                if beyond_registers(name) {
                    p.seen.system.get_or_insert(at);
                }
                out.push(piece);
            }
        }
        if !l.over() {
            return bad(l.at(), "expected the end of the line");
        }
    }
    if let Some((_, at)) = p.seen.changed.iter().find(|c| c.0 == SP) {
        p.seen.stack.get_or_insert(*at);
    }
    let mut starts = vec![];
    let mut at = 0i64;
    for piece in &out {
        starts.push(at);
        at += match piece {
            Piece::Label(_) => 0,
            Piece::Address { .. } => 8,
            _ => 4,
        };
    }
    let mut o = vec![];
    for (piece, start) in out.iter().zip(&starts) {
        let distance = |to: &str| starts[out.iter().position(|p| matches!(p, Piece::Label(l) if l == to)).unwrap()] - start;
        let near = |by: i64, bits: u32, at: u32| if (-(1 << bits)..1 << bits).contains(&by) { Ok(by) } else { bad(at, "the label is too far away for this jump") };
        let word = match piece {
            Piece::Label(_) => continue,
            Piece::Word(w) => *w,
            Piece::Branch { word, to, at } => word | branch(near(distance(to), 12, *at)?),
            Piece::Jump { word, to, at } => word | jump(near(distance(to), 20, *at)?),
            Piece::Address { reg, to } => {
                let by = distance(to);
                let low = by << 52 >> 52;
                o.extend_from_slice(&(AUIPC | reg << 7 | (by - low) as u32).to_le_bytes());
                ADDI | reg << 7 | reg << 15 | (low as u32) << 20
            }
        };
        o.extend_from_slice(&word.to_le_bytes());
    }
    Ok((o, p.seen))
}
