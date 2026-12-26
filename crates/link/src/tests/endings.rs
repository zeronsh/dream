use super::*;
use dream_x64::abi::Reg;
use dream_x64::asm::{Alu, Asm, Cond, Label, Mem, Sz};

const FUNCTIONS: u32 = 24;
const KEPT: [Reg; 5] = [Reg::RBX, Reg::RBP, Reg::R12, Reg::R13, Reg::R14];

struct Dice(u64);
impl Dice {
    fn below(&mut self, n: u32) -> u32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as u32
    }
}

struct Frame {
    saved: usize,
    room: i32,
}

fn leave(a: &mut Asm, frame: &Frame) {
    if frame.room > 0 {
        a.alu_imm(Alu::Add, Sz::Q, Reg::RSP, frame.room);
    }
    KEPT[..frame.saved].iter().rev().for_each(|r| a.pop(*r));
}

fn some_steps(a: &mut Asm, d: &mut Dice) {
    for _ in 0..d.below(4) {
        match d.below(4) {
            0 => a.alu_imm(Alu::Add, Sz::D, Reg::RAX, 1 + d.below(3) as i32),
            1 => a.lea(Sz::D, Reg::RAX, Mem::base(Reg::RAX, 1000 + d.below(3) as i32)),
            2 => a.lea(Sz::D, Reg::RAX, Mem::index(Reg::RAX, 2, d.below(3) as i32)),
            _ => a.alu_imm(Alu::Xor, Sz::D, Reg::RAX, 0x1234 + d.below(2) as i32),
        }
    }
}

fn function(me: u32, d: &mut Dice) -> Code {
    let mut a = Asm::default();
    a.knows_starts = true;
    let frame = Frame { saved: d.below(5) as usize, room: 8 * d.below(3) as i32 };
    let span = |d: &mut Dice| Span::new(1 + d.below(200), 201);
    a.line(span(d));
    KEPT[..frame.saved].iter().for_each(|r| a.push(*r));
    if frame.room > 0 {
        a.alu_imm(Alu::Sub, Sz::Q, Reg::RSP, frame.room);
    }
    let blocks: Vec<Label> = (0..1 + d.below(5)).map(|_| a.label()).collect();
    let trap = a.label();
    for (k, b) in blocks.iter().enumerate() {
        a.bind(*b);
        a.line(span(d));
        some_steps(&mut a, d);
        if let Some(later) = blocks[k + 1..].get(d.below(4) as usize) {
            a.alu_imm(Alu::Cmp, Sz::D, Reg::RAX, 1500 + d.below(1000) as i32);
            a.jcc([Cond::B, Cond::E, Cond::A][d.below(3) as usize], *later);
        }
        if d.below(4) == 0 {
            a.alu_imm(Alu::Cmp, Sz::D, Reg::RAX, 0x7fff_0000 + k as i32);
            a.jcc(Cond::E, trap);
        }
        if me + 1 < FUNCTIONS && d.below(3) == 0 {
            a.call(Sym::Func(FuncId(me + 1 + d.below(FUNCTIONS - me - 1))));
            a.wall();
        }
        a.line(span(d));
        some_steps(&mut a, d);
        leave(&mut a, &frame);
        if me + 1 < FUNCTIONS && d.below(3) == 0 {
            a.jmp_sym(Sym::Func(FuncId(me + 1 + d.below((FUNCTIONS - me - 1).min(3)))));
        } else {
            a.ret();
        }
        a.ends_here();
    }
    a.bind(trap);
    a.trap(TrapCode::Bounds, Span::new(3, 4));
    a.finish(true)
}

fn main_of() -> Code {
    let mut a = Asm::default();
    a.mov_imm(Reg::RAX, 7);
    for f in 1..FUNCTIONS {
        a.call(Sym::Func(FuncId(f)));
        a.alu_imm(Alu::Add, Sz::D, Reg::RAX, f as i32);
    }
    a.lea(Sz::D, Reg::RDI, Mem::base(Reg::RAX, 0));
    a.shift_imm(dream_x64::asm::Shift::Shr, Sz::D, Reg::RAX, 11);
    a.alu(Alu::Add, Sz::D, Reg::RDI, Reg::RAX);
    a.mov_imm(Reg::RAX, 231);
    a.syscall();
    a.finish(true)
}

fn program(seed: u64) -> Case {
    let mut d = Dice(seed);
    let mut c = Case::default();
    c.sources.add("a.dream", "a", "line\n".repeat(60));
    for f in 0..FUNCTIONS {
        let id = c.function(&format!("f{f}"), &[]);
        *c.at(id) = if f == 0 { main_of() } else { function(f, &mut d) };
    }
    c
}

#[test]
fn programs_that_share_their_endings_do_the_same() {
    let mut saved = 0;
    for seed in 0..150 {
        let c = program(seed);
        let apart = Options { relax: false, ..Options::default() };
        assert_eq!(c.run(), c.run_with(apart), "seed {seed}");
        let pieces = Pieces::new(&c.program(Target::host()), false);
        let size = |code: &[Option<Code>]| code.iter().flatten().map(|c| c.bytes.len()).sum::<usize>();
        for across in [false, true] {
            let program = c.program(Target::host());
            let Some(cut) = crate::endings::shared(&program, &pieces, across).unwrap() else { continue };
            let mut shared = c.code.clone();
            cut.iter().for_each(|(f, code)| shared[f.0 as usize] = Some(code.clone()));
            let whole = Program { code: &shared, ..c.program(Target::host()) };
            let program = Program { cut: &cut, ..program };
            for options in [apart, Options { debug_info: true, ..apart }] {
                let made = |p: &Program<'_>, pieces: &Pieces| crate::link_pieces(p, pieces, options).unwrap();
                let anew = made(&whole, &Pieces::new(&whole, options.debug_info));
                assert!(made(&program, &Pieces::new(&c.program(Target::host()), options.debug_info).with_cuts(&program)) == anew, "seed {seed}");
            }
            saved += size(&c.code) - size(&shared);
            let begins_with_jump = |r: &Reloc| matches!(r.target, RelocTarget::Sym(Sym::Func(f)) if r.addend > -4 && matches!(shared[f.0 as usize].as_ref().unwrap().bytes[(r.addend + 4) as usize], 0xe9 | 0xeb));
            assert!(!shared.iter().flatten().flat_map(|c| &c.relocs).any(begins_with_jump), "seed {seed}");
            for (old, new) in c.code.iter().flatten().zip(shared.iter().flatten()) {
                assert_eq!(old.traps.len(), new.traps.len());
                assert!(new.traps.iter().all(|t| new.bytes[t.0 as usize..].starts_with(&[0x0f, 0x0b])));
                assert!(new.lines.is_sorted_by_key(|l| l.0) && new.lines.iter().all(|l| (l.0 as usize) < new.bytes.len()));
                let line_at = |c: &Code, p: u32| c.lines.iter().rfind(|l| l.0 <= p).map(|l| l.1);
                assert!(old.traps.iter().zip(&new.traps).all(|(a, b)| line_at(old, a.0) == line_at(new, b.0)));
            }
        }
    }
    assert!(saved > 10_000, "{saved}");
}
