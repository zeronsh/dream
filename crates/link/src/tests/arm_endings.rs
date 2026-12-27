use super::*;
use dream_a64::op::{Cond, Width};
use dream_a64::{Asm, Encode, Reg};
use dream_obj::{Label, distance_in};

const FUNCTIONS: u32 = 24;
const RET: u32 = 0xd65f_03c0;

struct Dice(u64);
impl Dice {
    fn below(&mut self, n: u32) -> u32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as u32
    }
}

fn some_steps(a: &mut Asm, d: &mut Dice, most: u32) {
    (0..d.below(most)).for_each(|_| a.word(0x9100_0000 | d.below(3) << 10));
}

fn function(me: u32, d: &mut Dice) -> Code {
    let mut a = Asm::default();
    a.goes_straight = d.below(2) == 0;
    let another = |d: &mut Dice| Sym::Func(FuncId(me + 1 + d.below((FUNCTIONS - me - 1).min(3))));
    let blocks: Vec<Label> = (0..1 + d.below(6)).map(|_| a.label()).collect();
    let trap = a.label();
    let first = a.label();
    a.bind(first);
    for (k, b) in blocks.iter().enumerate() {
        a.bind(*b);
        a.line(Span::new(1 + d.below(200), 201));
        some_steps(&mut a, d, 4);
        for _ in 0..d.below(3) {
            let to = blocks[k + 1..].get(d.below(5) as usize).copied().unwrap_or(trap);
            match d.below(4) {
                0 => a.b_if([Cond::Eq, Cond::Ne][d.below(2) as usize], to),
                1 => a.cbnz(Width::X, Reg::X3, to),
                2 => a.tbz(Reg::X4, d.below(64), to),
                _ => a.cbz(Width::W, Reg::X5, if k > 0 { blocks[k - 1] } else { first }),
            }
        }
        if me + 1 < FUNCTIONS && d.below(3) == 0 {
            a.bl_sym(another(d));
            a.wall();
        }
        some_steps(&mut a, d, 7);
        match d.below(5) {
            0 if me + 1 < FUNCTIONS => a.b_sym(another(d)),
            1 if k + 1 < blocks.len() => {
                a.b(blocks[k + 1 + d.below((blocks.len() - k - 1) as u32) as usize]);
                continue;
            }
            _ => a.ret(),
        }
        a.ends_here();
        a.share_end(*b, false, *b);
    }
    a.bind(trap);
    a.trap(TrapCode::Bounds, Span::new(3, 4));
    a.finish()
}

fn way(code: &[Option<Code>], f: u32, seed: u64, takes_shortcuts: bool) -> Vec<u32> {
    let mut d = Dice(seed);
    let (mut told, mut callers, mut at) = (vec![], vec![], (f, 0));
    while told.len() < 400 {
        let c = code[at.0 as usize].as_ref().unwrap();
        let word = u32::from_le_bytes(c.bytes[at.1 as usize..][..4].try_into().unwrap());
        let next = (at.0, at.1 + 4);
        let known = c.relocs.iter().find(|r| r.offset == at.1).map(|r| {
            let RelocTarget::Sym(Sym::Func(to)) = r.target else { panic!("a branch to a function") };
            (r.kind, (to.0, r.addend as u32))
        });
        let Some((low, bits)) = distance_in(word) else {
            told.push(word);
            at = if word == RET { callers.pop().unwrap_or((u32::MAX, 0)) } else { next };
            if at.0 == u32::MAX || word >> 21 == 0x6a1 || c.traps.iter().any(|t| t.0 + 4 == next.1) {
                break;
            }
            continue;
        };
        let distance = (word << (32 - low - bits)) as i32 >> (32 - bits);
        let inside = (at.0, at.1.wrapping_add_signed(distance * 4));
        let to = match known {
            Some((kind, to)) if !kind.is_shortcut() || takes_shortcuts => to,
            _ => inside,
        };
        if bits == 26 {
            if word >> 31 != 0 {
                callers.push(next);
            }
            at = to;
        } else {
            told.push(word & !(((1 << bits) - 1) << low));
            at = if d.below(2) == 0 { to } else { next };
        }
    }
    told
}

#[test]
fn functions_that_share_their_endings_on_arm_do_the_same() {
    let (mut saved, mut shortcuts, mut archived) = (0, 0, 0);
    for seed in 0..600 {
        let mut d = Dice(seed);
        let mut c = Case::default();
        c.sources.add("a.dream", "a", "line\n".repeat(60));
        for f in 0..FUNCTIONS {
            let id = c.function(&format!("f{f}"), &[]);
            *c.at(id) = function(f, &mut d);
        }
        for f in 1..FUNCTIONS {
            c.at(FuncId(0)).callees.push(FuncId(f));
        }
        let program = c.program(Target::A64_LINUX);
        let pieces = Pieces::new(&program, false);
        let archive = |relax: bool| link_archive(&program, &pieces, Options { relax, ..Options::default() }).unwrap().len();
        archived += archive(false) - archive(true);
        for across in [false, true] {
            let Some(cut) = crate::endings::shared(&program, &pieces, across).unwrap() else { continue };
            let mut shared = c.code.clone();
            cut.iter().for_each(|(f, code)| shared[f.0 as usize] = Some(code.clone()));
            for f in 0..FUNCTIONS {
                for (dice, takes_shortcuts) in (0..12).map(|k| (seed * 12 + k, k % 2 == 0)) {
                    assert_eq!(way(&c.code, f, dice, takes_shortcuts), way(&shared, f, dice, takes_shortcuts), "seed {seed}, function {f}");
                }
            }
            let size = |code: &[Option<Code>]| code.iter().flatten().map(|c| c.bytes.len()).sum::<usize>();
            saved += size(&c.code) - size(&shared);
            for (old, new) in c.code.iter().flatten().zip(shared.iter().flatten()) {
                assert_eq!(old.traps.len(), new.traps.len());
                assert!(new.relocs.is_sorted_by(|a, b| a.offset < b.offset) && new.lines.is_sorted_by_key(|l| l.0));
                let line_at = |c: &Code, p: u32| c.lines.iter().rfind(|l| l.0 <= p).map(|l| l.1);
                assert!(old.traps.iter().zip(&new.traps).all(|(a, b)| line_at(old, a.0) == line_at(new, b.0)));
                shortcuts += new.relocs.iter().filter(|r| r.kind.is_shortcut() && r.addend != 0).count();
            }
            let program = Program { cut: &cut, ..c.program(Target::A64_LINUX) };
            crate::link_pieces(&program, &pieces.with_cuts(&program), Options { relax: false, ..Options::default() }).unwrap();
        }
    }
    assert!(archived > 10_000, "{archived}");
    assert!(saved > 10_000 && shortcuts > 20, "{saved} {shortcuts}");
}
