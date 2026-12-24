use dream_base::Span;
use dream_ir::{FuncId, GlobalId, Sym, TrapCode};
use dream_obj::{Code, RelocKind, RelocTarget};
use dream_rv64::compress::{distance_of, expand};
use dream_rv64::decode::instructions;
use dream_rv64::op::*;
use dream_rv64::{Asm, Encode, Reg, relax};

fn next(state: &mut u64) -> u32 {
    *state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
    (*state >> 33) as u32
}

fn function(seed: u64) -> Code {
    let mut state = seed;
    let mut a = Asm::default();
    let labels: Vec<_> = (0..12).map(|_| a.label()).collect();
    for l in &labels {
        a.bind(*l);
        for _ in 0..next(&mut state) % 40 {
            let to = labels[next(&mut state) as usize % labels.len()];
            match next(&mut state) % 11 {
                0 | 1 => a.call_sym(Sym::Func(FuncId(next(&mut state) % 4))),
                2 => a.jump_sym(Sym::Func(FuncId(next(&mut state) % 4))),
                3 => a.address(Reg::A0, RelocTarget::Sym(Sym::Global(GlobalId(0))), 8),
                4 => a.address_of(Reg::A1, to),
                5 => a.j(to),
                6 => a.branch(BNE, Reg::A0, Reg::ZERO, to),
                7 => a.branch(BLTU, Reg::T0, Reg::S3, to),
                8 => a.trap(TrapCode::Bounds, Span::new(next(&mut state) % 99, 100)),
                9 => a.put(&[0x0000_0a63u32, 0x0000_0063].map(u32::to_le_bytes).concat()),
                _ => a.rri(ADDI, Reg::A0, Reg::A0, 1),
            }
            a.line(Span::new(next(&mut state) % 9, 100));
        }
    }
    a.table(labels.into_iter());
    a.finish()
}

fn is_near(f: u32) -> bool {
    f % 2 == 0
}

#[test]
fn near_calls_take_one_instruction_and_everything_else_keeps_its_meaning() {
    for seed in 0..300 {
        let old = function(seed);
        let new = relax(&old, |r| matches!(r.target, RelocTarget::Sym(Sym::Func(f)) if is_near(f.0)));
        let shorter: Vec<u32> = old.relocs.iter().filter(|r| matches!(r.target, RelocTarget::Sym(Sym::Func(f)) if is_near(f.0))).map(|r| r.offset).collect();
        let Some(new) = new else {
            assert!(shorter.is_empty());
            continue;
        };
        assert_eq!(old.bytes.len() - new.bytes.len(), shorter.len() * 4);
        let mut places = vec![u32::MAX; old.bytes.len() + 1];
        let mut left = instructions(&new.bytes);
        let mut skip = 0;
        let mut found = vec![];
        for (at, w, size) in instructions(&old.bytes) {
            if skip > 0 {
                skip -= 1;
                continue;
            }
            let (to, short, short_size) = left.next().unwrap();
            places[at as usize] = to;
            if shorter.contains(&at) {
                let link = u32::from_le_bytes(old.bytes[at as usize + 4..][..4].try_into().unwrap()) & 0xf80;
                assert_eq!(short, 0x6f | link);
                skip = 1;
                continue;
            }
            assert_eq!(size, short_size);
            let whole = |w: u32| if size == 2 { expand(w as u16).unwrap_or(0) } else { w };
            match (distance_of(whole(w)), distance_of(whole(short))) {
                (Some(a), Some(b)) if !old.whole.iter().any(|r| (r.0..r.1).contains(&at)) => found.push((at.wrapping_add_signed(a), to.wrapping_add_signed(b))),
                _ => assert_eq!(w, short),
            }
        }
        places[old.bytes.len()] = new.bytes.len() as u32;
        assert!(left.next().is_none());
        found.iter().for_each(|(a, b)| assert_eq!(places[*a as usize], *b));
        for (a, b) in old.relocs.iter().chain(&old.rodata_relocs).zip(new.relocs.iter().chain(&new.rodata_relocs)) {
            let is_short = shorter.contains(&a.offset) && a.kind == RelocKind::FarCall;
            assert_eq!(b.kind, if is_short { RelocKind::Jump21 } else { a.kind });
            assert_eq!(b.offset, if a.kind == RelocKind::Pc32 { a.offset } else { places[a.offset as usize] });
            match (a.target, b.target) {
                (RelocTarget::Code(a), RelocTarget::Code(b)) => assert_eq!(places[a as usize], b),
                (a, b) => assert_eq!(a, b),
            }
        }
        old.traps.iter().zip(&new.traps).for_each(|(a, b)| assert_eq!((places[a.0 as usize], a.1, a.2), *b));
        old.lines.iter().zip(&new.lines).for_each(|(a, b)| assert_eq!((places[a.0 as usize], a.1), *b));
        old.whole.iter().zip(&new.whole).for_each(|(a, b)| assert_eq!((places[a.0 as usize], places[a.1 as usize]), *b));
    }
}
