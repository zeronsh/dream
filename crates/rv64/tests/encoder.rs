mod common;
use common::{Rng, objdump};
use dream_obj::RelocTarget;
use dream_rv64::compress::{compress, expand};
use dream_rv64::decode::{decode, disassemble, find};
use dream_rv64::op::*;
use dream_rv64::{Asm, Encode, Reg, imm};

const TIMES: usize = 40;

fn random(form: &Form, r: &mut Rng) -> u32 {
    loop {
        let mut w = form.bits & form.mask | r.next() as u32 & !form.mask;
        if form.args.contains('m') && !matches!(w >> 12 & 7, 0..=4 | 7) {
            continue;
        }
        if form.args == "f" && (w >> 24 & 15 == 0 || w >> 20 & 15 == 0) {
            continue;
        }
        if form.args.contains('c') {
            w = w & 0xf_ffff | [0xc00, 0xc01, 0xc02, 1, 2, 3][r.below(6) as usize] << 20;
        }
        if form.args.ends_with('a') {
            w &= !(1 << 21);
        }
        if form.args.ends_with('p') {
            w &= !(1 << 8);
        }
        if form.args.ends_with('u') && w >> 12 == 0 {
            continue;
        }
        if form.args.ends_with(['M', 'N']) && w >> 25 & 1 == 0 && w >> 7 & 31 == 0 {
            continue;
        }
        if form.args.ends_with('k') {
            w &= !(1 << 25 | 3 << 28);
            if w >> 20 & 7 == 4 {
                continue;
            }
        }
        if std::ptr::eq(find(w).unwrap(), form) {
            return w;
        }
    }
}

#[test]
fn every_form_reads_as_objdump_reads_it() {
    let mut r = Rng(1);
    let words: Vec<u32> = FORMS.iter().flat_map(|f| (0..if f.args.is_empty() { 1 } else { TIMES }).map(|_| random(f, &mut r)).collect::<Vec<_>>()).collect();
    let text: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let Some(lines) = objdump("forms", &text, false) else { return };
    assert_eq!(lines.len(), words.len());
    for (k, (w, line)) in words.iter().zip(lines).enumerate() {
        let line = if line == "fence w, 0" { "pause" } else { line.trim_end_matches(", dyn") };
        assert_eq!(decode(*w, k as u64 * 4).unwrap(), line, "{w:08x}");
    }
}

#[test]
fn a_short_form_reads_as_the_long_one() {
    let mut r = Rng(2);
    let mut pairs: Vec<(u32, u16)> = vec![];
    let forms: Vec<&Form> = FORMS.iter().filter(|f| !f.args.contains(['p', 'a', 'm', 'f', 'c', 'b'])).collect();
    let near = |r: &mut Rng, at: u32| (8 + r.below(8)) << at;
    for form in forms {
        for k in 0..4000 {
            let mut w = random(form, &mut r);
            if k % 4 != 0 {
                let d = near(&mut r, 7);
                w = w & !(31 << 7 | 31 << 15) | d | if k % 4 == 1 { d << 8 } else if k % 4 == 2 { near(&mut r, 15) } else { 2 << 15 };
                if k % 3 == 0 || form.args.contains('t') || form.args.contains('T') {
                    w = w & !(31 << 20) | near(&mut r, 20);
                }
                if form.args.contains(['i', 'o']) {
                    w = w & 0xf_ffff | (((r.below(64) as i32 - 24) << r.below(5)) as u32) << 20;
                }
                if form.args.contains('q') {
                    w = w & 0x01ff_f07f | imm::store_field(r.below(32) as i32 * (1 << r.below(4)));
                }
                if form.args.contains('u') {
                    w = w & 0xfff | ((r.below(64) as i32 - 32) as u32) << 12;
                }
                w = form.bits & form.mask | w & !form.mask;
            }
            if let Some(c) = compress(w, true) {
                pairs.push((w, c));
            }
        }
    }
    assert!(pairs.len() > 20_000);
    let mut kinds: Vec<u16> = pairs.iter().map(|p| p.1 & 0xe003 | if p.1 & 0xe003 == 0x8001 { p.1 & 0x0c60 } else { 0 }).collect();
    kinds.sort_unstable();
    kinds.dedup();
    assert!(kinds.len() > 30, "{}", kinds.len());
    for &(w, c) in &pairs {
        let back = expand(c).unwrap_or_else(|| panic!("{c:04x} of {w:08x} expands to nothing"));
        let same = back == w || {
            let adds = |w: u32| w & 0xfe00_707f == ADD.0 && w >> 15 & 31 != 0 && w >> 20 & 31 != 0;
            let swapped = |w: u32| w & !(31 << 15 | 31 << 20) | (w >> 20 & 31) << 15 | (w >> 15 & 31) << 20;
            let copies = w & 0xfe0f_f07f == ADD.0 && back == ADDI.0 | w & 31 << 7 | (w >> 20 & 31) << 15;
            let commutes = [XOR.0, OR.0, AND.0, ADDW.0, MUL.0].contains(&(w & 0xfe00_707f));
            copies || (adds(w) || commutes) && back == swapped(w)
        };
        assert!(same, "{w:08x} became {c:04x}, which is {back:08x}");
    }
    let text: Vec<u8> = pairs.iter().flat_map(|p| p.1.to_le_bytes()).collect();
    let Some(lines) = objdump("short", &text, true) else { return };
    let long: Vec<u8> = pairs.iter().flat_map(|p| expand(p.1).unwrap().to_le_bytes()).collect();
    let want = objdump("long", &long, true).unwrap();
    assert_eq!(lines.len(), pairs.len());
    for (k, (line, want)) in lines.iter().zip(&want).enumerate() {
        assert_eq!(line, want, "{:04x} of {:08x}", pairs[k].1, pairs[k].0);
    }
}

#[test]
fn every_short_form_expands_and_shrinks_again() {
    let mut met = 0;
    for c in 1..=u16::MAX {
        if c & 3 == 3 {
            continue;
        }
        let Some(w) = expand(c) else { continue };
        let Some(back) = compress(w, true) else {
            assert!(matches!(w & 0x7f, 0x63 | 0x6f) || w >> 7 & 31 == 0 || w & 0xfc00_707f == SLLI.0 || w == 0x13 || w >> 20 & 63 == 0, "{c:04x} is {w:08x}, which stays long");
            continue;
        };
        met += 1;
        assert_eq!(expand(back), Some(w), "{c:04x} is {w:08x}, which becomes {back:04x}");
    }
    assert!(met > 30_000, "{met}");
}

#[test]
fn jumps_take_the_room_their_distance_asks_for() {
    let mut r = Rng(3);
    for round in 0..60u32 {
        let mut a = Asm::default();
        let n = 30 + r.below(60) as usize;
        let labels: Vec<_> = (0..n).map(|_| a.label()).collect();
        let mut jumps = vec![];
        for (k, l) in labels.iter().enumerate() {
            a.bind(*l);
            for _ in 0..r.below([8, 40, 300, 3000][round as usize % 4]) {
                if r.below(2) == 0 { a.rrr(ADD, Reg::A0, Reg::A0, Reg::A1) } else { a.rrr(SUB, Reg::T0, Reg::A0, Reg::A1) }
            }
            let to = r.below(n as u32) as usize;
            jumps.push((k, to));
            match r.below(3) {
                0 => a.j(labels[to]),
                1 => a.branch(BNE, Reg::A3, Reg::ZERO, labels[to]),
                _ => a.branch(BLTU, Reg::T3, Reg::A0, labels[to]),
            }
            a.address(Reg::A1, RelocTarget::Rodata(0), k as i64);
            a.lines.push((a.pos(), dream_base::Span::new(k as u32 + 1, k as u32 + 2)));
        }
        let code = a.finish();
        assert_eq!(code.relocs.len(), n);
        let lines = disassemble(&code.bytes);
        let at = |k: usize| if k == 0 { 0 } else { code.lines[k - 1].0 };
        for (k, to) in jumps {
            let end = code.relocs[k].offset;
            let i = lines.partition_point(|l| l.0 < end) - 1;
            let far = i > 0 && lines[i].1.starts_with("jal") && lines[i - 1].1.starts_with(['b']) && lines[i - 1].1.ends_with(&format!(" {end:#x}"));
            assert!(lines[i].1.ends_with(&format!(" {:#x}", at(to))), "{} does not go to {:#x}, far: {far}", lines[i].1, at(to));
        }
        if let Some(dumped) = objdump(&format!("jumps{round}"), &code.bytes, true) {
            assert_eq!(dumped.len(), lines.len());
        }
    }
}

#[test]
fn a_function_carries_its_tables_and_constants() {
    let mut a = Asm::default();
    let (x, y) = (a.label(), a.label());
    a.load_constant(Reg::f(10), &1.5f64.to_le_bytes(), Reg::T6);
    a.load_constant(Reg::f(11), &1.5f64.to_le_bytes(), Reg::T6);
    a.load_constant(Reg::f(11), &2.5f32.to_le_bytes(), Reg::T6);
    let table = a.table([x, y, x].into_iter());
    a.jump_through(table, Reg::A0, false);
    a.bind(x);
    a.ret();
    a.bind(y);
    a.trap(dream_ir::TrapCode::Bounds, dream_base::Span::NONE);
    let code = a.finish();
    assert_eq!(code.rodata.len(), 8 + 4 + 12);
    assert_eq!(code.rodata_relocs.iter().map(|r| (r.offset, r.addend, r.target)).collect::<Vec<_>>(), {
        let end = code.bytes.len() as u32;
        [(12, 0, end - 4), (16, 4, end - 2), (20, 8, end - 4)].map(|(o, by, to)| (o, by, RelocTarget::Code(to)))
    });
    assert_eq!(code.traps[0].0 as usize, code.bytes.len() - 2);
}
