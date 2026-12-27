#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

mod common;
use common::{agree, compile_all, valid};
use dream_cpu::Cpu;
use dream_ir::Sym;
use dream_ir::parse::parse_module;
use dream_obj::RelocTarget;

const STEPS: &str = "
sig 0 (i64, i64) chain -> i64
func @add(v0: i64, v1: i64) chain -> i64 {
b0:
  v2 = inttoptr.ptr v0
  v3 = load.i64 v2 + 8 align 8
  v4 = inttoptr.ptr v1
  v5 = addr v4 + v3*8
  v6 = load.i32 v4 + 0 align 4
  v7 = load.i32 v5 + 0 align 4
  v8, v9 = ovf.sadd v6, v7
  br v9, b1, b2
b1:
  tailcall @large(v0, v1)
b2:
  store v8, v4 + 0 align 4
  v10 = iconst.i64 16
  v11 = add v0, v10
  v13 = load.ptr v2 + 16 align 8
  tailcall v13:sig0(v11, v1)
}
func @large(v0: i64, v1: i64) chain -> i64 noinline {
b0:
  v2 = iconst.i64 -1
  ret v2
}
func @last(v0: i64, v1: i64) chain -> i64 {
b0:
  v2 = inttoptr.ptr v1
  v3 = load.i32 v2 + 0 align 4
  v4 = zext.i64 v3
  ret v4
}
func @main(v0: ptr) -> i64 {
b0:
  v1 = funcaddr @add
  v2 = funcaddr @last
  v3 = iconst.i64 1
  v4 = iconst.i32 2147483600
  v5 = iconst.i32 FIRST
  store v1, v0 + 0 align 8
  store v3, v0 + 8 align 8
  store v1, v0 + 16 align 8
  store v3, v0 + 24 align 8
  store v2, v0 + 32 align 8
  store v5, v0 + 64 align 4
  store v4, v0 + 72 align 4
  v6 = ptrtoint.i64 v0
  v7 = iconst.i64 64
  v8 = add v6, v7
  v9 = call v1:sig0(v6, v8)
  store v3, v0 + 0 align 8
  store v3, v0 + 16 align 8
  store v3, v0 + 32 align 8
  ret v9
}
";

#[test]
fn a_handler_goes_on_in_a_straight_line_where_nothing_overflows() {
    for first in ["-2147483600", "40", "-5"] {
        let m = parse_module(&STEPS.replace("FIRST", first)).unwrap();
        valid(&m);
        agree(m.clone(), m.find("main").unwrap(), vec![0; 1024]).unwrap();
    }
    let m = parse_module(&STEPS.replace("FIRST", "1")).unwrap();
    let code = compile_all(&m, Cpu::baseline(), 0)[m.find("add").unwrap().0 as usize].clone().unwrap();
    let at = |what: &[u8]| code.bytes.windows(what.len()).position(|w| w == what);
    let next = at(&[0x48, 0x83, 0xc3, 0x10, 0xff, 0x23]).unwrap_or_else(|| panic!("{:02x?}", code.bytes));
    let large = at(&[0x0f, 0x80]).unwrap_or_else(|| panic!("{:02x?}", code.bytes));
    assert!(large < next && next + 6 == code.bytes.len(), "{:02x?}", code.bytes);
    assert!(code.relocs.iter().any(|r| r.offset as usize == large + 2 && r.target == RelocTarget::Sym(Sym::Func(m.find("large").unwrap()))), "{:?}", code.relocs);
}

#[test]
fn loads_of_a_handler_start_in_both_halves_of_what_forwards_stores() {
    let loads = (0..8).map(|k| format!("  v{} = addr v0 + v{}*8\n  v{} = load.i64 v{} + 0 align 8\n", 10 + 2 * k, if k == 0 { 1 } else { 9 + 2 * k }, 11 + 2 * k, 10 + 2 * k)).collect::<String>();
    let text = format!("func @step(v0: ptr, v1: i64) chain -> i64 {{\nb0:\n{loads}  ret v25\n}}\nfunc @main(v0: ptr) -> i64 {{\nb0:\n  v1 = iconst.i64 3\n  v2 = call @step(v0, v1)\n  ret v2\n}}\n");
    let m = parse_module(&text).unwrap();
    valid(&m);
    agree(m.clone(), m.find("main").unwrap(), (0..1024).map(|k| if k % 8 == 0 { (k / 8 * 7 % 128) as u8 } else { 0 }).collect()).unwrap();
    for (name, spreads) in [("znver5", true), ("skylake", false)] {
        let code = compile_all(&m, Cpu::named(name).unwrap(), 0)[m.find("step").unwrap().0 as usize].clone().unwrap();
        let (mut at, mut halves, mut padded) = (0, [0, 0], 0);
        while at < code.bytes.len() as u32 {
            let d = dream_x64::decode::decode(&code.bytes, at).unwrap();
            if d.to_string().contains("*8]") {
                halves[((at ^ at >> 1) & 1) as usize] += 1;
            }
            padded += (code.bytes[at as usize] == 0x3e) as usize;
            at = d.end();
        }
        assert_eq!(halves[0] + halves[1], 8, "{:02x?}", code.bytes);
        assert!(if spreads { halves == [4, 4] } else { padded == 0 }, "{name}: {halves:?} {:02x?}", code.bytes);
    }
}

#[test]
fn the_jumps_of_handlers_tell_whether_they_go_on_or_elsewhere() {
    let kind_of_last = |code: &dream_obj::Code| {
        let (mut at, mut last) = (0, None);
        while at < code.bytes.len() as u32 {
            let d = dream_x64::decode::decode(&code.bytes, at).unwrap();
            if code.bytes[at as usize..].iter().find(|b| !matches!(b, 0x3e | 0x40..=0x4f)) == Some(&0xff) {
                last = Some((d.end() - 1) / 4 % 4);
            }
            at = d.end();
        }
        last.unwrap_or_else(|| panic!("no jump to the next handler: {:02x?}", code.bytes))
    };
    let ways = [
        ("  v41 = add v2, v40\n", Some(true)),
        ("  v41 = iconst.i64 3\n", Some(false)),
        ("  v41 = lshr v3, v40\n", Some(false)),
        ("  v44 = load.i64 v0 + 8 align 8\n  v41 = add v2, v44\n", Some(false)),
        ("  v41 = load.i64 v1 + 200 align 8\n", None),
        ("  v44 = addr v0 + v2*8\n  v41 = load.i64 v44 + 0 align 8\n", None),
    ];
    for (place, goes_on) in ways {
        let kinds: Vec<u32> = (0..12)
            .map(|size| {
                let work: String = (0..size).map(|k| format!("  v{} = add v{}, v{}\n", 21 + k, 20 + k, 10 + k % 2)).collect();
                let text = format!(
                    "sig 0 (ptr, ptr, i64, i64) chain -> i64
func @step(v0: ptr, v1: ptr, v2: i64, v3: i64) chain -> i64 {{
b0:
  v10 = load.i64 v1 + 8 align 8
  v11 = iconst.i64 77777
  v20 = load.i64 v1 + 0 align 8
{work}  store v{}, v1 + 0 align 8
  v40 = iconst.i64 1
{place}  v42 = addr v0 + v41*8
  v43 = load.i64 v42 + 0 align 8
  v45 = addr v1 + v43*8
  v46 = load.ptr v45 + 512 align 8
  tailcall v46:sig0(v0, v1, v41, v43)
}}
",
                    20 + size
                );
                let m = parse_module(&text).unwrap();
                valid(&m);
                let code = compile_all(&m, Cpu::baseline(), 0)[0].clone().unwrap();
                assert!(code.align_log2 >= 4);
                kind_of_last(&code)
            })
            .collect();
        let expected = match goes_on {
            Some(true) => kinds.iter().all(|k| *k != 0) && kinds.iter().any(|k| *k != kinds[0]),
            Some(false) => kinds.iter().all(|k| *k == 0),
            None => (0..4).filter(|k| kinds.contains(k)).count() > 2,
        };
        assert!(expected, "{place}{kinds:?}");
    }
}
