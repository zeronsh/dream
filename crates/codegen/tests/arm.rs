use dream_a64::decode::decode;
use dream_codegen::{Ctx, compile, expand};
use dream_cpu::{Arch, Cpu, Feature};
use dream_interp::diff::Campaign;
use dream_interp::fuzz::{Config, generate};
use dream_ir::parse::parse_module;
use dream_ir::{Function, Inst, Sym, UnOp, verify};
use dream_obj::{Code, Form, RelocKind, RelocTarget, Target};

const SIZES: [(&str, &str); 4] = [("i8", "b"), ("i16", "h"), ("i32", ""), ("i64", "")];
const ORDERS: [&str; 5] = ["relaxed", "acquire", "release", "acqrel", "seqcst"];

fn names(cpu: &str, text: &str) -> Vec<String> {
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap();
    let main = m.find("main").unwrap();
    let cx = Ctx { cpu: Cpu::named(cpu).unwrap(), check: true, target: Target::A64_LINUX, ..Ctx::default() };
    let code = compile(&m, main, m.bodies[main].as_ref().unwrap(), &cx);
    text_of(&code)
}
fn accesses(cpu: &str, ty: &str, line: &str) -> Vec<String> {
    let all = names(cpu, &format!("func @main(v0: ptr, v1: {ty}) -> i64 {{\nb0:\n  {line}\n  v9 = iconst.i64 0\n  ret v9\n}}\n"));
    all.iter().filter(|l| l.contains("[x") || l.starts_with("dmb")).map(|l| l.split(' ').next().unwrap().into()).collect()
}

#[test]
fn atomics_keep_their_order() {
    const RMW: [(&str, &str); 6] = [("add", "ldadd"), ("sub", "ldadd"), ("and", "ldclr"), ("or", "ldset"), ("xor", "ldeor"), ("xchg", "swp")];
    for (ty, size) in SIZES {
        for (cpu, acquires) in [("apple-m1", "ldapr"), ("armv8-a", "ldar")] {
            for (order, name) in [("relaxed", "ldr"), ("acquire", acquires), ("seqcst", "ldar")] {
                assert_eq!(accesses(cpu, ty, &format!("v2 = aload.{ty} v0 {order}")), [format!("{name}{size}")], "{cpu} {order}");
            }
            for (order, name) in [("relaxed", "str"), ("release", "stlr"), ("seqcst", "stlr")] {
                assert_eq!(accesses(cpu, ty, &format!("astore v1, v0 {order}")), [format!("{name}{size}")], "{cpu} {order}");
            }
        }
        for order in ORDERS {
            let (acquires, releases) = (!matches!(order, "relaxed" | "release"), !matches!(order, "relaxed" | "acquire"));
            let suffix = format!("{}{}{size}", if acquires { "a" } else { "" }, if releases { "l" } else { "" });
            let asked = |single: &str| ["ldr".into(), format!("{single}{suffix}"), format!("ld{}xr{size}", if acquires { "a" } else { "" }), format!("st{}xr{size}", if releases { "l" } else { "" })];
            for (op, name) in RMW {
                let line = format!("v2 = armw.{op} v0, v1 {order}");
                assert_eq!(accesses("apple-m1", ty, &line), [format!("{name}{suffix}")], "{line}");
                assert_eq!(accesses("armv8-a", ty, &line), asked(name), "{line}");
            }
            let line = format!("v2, v3 = cmpxchg v0, v1, v1 {order}");
            assert_eq!(accesses("apple-m1", ty, &line), [format!("cas{suffix}")]);
            assert_eq!(accesses("armv8-a", ty, &line), asked("cas"));
        }
    }
    for (order, want) in [("acquire", "dmb ishld"), ("release", "dmb ish"), ("acqrel", "dmb ish"), ("seqcst", "dmb ish")] {
        let all = names("armv8-a", &format!("func @main() {{\nb0:\n  fence {order}\n  ret\n}}\n"));
        assert!(all.iter().any(|l| l == want), "{order}: {all:#?}");
    }
}

#[test]
fn a_store_that_loses_its_place_is_tried_again() {
    for op in ["armw.add", "armw.xchg", "armw.and"] {
        let all = names("armv8-a", &format!("func @main(v0: ptr, v1: i64) -> i64 {{\nb0:\n  v2 = {op} v0, v1 seqcst\n  ret v2\n}}\n"));
        let at = all.iter().position(|l| l.starts_with("stlxr ")).unwrap();
        let status = all[at].split([' ', ',']).nth(1).unwrap();
        assert!(all[at + 1].starts_with(&format!("cbnz {status},")), "{op}: {all:#?}");
    }
}

fn text_of(code: &Code) -> Vec<String> {
    let words: Vec<u32> = code.bytes.chunks(4).map(|w| u32::from_le_bytes(w.try_into().unwrap())).collect();
    let mut is_data = vec![false; words.len()];
    for (k, w) in words.iter().enumerate().filter(|(_, w)| **w & 0x3b00_0000 == 0x1800_0000) {
        let from = k as i64 + ((*w << 8) as i32 >> 13) as i64;
        let long = if w >> 26 & 1 != 0 { 1 << (w >> 30) } else { 1 + (w >> 30 & 1) as usize };
        if let Some(d) = usize::try_from(from).ok().and_then(|from| is_data.get_mut(from..from + long)) {
            d.fill(true);
        }
    }
    words.iter().zip(is_data).map(|(w, is_data)| if is_data { None } else { decode(*w) }.map_or("?".into(), |d| d.text(0))).collect()
}
fn check_calls(code: &Code) -> Result<(), String> {
    for r in code.relocs.iter().filter(|r| r.kind == RelocKind::Branch26) {
        if let RelocTarget::Sym(Sym::Func(f)) = r.target
            && !code.callees.contains(&f)
        {
            return Err(format!("{f:?} is called but not listed"));
        }
    }
    let all = text_of(code);
    let jumps = |k: usize| all[k] == "br x16" && k > 1 && all[k - 1].starts_with("add x16, ") && all[k - 1].ends_with(", x17") && all[k - 2].starts_with("ldrsw x17, [");
    match (0..all.len()).find(|k| all[*k].starts_with("blr ") || all[*k].starts_with("br ") && !jumps(*k)) {
        Some(k) if !code.has_indirect_calls => Err(format!("`{}` is not reported", all[k])),
        _ => Ok(()),
    }
}
fn check_needs(code: &Code, cpu: &Cpu) -> Result<(), String> {
    const NEEDS: [(Feature, &[&str]); 4] = [
        (Feature::Lse, &["cas", "swp", "ldadd", "ldset", "ldclr", "ldeor", "ldsmax", "ldsmin", "ldumax", "ldumin", "stadd", "stset", "stclr", "steor"]),
        (Feature::Rcpc, &["ldapr"]),
        (Feature::DotProd, &["udot", "sdot"]),
        (Feature::Sha3, &["eor3", "bcax"]),
    ];
    let all = text_of(code);
    let asked = |k: usize| all[..k].iter().rev().take(2).any(|l| l.starts_with("tbz w16, #0x8,"));
    let missing = |n: &(Feature, &[&str])| (0..all.len()).find(|k| n.1.iter().any(|name| all[*k].starts_with(name)) && !(n.0 == Feature::Lse && asked(*k)));
    match NEEDS.iter().filter(|n| !cpu.features.has(n.0)).find_map(missing) {
        Some(k) => Err(format!("{} does not have `{}`", cpu.name, all[k])),
        None => Ok(()),
    }
}
fn check_places(code: &Code) -> Result<(), String> {
    let end = code.bytes.len() as u32;
    if !code.lines.is_sorted_by(|a, b| a.0 < b.0) || code.lines.last().is_some_and(|l| l.0 >= end) {
        return Err(format!("{:?} are no places in {end} bytes", code.lines));
    }
    let all = text_of(code);
    match code.traps.iter().find(|t| t.0 >= end || !all[t.0 as usize / 4].starts_with("brk ")) {
        Some(t) => Err(format!("no trap at {:#x}", t.0)),
        None => Ok(()),
    }
}
fn check_record(code: &Code) -> Result<(), String> {
    const PAIRS: [(u32, &str); 9] =
        [(1, "x20, x19"), (2, "x22, x21"), (4, "x24, x23"), (8, "x26, x25"), (0x10, "x28, x27"), (0x100, "d9, d8"), (0x200, "d11, d10"), (0x400, "d13, d12"), (0x800, "d15, d14")];
    let all = text_of(code);
    let at = all.iter().position(|l| l.starts_with("stp x29, x30, "));
    if code.unwind >> 24 == 2 {
        let moved: u32 = all.iter().skip_while(|l| !l.starts_with("sub sp, ")).take_while(|l| l.starts_with("sub sp, sp, #")).map(|l| amount(l)).sum();
        let never = moved == 0 && code.unframed.iter().map(|r| r.1 - r.0).sum::<u32>() as usize == code.bytes.len();
        return if !never && (at.is_some() || moved != (code.unwind >> 12 & 0xfff) * 16) { Err(format!("{:#x} without a record, the stack moves by {moved}", code.unwind)) } else { Ok(()) };
    }
    let Some(at) = at else { return Err("the frame has no record".into()) };
    let saved: Vec<&str> = PAIRS.iter().filter(|p| code.unwind & p.0 != 0).map(|p| p.1).collect();
    let want: Vec<String> = if all[at].ends_with("!") {
        let pushed = saved.iter().map(|p| format!("stp {p}, [sp, #-0x10]!"));
        ["stp x29, x30, [sp, #-0x10]!".into(), "mov x29, sp".into()].into_iter().chain(pushed).collect()
    } else {
        let pushed = saved.last().is_some_and(|p| all[at - 1].starts_with(&format!("stp {p}, [sp, #-")));
        let top = amount(&all[at - 1]) - 16;
        let place = |k: u32| if k == 0 { "[sp]".to_string() } else { format!("[sp, #{k:#x}]") };
        let stored = saved.iter().zip(1..).take(saved.len() - pushed as usize).map(|(p, n)| format!("stp {p}, {}", place(top - 16 * n)));
        let set = if top == 0 { "mov x29, sp".to_string() } else { format!("add x29, sp, #{top:#x}") };
        if pushed != (top == 16 * saved.len() as u32 && top < 504) {
            return Err(format!("{saved:?} go {top} below the record: {:#?}", &all[..at + 1]));
        }
        [format!("stp x29, x30, {}", place(top))].into_iter().chain(stored).chain([set]).collect()
    };
    if all[at..].starts_with(&want) { Ok(()) } else { Err(format!("{:#x} promises {want:#?} but there is {:#?}", code.unwind, &all[at..all.len().min(at + 14)])) }
}
fn amount(line: &str) -> u32 {
    let mut parts = line.split('#').skip(1);
    let n = u32::from_str_radix(parts.next().unwrap().trim_start_matches('-').trim_start_matches("0x").trim_end_matches(", lsl ").trim_end_matches("]!"), 16).unwrap();
    if parts.next().is_some() { n << 12 } else { n }
}

#[test]
fn frames_and_calls_are_what_the_code_says_of_itself() {
    let (mut records, mut without) = (0, 0);
    for seed in 0..400 {
        let c = generate(seed, &Config { stacks: false, digests: false, ..Config::native(seed) });
        for (id, f) in c.module.bodies.iter_enumerated() {
            let cpu = Cpu::named(if seed % 2 == 0 { "apple-m1" } else { ["armv8-a", "cortex-a72", "neoverse-n1", "neoverse-v2"][seed as usize / 2 % 4] }).unwrap();
            let target = if seed % 2 == 0 { Target::A64_MACOS } else { Target::A64_LINUX };
            let code = compile(&c.module, id, f.as_ref().unwrap(), &Ctx { cpu, check: true, target, withheld_registers: seed as u32 % 13, ..Ctx::default() });
            check_calls(&code).and_then(|_| check_record(&code)).and_then(|_| check_needs(&code, cpu)).and_then(|_| check_places(&code)).unwrap_or_else(|e| panic!("seed {seed}: @{}: {e}", c.module.decls[id].name));
            *(if code.unwind >> 24 == 2 { &mut without } else { &mut records }) += 1;
        }
    }
    assert!(records > 200 && without > 100, "{records} {without}");
}

#[test]
fn what_c_calls_looks_for_its_thread_before_it_asks_it() {
    let text = |conv: &str, line: &str| format!("func @other() {{\nb0:\n  ret\n}}\nfunc @main(v0: ptr, v1: i64) {conv} -> i64 {{\nb0:\n  {line}\n  ret v2\n}}\n");
    for op in ["v2 = armw.add v0, v1 seqcst", "v2, v3 = cmpxchg v0, v1, v1 seqcst"] {
        let asks = |all: &[String]| all.iter().position(|l| l.contains("[x27, #0x80]"));
        assert!(asks(&names("armv8-a", &text("", op))).is_some());
        assert_eq!(asks(&names("armv8-a", &text("aapcs", op))), None);
        let all = names("armv8-a", &text("aapcs", &format!("call @other()\n  {op}")));
        let found = all.iter().position(|l| l.starts_with("ldr x27, ")).unwrap();
        assert!(asks(&all).unwrap() > found, "{all:#?}");
    }
}

#[test]
fn a_third_that_is_read_before_the_last_of_them_does_not_wait_for_it() {
    let thirds = [
        ("x000306090c0f1215181b1e0000000000", "x000102030405060708090a1114171a1d"),
        ("x0104070a0d101316191c1f0000000000", "x000102030405060708090a1215181b1e"),
        ("x0205080b0e1114171a1d000000000000", "x00010203040506070809101316191c1f"),
    ];
    for order in [[0usize, 1, 2], [1, 0, 2], [2, 1, 0], [1, 2, 0]] {
        let mut lines: Vec<String> = (0..3).map(|k| format!("v{} = load.i8x16 v0 + {}", 1 + k, 16 * k)).collect();
        lines.extend((0..3).map(|k| format!("v{} = shuffle v1, v2, {}", 4 + k, thirds[k].0)));
        let last = |r: usize, k: usize| format!("v{r} = shuffle v{}, v3, {}", 4 + k, thirds[k].1);
        lines.extend([last(11, order[0]), "v12 = add v11, v11".into(), last(13, order[1]), last(14, order[1]), last(15, order[2])]);
        lines.extend((11..16).map(|v| format!("store v{v}, v0 + {}", 16 * (v - 7))));
        assert!(!names("apple-m1", &format!("func @main(v0: ptr) {{\nb0:\n  {}\n  ret\n}}\n", lines.join("\n  "))).is_empty());
    }
}

#[test]
fn a_switch_of_tasks_finds_the_slot_of_the_thread_as_its_system_keeps_it() {
    let text = "func @main(v0: ptr, v1: ptr, v2: i64, v3: ptr) -> i64 {\nb0:\n  v4 = switchtask v0, v1, v2, v3\n  ret v4\n}\n";
    let m = parse_module(text).unwrap();
    let main = m.find("main").unwrap();
    let from = |target: Target| {
        let code = compile(&m, main, m.bodies[main].as_ref().unwrap(), &Ctx { cpu: Cpu::named("apple-m1").unwrap(), check: true, target: Target { form: Form::Library, ..target }, ..Ctx::default() });
        text_of(&code).into_iter().find(|l| l.starts_with("mrs ")).unwrap()
    };
    let mac = from(Target::A64_MACOS);
    assert_ne!(mac, from(Target::A64_LINUX));
    assert_eq!([from(Target::A64_IOS), from(Target::A64_IOS_SIMULATOR)], [mac.clone(), mac]);
}

fn body(cpu: &str, params: &str, lines: &str) -> Vec<String> {
    let all = names(cpu, &format!("func @main({params}) {{\nb0:\n  {}\n  ret\n}}\n", lines.trim().replace("; ", "\n  ")));
    all.iter().map(|l| l.split(' ').next().unwrap().to_string()).filter(|l| !matches!(l.as_str(), "ldr" | "ldp" | "str" | "stp" | "ret" | "nop" | "mov")).collect()
}

#[test]
fn what_one_instruction_does_takes_one() {
    let two = "v0: ptr";
    let bytes = "v1 = load.i8x16 v0 + 0; v2 = load.i8x16 v0 + 16; ";
    let words = "v1 = load.i32x4 v0 + 0; v2 = load.i32x4 v0 + 16; ";
    let longs = "v1 = load.i64x2 v0 + 0; v2 = load.i64x2 v0 + 16; ";
    let halves = "v1 = load.i16x8 v0 + 0; v2 = load.i16x8 v0 + 16; ";
    let cases: [(&str, &str, &[&str]); 11] = [
        (halves, "v3 = shuffle v1, v1, x04050607; v4 = shuffle v2, v2, x04050607; v5 = zext.i32x4 v3; v6 = zext.i32x4 v4; v7 = add v5, v6; store v7, v0 + 32", &["uaddl2"]),
        (halves, "v3 = shuffle v1, v1, x00010203; v4 = shuffle v2, v2, x00010203; v5 = sext.i32x4 v3; v6 = sext.i32x4 v4; v7 = sub v5, v6; store v7, v0 + 32", &["ssubl"]),
        (bytes, "v3 = cmp.ult v1, v2; v4 = sub v2, v1; v5 = vconst.i8x16 x00000000000000000000000000000000; v6 = select v3, v4, v5; store v6, v0 + 32", &["uqsub"]),
        (bytes, "v3 = umax v1, v2; v4 = umin v2, v1; v5 = sub v3, v4; store v5, v0 + 32", &["uabd"]),
        (words, "v3 = smax v1, v2; v4 = smin v1, v2; v5 = sub v3, v4; store v5, v0 + 32", &["sabd"]),
        (longs, "v3 = vconst.i64x2 x20000000000000002000000000000000; v4 = lshr v1, v3; v5 = lshr v2, v3; v6 = mul v4, v5; store v6, v0 + 32", &["ushr", "ushr", "xtn", "xtn", "umull"]),
        (longs, "v3 = vconst.i64x2 xffffffff00000000ffffffff00000000; v4 = and v1, v3; v5 = and v2, v3; v6 = mul v4, v5; store v6, v0 + 32", &["xtn", "xtn", "umull"]),
        (words, "v3 = shuffle v1, v1, x0001; v4 = shuffle v1, v1, x0203; v5 = sext.i64x2 v3; v6 = sext.i64x2 v4; v7 = abs v5; v8 = abs v6; v9 = load.i64x2 v0 + 32; v10 = add v9, v7; v11 = add v10, v8; store v11, v0 + 48", &["abs", "uaddw", "uaddw2"]),
        (words, "v3 = vconst.i32x4 x00400000004000000040000000400000; v4 = vconst.i32x4 x0f0000000f0000000f0000000f000000; v5 = add v1, v3; v6 = add v2, v3; v7 = ashr v5, v4; v8 = ashr v6, v4; v9 = trunc.i16x4 v7; v10 = trunc.i16x4 v8; v11 = shuffle v9, v10, x0001020304050607; store v11, v0 + 32", &["rshrn", "rshrn2"]),
        (halves, "v3 = vconst.i16x8 x02000200020002000200020002000200; v4 = lshr v1, v3; v5 = lshr v2, v3; v6 = bitcast.i8x16 v4; v7 = bitcast.i8x16 v5; v8 = shuffle v6, v7, x00020406080a0c0e10121416181a1c1e; store v8, v0 + 32", &["shrn", "shrn2"]),
        (bytes, "v3 = shuffle v1, v2, x00020406080a0c0e10121416181a1c1e; v4 = shuffle v1, v2, x01030507090b0d0f11131517191b1d1f; v5 = shuffle v3, v4, x00100111021203130414051506160717; store v5, v0 + 32", &[]),
    ];
    for (before, lines, want) in cases {
        let lines = format!("{before}{lines}");
        assert_eq!(body("apple-m1", two, &lines), want, "{lines}");
    }
}

#[test]
fn a_checked_sum_of_words_is_not_extended_again() {
    for (op, name) in [("ovf.sadd", "adds"), ("ovf.uadd", "adds"), ("ovf.ssub", "subs"), ("ovf.usub", "subs")] {
        let all = names("apple-m1", &format!("func @main(v0: ptr, v1: i32, v2: i32) -> i64 {{\nb0:\n  v3, v4 = {op} v1, v2\n  br v4, b1, b2\nb1:\n  v5 = iconst.i64 0\n  ret v5\nb2:\n  v6 = zext.i64 v3\n  store v6, v0 + 0\n  ret v6\n}}\n"));
        let at = all.iter().position(|l| l.starts_with(name)).unwrap_or_else(|| panic!("{all:#?}"));
        let stored = all.iter().position(|l| l.starts_with("str ")).unwrap_or_else(|| panic!("{all:#?}"));
        assert!(!all[at..stored].iter().any(|l| l.starts_with("mov") && !l.contains('#') || l.starts_with("uxtw") || l.starts_with("ubfx")), "{op}: {all:#?}");
    }
}

#[test]
fn a_product_that_overflowed_is_extended() {
    let text = "func @main(v0: ptr) -> i64 {\nb0:\n  v1 = load.i32 v0 + 0\n  v2 = load.i32 v0 + 4\n  v3, v4 = ovf.umul v1, v2\n  v5 = zext.i64 v3\n  v6 = zext.i64 v4\n  store v6, v0 + 8\n  ret v5\n}\n";
    let all = names("apple-m1", text);
    let at = all.iter().position(|l| l.starts_with("umull")).unwrap_or_else(|| panic!("{all:#?}"));
    assert!(all[at..].iter().any(|l| l.starts_with("mov w")), "{all:#?}");
}

#[test]
fn a_carry_stays_in_the_flags_from_one_word_to_the_next() {
    let words = "v1 = load.i64 v0 + 0; v2 = load.i64 v0 + 8; v3 = load.i64 v0 + 16; ";
    let adds = "v4, v5 = ovf.uadd v1, v2; v6, v7 = carry.add v2, v3, v5; v8, v9 = carry.add v3, v1, v7; ";
    let subs = "v4, v5 = ovf.usub v1, v2; v6, v7 = carry.sub v2, v3, v5; v8, v9 = carry.sub v3, v1, v7; ";
    let keep = "store v4, v0 + 24; store v6, v0 + 32; store v8, v0 + 40; v10 = zext.i64 v9; store v10, v0 + 48";
    assert_eq!(body("apple-m1", "v0: ptr", &format!("{words}{adds}{keep}")), ["adds", "adcs", "adcs", "cset"]);
    assert_eq!(body("apple-m1", "v0: ptr", &format!("{words}{subs}{keep}")), ["subs", "sbcs", "sbcs", "cset"]);
    let mul = "v4, v5 = mulwide.u v1, v2; v6, v7 = mulwide.u v1, v3; v8, v9 = ovf.uadd v4, v3; v10, v11 = carry.add v5, v6, v9; v12 = zext.i64 v11; v13 = add v7, v12; ";
    assert_eq!(body("apple-m1", "v0: ptr", &format!("{words}{mul}store v8, v0 + 24; store v10, v0 + 32; store v13, v0 + 40")), ["mul", "umulh", "mul", "umulh", "adds", "adcs", "cinc"]);
}

#[test]
fn bytes_moved_to_known_places_ask_for_no_mask() {
    let moved = |places: &str| body("apple-m1", "v0: ptr", &format!("v1 = load.i8x16 v0 + 0; v2 = vconst.i8x16 x{places}; v3 = shufbytes v1, v2; store v3, v0 + 16"));
    assert_eq!(moved("80808080808080800001020304050607"), ["movi", "ext"]);
    assert_eq!(moved("030405060708090a0b0c0d0e0fff80a0"), ["movi", "ext"]);
    for places in ["030405060708090a0b0c0d0e0f008080", "80808080808080808080808080808003"] {
        assert_eq!(moved(places).iter().take_while(|i| *i != "udf").collect::<Vec<_>>(), ["tbl"]);
    }
}

#[test]
fn a_table_of_several_registers_is_looked_up_at_once() {
    let all = |bytes: &str| bytes.repeat(16);
    let found = |starts: &[u8]| {
        let mut lines = format!("v1 = load.i8x16 v0 + 0; v2 = vconst.i8x16 x{}; ", all("70"));
        let mut next = 3;
        let mut either = None;
        for (i, start) in starts.iter().enumerate() {
            let [table, back, at, sure, part, or] = [0, 1, 2, 3, 4, 5].map(|k| next + k);
            next += 6;
            lines += &format!("v{table} = load.i8x16 v0 + {}; ", 16 + i * 16);
            let at = if *start == 0 {
                1
            } else {
                lines += &format!("v{back} = vconst.i8x16 x{}; v{at} = add v1, v{back}; ", all(&format!("{:02x}", start.wrapping_neg())));
                at
            };
            lines += &format!("v{sure} = uaddsat v{at}, v2; v{part} = shufbytes v{table}, v{sure}; ");
            either = Some(match either {
                Some(before) => {
                    lines += &format!("v{or} = or v{before}, v{part}; ");
                    or
                }
                None => part,
            });
        }
        body("apple-m1", "v0: ptr", &format!("{lines}store v{}, v0 + 0", either.unwrap()))
    };
    assert_eq!(found(&[0, 16]), ["tbl"]);
    assert_eq!(found(&[0, 16, 32, 48]), ["tbl"]);
    let of = |all: Vec<String>, name: &str| all.iter().filter(|i| *i == name).count();
    assert_eq!(of(found(&[0, 16, 32, 48, 64, 80, 96, 112]), "tbl"), 2);
    for (apart, lookups) in [(&[0, 32][..], 2), (&[0, 8], 2), (&[16, 32], 2), (&[0, 16, 16], 2), (&[0, 16, 48], 2), (&[0, 48, 16], 3)] {
        assert_eq!(of(found(apart), "tbl"), lookups, "{apart:?}");
    }
}

#[test]
fn rows_of_three_are_loaded_apart() {
    let loads = "v1 = load.i32x4 v0 + 48; v2 = load.i32x4 v0 + 64; v3 = load.i32x4 v0 + 80; ";
    let moves = "v4 = shuffle v1, v2, x00030600; v5 = shuffle v4, v3, x00010205; v6 = shuffle v1, v2, x01040700; v7 = shuffle v6, v3, x00010206; v8 = shuffle v1, v2, x02050000; v9 = shuffle v8, v3, x00010407; ";
    let sum = "v10 = mul v5, v7; v11 = xor v10, v9; ";
    let end = "store v11, v0 + 0";
    assert_eq!(body("apple-m1", "v0: ptr", &format!("{loads}{moves}{sum}{end}")), ["add", "ld3", "mul", "eor"]);
    for broken in [format!("{loads}store v1, v0 + 60 align 1; {moves}{sum}{end}"), format!("{loads}{moves}{sum}{end}; store v2, v0 + 16"), format!("{}{moves}{sum}{end}", loads.replace("+ 80", "+ 84"))] {
        assert!(!body("apple-m1", "v0: ptr", &broken).contains(&"ld3".to_string()), "{broken}");
    }
}

#[test]
fn rows_of_three_are_stored_together() {
    let words = "v1 = load.i32x4 v0 + 96; v2 = load.i32x4 v0 + 128; v3 = load.i32x4 v0 + 160; ";
    let moves = "v4 = shuffle v1, v2, x00040001; v5 = shuffle v4, v3, x00010403; v6 = shuffle v1, v2, x05000206; v7 = shuffle v6, v3, x00050203; v8 = shuffle v1, v2, x00030700; v9 = shuffle v8, v3, x06010207; ";
    let stores = ["store v5, v0 + 48", "store v7, v0 + 64", "store v9, v0 + 80"];
    for order in [[0, 1, 2], [2, 0, 1], [1, 2, 0]] {
        let all = order.map(|k: usize| stores[k]).join("; ");
        assert_eq!(body("apple-m1", "v0: ptr", &format!("{words}{moves}{all}")), ["add", "st3"], "{all}");
    }
    let whole = stores.join("; ");
    let kept = [
        format!("{words}{moves}{}", whole.replace("+ 80", "+ 84")),
        format!("{words}{moves}{}; v10 = load.i32x4 v0 + 60; {}; store v10, v0 + 0", stores[0], stores[1..].join("; ")),
        format!("{words}{moves}{whole}; store v7, v0 + 0"),
        format!("{words}{}{whole}", moves.replace("x00050203", "x00050302")),
    ];
    for text in kept {
        assert!(!body("apple-m1", "v0: ptr", &text).contains(&"st3".to_string()), "{text}");
    }
    let bytes = "v1 = load.i8x16 v0 + 96; v2 = load.i8x16 v0 + 112; v3 = load.i8x16 v0 + 128; v4 = shuffle v1, v2, x00100001110002120003130004140005; v5 = shuffle v4, v3, x000110030411060712090a130c0d140f; v6 = shuffle v1, v2, x15000616000717000818000919000a1a; v7 = shuffle v6, v3, x00150203160506170809180b0c190e0f; v8 = shuffle v1, v2, x000b1b000c1c000d1d000e1e000f1f00; v9 = shuffle v8, v3, x1a01021b04051c07081d0a0b1e0d0e1f; ";
    assert_eq!(body("apple-m1", "v0: ptr", &format!("{bytes}store v5, v0 + 0; store v7, v0 + 16; store v9, v0 + 32")), ["st3"]);
}

#[test]
fn a_place_beside_an_index_is_one_access() {
    let turn = |first: &str, second: &str| {
        let text = format!(
            "func @main(v0: ptr, v1: i64, v2: i64) {{\nb0:\n  jump b1(v1)\nb1(v3: i64):\n  v4 = addr v0 + v3 * 8\n  v5 = load.i64 v4 + -8\n  v6 = mul v5, v5\n  {first}\n  {second}\n  v7 = mul v3, v3\n  v8 = cmp.ult v7, v2\n  br v8, b1(v7), b2\nb2:\n  ret\n}}\n"
        );
        names("apple-m1", &text)
    };
    let in_the_loop = |all: &[String]| {
        let start = all.iter().position(|l| l.starts_with("ldr ") || l.starts_with("add ") && l.ends_with("lsl #3") || l.starts_with("ldur ")).unwrap();
        all[start..].iter().take_while(|l| !l.starts_with("b.")).map(|l| l.split(' ').next().unwrap().to_string()).collect::<Vec<_>>()
    };
    let same = turn("store v6, v4 + -8", "store v5, v4 + -8");
    assert_eq!(in_the_loop(&same).iter().filter(|n| *n == "add").count(), 0, "{same:#?}");
    let other = turn("store v6, v4 + -8", "store v5, v4 + 8");
    assert_eq!(in_the_loop(&other).iter().filter(|n| *n == "add").count(), 1, "{other:#?}");
}

#[test]
fn a_size_that_is_known_is_not_compared() {
    for (op, longest) in [("memcopy v0, v1, v2", 4000), ("memmove v0, v1, v2", 256), ("memset v0, v3, v2", 4000)] {
        for size in [144, 200, 256, longest] {
            let text = format!("func @main(v0: ptr, v1: ptr) {{\nb0:\n  v2 = iconst.i64 {size}\n  v3 = iconst.i8 0\n  {op}\n  ret\n}}\n");
            let all = names("apple-m1", &text);
            let branches = all.iter().filter(|l| l.starts_with("b.")).count();
            assert_eq!(branches, if size > 256 { 2 } else { 0 }, "{op} {size}: {all:#?}");
        }
    }
}

#[test]
fn a_counter_that_only_finds_places_runs_to_zero() {
    let all = names(
        "apple-m1",
        "func @main(v0: ptr, v1: ptr, v2: i64) {
b0:
  v3 = iconst.i64 0
  v4 = iconst.i64 8
  jump b1(v3)
b1(v5: i64):
  v6 = addr v0 + v5 * 4 + 0
  v7 = load.i32x4 v6 + 0 align 4
  v8 = load.i32x4 v6 + 16 align 4
  v9 = addr v1 + v5 * 4 + 0
  store v7, v9 + 0 align 4
  store v8, v9 + 16 align 4
  v10 = add v5, v4
  v11 = cmp.ne v10, v2
  br v11, b1(v10), b2
b2:
  ret
}
",
    );
    let from = all.iter().position(|l| l.contains("ldp")).unwrap();
    let names: Vec<&str> = all[from..].iter().map(|l| l.split(' ').next().unwrap()).take(4).collect();
    assert_eq!(names, ["ldp", "stp", "adds", "b.ne"], "{all:#?}");
    assert!(all[from].ends_with("], #0x20") && all[from + 1].ends_with("], #0x20"), "{all:#?}");
}

#[test]
fn what_is_prepared_for_this_machine_is_sound() {
    let mut changed = 0;
    for seed in 0..3000 {
        let mut m = if seed % 3 == 0 { generate(seed, &Config { digests: false, ..Config::native(seed) }) } else { Campaign::kernels(seed, 1).case(seed) }.module;
        let in_halves = |t: &dream_ir::Type| t.bytes() > 16;
        if m.decls.iter().any(|d| d.sig.rets.iter().chain(d.sig.errs.iter().flatten()).any(in_halves) || d.sig.params.iter().any(|p| in_halves(&p.ty))) {
            continue;
        }
        let of_the_other = |f: &Function| f.insts.iter().any(|i| matches!(i.op, Inst::Digest(_, a, _) if f.ty(a).bytes() > 16));
        if m.bodies.iter().flatten().any(of_the_other) {
            continue;
        }
        let cpu = Cpu::named(["apple-m1", "armv8-a"][seed as usize % 2]).unwrap();
        if seed % 4 != 0 {
            dream_opt::optimize(&mut m, &dream_opt::Opts { cpu, ..dream_opt::Opts::default() });
        }
        for f in m.bodies.iter().flatten() {
            let Some(e) = expand(f, &Ctx { cpu, target: Target::A64_LINUX, ..Ctx::default() }) else { continue };
            verify::function(&m, &e).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
            changed += 1;
        }
    }
    assert!(changed > 1000, "{changed}");
}

#[test]
fn masks_that_reach_a_block_as_its_parameter_are_sound_there() {
    let start = "func @main(v0: i32x2) -> i32 {\nb0:\n  v1 = movemask v0\n  v2 = iconst.i32 0\n  v3 = iconst.i32 -1\n  v4 = iconst.i32 2\n";
    for rest in [
        "  jump b1(v1)\nb1(v5: i32):\n  v6 = not v5\n  v7 = and v6, v4\n  v8 = cmp.eq v7, v4\n  v9 = zext.i32 v8\n  ret v9\n",
        "  v10 = cmp.ne v1, v2\n  br v10, b1(v1), b2\nb1(v5: i32):\n  v6 = ctz v5\n  v7 = add v5, v3\n  v8 = and v5, v7\n  v9 = cmp.ne v8, v2\n  br v9, b1(v8), b2\nb2:\n  ret v2\n",
    ] {
        let m = parse_module(&format!("{start}{rest}}}\n")).unwrap();
        let f = m.bodies.iter().flatten().next().unwrap();
        let e = expand(f, &Ctx { cpu: Cpu::named("apple-m1").unwrap(), target: Target::A64_LINUX, ..Ctx::default() }).unwrap();
        assert!(!e.insts.iter().any(|i| matches!(i.op, Inst::Un(UnOp::MoveMask, _))));
        verify::function(&m, &e).unwrap();
    }
}

#[test]
fn a_number_kept_while_a_condition_holds_is_one_select() {
    let all = names("apple-m1", "func @main(v0: i64, v1: i64, v2: i64) -> i64 {\nb0:\n  v3 = cmp.ult v0, v1\n  v4 = sext.i64 v3\n  v5 = and v2, v4\n  ret v5\n}\n");
    assert_eq!(all, ["cmp x0, x1", "csel x0, x2, xzr, lo", "ret"]);
}

#[test]
fn a_switch_of_few_cases_compares_and_one_of_many_reads_a_table() {
    let of = |n: usize| {
        let cases: Vec<String> = (0..n).map(|k| format!("{k}: b{},", k + 1)).collect();
        let blocks: String = (1..=n + 1).map(|k| format!("b{k}:\n  store v1, v0+{}\n  ret\n", k * 8)).collect();
        names("apple-m1", &format!("func @main(v0: ptr, v1: i64) {{\nb0:\n  switch v1 [{} else b{}]\n{blocks}}}\n", cases.join(" "), n + 1))
    };
    for (n, table) in [(4, false), (6, false), (7, true), (30, true)] {
        let all = of(n);
        assert_eq!(all.iter().any(|l| l.starts_with("br x")), table, "{n}: {all:#?}");
    }
}

#[test]
fn a_walk_moves_its_pointer_with_the_last_access() {
    let loads: String = (0..4).map(|k| format!("  v{} = load.i32x4 v10 + {}\n", 20 + k, 16 * k)).chain((0..4).map(|k| format!("  v{} = add v{}, v{1}\n", 30 + k, 20 + k))).collect();
    let stores: String = (0..4).map(|k| format!("  store v{}, v11 + {}\n", 30 + k, 16 * k)).collect();
    let all = names("apple-m1", &format!("func @main(v0: ptr, v1: ptr, v2: i64) {{\nb0:\n  v3 = iconst.i64 0\n  v4 = iconst.i64 16\n  jump b1(v3)\nb1(v5: i64):\n  v10 = addr v0 + v5 * 4 + 0\n  v11 = addr v1 + v5 * 4 + 0\n{loads}{stores}  v6 = add v5, v4\n  v7 = cmp.ne v6, v2\n  br v7, b1(v6), b2\nb2:\n  ret\n}}\n"));
    let count = |start: &str, end: &str| all.iter().filter(|l| l.starts_with(start) && l.ends_with(end)).count();
    assert_eq!((count("ldp q", "], #0x40"), count("stp q", "], #0x40"), count("ldp q", ""), count("stp q", "")), (1, 1, 2, 2), "{all:#?}");
}
#[test]
fn neighbours_in_rows_that_are_read_and_written_in_turns_go_together() {
    for (classes, together) in [([0, 1, 2], (3, 3)), ([0, 1, 1], (0, 1))] {
        let turns = || (0..2).flat_map(|k| (0..3).map(move |r| (r, k)));
        let loads: String = turns().map(|(r, k)| format!("  v{} = load.i64x2 v{r} + {} alias a{}\n", 10 + 3 * k + r, 16 * k, classes[r])).collect();
        let sums: String = turns().map(|(r, k)| format!("  v{} = add v{1}, v{1}\n", 20 + 3 * k + r, 10 + 3 * k + r)).collect();
        let stores: String = turns().map(|(r, k)| format!("  store v{}, v{r} + {} alias a{}\n", 20 + 3 * k + r, 16 * k, classes[r])).collect();
        let all = names("apple-m1", &format!("func @main(v0: ptr, v1: ptr, v2: ptr) {{\n  alias a0 domain 0\n  alias a1 domain 0\n  alias a2 domain 0\nb0:\n{loads}{sums}{stores}  ret\n}}\n"));
        let count = |start: &str| all.iter().filter(|l| l.starts_with(start)).count();
        assert_eq!((count("ldp q"), count("stp q")), together, "{all:#?}");
    }
}
#[test]
fn three_vectors_are_joined_at_once_where_the_processor_can() {
    let text = "func @main(v0: ptr) {\nb0:\n  v1 = load.i64x2 v0 + 0\n  v2 = load.i64x2 v0 + 16\n  v3 = load.i64x2 v0 + 32\n  v4 = load.i64x2 v0 + 48\n  v5 = xor v1, v2\n  v6 = xor v5, v3\n  v7 = andnot v4, v6\n  v8 = xor v7, v1\n  store v8, v0 + 0\n  ret\n}\n";
    for (cpu, joined) in [("apple-m1", ["eor3", "bcax"].as_slice()), ("armv8-a", &["bic", "eor", "eor", "eor"])] {
        let all = names(cpu, text);
        let mut found: Vec<&str> = all.iter().filter_map(|l| ["eor3", "bcax", "eor", "bic"].into_iter().find(|o| l.split([' ', '.']).next() == Some(o))).collect();
        found.sort();
        let mut joined = joined.to_vec();
        joined.sort();
        assert_eq!(found, joined, "{cpu}: {all:#?}");
    }
}
#[test]
fn lanes_of_a_walk_are_read_in_pairs_and_fields_that_were_stored_alone_are_not() {
    for (stores, apart, paired) in [(8, 4, 4), (2, 4, 4), (2, 8, 2)] {
        let loads: String = (0..8).map(|k| format!("  v{} = load.i32 v10 + {}\n", 20 + k, 4 * k)).collect();
        let kept: String = (0..stores).map(|k| format!("  store v{}, v11 + {}\n", 27 - k, apart * k)).collect();
        let sums: String = (0..8).map(|k| format!("  v{} = add v{}, v{}\n", 40 + k, if k == 0 { 20 } else { 39 + k }, 20 + k)).collect();
        let all = names("apple-m1", &format!("func @main(v0: ptr, v1: ptr, v2: i64) -> i32 {{\nb0:\n  v3 = iconst.i64 0\n  v4 = iconst.i64 8\n  jump b1(v3)\nb1(v5: i64):\n  v10 = addr v0 + v5 * 4 + 0\n  v11 = addr v1 + v5 * 4 + 0\n{loads}{sums}{kept}  v6 = add v5, v4\n  v7 = cmp.ne v6, v2\n  br v7, b1(v6), b2\nb2:\n  ret v47\n}}\n"));
        assert_eq!(all.iter().filter(|l| l.starts_with("ldp w")).count(), paired, "{all:#?}");
    }
}
#[test]
fn a_vector_of_single_values_is_joined_in_a_tree() {
    for (ty, lanes, steps) in [("i32", 4, 3), ("i64", 2, 1), ("f32", 4, 3), ("i16", 8, 7), ("i32", 2, 1)] {
        let size: usize = ty[1..].parse::<usize>().unwrap() / 8;
        let loads: String = (0..lanes).map(|k| format!("  v{} = load.{ty} v0 + {}\n", 10 + k, 40 * k)).collect();
        let joins: String = (1..lanes).map(|k| format!("  v{} = insert v{}, v{}, {k}\n", 30 + k, 29 + k, 10 + k)).collect();
        let all = names("apple-m1", &format!("func @main(v0: ptr, v1: ptr) {{\nb0:\n{loads}  v30 = splat.{ty}x{lanes} v10\n{joins}  v50 = {} v{}, v{1}\n  store v50, v1 + 0\n  ret\n}}\n", if ty == "f32" { "fadd" } else { "add" }, 29 + lanes));
        let count = |start: &str| all.iter().filter(|l| l.starts_with(start)).count();
        assert_eq!((count("zip1"), count("ldr"), count("dup"), count("ins") + count("mov")), (steps, lanes, 0, 0), "{size}: {all:#?}");
    }
}
#[test]
fn bytes_become_words_by_a_table_each_in_a_loop() {
    let halves: String = [(12, "x0001020304050607", 11), (13, "x08090a0b0c0d0e0f", 11)].iter().map(|(v, m, of)| format!("  v{v} = shuffle v{of}, v{of}, {m}\n  v{} = zext.i16x8 v{v}\n", v + 2)).collect();
    let quarters: String = (0..4).map(|k| format!("  v{} = shuffle v{}, v{1}, {}\n  v{} = zext.i32x4 v{0}\n", 20 + k, 14 + k / 2, ["x00010203", "x04050607"][k % 2], 30 + k)).collect();
    let sums: String = (0..4).map(|k| format!("  v{} = xor v{}, v{}\n", 40 + k, if k == 0 { 8 } else { 39 + k }, 30 + k)).collect();
    let all = names("apple-m1", &format!("func @main(v0: ptr, v1: i64, v2: ptr) {{\nb0:\n  v3 = iconst.i64 0\n  v4 = iconst.i64 16\n  v5 = iconst.i32 7\n  v6 = splat.i32x4 v5\n  jump b1(v3, v6)\nb1(v7: i64, v8: i32x4):\n  v10 = addr v0 + v7 * 1 + 0\n  v11 = load.i8x16 v10 + 0\n{halves}{quarters}{sums}  v50 = add v7, v4\n  v51 = cmp.ne v50, v1\n  br v51, b1(v50, v43), b2\nb2:\n  store v43, v2 + 0\n  ret\n}}\n"));
    let count = |start: &str| all.iter().filter(|l| l.starts_with(start)).count();
    assert_eq!((count("tbl"), count("ushll")), (4, 0), "{all:#?}");
}
#[test]
fn a_failure_that_is_passed_on_keeps_its_flag() {
    let all = names("apple-m1", "func @main(v0: i64) -> i64 fails i64 {\nb0:\n  v1 = iconst.i64 99\n  v2 = cmp.eq v0, v1\n  br v2, b1, b2\nb1:\n  fail v0\nb2:\n  v3 = add v0, v1\n  ret v3\n}\n");
    assert_eq!(all.iter().filter(|l| l.starts_with("cmp ") || l.starts_with("cmn ")).count(), 2, "{all:#?}");
}
#[test]
fn a_number_added_to_an_address_is_part_of_the_access() {
    let all = names("apple-m1", "func @main(v0: i64) -> i64 {\nb0:\n  v1 = iconst.i64 32\n  v2 = add v0, v1\n  v3 = inttoptr.ptr v2\n  v4 = load.i64 v3 + 8\n  v5 = load.i64 v3 + 64\n  v6 = sub v4, v5\n  ret v6\n}\n");
    assert_eq!(all, ["ldr x1, [x0, #0x28]", "ldr x0, [x0, #0x60]", "sub x0, x1, x0", "ret"]);
}
#[test]
fn a_place_that_is_only_fetched_ahead_moves_on_by_itself() {
    let all = names("apple-m1", "func @main(v20: i64, v0: ptr, v1: i64) -> i64 {\nb0:\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  jump b1(v0, v1, v2)\nb1(v4: ptr, v5: i64, v6: i64):\n  v7 = load.i64 v4 + 512\n  v8 = add v6, v7\n  prefetch v4\n  v9 = addr v4 + 64\n  v10 = sub v5, v3\n  v11 = cmp.ne v10, v2\n  br v11, b1(v9, v10, v8), b2\nb2:\n  ret v8\n}\n");
    assert!(all.iter().any(|l| l.starts_with("prfm") && l.ends_with("[x1]")), "{all:#?}");
    assert!(all.iter().any(|l| l.starts_with("add") && l.ends_with("#0x40")), "{all:#?}");
}
#[test]
fn a_volatile_row_is_stored_at_once() {
    let text = |how: &str| format!("func @main(v0: ptr, v1: ptr, v2: i64) {{\nb0:\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  jump b1(v2)\nb1(v5: i64):\n  v6 = load.i32 v0 + 0\n  v7 = load.i32 v0 + 16\n  v8 = load.i32 v0 + 32\n  v9 = load.i32 v0 + 48\n  v10 = splat.i32x4 v6\n  v11 = insert v10, v7, 1\n  v12 = insert v11, v8, 2\n  v13 = insert v12, v9, 3\n  store v13, v1 + 0{how}\n  v14 = sub v5, v4\n  v15 = cmp.ne v14, v3\n  br v15, b1(v14), b2\nb2:\n  ret\n}}\n");
    let stores = |how: &str| names("apple-m1", &text(how)).into_iter().filter(|l| l.starts_with("st")).map(|l| l[..5].to_string()).collect::<Vec<_>>();
    assert_eq!((stores("").len(), stores(" volatile")), (2, vec!["str q".to_string()]));
}
#[test]
fn a_tail_call_jumps_through_the_register_its_target_is_in() {
    let step = "sig 0 (ptr, i64) chain -> i64\nfunc @main(v0: ptr, v1: i64) chain -> i64 {\nb0:\n  v2 = load.i64 v0 + 0\n  v3 = addr v0 + v2 * 8 + 0\n  v4 = load.ptr v3 + 0\n  v5 = add v1, v2\n  tailcall v4:sig0(v0, v5)\n}\n";
    let jumps = |all: &[String]| (all.iter().filter(|l| l.contains("x16")).count(), all.last().unwrap().starts_with("br x"));
    let all = names("apple-m1", step);
    assert_eq!((jumps(&all), all.len()), ((0, true), 4), "{all:#?}");
    let all = names("apple-m1", &step.replace(" chain", ""));
    assert_eq!((jumps(&all), all.len()), ((0, true), 4), "{all:#?}");
}
#[test]
fn the_target_of_a_tail_call_outlives_the_frame() {
    let all = names("apple-m1", "sig 0 (i64) -> i64\ndeclare @other(i64) -> i64\nfunc @main(v0: ptr, v1: i64) -> i64 {\nb0:\n  v2 = call @other(v1)\n  v3 = add v2, v1\n  tailcall v0:sig0(v3)\n}\n");
    let at = |start: &str| all.iter().rposition(|l| l.starts_with(start)).unwrap_or_else(|| panic!("no {start}: {all:#?}"));
    assert!(at("mov x16, x") < at("ldp "), "{all:#?}");
    assert_eq!(all.last().unwrap(), "br x16", "{all:#?}");
}
#[test]
fn what_changes_goes_on_in_its_register_and_who_reads_the_old_value_takes_the_copy() {
    let step = |k: usize| format!("  v{} = sha.hash v{}, v{}, v10\n  v{} = sha.hashsecond v{}, v{}, v10\n", 22 + 2 * k, 20 + 2 * k, 21 + 2 * k, 23 + 2 * k, 21 + 2 * k, 20 + 2 * k);
    let steps: String = (0..6).map(step).collect();
    let all = names("apple-m1", &format!("func @main(v0: ptr, v1: i64) -> i32x4 {{\nb0:\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  v4 = load.i32x4 v0 + 0\n  v5 = load.i32x4 v0 + 16\n  jump b1(v2, v4, v5)\nb1(v6: i64, v20: i32x4, v21: i32x4):\n  v9 = addr v0 + v6 * 8 + 32\n  v10 = load.i32x4 v9 + 0\n{steps}  v11 = add v20, v32\n  v12 = add v21, v33\n  v7 = add v6, v3\n  v8 = cmp.ne v7, v1\n  br v8, b1(v7, v11, v12), b2\nb2:\n  v13 = xor v11, v12\n  ret v13\n}}\n"));
    let register = |l: &String| l.split([' ', ',', '.']).find(|w| w.len() > 1 && w[1..].parse::<u8>().is_ok()).map(|w| w[1..].to_string());
    let mut copied = vec![];
    let mut late = 0;
    for l in &all {
        if l.starts_with("mov v") {
            copied.push(register(l));
        } else if l.starts_with("sha256h ") {
            late += copied.contains(&register(l)) as usize;
            copied.clear();
        }
    }
    assert!(late <= 1 && all.iter().filter(|l| l.starts_with("sha256h ")).count() == 6, "{late}: {all:#?}");
}
#[test]
fn what_a_register_still_holds_is_not_brought_again() {
    let table: String = (0..4).map(|k| format!("  v{} = vconst.i8x16 x{}\n", 10 + k, (0..16).map(|i| format!("{:02x}", (16 * k + i) ^ 0x5a)).collect::<String>())).collect();
    let bytes = |b: u8| format!("{b:02x}").repeat(16);
    let lookup = |n: usize| {
        let at = |k: usize| 100 * n + k;
        let parts: String = (0..4usize)
            .map(|k| {
                let place = if k == 0 { at(1) } else { at(10 + k) };
                let moved = if k == 0 { String::new() } else { format!("  v{} = vconst.i8x16 x{}\n  v{} = add v{}, v{}\n", at(20 + k), bytes((16 * k as u8).wrapping_neg()), at(10 + k), at(1), at(20 + k)) };
                let joined = if k == 0 { String::new() } else { format!("  v{} = or v{}, v{}\n", at(50 + k), if k == 1 { at(40) } else { at(49 + k) }, at(40 + k)) };
                format!("{moved}  v{} = uaddsat v{place}, v9\n  v{} = shufbytes v{}, v{}\n{joined}", at(30 + k), at(40 + k), 10 + k, at(30 + k))
            })
            .collect();
        format!("  v{} = load.i8x16 v1 + {}\n{parts}  store v{}, v1 + {}\n", at(1), 16 * n, at(53), 16 * n)
    };
    let all = names("apple-m1", &format!("func @main(v0: ptr, v1: ptr) {{\nb0:\n  v9 = vconst.i8x16 x{}\n{table}{}{}{}  ret\n}}\n", bytes(0x70), lookup(1), lookup(2), lookup(3)));
    let count = |start: &str| all.iter().filter(|l| l.starts_with(start)).count();
    assert_eq!(count("tbl"), 3, "{all:#?}");
    assert_eq!((count("ldr q"), count("mov v")), (5, 0), "{all:#?}");
}
#[test]
fn what_is_read_at_the_far_end_of_an_offset_stays_behind_the_write_before_it() {
    let all = names("apple-m1", "func @main(v0: ptr, v1: i32) -> i64 {\nb0:\n  v2 = load.i64 v0 + 2147483632\n  store v1, v0 + 2147483644\n  v3 = load.i64 v0 + 2147483640\n  v4 = xor v2, v3\n  ret v4\n}\n");
    let at = |what: &str| all.iter().position(|l| l.starts_with(what)).unwrap_or_else(|| panic!("no {what}: {all:#?}"));
    assert!(at("ldr") < at("str") && at("str") < all.iter().rposition(|l| l.starts_with("ldr")).unwrap(), "{all:#?}");
}
#[test]
fn a_row_at_the_far_end_of_an_offset_is_stored_in_one_place() {
    let lanes: String = (1..4).map(|k| format!("  v{} = load.i32 v1 + {}\n  v{} = insert v{}, v{}, {k}\n", 2 * k + 2, 20 * k, 2 * k + 3, 2 * k + 1, 2 * k + 2)).collect();
    let all = names("apple-m1", &format!("func @main(v0: ptr, v1: ptr) {{\nb0:\n  v2 = load.i32 v1 + 0\n  v3 = splat.i32x4 v2\n{lanes}  store v9, v0 + 2147483640 align 1\n  ret\n}}\n"));
    assert!(all.iter().any(|l| l.contains("#0x7ffffff8")) && !all.iter().any(|l| l.contains("80000000")), "{all:#?}");
}

#[test]
fn a_handler_steps_to_the_next_operation_without_a_copy() {
    let steps = "sig 0 (i64, i64) chain -> i64\nfunc @main(v0: i64, v1: i64) chain -> i64 {\nb0:\n  v2 = inttoptr.ptr v0\n  v3 = iconst.i64 16\n  v4 = add v0, v3\n  v5 = load.ptr v2 + 16 align 8\n  tailcall v5:sig0(v4, v1)\n}\n";
    let all = names("cortex-a76", steps);
    assert_eq!(all, ["ldr x0, [x19, #0x10]", "add x19, x19, #0x10", "br x0"]);
}

#[test]
fn a_table_is_found_from_the_far_end_of_a_long_loop() {
    const GIVEN: usize = 60;
    const CASES: usize = 15;
    const CALLS: usize = 200;
    let numbers: String = (0..GIVEN).map(|k| format!("  v{} = iconst.i64 {}\n", 10 + k, 0x9e37_79b9_7f4b * (2 * k + 1) & 0xffff_ffff_ffff)).collect();
    let given = |k: usize| (0..GIVEN).map(|a| format!("v{}", 10 + (7 * a + k) % GIVEN)).collect::<Vec<_>>().join(", ");
    let calls = |case: usize| (0..CALLS).map(|k| format!("  v{} = call @other({})\n", 1000 * (case + 1) + k, given(k))).collect::<String>();
    let cases: String = (0..CASES).map(|k| format!("{k}: b{}, ", 2 + k)).collect();
    let blocks: String = (0..CASES).map(|k| format!("b{}:\n{}  jump b1(v{})\n", 2 + k, calls(k), 1000 * (k + 1) + CALLS - 1)).collect();
    let types = ["i64"; GIVEN].join(", ");
    let all = names("apple-m1", &format!("declare @other({types}) -> i64\nfunc @main(v0: i64) -> i64 {{\nb0:\n{numbers}  jump b1(v0)\nb1(v1: i64):\n  switch v1 [{cases}else b99]\n{blocks}b99:\n  ret v1\n}}\n"));
    assert!(all.len() > 1 << 18, "{}", all.len());
    assert_eq!(all.iter().filter(|l| l.starts_with("br x")).count(), CASES + 1);
}

#[test]
fn programs_that_reach_what_random_ones_do_not_are_compiled_for_every_model() {
    for text in include_str!("reaching.ir").split("\n===\n") {
        let m = parse_module(text).unwrap();
        for cpu in Cpu::all(Arch::A64) {
            for (id, f) in m.bodies.iter_enumerated().filter_map(|(id, f)| Some((id, f.as_ref()?))) {
                compile(&m, id, f, &Ctx { cpu, check: true, target: Target::A64_LINUX, ..Ctx::default() });
            }
        }
    }
}
#[test]
fn a_small_program_reads_neighbours_in_pairs_whatever_stored_them() {
    let text = "func @main(v0: ptr) -> i64 {\nb0:\n  v1 = iconst.i64 7\n  store v1, v0 + 8\n  call @other()\n  v2 = load.i64 v0 + 8\n  v3 = load.i64 v0 + 16\n  v4 = mul v2, v3\n  ret v4\n}\nfunc @other() noinline {\nb0:\n  ret\n}\n";
    let m = parse_module(text).unwrap();
    let main = m.find("main").unwrap();
    for (small, paired) in [(true, true), (false, false)] {
        let all = text_of(&compile(&m, main, m.bodies[main].as_ref().unwrap(), &Ctx { cpu: Cpu::named("armv8-a").unwrap(), check: true, target: Target::A64_LINUX, small, ..Ctx::default() }));
        assert_eq!(all.iter().any(|l| l.starts_with("ldp x") && l.contains("#0x8]")), paired, "{all:#?}");
    }
}
#[test]
fn an_index_whose_upper_half_is_clear_is_not_extended_again() {
    let text = |index: &str| format!("func @main(v0: ptr, v1: i64, v2: i32) -> i64 {{\nb0:\n  v3 = trunc.i32 v1\n  v4 = iconst.i32 16\n  v5 = lshr v3, v4\n  v6 = zext.i64 {index}\n  v9 = addr v0 + v6 * 8 + 0\n  v10 = load.i64 v9 + 0\n  ret v10\n}}\n");
    for (index, form) in [("v5", ", lsl #3]"), ("v2", ", uxtw #3]"), ("v3", ", uxtw #3]")] {
        let all = names("armv8-a", &text(index));
        assert!(all.iter().any(|l| l.starts_with("ldr x0, ") && l.ends_with(form)), "{index}: {all:#?}");
    }
}
#[test]
fn a_carry_that_every_way_leaves_clear_is_not_cleared_again() {
    let text = "func @step(v0: i64) -> i64 fails () noinline {\nb0:\n  v1 = iconst.i64 7\n  v2 = cmp.eq v0, v1\n  br v2, b1, b2\nb1:\n  fail\nb2:\n  ret v0\n}\nfunc @main(v0: i64, v1: i64, v2: ptr) -> i64 fails () {\nb0:\n  invoke @step(v0) ok b1 err b4\nb1(v3: i64):\n  v4 = and v1, v1\n  v5 = iconst.i64 0\n  v6 = cmp.eq v4, v5\n  br v6, b2, b3\nb2:\n  store v3, v2 + 0\n  jump b3\nb3:\n  ret v3\nb4:\n  fail\n}\n";
    let all = names("armv8-a", text);
    assert!(!all.iter().any(|l| l.starts_with("cmn")), "{all:#?}");
}
