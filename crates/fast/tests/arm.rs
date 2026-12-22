use dream_a64::decode::decode;
use dream_ir::parse::parse_module;
use dream_ir::verify;
use dream_obj::{Code, Target};

fn compiled(text: &str) -> Code {
    compiled_for(Target::A64_LINUX, text)
}
fn compiled_for(target: Target, text: &str) -> Code {
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap();
    let main = m.find("main").unwrap();
    dream_fast::compile_for(target, &m, main, m.bodies[main].as_ref().unwrap())
}
fn names(target: Target, text: &str) -> Vec<String> {
    lines(&compiled_for(target, text))
}
fn lines(code: &Code) -> Vec<String> {
    code.bytes.chunks(4).map(|w| decode(u32::from_le_bytes(w.try_into().unwrap())).unwrap().text(0)).collect()
}

#[test]
fn atomics_keep_their_order() {
    const RMW: [(&str, &str); 6] = [("add", "ldadd"), ("sub", "ldadd"), ("and", "ldclr"), ("or", "ldset"), ("xor", "ldeor"), ("xchg", "swp")];
    const ORDERS: [(&str, &str); 5] = [("relaxed", ""), ("acquire", "a"), ("release", "l"), ("acqrel", "al"), ("seqcst", "al")];
    for (ty, size) in [("i8", "b"), ("i16", "h"), ("i32", ""), ("i64", "")] {
        let one = |line: &str, want: String| {
            let text = format!("func @main(v0: ptr, v1: {ty}) -> i64 {{\nb0:\n  {line}\n  v9 = iconst.i64 0\n  ret v9\n}}\n");
            let all = names(Target::A64_MACOS, &text);
            assert_eq!(all.iter().filter(|l| l.starts_with(&format!("{want} "))).count(), 1, "{line}: {want} in {all:#?}");
            let accesses = all.iter().filter(|l| l.contains("[x0]")).count();
            assert_eq!(accesses, 1, "{all:#?}");
            assert!(!all.iter().any(|l| l.contains("[x0]") && l.contains("zr")), "{all:#?}");
        };
        for (order, name) in [("relaxed", "ldr"), ("acquire", "ldapr"), ("seqcst", "ldar")] {
            one(&format!("v2 = aload.{ty} v0 {order}"), format!("{name}{size}"));
        }
        for (order, name) in [("relaxed", "str"), ("release", "stlr"), ("seqcst", "stlr")] {
            one(&format!("astore v1, v0 {order}"), format!("{name}{size}"));
        }
        for (order, suffix) in ORDERS {
            for (op, name) in RMW {
                one(&format!("v2 = armw.{op} v0, v1 {order}"), format!("{name}{suffix}{size}"));
            }
            one(&format!("v2, v3 = cmpxchg v0, v1, v1 {order}"), format!("cas{suffix}{size}"));
        }
    }
    for (order, want) in [("acquire", "dmb ishld"), ("release", "dmb ish"), ("acqrel", "dmb ish"), ("seqcst", "dmb ish")] {
        let all = names(Target::A64_LINUX, &format!("func @main() {{\nb0:\n  fence {order}\n  ret\n}}\n"));
        assert!(all.iter().any(|l| l == want), "{order}: {all:#?}");
    }
}

#[test]
fn atomics_need_nothing_the_oldest_processors_lack() {
    const RMW: [(&str, &str); 5] = [("add", "add"), ("sub", "sub"), ("and", "and"), ("or", "orr"), ("xor", "eor")];
    for (ty, size) in [("i8", "b"), ("i16", "h"), ("i32", ""), ("i64", "")] {
        let accesses = |line: &str| {
            let all = names(Target::A64_LINUX, &format!("func @main(v0: ptr, v1: {ty}) -> i64 {{\nb0:\n  {line}\n  v9 = iconst.i64 0\n  ret v9\n}}\n"));
            let at = |l: &String| l.contains("[x0]");
            let list: Vec<String> = all.iter().filter(|l| at(l)).map(|l| l.split(' ').next().unwrap().into()).collect();
            let within = all.iter().skip_while(|l| !at(l)).skip(1).take_while(|l| !at(l)).map(|l| l.split(' ').next().unwrap().into()).collect::<Vec<String>>();
            (list, within)
        };
        for order in ["acquire", "seqcst"] {
            assert_eq!(accesses(&format!("v2 = aload.{ty} v0 {order}")).0, [format!("ldar{size}")]);
        }
        for (order, load, store) in [("relaxed", "ldxr", "stxr"), ("acquire", "ldaxr", "stxr"), ("release", "ldxr", "stlxr"), ("acqrel", "ldaxr", "stlxr"), ("seqcst", "ldaxr", "stlxr")] {
            let pair = [format!("{load}{size}"), format!("{store}{size}")];
            for (op, name) in RMW {
                assert_eq!(accesses(&format!("v2 = armw.{op} v0, v1 {order}")), (pair.to_vec(), vec![name.to_string()]));
            }
            assert_eq!(accesses(&format!("v2 = armw.xchg v0, v1 {order}")), (pair.to_vec(), vec![]));
            assert_eq!(accesses(&format!("v2, v3 = cmpxchg v0, v1, v1 {order}")), (pair.to_vec(), vec!["cmp".into(), "b.ne".into()]));
        }
    }
}

#[test]
fn frames_are_what_their_unwinding_word_says() {
    const PAIRS: [(u32, &str); 8] =
        [(1, "x20, x19"), (2, "x22, x21"), (4, "x24, x23"), (8, "x26, x25"), (0x100, "d9, d8"), (0x200, "d11, d10"), (0x400, "d13, d12"), (0x800, "d15, d14")];
    let mut largest = 0;
    for (ints, floats) in [(0, 0), (1, 0), (2, 0), (3, 1), (5, 4), (8, 8), (0, 3), (12, 12)] {
        let list = |first: usize, n: usize| (first..first + n).map(|v| format!("v{v}")).collect::<Vec<_>>();
        let loads: String = list(10, ints).iter().zip(0..).map(|(v, k)| format!("  {v} = load.i64 v0 + {} align 8\n", k * 8)).collect::<String>()
            + &list(40, floats).iter().zip(0..).map(|(v, k)| format!("  {v} = load.f64 v0 + {} align 8\n", 200 + k * 8)).collect::<String>();
        let stores: String = list(10, ints).into_iter().chain(list(40, floats)).zip(0..).map(|(v, k)| format!("  store {v}, v0 + {} align 8\n", 400 + k * 8)).collect();
        let code = compiled(&format!("declare @other()\nfunc @main(v0: ptr) {{\nb0:\n{loads}  call @other()\n{stores}  ret\n}}\n"));
        let all = lines(&code);
        assert_eq!(all[..2], ["stp x29, x30, [sp, #-0x10]!", "mov x29, sp"]);
        let pushed: Vec<&String> = all[2..].iter().take_while(|l| l.ends_with("[sp, #-0x10]!")).collect();
        let want: Vec<String> = PAIRS.iter().filter(|p| code.unwind & p.0 != 0).map(|p| format!("stp {}, [sp, #-0x10]!", p.1)).collect();
        assert_eq!(pushed.into_iter().cloned().collect::<Vec<_>>(), want);
        assert_eq!(code.unwind >> 24, 4);
        let popped: Vec<&String> = all.iter().filter(|l| l.ends_with("[sp], #0x10")).collect();
        let restored: Vec<String> = want.iter().rev().map(|l| l.replace("stp", "ldp").replace("[sp, #-0x10]!", "[sp], #0x10")).chain(["ldp x29, x30, [sp], #0x10".into()]).collect();
        assert_eq!(popped.into_iter().cloned().collect::<Vec<_>>(), restored);
        largest = largest.max(want.len());
    }
    assert_eq!(largest, 8);
}
