use dream_a64::decode::decode;
use dream_codegen::{Ctx, compile};
use dream_cpu::Cpu;
use dream_ir::parse::parse_module;
use dream_ir::verify;
use dream_obj::Target;

const SIZES: [(&str, &str); 4] = [("i8", "b"), ("i16", "h"), ("i32", ""), ("i64", "")];
const ORDERS: [&str; 5] = ["relaxed", "acquire", "release", "acqrel", "seqcst"];

fn names(cpu: &str, text: &str) -> Vec<String> {
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap();
    let main = m.find("main").unwrap();
    let cx = Ctx { cpu: Cpu::named(cpu).unwrap(), check: true, target: Target::A64_LINUX, ..Ctx::default() };
    let code = compile(&m, main, m.bodies[main].as_ref().unwrap(), &cx);
    code.bytes.chunks(4).map(|w| decode(u32::from_le_bytes(w.try_into().unwrap())).unwrap().text(0)).collect()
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
            let pair = [format!("ld{}xr{size}", if acquires { "a" } else { "" }), format!("st{}xr{size}", if releases { "l" } else { "" })];
            for (op, name) in RMW {
                let line = format!("v2 = armw.{op} v0, v1 {order}");
                assert_eq!(accesses("apple-m1", ty, &line), [format!("{name}{suffix}")], "{line}");
                assert_eq!(accesses("armv8-a", ty, &line), pair, "{line}");
            }
            let line = format!("v2, v3 = cmpxchg v0, v1, v1 {order}");
            assert_eq!(accesses("apple-m1", ty, &line), [format!("cas{suffix}")]);
            assert_eq!(accesses("armv8-a", ty, &line), pair);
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
