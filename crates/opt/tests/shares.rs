use dream_cpu::Cpu;
use dream_interp::{Machine, Val};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, optimize};

fn program(ty: &str, bytes: u32, apart: u32, by: &str, amount: i64, from: i64, plus: i64, checked: bool) -> String {
    let check = if checked { " v40 = cmp.ult v14, v3\n check.bounds v40\n" } else { "" };
    let mix = if ty.starts_with('f') { "fadd" } else { "add" };
    let sum = match (ty, bytes) {
        ("i64", _) => " v36 = or v35, v35\n".to_owned(),
        ("f32", _) => " v37 = bitcast.i32 v35\n v36 = zext.i64 v37\n".to_owned(),
        _ => " v36 = zext.i64 v35\n".to_owned(),
    };
    format!(
        "func @k(v0: ptr nonnull readonly noalias, v1: ptr nonnull noalias, v2: i64, v3: i64) noinline {{
b0:
 valid v0, v3 * {apart}
 valid v1, v2 * {bytes}
 v10 = iconst.i64 {from}
 v11 = iconst.i64 {amount}
 v12 = iconst.i64 1
 v13 = iconst.i64 {plus}
 jump b1(v10)
b1(v4: i64):
 v5 = cmp.ult v4, v2
 br v5, b2, b3
b2:
 v14 = {by} v4, v11
{check} v15 = add v14, v13
 v16 = addr v0 + v15 * {apart} + 0
 v17 = load.{ty} v16 + 0 align {bytes}
 v18 = addr v1 + v4 * {bytes} + 0
 v19 = load.{ty} v18 + 0 align {bytes}
 v20 = {mix} v17, v19
 store v20, v18 + 0 align {bytes}
 v21 = add v4, v12
 jump b1(v21)
b3:
 ret
}}
func @f(v0: i64, v1: i64) -> i64 {{
 slot s0 8192 align 64
 slot s1 4096 align 64
b0:
 v2 = slotaddr s0+0
 v3 = slotaddr s1+0
 v4 = iconst.i64 0
 v5 = iconst.i64 1
 v6 = iconst.i64 {count}
 v7 = iconst.i64 31
 jump b1(v4)
b1(v8: i64):
 v9 = {number}
 v10 = addr v2 + v8 * {bytes} + 0
 store v9, v10 + 0 align {bytes}
 store v9, v10 + {second} align {bytes}
 store v9, v10 + {third} align {bytes}
 v11 = addr v3 + v8 * {bytes} + 0
 store v9, v11 + 0 align {bytes}
 v12 = add v8, v5
 v13 = cmp.ult v12, v6
 br v13, b1(v12), b2
b2:
 call @k(v2, v3, v0, v1)
 jump b3(v4, v4)
b3(v30: i64, v31: i64):
 v34 = addr v3 + v30 * {bytes} + 0
 v35 = load.{ty} v34 + 0 align {bytes}
{sum} v38 = mul v31, v7
 v39 = add v38, v36
 v40 = add v30, v5
 v41 = cmp.ult v40, v6
 br v41, b3(v40, v39), b4
b4:
 ret v39
}}",
        count = 256,
        second = 256 * bytes,
        third = 512 * bytes,
        number = match ty {
            "f32" => "uitofp.f32 v8",
            "i64" => "mul v8, v7",
            "i8" => "trunc.i8 v8",
            _ => "trunc.i32 v8",
        }
    )
}

#[test]
fn an_element_that_several_turns_share_is_read_once_for_all() {
    let cpus = ["x86-64-v3", "znver5", "neoverse-n1"].map(|c| Cpu::named(c).unwrap());
    let mut in_vectors = 0;
    let mut all = 0;
    for (ty, bytes, apart) in [("i8", 1, 1), ("i32", 4, 4), ("f32", 4, 4), ("i64", 8, 8), ("i8", 1, 3), ("i32", 4, 12), ("f32", 4, 8), ("i64", 8, 24)] {
        for (by, amount) in [("lshr", 1), ("lshr", 2), ("lshr", 3), ("lshr", 4), ("lshr", 6), ("udiv", 3)] {
            for (from, plus, checked) in [(0, 0, false), (0, 0, true), (0, 3, true), (1, 0, true), (64, 0, true)] {
                let text = program(ty, bytes, apart, by, amount, from, plus, checked);
                let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
                verify::module(&m).unwrap();
                let f = m.find("f").unwrap();
                for cpu in cpus {
                    let mut after = m.clone();
                    optimize(&mut after, &Opts { verify: true, cpu, ..Opts::default() });
                    all += 1;
                    in_vectors += after.to_string().lines().any(|l| l.contains("store") && l.contains("align")) as u32 * (after.to_string().contains("splat") || after.to_string().contains("shuffle")) as u32;
                    for n in [0, 1, 5, 16, 63, 64, 65, 100, 128, 200, 256] {
                        for len in [n, n / 2, 7] {
                            let run = |m| format!("{:?}", Machine::new(m).call(f, &[Val::i64(n), Val::i64(len)]));
                            let (x, y) = (run(&m), run(&after));
                            assert_eq!(x, y, "{ty} each {apart} bytes, {by} {amount} from {from} plus {plus} checked {checked}, {n} of {len} for {}\n{after}", cpu.name);
                        }
                    }
                }
            }
        }
    }
    assert!(in_vectors * 3 > all * 2, "only {in_vectors} of {all} loops are done in vectors");
}
