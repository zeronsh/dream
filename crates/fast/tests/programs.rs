mod common;
use common::{agree, execute};
use dream_base::Span;
use dream_interp::diff::Native;
use dream_ir::parse::parse_module;
use dream_ir::*;

fn module(text: &str) -> (Module, FuncId) {
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap_or_else(|e| panic!("{e}\n{text}"));
    let main = m.find("main").unwrap();
    (m, main)
}
fn memory(seed: u64) -> Vec<u8> {
    (0..1024u64).map(|i| ((i + 3) * (seed * 2 + 0x9d) >> 3) as u8).collect()
}
fn agrees(text: &str) {
    let (m, main) = module(text);
    for seed in 0..8 {
        agree(m.clone(), main, memory(seed)).unwrap();
    }
}
fn native(text: &str) -> Native {
    let (m, main) = module(text);
    let mut mem = vec![0u64; 1024];
    let bytes = unsafe { std::slice::from_raw_parts_mut(mem.as_mut_ptr() as *mut u8, 8192) };
    execute(&m, main, bytes)
}

#[test]
fn arguments_on_the_stack() {
    let ints = 14;
    let floats = 11;
    let mut params = vec![];
    let mut loads = String::new();
    let mut sum = String::from("  v100 = iconst.i64 7\n  v101 = fconst.f64 0x0\n  v102 = vconst.i32x8 x0000000000000000000000000000000000000000000000000000000000000000\n");
    let (mut i, mut f, mut x, mut n) = (100, 101, 102, 103);
    for k in 0..ints + floats + 11 {
        let (ty, at) = match k % 3 {
            0 if k / 3 < ints => ("i64", k * 8),
            1 if k / 3 < floats => ("f64", k * 8),
            _ => ("i32x8", 256 + k * 8),
        };
        let v = params.len();
        params.push(format!("v{v}: {ty}"));
        loads += &format!("  v{} = load.{ty} v0 + {at} align 1\n", v + 1);
        match ty {
            "i64" => {
                sum += &format!("  v{n} = mul v{i}, v100\n  v{} = add v{n}, v{v}\n", n + 1);
                i = n + 1;
                n += 2;
            }
            "f64" => {
                sum += &format!("  v{n} = fsub v{f}, v{v}\n");
                f = n;
                n += 1;
            }
            _ => {
                sum += &format!("  v{n} = add v{x}, v{x}\n  v{} = xor v{n}, v{v}\n", n + 1);
                x = n + 1;
                n += 2;
            }
        }
    }
    let count = params.len();
    let args = (1..=count).map(|v| format!("v{v}")).collect::<Vec<_>>().join(", ");
    for slot in ["", "  slot s0 64 align 64\n"] {
        for how in ["call", "tail"] {
            let forward = (0..count).map(|v| format!("v{v}")).collect::<Vec<_>>().join(", ");
            let types = params.iter().map(|p| p.split(": ").nth(1).unwrap()).collect::<Vec<_>>();
            let swapped = {
                let mut order: Vec<usize> = (0..count).collect();
                for a in 0..count {
                    if let Some(b) = (a + 1..count).rev().find(|b| types[*b] == types[a] && order[a] == a && order[*b] == *b) {
                        order.swap(a, b);
                    }
                }
                order.iter().map(|v| format!("v{v}")).collect::<Vec<_>>().join(", ")
            };
            let touch = if slot.is_empty() { "" } else { "  v90 = slotaddr s0+0\n  store v0, v90 + 8 align 8\n" };
            let middle = match how {
                "call" => format!("{touch}  v91, v92, v93 = call @sum({swapped})\n  v94, v95, v96 = call @sum({forward})\n  v97 = sub v91, v94\n  ret v97, v95, v93\n"),
                _ => format!("{touch}  tailcall @sum({swapped})\n"),
            };
            agrees(&format!(
                "func @sum({p}) -> i64, f64, i32x8 {{\n{slot}b0:\n{sum}  ret v{i}, v{f}, v{x}\n}}\nfunc @middle({p}) -> i64, f64, i32x8 {{\n{slot}b0:\n{middle}}}\nfunc @main(v0: ptr) -> i64 {{\nb0:\n{loads}  v60, v61, v62 = call @middle({args})\n  store v61, v0 + 0 align 8\n  store v62, v0 + 64 align 1\n  ret v60\n}}\n",
                p = params.join(", ")
            ));
        }
    }
}

#[test]
fn context_parameters() {
    agrees(
        "func @leaf(v0: i64, v1: ptr ctx) -> i64 {
b0:
  v2 = load.i64 v1 + 0 align 8
  v3 = add v2, v0
  store v3, v1 + 0 align 8
  ret v3
}
func @other(v0: ptr ctx, v1: ptr) -> i64 {
b0:
  v2 = load.i64 v0 + 0 align 8
  v3 = call @leaf(v2, v1)
  v4 = load.i64 v0 + 0 align 8
  v5 = call @leaf(v3, v0)
  v6 = xor v4, v5
  v7 = load.i64 v0 + 0 align 8
  v8 = add v6, v7
  ret v8
}
func @swap(v0: ptr ctx, v1: ptr) -> i64 {
b0:
  tailcall @other(v1, v0)
}
func @keep(v0: ptr ctx, v1: ptr) -> i64 {
b0:
  tailcall @other(v0, v1)
}
func @main(v0: ptr) -> i64 {
b0:
  v1 = addr v0 + 8
  v2 = addr v0 + 64
  v3 = call @other(v1, v2)
  v4 = call @swap(v1, v2)
  v5 = call @keep(v2, v1)
  v6 = add v3, v4
  v7 = xor v6, v5
  ret v7
}
",
    );
}

#[test]
fn aligned_slots() {
    for align in [32, 64, 4096] {
        agrees(&format!(
            "func @probe(v0: i64, v1: ptr) -> i64, i64 {{
  slot s0 40 align {align}
  slot s1 3 align 1
  slot s2 32 align 32
b0:
  v2 = slotaddr s0+0
  v3 = slotaddr s2+0
  store v0, v2 + 8 align 8
  v4 = ptrtoint.i64 v2
  v5 = iconst.i64 {mask}
  v6 = and v4, v5
  v7 = ptrtoint.i64 v3
  v8 = iconst.i64 31
  v9 = and v7, v8
  v10 = add v6, v9
  v11 = iconst.i64 0
  v12 = cmp.eq v0, v11
  br v12, b1, b2
b1:
  ret v10, v0
b2:
  v13 = iconst.i64 1
  v14 = sub v0, v13
  v15, v16 = call @probe(v14, v2)
  v17 = load.i64 v2 + 8 align 8
  v18 = add v17, v16
  v19 = or v15, v10
  ret v19, v18
}}
func @main(v0: ptr) -> i64 {{
b0:
  v1 = iconst.i64 9
  v2, v3 = call @probe(v1, v0)
  v4 = iconst.i64 32
  v5 = shl v2, v4
  v6 = add v5, v3
  ret v6
}}
",
            mask = align - 1
        ));
    }
}

#[test]
fn deep_tail_calls() {
    agrees(
        "sig 0 (i64, i64) -> i64
func @even(v0: i64, v1: i64) -> i64 {
b0:
  v2 = iconst.i64 0
  v3 = cmp.eq v0, v2
  br v3, b1, b2
b1:
  ret v1
b2:
  v4 = iconst.i64 1
  v5 = sub v0, v4
  v6 = add v1, v0
  v7 = funcaddr @odd
  v8 = blackbox v7
  tailcall v8:sig0(v5, v6)
}
func @odd(v0: i64, v1: i64) -> i64 {
b0:
  v2 = iconst.i64 3
  v3 = mul v1, v2
  tailcall @even(v0, v3)
}
func @main(v0: ptr) -> i64 {
b0:
  v1 = iconst.i64 60000
  v2 = iconst.i64 1
  v3 = call @even(v1, v2)
  ret v3
}
",
    );
}

#[test]
fn fallible_calls() {
    agrees(
        "sig 0 (i64, ptr ctx) -> i64, f64 fails i64, i8
func @half(v0: i64, v1: ptr ctx) -> i64, f64 fails i64, i8 {
b0:
  v2 = iconst.i64 1
  v3 = and v0, v2
  v4 = trunc.b1 v3
  br v4, b1, b2 unlikely
b1 cold:
  v5 = iconst.i8 7
  fail v0, v5
b2:
  v6 = ashr v0, v2
  v7 = sitofp.f64 v6
  ret v6, v7
}
func @quarter(v0: i64, v1: ptr ctx) -> i64, f64 fails i64, i8 {
b0:
  invoke @half(v0, v1) ok b1 err b2(v0)
b1(v2: i64, v3: f64):
  tailcall @half(v2, v1)
b2(v4: i64, v5: i8, v6: i64):
  v7 = add v4, v6
  fail v7, v5
}
func @main(v0: ptr) -> i64 {
b0:
  v1 = iconst.i64 0
  jump b1(v1, v1)
b1(v2: i64, v3: i64):
  v4 = iconst.i64 64
  v5 = cmp.slt v2, v4
  br v5, b2, b5
b2:
  v6 = funcaddr @quarter
  v7 = blackbox v6
  invoke v7:sig0(v2, v0) ok b3(v2) err b4
b3(v8: i64, v9: f64, v10: i64):
  v11 = iconst.i64 1
  v12 = add v10, v11
  v13 = fptosi.i64 v9
  v14 = add v13, v8
  v15 = add v14, v3
  jump b1(v12, v15)
b4(v16: i64, v17: i8) cold:
  v18 = zext.i64 v17
  v19 = mul v18, v16
  v20 = xor v3, v19
  v21 = iconst.i64 1
  v22 = add v2, v21
  jump b1(v22, v20)
b5:
  ret v3
}
",
    );
}

#[test]
fn switches() {
    let sets: [(&str, Vec<i64>); 9] = [
        ("i64", (0..40).collect()),
        ("i64", vec![-3, -2, -1, 0, 1, 5, 9]),
        ("i64", vec![i64::MIN, -5, 0, 1 << 40, i64::MAX, 77, 78, 79, 1000]),
        ("i64", (0..12).map(|k| (1 << 50) + k).collect()),
        ("i32", vec![-2147483648, 2147483647, 0, 9, 100000]),
        ("i32", (0..300).map(|k| k * 3 - 100).collect()),
        ("i8", (-128..128).collect()),
        ("i16", vec![-1, 1, 2, 3, 32767]),
        ("i64", vec![]),
    ];
    for (ty, keys) in sets {
        let cases = keys.iter().enumerate().map(|(i, k)| if i % 5 == 0 { format!("{k}: b4(v3)") } else { format!("{k}: b{}", 6 + i % 7) }).collect::<Vec<_>>().join(", ");
        let probes: Vec<i64> = keys.iter().flat_map(|k| [*k, k.wrapping_add(1), k.wrapping_sub(1)]).chain([0, 1 << 32, -1]).collect();
        let bytes: String = probes.iter().flat_map(|p| p.to_le_bytes()).map(|b| format!("{b:02x}")).collect();
        let narrow = if ty == "i64" { "  v7 = or v6, v6\n".to_string() } else { format!("  v7 = trunc.{ty} v6\n") };
        let mut arms = String::new();
        for k in 0..7 {
            arms += &format!("b{}:\n  v{} = iconst.i64 {}\n  jump b4(v{})\n", 6 + k, 30 + k, k * 1000 + 17, 30 + k);
        }
        agrees(&format!(
            "global $probes align 8 x{bytes}
func @main(v0: ptr) -> i64 {{
b0:
  v1 = iconst.i64 0
  jump b1(v1, v1)
b1(v2: i64, v3: i64):
  v4 = iconst.i64 {n}
  v5 = cmp.ult v2, v4
  br v5, b2, b3
b2:
  v20 = global $probes+0
  v21 = addr v20 + v2 * 8 + 0
  v6 = load.i64 v21 + 0 align 8
{narrow}  switch v7 [{cases}{sep}else b5]
b3:
  ret v3
b4(v10: i64):
  v11 = iconst.i64 31
  v12 = mul v3, v11
  v13 = add v12, v10
  v14 = iconst.i64 1
  v15 = add v2, v14
  jump b1(v15, v13)
b5:
  v16 = iconst.i64 -9
  jump b4(v16)
{arms}}}
",
            n = probes.len(),
            sep = if cases.is_empty() { "" } else { ", " }
        ));
    }
    agrees(
        "func @main(v0: ptr) -> i64 {
b0:
  v1 = load.i8 v0 + 1 align 1
  v2 = trunc.b1 v1
  switch v2 [0: b1, else b2]
b1:
  v3 = iconst.i64 5
  ret v3
b2:
  v4 = iconst.i64 6
  ret v4
}
",
    );
}

#[test]
fn tables_of_functions_and_globals() {
    agrees(
        "sig 0 (i64) -> i64
global $table align 8 x000000000000000000000000000000000000000000000000 reloc 0 @double+0 reloc 8 @negate+0 reloc 16 $state+16
global $state align 32 writable x0100000000000000 zero 4000
func @double(v0: i64) -> i64 {
b0:
  v1 = add v0, v0
  ret v1
}
func @negate(v0: i64) -> i64 {
b0:
  v1 = neg v0
  ret v1
}
func @main(v0: ptr) -> i64 {
b0:
  v1 = global $table+0
  v2 = load.i64 v0 + 0 align 8
  v3 = iconst.i64 1
  v4 = and v2, v3
  v5 = addr v1 + v4 * 8 + 0
  v6 = load.ptr v5 + 0 align 8
  v7 = call v6:sig0(v2)
  v8 = load.ptr v1 + 16 align 8
  store v7, v8 + 0 align 8
  v9 = global $state+0
  v10 = load.i64 v9 + 16 align 8
  v11 = iconst.i64 3
  v12 = addr v9 + v11 * 1000 + 8
  v13 = load.i64 v12 + 0 align 8
  store v10, v12 + 0 align 8
  v14 = addr v9 + v4 * 2 + 3000
  v15 = load.i64 v14 + 2 align 1
  v16 = add v10, v13
  v17 = xor v16, v15
  v18 = load.i64 v9 + 0 align 8
  v19 = add v17, v18
  ret v19
}
",
    );
}

#[test]
fn large_frames() {
    let program = "func @main(v0: ptr) -> i64 {
  slot s0 8 align 8
  slot s1 3000000 align 8
  slot s2 8 align 8
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = slotaddr s0+0
  v3 = slotaddr s1+2999992
  v4 = slotaddr s2+0
  store v1, v2 + 0 align 8
  store v2, v3 + 0 align 8
  v5 = load.ptr v3 + 0 align 8
  v6 = load.i64 v5 + 0 align 8
  store v6, v4 + 0 align 8
  v7 = load.i64 v4 + 0 align 8
  v8 = iconst.i64 2000000
  v9 = slotaddr s1+0
  v10 = addr v9 + v8 * 1 + 16
  store v7, v10 + 0 align 8
  v11 = load.i64 v9 + 2000016 align 8
  ret v11
}
";
    std::thread::Builder::new().stack_size(16 << 20).spawn(|| agrees(program)).unwrap().join().unwrap();
}

#[test]
fn every_trap() {
    for &code in TrapCode::ALL {
        let text = format!(
            "func @deep(v0: i64) -> i64 {{
b0:
  v1 = iconst.i64 200
  v2 = cmp.ult v0, v1
  check.{code} v2
  v3 = iconst.i64 1
  v4 = add v0, v3
  v5 = call @deep(v4)
  v6 = add v5, v3
  ret v6
}}
func @main(v0: ptr) -> i64 {{
b0:
  v1 = iconst.i64 0
  v2 = call @deep(v1)
  ret v2
}}
"
        );
        agrees(&text.replace("200", "100"));
        assert_eq!(native(&text), Native::Trapped(Some(code)));
        assert_eq!(native(&format!("func @main(v0: ptr) -> i64 {{\nb0:\n  trap.{code}\n}}\n")), Native::Trapped(Some(code)));
    }
}

#[test]
fn trap_and_line_positions() {
    let sig = Sig { params: vec![Param::new(Type::I64); 2], rets: vec![Type::I64], errs: None };
    let mut m = Module::default();
    let id = m.declare("f", sig.clone(), FuncAttrs::default());
    let mut f = Function { sig, ..Default::default() };
    let mut b = Builder::start(&mut f);
    let spans: Vec<Span> = (0..4).map(|k| Span { lo: k * 10 + 1, hi: k * 10 + 5, ..Span::NONE }).collect();
    let mut v = b.param(0);
    for (k, op) in [CkOp::SAdd, CkOp::SMul, CkOp::USub].into_iter().enumerate() {
        b.span = spans[k];
        let w = b.param(1);
        v = b.ins(Inst::Ck(op, v, w));
    }
    b.span = spans[3];
    b.ret(&[v]);
    m.define(id, f);
    let code = dream_fast::compile(&m, id, m.bodies[id].as_ref().unwrap());
    let traps: Vec<Span> = code.traps.iter().map(|t| t.2).collect();
    assert_eq!(traps, spans[..3]);
    for t in &code.traps {
        assert_eq!(code.bytes[t.0 as usize..][..2], [0x0f, 0x0b]);
    }
    assert!(code.lines.is_sorted_by_key(|l| l.0));
    let lines: Vec<Span> = code.lines.iter().map(|l| l.1).filter(|s| *s != Span::NONE).collect();
    assert!(lines.starts_with(&spans[..3]), "{lines:?}");
}

#[test]
fn stack_switching() {
    let text = "func @worker(v0: i64) noinline {
b0:
  v1 = global $back+0
  v2 = global $here+0
  jump b1(v0, v0)
b1(v3: i64, v4: i64):
  v5 = load.ptr v1 + 0 align 8
  v6 = add v3, v4
  v7 = switchstack v2, v5, v6
  v8 = call @twice(v7)
  jump b1(v8, v6)
}
func @twice(v0: i64) -> i64 noinline {
b0:
  v1 = add v0, v0
  ret v1
}
global $back align 8 writable x0000000000000000
global $here align 8 writable x0000000000000000
func @main(v0: ptr) -> i64 {
b0:
  v1 = addr v0 + 8136
  v2 = funcaddr @worker
  store v2, v1 + 0 align 8
  v3 = addr v0 + 8088
  v4 = global $here+0
  store v3, v4 + 0 align 8
  v5 = iconst.i64 0
  jump b1(v5, v5)
b1(v6: i64, v7: i64):
  v8 = load.ptr v4 + 0 align 8
  v9 = global $back+0
  v10 = switchstack v9, v8, v6
  v11 = iconst.i64 10
  v12 = mul v7, v11
  v13 = add v12, v10
  v14 = iconst.i64 1
  v15 = add v6, v14
  v16 = iconst.i64 5
  v17 = cmp.ult v15, v16
  br v17, b1(v15, v13), b2
b2:
  ret v13
}
";
    let (mut total, mut previous) = (0i64, 0i64);
    for k in 0..5 {
        previous += if k == 0 { 0 } else { 2 * k };
        total = total * 10 + previous;
    }
    assert_eq!(native(text), Native::Returned(total));
}

#[test]
fn machine_operations() {
    let pid = native("func @main(v0: ptr) -> i64 {\nb0:\n  v1 = iconst.i64 39\n  v2 = syscall(v1)\n  ret v2\n}\n");
    assert_eq!(pid, Native::Returned(std::process::id() as i64));
    let same = native(
        "func @main(v0: ptr) -> i64 {
b0:
  v1 = threadptr
  v2 = load.ptr v1 + 0 align 8
  v3 = cmp.eq v1, v2
  v4 = cyclecount
  prefetch v0
  fence seqcst
  v5 = cyclecount
  v6 = cmp.ult v4, v5
  v7 = and v3, v6
  v8 = zext.i64 v7
  ret v8
}
",
    );
    assert_eq!(same, Native::Returned(1));
    let bad = "func @main(v0: ptr) -> i64 {\nb0:\n  v1 = iconst.ptr 8\n  v2 = load.i64 v1 + 0 align 8 volatile\n  v3 = iconst.i64 0\n  ret v3\n}\n";
    assert!(matches!(native(bad), Native::Crashed(s) if s.starts_with("signal 11 at @main")));
    let endless = "func @main(v0: ptr) -> i64 {\nb0:\n  jump b1\nb1:\n  jump b1\n}\n";
    assert!(matches!(native(endless), Native::Crashed(s) if s.contains("did not finish")));
}
