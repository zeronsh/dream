#![cfg(any(all(target_arch = "x86_64", target_os = "freebsd"), all(any(target_arch = "x86_64", target_arch = "riscv64"), target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{GETPID, GUARDED, LEFT_BEHIND, RESUME, SWITCH, UNMAPPED, agree, agree_on, execute, execute_at, frame_sizes, is_trap, on_threads, valid};
use dream_fast::jit::Edge;
use dream_base::Span;
use dream_interp::diff::Native;
use dream_ir::parse::parse_module;
use dream_ir::*;
use dream_obj::Target;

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
    valid(&m);
    agree_on(m, main, (0..8).map(memory)).unwrap();
}
fn native(text: &str) -> Native {
    let (m, main) = module(text);
    let mut mem = vec![0u64; 1024];
    let bytes = unsafe { std::slice::from_raw_parts_mut(mem.as_mut_ptr() as *mut u8, 8192) };
    execute(&m, main, bytes)
}

#[test]
fn a_call_that_may_fail_with_moves_before_the_branch() {
    valid(
        &module(
            "sig 0 (i64, i32x4, ptr noalias readonly nonnull ctx deref 16, i64) -> i32
sig 1 (ptr nonnull unshared, ptr noalias nonnull align 16, ptr noalias readonly nonnull deref 8) -> i64 fails i8, i32x2
global $fp0 align 8 x0000000000000000 reloc 0 @f0+0
global $fp1 align 8 x0000000000000000 reloc 0 @f1+0

declare @f0(i64, i32x4, ptr noalias readonly nonnull ctx deref 16, i64) -> i32

declare @f1(ptr, ptr, ptr) -> i64 fails i8, i32x2

declare @f2(i32x2, ptr, i8, i64, ptr, ptr, b1) fails i32x4

func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.ptr 0
  v2 = iconst.ptr 0
  v3 = iconst.i64 0
  v4 = iconst.b1 0
  br v4, b1, b2 unlikely
b1:
  v5 = vconst.i32x4 x00000000000000000000000000000000
  v6 = iconst.i64 1
  v7 = iconst.ptr 0
  v8 = iconst.ptr 0
  v9 = call v8:sig0(v6, v5, v7, v3)
  v10 = iconst.i64 0
  ret v10
b2:
  v11 = iconst.i64 0
  v12 = iconst.i64 1
  v13 = vconst.i32x4 x00000000000000000000000000000000
  v14 = iconst.i64 1
  v15 = call @f0(v12, v13, v1, v14)
  v16 = iconst.ptr 0
  v17 = iconst.ptr 0
  invoke v17:sig1(v16, v1, v2) ok b3 err b4
b3(v18: i64):
  v19 = iconst.i64 0
  store v19, v0 + 0 align 8
  ret v19
b4(v20: i8, v21: i32x2):
  ret v11
}
",
        )
        .0,
    );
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
fn chains_with_as_many_parameters_as_they_have_room_for() {
    let (vectors, words) = (Conv::CHAIN_VECTORS * 2, Conv::CHAIN_WORDS - 1);
    let params: String = (0..vectors + words).map(|v| format!(", v{}: {}", v + 1, if v < vectors { "i64x4" } else { "i64" })).collect();
    let (mut sum, mut n, mut x) = (String::new(), 100, 0);
    for v in 1..=vectors + words {
        let lanes = if v <= vectors { 4 } else { 1 };
        for lane in 0..lanes {
            let word = if lanes == 1 { format!("v{v}") } else { format!("v{n}") };
            if lanes != 1 {
                sum += &format!("  v{n} = extract v{v}, {lane}\n");
                n += 1;
            }
            sum += &format!("  v{n} = add v{x}, v{x}\n  v{} = xor v{n}, {word}\n", n + 1);
            x = n + 1;
            n += 2;
        }
    }
    let values = |skip: usize, to: usize| (0..vectors).map(|v| (v + skip) % vectors).chain((0..words).map(|w| vectors + (w + skip) % words)).map(|v| format!(", v{}", v + to)).collect::<String>();
    let loads: String = (0..vectors + words).map(|v| if v < vectors { format!("  v{} = load.i64x4 v0 + {} align 8\n", v + 10, v * 32) } else { format!("  v{} = load.i64 v0 + {} align 8\n", v + 10, v * 8) }).collect();
    let (rotated, loaded) = (values(1, 1), values(0, 10));
    agrees(&format!(
        "func @sum(v0: i64{params}) chain -> i64 {{\nb0:\n{sum}  ret v{x}\n}}\nfunc @rotated(v0: i64{params}) chain -> i64 {{\nb0:\n  tailcall @sum(v0{rotated})\n}}\nfunc @begin(v0: ptr) chain -> i64 {{\nb0:\n  v1 = load.i64 v0 + 8 align 8\n{loads}  tailcall @rotated(v1{loaded})\n}}\nfunc @main(v0: ptr) -> i64 {{\nb0:\n  v1 = call @begin(v0)\n  v2 = load.i64 v0 + 8 align 8\n{loads}  v3 = call @sum(v2{loaded})\n  v4 = sub v1, v3\n  ret v4\n}}\n"
    ));
}

#[test]
fn chains_go_round_without_growing_the_stack() {
    let words = Conv::CHAIN_WORDS - 1;
    let params: String = (1..=words).map(|v| format!(", v{v}: i64")).collect();
    let turned: String = (0..words).map(|v| format!(", v{}", (v + 1) % words + 1)).collect();
    let loads: String = (1..=words).map(|v| format!("  v{} = load.i64 v0 + {} align 8\n", v + 20, v * 8)).collect();
    let loaded: String = (1..=words).map(|v| format!(", v{}", v + 20)).collect();
    let sum: String = (2..=words).map(|v| format!("  v{} = add v{}, v{}\n  v{} = xor v{}, v{v}\n", v * 2 + 40, v * 2 + 39, v * 2 + 39, v * 2 + 41, v * 2 + 40)).collect();
    for (one, other) in [(0, 0), (0, 64), (64, 32), (16, 0)] {
        let link = |name: &str, next: &str, align: usize| {
            let (slot, touch) = if align == 0 { (String::new(), "") } else { (format!("  slot s0 64 align {align}\n"), "  v90 = slotaddr s0+0\n  store v0, v90 + 8 align 8\n") };
            format!("func @{name}(v0: i64{params}) chain -> i64 noinline {{\n{slot}b0:\n{touch}  v30 = iconst.i64 0\n  v31 = cmp.eq v0, v30\n  br v31, b1, b2\nb1:\n  v43 = add v1, v30\n{sum}  ret v{}\nb2:\n  v32 = iconst.i64 1\n  v33 = sub v0, v32\n  tailcall @{next}(v33{turned})\n}}\n", words * 2 + 41)
        };
        let (ping, pong) = (link("ping", "pong", one), link("pong", "ping", other));
        agrees(&format!("{ping}{pong}func @main(v0: ptr) -> i64 {{\nb0:\n  v1 = iconst.i64 100003\n{loads}  v2 = call @ping(v1{loaded})\n  ret v2\n}}\n"));
    }
}

#[test]
fn addresses_that_walk_with_a_counter() {
    let around = |loops: &str| {
        agrees(&format!(
            "func @loops(v0: ptr, v1: i64, v2: i64, v3: i64) -> i64 noinline {{\nb0:\n  v4 = iconst.i64 0\n  v5 = iconst.i64 1\n  v6 = iconst.i64 -1\n  v7 = iconst.i64 3\n{loops}}}\nfunc @main(v0: ptr) -> i64 {{\nb0:\n  v1 = load.i64 v0 + 0 align 8\n  v2 = iconst.i64 15\n  v3 = and v1, v2\n  v4 = iconst.i64 1\n  v5 = add v3, v4\n  v6 = load.i64 v0 + 8 align 8\n  v7 = and v6, v2\n  v8 = add v7, v4\n  v9 = iconst.i64 9223372036854775807\n  v10 = call @loops(v0, v5, v8, v9)\n  v11 = iconst.i64 4611686018427387909\n  v12 = call @loops(v0, v8, v5, v11)\n  v13 = add v12, v12\n  v14 = xor v10, v13\n  ret v14\n}}\n"
        ));
    };
    around(
        "  jump b1(v4, v4)
b1(v10: i64, v11: i64):
  v12 = addr v0 + v10 * 4 + 0
  v13 = load.i32 v12 + 0 align 4
  v14 = zext.i64 v13
  v15 = xor v14, v11
  v16 = add v15, v15
  v17 = add v10, v5
  v18 = cmp.ule v17, v1
  br v18, b2, b3
b2:
  v19 = cmp.ne v17, v3
  br v19, b1(v17, v16), b3
b3:
  v20 = add v16, v17
  ret v20
",
    );
    around(
        "  jump b1(v1, v4)
b1(v10: i64, v11: i64):
  v12 = add v10, v6
  v13 = addr v0 + v12 * 8 + 16
  v14 = load.i64 v13 + 0 align 8
  v15 = addr v0 + v12 * 2 + 6
  v16 = load.i16 v15 + 0 align 2
  v17 = sext.i64 v16
  v18 = xor v14, v17
  v19 = add v18, v11
  v20 = cmp.ne v12, v4
  br v20, b1(v12, v19), b2(v12)
b2(v21: i64):
  v22 = add v19, v21
  ret v22
",
    );
    around(
        "  jump b1(v4, v4)
b1(v10: i64, v11: i64):
  jump b2(v4, v11)
b2(v12: i64, v13: i64):
  v14 = mul v12, v2
  v15 = add v14, v10
  v16 = addr v0 + v15 * 2 + 0
  v17 = load.i16 v16 + 0 align 2
  v18 = zext.i64 v17
  v19 = add v13, v13
  v20 = add v19, v18
  v21 = add v12, v5
  v22 = cmp.ult v21, v1
  br v22, b2(v21, v20), b3
b3:
  v23 = add v10, v5
  v24 = addr v0 + v10 * 20 + 512
  store v20, v24 + 4 align 4
  v25 = cmp.ult v23, v2
  br v25, b1(v23, v20), b4
b4:
  v26 = add v20, v23
  ret v26
",
    );
    around(
        "  v8 = iconst.i64 64
  jump b1(v5, v4)
b1(v10: i64, v11: i64):
  v12 = addr v0 + v10 * 12 + 0
  v13 = load.i32 v12 + 8 align 4
  v14 = sext.i64 v13
  v15 = add v14, v11
  v16 = and v13, v13
  v17 = trunc.b1 v16
  v18 = add v10, v7
  br v17, b2, b3
b2:
  store v13, v12 + 0 align 4
  v19 = cmp.ult v18, v8
  br v19, b1(v18, v15), b4(v18)
b3:
  v20 = add v10, v5
  v21 = cmp.ult v20, v8
  br v21, b1(v20, v15), b4(v20)
b4(v22: i64):
  v23 = xor v22, v15
  ret v23
",
    );
    around(
        "  v8 = iconst.i64 0
  jump b1(v7, v4)
b1(v10: i64, v11: i64):
  v12 = add v10, v6
  v13 = addr v0 + v12 * 2 + 0
  v14 = load.i16 v13 + 0 align 2
  v15 = sext.i64 v14
  v16 = add v15, v11
  v17 = cmp.ne v12, v8
  br v17, b1(v12, v16), b2
b2:
  v18 = add v16, v12
  ret v18
",
    );
    around(
        "  jump b1(v4, v4)
b1(v10: i64, v11: i64):
  v12 = cmp.ult v10, v1
  br v12, b2, b5
b2:
  jump b3(v4, v11)
b3(v13: i64, v14: i64):
  v15 = cmp.ult v13, v1
  br v15, b4, b6
b4:
  v16 = addr v0 + v10 * 8 + 0
  v17 = load.i64 v16 + 0 align 8
  v18 = add v10, v5
  v19 = add v13, v18
  v20 = addr v0 + v19 * 8 + 0
  v21 = load.i64 v20 + 0 align 8
  v22 = xor v14, v17
  v23 = add v22, v21
  v24 = add v13, v5
  jump b3(v24, v23)
b6:
  v25 = add v10, v5
  jump b1(v25, v14)
b5:
  ret v11
",
    );
}

#[test]
fn context_parameters() {
    agrees(
        "func @leaf(v0: i64, v1: ptr ctx deref 8) -> i64 {
b0:
  v2 = load.i64 v1 + 0 align 8
  v3 = add v2, v0
  store v3, v1 + 0 align 8
  ret v3
}
func @other(v0: ptr ctx deref 8, v1: ptr) -> i64 {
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
func @swap(v0: ptr ctx deref 8, v1: ptr) -> i64 {
b0:
  tailcall @other(v1, v0)
}
func @keep(v0: ptr ctx deref 8, v1: ptr) -> i64 {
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
fn call_targets_survive_calls_with_many_results() {
    for results in 1..=8 {
        for context in ["ptr nonnull ctx deref 24", "ptr nonnull"] {
            let types = vec!["i64"; results].join(", ");
            let mut text = format!("sig 0 ({context}, i64) -> {types}\nfunc @many(v0: {context}, v1: i64) -> {types} noinline {{\nb0:\n  v2 = load.i64 v0 + 16 align 8\n");
            (0..results).for_each(|k| text += &format!("  v{} = iconst.i64 {}\n  v{} = mul v1, v{}\n  v{} = add v{}, v2\n", 10 + k, 2 * k + 3, 20 + k, 10 + k, 30 + k, 20 + k));
            let list = |from: usize| (0..results).map(|k| format!("v{}", from + k)).collect::<Vec<_>>().join(", ");
            text += &format!("  ret {}\n}}\nfunc @main(v0: ptr) -> i64 {{\nb0:\n  v1 = funcaddr @many\n  store v1, v0 + 0 align 8\n  v2 = load.ptr v0 + 0 align 8\n  v3 = load.i64 v0 + 8 align 8\n", list(30));
            for call in 1..=3 {
                text += &format!("  {} = call v2:sig0(v0, v3)\n", list(call * 100));
            }
            text += "  v400 = iconst.i64 0\n  store v400, v0 + 0 align 8\n";
            for k in 0..3 * results {
                text += &format!("  v{} = add v{}, v{}\n  v{} = rotl v{}, v3\n", 401 + 2 * k, 400 + 2 * k, (k / results + 1) * 100 + k % results, 402 + 2 * k, 401 + 2 * k);
            }
            text += &format!("  ret v{}\n}}\n", 400 + 6 * results);
            agrees(&text);
        }
    }
}

#[test]
fn values_across_a_call_come_before_its_results() {
    agrees(
        "sig 0 (i64, i32, ptr, i64, ptr, f64, ptr ctx, ptr, ptr, i64, ptr, i32, f64, f64, ptr, ptr, i64, ptr) -> i8, i64, f64, i32, b1, i64, i64, i8
func @f0(v0: i64, v1: i32, v2: ptr, v3: i64, v4: ptr, v5: f64, v6: ptr ctx, v7: ptr, v8: ptr, v9: i64, v10: ptr, v11: i32, v12: f64, v13: f64, v14: ptr, v15: ptr, v16: i64, v17: ptr) -> i8, i64, f64, i32, b1, i64, i64, i8 {
b0:
  v18 = iconst.i8 0
  v19 = iconst.i64 0
  v20 = fconst.f64 0x0
  v21 = iconst.i32 0
  v22 = iconst.b1 0
  v23 = iconst.i64 0
  v24 = iconst.i64 0
  v25 = iconst.i8 0
  ret v18, v19, v20, v21, v22, v23, v24, v25
}
func @f3(v0: i64, v1: i32, v2: i8) -> i32 fails i32 {
b0:
  v3 = iconst.i32 0
  ret v3
}
func @main(v0: ptr) -> i64 export {
  slot s0 128 align 32
  slot s1 32 align 256
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = fconst.f64 0x0
  v3 = addr v0 + 0
  v4 = addr v0 + 992
  v5 = slotaddr s0+0
  v6 = slotaddr s1+0
  v7 = iconst.i64 0
  v8 = iconst.i64 0
  v9 = funcaddr @f0
  v10, v11, v12, v13, v14, v15, v16, v17 = call v9:sig0(v7, v1, v5, v8, v0, v2, v3, v0, v5, v7, v6, v1, v2, v2, v0, v0, v7, v3)
  v18 = fmul v12, v12
  v19 = iconst.i64 0
  v20, v21 = mulwide.u v19, v19
  v22 = iconst.i64 17
  v23 = urem v7, v22
  memcopy v6, v0, v23 align 1
  v24 = iconst.i64 1
  v25 = iconst.i64 0
  v26 = cmp.eq v21, v25
  v27 = sext.i16 v17
  jump b1(v10)
b1(v28: i8):
  v29 = fconst.f64 0x0
  v30 = usubsat v15, v23
  v31 = iconst.i64 2
  v32 = umin v15, v31
  jump b2
b2:
  v33 = iconst.i64 0
  v34 = cmp.ult v33, v32
  br v34, b3, b4
b3:
  v35 = load.f64 v4 + 0 align 8
  store v35, v5 + 0 align 8
  jump b2
b4:
  v36 = iconst.i64 3
  v37 = umin v21, v36
  v38 = iconst.i8 0
  invoke @f3(v24, v13, v38) ok b5 err b6
b5(v39: i32):
  v40 = iconst.i64 0
  ret v40
b6(v41: i32):
  v42 = iconst.i64 0
  switch v42 [else b8]
b8:
  v44 = iconst.i32 0
  v45 = iconst.i64 0
  v46 = iconst.i64 1
  v47 = funcaddr @f0
  v48, v49, v50, v51, v52, v53, v54, v55 = call v47:sig0(v16, v44, v0, v45, v3, v29, v5, v6, v0, v46, v4, v1, v18, v29, v0, v0, v24, v5)
  v56 = iconst.i32 0
  v57 = iconst.i8 0
  invoke @f3(v20, v56, v57) ok b9 err b10
b9(v58: i32):
  v59 = iconst.i64 0
  ret v59
b10(v60: i32) cold:
  v61 = xor v37, v30
  v62 = zext.i64 v28
  v63 = xor v61, v62
  v64 = zext.i64 v27
  v65 = xor v63, v64
  v66 = sext.i64 v26
  v67 = xor v65, v66
  ret v67
}
",
    );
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
fn switch_keys_are_read_modulo_the_width() {
    for (ty, bits) in [("b1", 1), ("i8", 8), ("i16", 16), ("i32", 32)] {
        let top = 1i64 << (bits - 1);
        for keys in [vec![top], vec![2 * top - 1, 0], vec![top, top - 1, 0], vec![2 * top - 1, 2 * top - 2, top, top + 1, 1], vec![0, 1, 2 * top + 1, 2, 2 * top + 3, 3]] {
            for probe in [0, 1, 2, 3, top - 1, top, top + 1, 2 * top - 2, 2 * top - 1] {
                let cases: Vec<String> = keys.iter().enumerate().map(|(k, key)| format!("{key}: b{}", k + 2)).collect();
                let blocks: String = (0..keys.len()).map(|k| format!("b{}:\n  v{} = iconst.i64 {}\n  ret v{}\n", k + 2, k + 20, k + 7, k + 20)).collect();
                agrees(&format!(
                    "func @main(v0: ptr) -> i64 {{
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = iconst.i64 0
  v3 = and v1, v2
  v4 = iconst.i64 {probe}
  v5 = or v3, v4
  v6 = trunc.{ty} v5
  switch v6 [{}, else b1]
b1:
  ret v2
{blocks}}}
",
                    cases.join(", ")
                ));
            }
        }
    }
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
fn values_kept_in_the_result_register_of_a_call_that_writes_none() {
    let program = "func @f1() fails i8 noinline {
b0:
  ret
}
func @main(v0: ptr) -> i64 export {
b0:
  v2 = iconst.ptr 0
  v3 = vconst.i64x2 x00000000000000000000000000000000
  store v3, v2 + 0 align 16
  v4 = iconst.i64 0
  invoke @f1() ok b1 err b2
b1:
  v7 = iconst.i64 0
  ret v7
b2(v8: i8) cold:
  ret v4
}
";
    valid(&parse_module(program).unwrap());
}

#[test]
fn a_shift_leaves_a_value_that_is_shifted_again() {
    agrees(
        "sig 0 (i64, i32, i8, i8, i64) -> i32 fails ()

func @f0(v0: i64, v1: i32, v2: i8, v3: i8, v4: i64) -> i32 fails () {
b0:
  v5 = iconst.i32 0
  ret v5
}

func @f1(v0: i32, v1: i32) -> i32 {
b0:
  v2 = iconst.i32 0
  ret v2
}

func @f2(v0: ptr, v1: ptr, v2: i32) -> i32 {
b0:
  ret v2
}

func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = load.i8 v0 + 4 align 1
  v3 = load.i32 v0 + 8 align 4
  v4 = addr v0 + 256
  v5 = iconst.ptr 0
  v6 = iconst.ptr 0
  v7 = zext.i64 v3
  v8 = iconst.i64 0
  v9 = iconst.b1 0
  v10 = iconst.i64 0
  v11 = trunc.i16 v8
  invoke @f0(v10, v3, v2, v2, v8) ok b1 err b14(v8)
b1(v12: i32):
  jump b2(v12)
b2(v13: i32):
  v14 = iconst.i64 0
  v15 = bitcast.i64 v7
  v16 = ssubsat v2, v2
  v17 = iconst.i32 1
  v18 = call @f1(v12, v17)
  v19 = iconst.i64 0
  v20 = funcaddr @f0
  invoke v20:sig0(v19, v12, v2, v2, v15) ok b3 err b4
b3(v21: i32):
  v22 = iconst.i64 0
  v23 = call @f1(v13, v3)
  v24 = iconst.i64 0
  ret v24
b4 cold:
  jump b5(v3)
b5(v25: i32):
  v26 = call @f2(v4, v5, v18)
  v27 = iconst.i64 0
  invoke @f0(v27, v18, v2, v16, v15) ok b6 err b9
b6(v28: i32):
  v76 = iconst.b1 0
  v30 = iconst.i64 0
  invoke @f0(v30, v3, v16, v2, v15) ok b7(v25) err b8
b7(v31: i32, v32: i32):
  v77 = iconst.i64 0
  store v11, v0 + 50 align 2
  jump b13
b8 cold:
  v34 = iconst.i64 0
  ret v34
b9 cold:
  v75 = iconst.b1 0
  v36, v37 = mulwide.u v7, v15
  v38 = iconst.i64 1
  v39 = iconst.i64 0
  jump b10(v39, v18, v18, v2)
b10(v40: i64, v41: i32, v42: i32, v43: i8):
  v44 = cmp.ult v40, v38
  br v44, b11, b12(v36, v75)
b11:
  v45 = bswap v41
  v46 = rotr v16, v43
  v47 = call @f1(v12, v45)
  jump b10(v40, v47, v18, v46)
b12(v48: i64, v49: b1):
  v50 = addr v6 + v36 * 4 + 0
  store v1, v50 + 0 align 4
  jump b13
b13:
  v51 = sext.i64 v26
  v52 = zext.i64 v25
  v53 = xor v51, v52
  v54 = zext.i64 v16
  v55 = xor v53, v54
  v56 = xor v55, v15
  v57 = sext.i64 v13
  v58 = xor v56, v57
  v59 = zext.i64 v12
  v60 = iconst.i64 1
  v61 = xor v58, v59
  v62 = sext.i64 v2
  v63 = iconst.i64 1
  v64 = xor v61, v62
  v65 = zext.i64 v9
  v66 = xor v64, v65
  v67 = iconst.i64 0
  v68 = xor v66, v7
  v69 = zext.i64 v3
  v70 = xor v68, v69
  v71 = zext.i64 v1
  v72 = xor v70, v71
  store v72, v0 + 0 align 8
  ret v72
b14(v73: i64):
  v74 = iconst.i64 0
  ret v74
}
",
    );
}

#[test]
fn checked_words_whose_value_is_widened() {
    const EDGES: [u64; 12] = [0, 1, 2, 127, 128, 0x7fff_ffff, 0x8000_0000, 0x8000_0001, 0xffff_ffff, 0xffff_fffe, 0x1234_5678, 0xfff_f000];
    let words = |k: usize| {
        let (x, y) = (EDGES[k % 12], EDGES[k / 12]);
        let above = [0, 0xffff_ffff, 0xdead_beef, 1][k % 4] << 32;
        let mut mem = memory(k as u64);
        mem[..8].copy_from_slice(&(x | above).to_le_bytes());
        mem[8..16].copy_from_slice(&(y | above.rotate_left(1) & !0xffff_ffff).to_le_bytes());
        mem
    };
    let first = ["v3 = load.i32 v0 + 0", "v3 = trunc.i32 v1"];
    let mut second: Vec<String> = ["v4 = load.i32 v0 + 8", "v4 = trunc.i32 v2", "v20 = trunc.i8 v2; v4 = zext.i32 v20", "v20 = trunc.i8 v2; v4 = sext.i32 v20", "v20 = trunc.i32 v2; v21 = iconst.i32 3; v4 = shl v20, v21"].map(String::from).into();
    second.extend([0i64, 1, -1, 4095, 4096, -4096, 0x1234_5678, i32::MAX as i64, i32::MIN as i64].map(|c| format!("v4 = iconst.i32 {c}")));
    let uses = [
        "v7 = zext.i64 v5; ret v7",
        "v7 = zext.i64 v5; v8 = zext.i64 v6; store v8, v0 + 256; ret v7",
        "br v6, b1, b2\nb1:\n  v7 = zext.i64 v5; store v7, v0 + 256; ret v7\nb2:\n  v8 = zext.i64 v5; ret v8",
        "br v6, b1, b2\nb1:\n  v7 = iconst.i64 7; ret v7\nb2:\n  v8 = iconst.i64 8; ret v8",
        "v7 = call @other(v1); v8 = zext.i64 v5; v9 = add v7, v8; ret v9",
        "jump b1(v5, v1)\nb1(v7: i32, v8: i64):\n  v9 = zext.i64 v7; v10 = add v8, v9; v11 = iconst.i32 268435441; v12, v13 = ovf.usub v7, v11; store v10, v0 + 256; br v13, b2, b1(v12, v10) unlikely\nb2:\n  ret v10",
        "br v6, b1(v5), b1(v3)\nb1(v7: i32):\n  v9 = zext.i64 v7; ret v9",
    ];
    for (at, op) in ["sadd", "uadd", "ssub", "usub", "smul", "umul"].iter().enumerate() {
        for (a, y) in first.iter().flat_map(|x| second.iter().map(move |y| (x, y))).enumerate() {
            for (k, end) in uses.iter().enumerate() {
                let turn = at + a + k;
                for (p, q) in [("v3", "v4"), ("v4", "v3")].into_iter().skip(turn % 2).step_by(2) {
                    let text = format!("func @other(v0: i64) -> i64 {{\nb0:\n  v1 = iconst.i64 9; v2 = mul v0, v1; ret v2\n}}\nfunc @main(v0: ptr) -> i64 {{\nb0:\n  v1 = load.i64 v0 + 0; v2 = load.i64 v0 + 8; {}; {}; v5, v6 = ovf.{op} {p}, {q}; {end}\n}}\n", y.0, y.1).replace("; ", "\n  ");
                    let (m, main) = module(&text);
                    agree_on(m, main, (turn..144).step_by(13).map(words)).unwrap();
                }
            }
        }
    }
}

#[test]
fn parameters_whose_upper_bits_are_undefined() {
    let program = "func @reversed(v0: i16) -> i64 {
b0:
  v1 = bitrev v0
  v2 = sext.i64 v1
  ret v2
}
func @zeros(v0: i16) -> i64 {
b0:
  v1 = ctz v0
  v2 = zext.i64 v1
  ret v2
}
func @low(v0: i16) -> i64 {
b0:
  v1 = iconst.i16 255
  v2 = and v0, v1
  v3 = iconst.i16 0
  v4 = cmp.eq v2, v3
  br v4, b1, b2
b1 cold:
  v5 = iconst.i64 0
  ret v5
b2:
  v6 = iconst.i64 1
  ret v6
}
";
    valid(&parse_module(program).unwrap());
}

#[test]
fn aligned_slots_without_calls() {
    for others in 0..3 {
        let more: String = (0..others).map(|k| format!("  slot s{} 8 align 8\n", k + 1)).collect();
        let uses: String = (0..others).map(|k| format!("  v{} = slotaddr s{}+0\n  store v0, v{} + 0 align 8\n", 20 + k, k + 1, 20 + k)).collect();
        agrees(&format!(
            "func @main(v0: ptr) -> i64 {{
  slot s0 16 align 16
{more}b0:
{uses}  v1 = slotaddr s0+0
  v2 = load.i8x16 v0 + 0 align 1
  store v2, v1 + 0 align 16
  v3 = ptrtoint.i64 v1
  v4 = iconst.i64 15
  v5 = and v3, v4
  store v5, v0 + 256 align 8
  v6 = load.i64 v1 + 8 align 8
  ret v6
}}
"
        ));
    }
}

#[test]
fn slots_smaller_than_their_alignment() {
    for size in [1, 4, 8] {
        let often: String = (0..12).map(|k| format!("  store v0, v1 + 0 align 8 volatile\n  v{} = load.i64 v1 + 0 align 8 volatile\n", 30 + k)).collect();
        let also = "  store v3, v2 + 0 align 16 volatile\n".repeat(6);
        agrees(&format!(
            "func @main(v0: ptr) -> i64 {{
  slot s0 8 align 8
  slot s1 16 align 16
  slot s2 {size} align 16
b0:
  v1 = slotaddr s0+0
{often}  v2 = slotaddr s1+0
  v3 = load.i8x16 v0 + 0 align 1
{also}  v4 = slotaddr s2+0
  v5 = iconst.i8 7
  store v5, v4 + 0 align 1 volatile
  v6 = ptrtoint.i64 v2
  v7 = ptrtoint.i64 v4
  v8 = or v6, v7
  v9 = iconst.i64 15
  v10 = and v8, v9
  v11 = load.i8 v4 + 0 align 1 volatile
  v12 = zext.i64 v11
  v13 = add v10, v12
  v14 = load.i64 v2 + 8 align 8 volatile
  v15 = xor v13, v14
  ret v15
}}
"
        ));
    }
}

#[test]
fn places_in_a_loop_lie_as_far_apart_as_numbers_go() {
    let half = 1i64 << 62;
    for (one, other, step) in [(0, 8, i64::MIN), (-half - 5, half + 9, 8), (i64::MIN, i64::MAX, 8), (0, 16, 8), (0, 8, half), (i64::MIN, i64::MIN + 8, 3)] {
        agrees(&format!(
            "func @main(v0: ptr) -> i64 {{
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = iconst.i64 31
  v3 = and v1, v2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 {one}
  v7 = iconst.i64 {other}
  v8 = iconst.i64 {step}
  v9 = iconst.i64 9
  v10 = ptrtoint.i64 v0
  jump b1(v3, v4, v4)
b1(v11: i64, v12: i64, v13: i64):
  v14 = mul v11, v8
  v15 = add v14, v6
  v16 = addr v0 + v15 * 1 + 0
  v17 = ptrtoint.i64 v16
  v18 = sub v17, v10
  v19 = add v14, v7
  v20 = addr v0 + v19 * 1 + 0
  v21 = ptrtoint.i64 v20
  v22 = sub v21, v10
  v23 = add v12, v18
  v24 = xor v23, v22
  v25 = add v11, v5
  v26 = add v13, v5
  v27 = cmp.ne v26, v9
  br v27, b1(v25, v24, v26), b2
b2:
  ret v24
}}
"
        ));
    }
}

#[test]
fn lanes_of_single_bits_are_compared_with_one_bit() {
    for k in ["eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"] {
        for (x, y) in [("v3", "v6"), ("v6", "v3"), ("v3", "v8"), ("v8", "v3"), ("v3", "v10"), ("v10", "v3")] {
            agrees(&format!(
                "func @main(v0: ptr) -> i64 {{
b0:
  v1 = load.i8x8 v0 + 0
  v2 = load.i8 v0 + 9
  v3 = trunc.b1x8 v1
  v4 = trunc.b1 v2
  v5 = load.i8x8 v0 + 16
  v6 = splat.b1x8 v4
  v7 = iconst.b1 0
  v8 = splat.b1x8 v7
  v9 = iconst.b1 1
  v10 = splat.b1x8 v9
  v11 = cmp.{k} {x}, {y}
  v12 = select v11, v1, v5
  v13 = bitcast.i64 v12
  v15 = bitcast.i64 v11
  v16 = add v13, v15
  ret v16
}}
"
            ));
        }
    }
}

#[test]
fn a_comparison_is_asked_again_after_its_flags_are_gone() {
    let between = [
        "  v20 = add v3, v1\n  v21 = cmp.eq v20, v9\n  v22 = select v21, v3, v20\n",
        "  v20, v21 = ovf.sadd v3, v1\n  v22 = select v21, v3, v20\n",
        "  v20 = add v3, v1\n  v22 = add v20, v2\n",
        "  store v3, v0 + 0 align 8\n  v22 = add v3, v2\n",
        "  v20 = mul v3, v1\n  v22 = xor v20, v2\n",
    ];
    for cc in ["slt", "eq", "ult"] {
        for (one, other) in between.iter().zip(between.iter().cycle().skip(1)) {
            for (first, second) in [("v1", "v1"), ("v1", "v40"), ("v41", "v40")] {
                let arm = |at: u32, text: &str| {
                    let text = format!("{text}  v40 = load.i64 v0 + 0 align 8\n  v23 = cmp.{cc} {second}, v2\n  v24 = select v23, v22, v3\n  v25 = add v24, v9\n  jump b3(v25)\n");
                    (20..26).chain([40]).fold(text, |t, k| t.replace(&format!("v{k}"), &format!("v{}", k + at)))
                };
                let (one, other) = (arm(100, one), arm(200, other));
                agrees(&format!(
                    "func @main(v0: ptr) -> i64 {{
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = load.i64 v0 + 8 align 8
  v3 = load.i64 v0 + 16 align 8
  v9 = iconst.i64 0
  v41 = load.i64 v0 + 0 align 8
  v4 = cmp.{cc} {first}, v2
  br v4, b1, b2
b1:
{one}b2:
{other}b3(v5: i64):
  ret v5
}}
"
                ));
            }
        }
    }
}

#[test]
fn vectors_live_across_functions_of_c() {
    let c = if cfg!(target_arch = "x86_64") {
        "sysv"
    } else if env!("CARGO_PKG_NAME") == "dream-fast" {
        return;
    } else if cfg!(target_arch = "riscv64") {
        "lp64d"
    } else {
        "aapcs"
    };
    let clears = "  v3 = load.i64x4 v1 + 0 align 1\n  v4 = add v3, v3\n  store v4, v1 + 64 align 1\n  v2 = load.i64 v1 + 0 align 1\n";
    for (name, inside) in [("leaf", ""), ("calls", ""), ("clears", clears), ("through", "  v2 = call @calls(v0, v1)\n")] {
        let own = |n: &str, conv: &str, body: &str| format!("func @{n}(v0: i64, v1: ptr) {conv} -> i64 noinline {{\nb0:\n{body}  ret v2\n}}\n");
        let leaf = own("leaf", c, "  v2 = add v0, v0\n");
        let calls = own("calls", c, "  v2 = call @leaf(v0, v1)\n");
        let called = if inside.is_empty() { String::new() } else { own(name, if name == "through" { "" } else { c }, inside) };
        agrees(&format!(
            "{leaf}{calls}{called}func @main(v0: ptr) -> i64 {{
b0:
  v1 = load.i64x4 v0 + 0 align 1
  v2 = load.i64x4 v0 + 32 align 1
  v3 = load.i64 v0 + 8 align 1
  v4 = call @{name}(v3, v0)
  v5 = splat.i64x4 v4
  v6 = add v1, v5
  v7 = xor v6, v2
  store v7, v0 + 128 align 1
  v8 = load.i64 v0 + 152 align 1
  ret v8
}}
"
        ));
    }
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
    let sig = Sig { params: vec![Param::new(Type::I64); 2], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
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
    let code = dream_fast::compile_for(Target::host(), &m, id, m.bodies[id].as_ref().unwrap());
    let traps: Vec<Span> = code.traps.iter().map(|t| t.2).collect();
    assert_eq!(traps, spans[..3]);
    for t in &code.traps {
        assert!(is_trap(&code.bytes[t.0 as usize..]));
    }
    assert!(code.lines.is_sorted_by_key(|l| l.0));
    let lines: Vec<Span> = code.lines.iter().map(|l| l.1).filter(|s| *s != Span::NONE).collect();
    assert!(lines.starts_with(&spans[..3]), "{lines:?}");
}

#[test]
fn stack_switching() {
    let switch = 8192 - SWITCH;
    let entry = switch + RESUME;
    let text = format!(
        "func @worker(v0: i64) noinline {{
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
}}
func @twice(v0: i64) -> i64 noinline {{
b0:
  v1 = add v0, v0
  ret v1
}}
global $back align 8 writable x0000000000000000
global $here align 8 writable x0000000000000000
func @main(v0: ptr) -> i64 {{
b0:
  v1 = addr v0 + {entry}
  v2 = funcaddr @worker
  store v2, v1 + 0 align 8
  v3 = addr v0 + {switch}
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
}}
"
    );
    let (mut total, mut previous) = (0i64, 0i64);
    for k in 0..5 {
        previous += if k == 0 { 0 } else { 2 * k };
        total = total * 10 + previous;
    }
    assert_eq!(native(&text), Native::Returned(total));
}

#[test]
fn a_change_of_stack_counts_what_it_leaves_behind() {
    let m = parse_module("func @change(v0: ptr, v1: ptr) -> i64 {\nb0:\n  v2 = iconst.i64 0\n  v3 = switchstack v0, v1, v2\n  ret v3\n}\n").unwrap();
    let frame = frame_sizes(&m)[0];
    assert!(frame >= LEFT_BEHIND, "{frame}");
}

#[test]
fn frames_never_step_over_a_guard_page() {
    let run = |frame: usize, align: usize, stack: usize| {
        let switch = stack - SWITCH;
        let entry = switch + RESUME;
        let text = format!(
            "global $back align 8 writable x0000000000000000
global $here align 8 writable x0000000000000000
func @deep(v0: i64, v1: i64) -> i64 noinline {{
  slot s0 {frame} align {align}
b0:
  v2 = slotaddr s0+0
  v3 = ptrtoint.i64 v2
  v4 = iconst.i64 {align}
  v5 = urem v3, v4
  v6 = add v0, v5
  v7 = mul v6, v1
  ret v7
}}
func @worker(v0: i64) noinline {{
b0:
  v1 = global $back+0
  v2 = global $here+0
  v3 = load.ptr v1 + 0 align 8
  v4 = iconst.i64 6
  v5 = call @deep(v0, v4)
  v6 = switchstack v2, v3, v5
  unreachable
}}
func @main(v0: ptr) -> i64 {{
b0:
  v1 = addr v0 + {entry}
  v2 = funcaddr @worker
  store v2, v1 + 0 align 8
  v3 = addr v0 + {switch}
  v4 = global $back+0
  v5 = iconst.i64 7
  v6 = switchstack v4, v3, v5
  ret v6
}}
"
        );
        let (m, main) = module(&text);
        execute_at(&m, main, &mut vec![0; stack], Edge::Start)
    };
    for align in [8, 64, 4096] {
        for frame in [4096usize, 5000, 9000, 20000, 24576, 70000, 1 << 20] {
            let enough = (frame + 2 * align).next_multiple_of(4096) + 4096;
            assert_eq!(run(frame, align, enough), Native::Returned(42), "{frame} align {align}");
            let short = (frame - 1) / 4096 * 4096;
            assert!(matches!(run(frame, align, short.max(4096)), Native::Crashed(s) if s.starts_with(&format!("signal {GUARDED} at @deep"))), "{frame} align {align} on {short}");
        }
    }
}

#[test]
fn values_survive_a_large_frame_that_is_built_late() {
    for size in [4096usize, 9000, 30000, 70000] {
        for alive in 1..14i64 {
            let mut text = format!("func @late(v0: i64) -> i64 noinline {{\n  slot s0 {size} align 8\nb0:\n");
            for k in 0..alive {
                text += &format!("  v{} = iconst.i64 {}\n  v{} = mul v0, v{}\n", 2 * k + 1, 3 * k + 2, 2 * k + 2, 2 * k + 1);
            }
            let n = 2 * alive + 1;
            text += &format!("  v{n} = iconst.i64 0\n  v{} = cmp.slt v0, v{n}\n  br v{}, b1, b2\nb1:\n  ret v0\nb2:\n  v{} = slotaddr s0+0\n  store v0, v{} + 8 align 8 volatile\n  v{} = load.i64 v{} + 8 align 8 volatile\n", n + 1, n + 1, n + 2, n + 2, n + 3, n + 2);
            let mut last = n + 3;
            for k in 0..alive {
                text += &format!("  v{} = add v{last}, v{last}\n  v{} = add v{}, v{}\n", last + 1, last + 2, last + 1, 2 * k + 2);
                last += 2;
            }
            text += &format!("  ret v{last}\n}}\nfunc @main(v0: ptr) -> i64 {{\nb0:\n  v1 = iconst.i64 7\n  v2 = blackbox v1\n  v3 = call @late(v2)\n  ret v3\n}}\n");
            let wanted = (0..alive).fold(7i64, |v, k| 2 * v + 7 * (3 * k + 2));
            assert_eq!(native(&text), Native::Returned(wanted), "{alive} values over {size} bytes");
        }
    }
}

#[test]
fn a_global_that_is_less_aligned_than_what_is_read_from_it() {
    let bytes: String = (1..=24u8).map(|b| format!("{b:02x}")).collect();
    for lead in 1..8 {
        for (ty, at) in [("i64", 0), ("i64", 8), ("i32", 4), ("i32x4", 0), ("i16", 2)] {
            let read = if ty == "i32x4" { "  v4 = reduce.xor v3\n  v5 = zext.i64 v4\n" } else if ty == "i64" { "  v5 = add v3, v3\n" } else { "  v5 = zext.i64 v3\n" };
            agrees(&format!(
                "global $lead align 1 x{}
global $odd align 1 x{bytes}
func @main(v0: ptr) -> i64 {{
b0:
  v1 = global $lead+0
  v2 = global $odd+0
  v3 = load.{ty} v2 + {at} align 1
{read}  v6 = load.i8 v1 + 0 align 1
  v7 = zext.i64 v6
  v8 = add v5, v7
  ret v8
}}
",
                "07".repeat(lead)
            ));
        }
    }
}

#[test]
fn neighbours_in_memory_are_read_where_the_code_reads_them() {
    for (first, second) in [("add v1, v1", "mul v1, v2"), ("mul v1, v2", "add v1, v1")] {
        agrees(&format!(
            "func @main(v0: ptr) -> i64 {{
b0:
  v1 = load.i64 v0 + 16 align 8
  v2 = load.i64 v0 + 24 align 8
  v3 = cmp.slt v1, v2
  br v3, b1, b2
b1:
  v4 = {first}
  store v4, v0 + 32 align 8
  v5 = load.i64 v0 + 0 align 8 volatile
  jump b3(v5)
b2:
  v6 = {second}
  store v6, v0 + 40 align 8
  v7 = load.i64 v0 + 0 align 8 volatile
  jump b3(v7)
b3(v8: i64):
  v9 = load.i64 v0 + 8 align 8
  v10 = add v8, v9
  ret v10
}}
"
        ));
    }
    for n in [3, 5, 7, 8, 9, 12, 13, 16, 17, 24, 31, 32] {
        for (at, flip) in [(0, 1), (0, 128), (n - 1, 1), (n / 2, 64), (0, 0)] {
            agrees(&format!(
                "func @main(v0: ptr) -> i64 {{
b0:
  v1 = addr v0 + 256
  v2 = iconst.i64 {n}
  memcopy v1, v0, v2 align 8
  v3 = load.i8 v1 + {at} align 1
  v4 = iconst.i8 {flip}
  v5 = xor v3, v4
  store v5, v1 + {at} align 1
  v6 = memeq v0, v1, v2
  v7 = zext.i64 v6
  ret v7
}}
"
            ));
        }
    }
}

#[test]
fn masks_leave_the_function_or_meet_masks_of_another_shape() {
    let start = "  v1 = load.i8x16 v0 + 0 align 1\n  v2 = load.i8x16 v0 + 16 align 1\n  v3 = load.i32x4 v0 + 32 align 1\n  v4 = load.i32x4 v0 + 48 align 1\n";
    for body in [
        "  v5 = movemask v1\n  ret v5\n",
        "  v5 = movemask v1\n  v6 = iconst.i32 -1\n  v7 = add v5, v6\n  ret v7\n",
        "  v5 = movemask v1\n  v6 = not v5\n  ret v6\n",
        "  v5 = movemask v1\n  v6 = iconst.i32 65535\n  v7 = xor v5, v6\n  v8 = ctz v7\n  ret v8\n",
        "  v5 = cmp.eq v1, v2\n  v6 = movemask v5\n  v7 = ctz v6\n  ret v7\n",
        "  v5 = cmp.eq v1, v2\n  v6 = movemask v5\n  v7 = movemask v2\n  v8 = iconst.i32 0\n  v9 = cmp.ne v7, v8\n  br v9, b1, b2\nb1:\n  v10 = ctz v6\n  ret v10\nb2:\n  ret v8\n",
        "  v5 = cmp.eq v1, v2\n  v6 = movemask v5\n  v7 = iconst.i32 0\n  v8 = cmp.eq v6, v7\n  br v8, b1, b2\nb1:\n  v9 = ctz v6\n  ret v9\nb2:\n  ret v7\n",
        "  v5 = movemask v1\n  v6 = iconst.i32 0\n  v7 = cmp.slt v3, v4\n  v8 = extract v3, 0\n  v9 = cmp.sgt v8, v6\n  br v9, b1, b2\nb1:\n  jump b3(v5)\nb2:\n  v10 = movemask v7\n  jump b3(v10)\nb3(v11: i32):\n  v12 = iconst.i32 15\n  v13 = cmp.eq v11, v12\n  v14 = cmp.eq v11, v6\n  v15 = xor v13, v14\n  v16 = zext.i32 v15\n  ret v16\n",
        "  v5 = cmp.eq v3, v3\n  v6 = cmp.eq v1, v1\n  v7 = iconst.i32 0\n  v8 = extract v3, 0\n  v9 = cmp.sgt v8, v7\n  br v9, b1, b2\nb1:\n  v10 = movemask v6\n  jump b3(v10)\nb2:\n  v11 = movemask v5\n  jump b3(v11)\nb3(v12: i32):\n  v13 = iconst.i32 65535\n  v14 = cmp.eq v12, v13\n  v15 = zext.i32 v14\n  ret v15\n",
        "  v5 = movemask v1\n  jump b1(v5)\nb1(v6: i32):\n  v7 = ctz v6\n  v8 = iconst.i32 -1\n  v9 = add v6, v8\n  v10 = and v6, v9\n  v11 = iconst.i32 0\n  v12 = cmp.ne v10, v11\n  br v12, b1(v10), b2\nb2:\n  ret v7\n",
    ] {
        agrees(&format!("func @mask(v0: ptr) -> i32 noinline {{\nb0:\n{start}{body}}}\nfunc @main(v0: ptr) -> i64 {{\nb0:\n  v1 = call @mask(v0)\n  v2 = zext.i64 v1\n  ret v2\n}}\n"));
    }
    for (first, second, by) in [("v1", "v2", 16), ("v3", "v4", 16), ("v3", "v4", 4), ("v1", "v4", 16)] {
        for (join, wide) in [("or", "i64"), ("add", "i64"), ("or", "i32")] {
            let whole = if wide == "i64" { "  v11 = add v10, v10\n" } else { "  v11 = zext.i64 v10\n" };
            let widened = if wide == "i64" { "  v7 = zext.i64 v5\n  v8 = zext.i64 v6\n" } else { "  v14 = iconst.i32 0\n  v7 = or v5, v14\n  v8 = or v6, v14\n" };
            agrees(&format!(
                "func @main(v0: ptr) -> i64 {{\nb0:\n{start}  v5 = movemask {first}\n  v6 = movemask {second}\n{widened}  v12 = iconst.{wide} {by}\n  v9 = shl v8, v12\n  v10 = {join} v7, v9\n{whole}  ret v11\n}}\n"
            ));
        }
    }
}

#[test]
fn a_mask_handed_to_a_block_is_turned_around_there() {
    for ty in ["i64x2", "i32x2", "i16x4", "i8x8", "i8x16"] {
        for (set, value) in [(2, 2), (2, 0), (3, 1), (3, 3)] {
            for fewer in ["", "  v3 = iconst.i32 -1\n  v4 = add v2, v3\n  v5 = and v2, v4\n"] {
                let handed = if fewer.is_empty() { "v2" } else { "v5" };
                agrees(&format!(
                    "func @main(v0: ptr) -> i64 {{
b0:
  v1 = load.{ty} v0 + 0 align 8
  v2 = movemask v1
{fewer}  jump b1({handed})
b1(v6: i32):
  v7 = not v6
  v8 = iconst.i32 {set}
  v9 = and v7, v8
  v10 = iconst.i32 {value}
  v11 = cmp.eq v9, v10
  v12 = zext.i64 v11
  ret v12
}}
"
                ));
            }
        }
    }
}

#[test]
fn what_lies_above_a_narrow_value_never_counts() {
    for (narrow, how) in [("i8", "zext"), ("i8", "sext"), ("i16", "zext"), ("i16", "sext"), ("i32", "zext"), ("i32", "sext")] {
        for last in ["v8 = blackbox v7", "v8 = add v7, v1", "v8 = sub v1, v7"] {
            agrees(&format!(
                "func @main(v0: ptr) -> i64 {{
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = load.i64 v0 + 8 align 8
  v3 = trunc.{narrow} v1
  v4 = trunc.{narrow} v2
  v5 = {how}.i64 v3
  v6 = {how}.i64 v4
  v7 = mul v5, v6
  {last}
  ret v8
}}
"
            ));
        }
    }
    let load = "  v1 = load.i64 v0 + 0 align 8\n  v2 = load.i16x8 v0 + 16 align 8\n  v3 = load.i32x4 v0 + 32 align 8\n  v4 = load.i8x8 v0 + 48 align 8\n  v5 = load.i8x16 v0 + 56 align 8\n  v6 = load.i32x2 v0 + 72 align 8\n";
    for (ty, body) in [
        ("i32x4", "  v10 = trunc.i32 v1\n  v11 = iconst.i32 0\n  v12 = splat.i32x4 v11\n  v9 = insert v12, v10, 0\n"),
        ("i32x2", "  v10 = trunc.i32 v1\n  v11 = iconst.i32 0\n  v12 = splat.i32x2 v11\n  v9 = insert v12, v10, 0\n"),
        ("i64", "  v10 = extract v2, 0\n  v9 = zext.i64 v10\n"),
        ("i64", "  v10 = extract v5, 0\n  v9 = zext.i64 v10\n"),
        ("i32", "  v10 = extract v2, 0\n  v11 = extract v2, 1\n  v12 = cmp.ult v10, v11\n  v9 = zext.i32 v12\n"),
        ("i16x8", "  v10 = zext.i16x8 v4\n  v9 = sub v10, v2\n"),
        ("i16x8", "  v10 = zext.i16x8 v4\n  v9 = sub v2, v10\n"),
        ("i16x8", "  v10 = sext.i16x8 v4\n  v9 = sub v10, v2\n"),
        ("i32x4", "  v10 = popcnt v3\n  v11 = trunc.i32 v1\n  v12 = splat.i32x4 v11\n  v9 = sub v12, v10\n"),
        ("i16x8", "  v10 = popcnt v2\n  v9 = sub v2, v10\n"),
        ("i16x8", "  v10 = popcnt v2\n  v9 = and v2, v10\n"),
        ("f32x2", "  v10 = shuffle v3, v3, x0203\n  v9 = sitofp.f32x2 v10\n"),
        ("f64x2", "  v10 = shuffle v3, v3, x0203\n  v9 = sitofp.f64x2 v10\n"),
        ("i32x2", "  v10 = shuffle v3, v3, x0203\n  v9 = neg v10\n"),
        ("i8x4", "  v10 = iconst.i32 8\n  v11 = splat.i32x4 v10\n  v12 = lshr v3, v11\n  v9 = trunc.i8x4 v12\n"),
        ("i8x4", "  v10 = iconst.i32 5\n  v11 = splat.i32x4 v10\n  v12 = ashr v3, v11\n  v9 = trunc.i8x4 v12\n"),
        ("i16x8", "  v10 = iconst.i16 3\n  v11 = splat.i16x8 v10\n  v12 = lshr v2, v11\n  v13 = trunc.b1x8 v12\n  v9 = zext.i16x8 v13\n"),
        ("i32x2", "  v10 = trunc.b1 v1\n  v11 = neg v6\n  v9 = select v10, v11, v6\n"),
        ("i32x4", "  v10 = trunc.b1 v1\n  v11 = not v3\n  v9 = select v10, v3, v11\n"),
        ("i32x2", "  v10 = iconst.i32 65535\n  v11 = trunc.i16x2 v6\n  v12 = zext.i32x2 v11\n  v13 = trunc.i32 v1\n  v14 = and v13, v10\n  v15 = splat.i32x2 v14\n  v9 = mul v12, v15\n"),
        ("i32x4", "  v10 = iconst.i32 65535\n  v11 = trunc.i16x4 v3\n  v12 = zext.i32x4 v11\n  v13 = trunc.i32 v1\n  v14 = and v13, v10\n  v15 = splat.i32x4 v14\n  v9 = mul v12, v15\n"),
        ("i16x8", "  v10 = extract v4, 1\n  v11 = splat.i8x8 v10\n  v12 = shuffle v11, v11, x0001020304050607\n  v13 = shuffle v5, v5, x08090a0b0c0d0e0f\n  v14 = sext.i16x8 v12\n  v15 = sext.i16x8 v13\n  v9 = mul v14, v15\n"),
        ("i8x16", "  v10 = iconst.i8 31\n  v11 = splat.i8x16 v10\n  v12 = and v5, v11\n  v13 = bitcast.i8x16 v2\n  v9 = shufbytes v13, v12\n"),
        ("i8x8", "  v10 = shuffle v4, v4, x0100030205040706\n  v11 = bitcast.i8x8 v6\n  v9 = shuffle v10, v11, x0109030b050d070f\n"),
    ] {
        agrees(&format!("func @main(v0: ptr) -> i64 {{\nb0:\n{load}{body}  store v9, v0 + 96 align 8\n  v20 = load.{ty} v0 + 96 align 8\n  store v20, v0 + 128 align 8\n  v21 = iconst.i64 0\n  ret v21\n}}\n"));
    }
}

#[test]
fn a_function_that_brings_its_own_stack_sees_the_top_it_was_given() {
    let text = "global $away align 64 writable x zero 65536
func @deep(v0: i64, v1: ptr) -> i64 noinline ownstack {
  slot s0 256 align 16
b0:
  v2 = global $away+65536
  v3 = cmp.eq v1, v2
  v4 = zext.i64 v3
  v5 = slotaddr s0+0
  store v0, v5 + 8 align 8 volatile
  v6 = load.i64 v5 + 8 align 8 volatile
  v7 = add v4, v6
  ret v7
}
func @main(v0: ptr) -> i64 {
b0:
  v1 = iconst.i64 41
  v2 = global $away+65536
  v3 = call @deep(v1, v2)
  ret v3
}
";
    assert_eq!(native(text), Native::Returned(42));
    let frameless = text.replace("  slot s0 256 align 16\n", "").replace("  v5 = slotaddr s0+0\n  store v0, v5 + 8 align 8 volatile\n  v6 = load.i64 v5 + 8 align 8 volatile\n  v7 = add v4, v6\n", "  v7 = add v4, v0\n");
    assert_eq!(native(&frameless), Native::Returned(42));
}

#[test]
fn an_address_between_two_words_leaves_the_carry() {
    agrees(
        "func @add(v0: ptr, v1: ptr, v2: i64, v20: i64, v21: i64, v22: i64) -> i64 noinline {
b0:
  v3 = load.i64 v0 + 0 align 8
  v4 = load.i64 v1 + 0 align 8
  v5, v6 = ovf.uadd v3, v4
  v7 = addr v1 + v2 * 1 + 24
  v8 = load.i64 v0 + 8 align 8
  v9 = load.i64 v7 + 0 align 8
  v10, v11 = carry.add v8, v9, v6
  store v10, v7 + 8 align 8
  v12 = zext.i64 v11
  v16 = cmp.ugt v7, v0
  v13 = zext.i64 v16
  v14 = xor v13, v12
  v15 = add v14, v5
  v30 = mul v15, v20
  v31 = mul v30, v21
  v32 = mul v31, v22
  v33 = mul v32, v2
  ret v33
}
func @main(v0: ptr) -> i64 {
b0:
  v1 = addr v0 + 256
  v2 = iconst.i64 40
  v3 = iconst.i64 3
  v4 = blackbox v2
  v5 = blackbox v3
  v6 = call @add(v0, v1, v4, v5, v5, v5)
  ret v6
}
",
    );
}

#[test]
fn a_pointer_takes_the_register_of_the_one_it_came_from() {
    for (next, value) in [(0, 8), (8, 0), (8, 16), (16, 8)] {
        let text = format!(
            "func @second(v0: ptr) -> i64 noinline {{
b0:
  v1 = load.ptr v0 + {next} align 8
  v2 = load.i64 v1 + {value} align 8
  ret v2
}}
func @main(v0: ptr) -> i64 {{
  slot s0 48 align 16
b0:
  v1 = slotaddr s0+0
  v2 = slotaddr s0+24
  v3 = iconst.i64 5
  v4 = iconst.i64 7
  store v2, v1 + {next} align 8
  store v3, v1 + {value} align 8
  store v4, v2 + {value} align 8
  v5 = call @second(v1)
  ret v5
}}
"
        );
        assert_eq!(native(&text), Native::Returned(7), "{next} {value}");
    }
}

#[test]
fn machine_operations() {
    let pid = native(&format!("func @main(v0: ptr) -> i64 {{\nb0:\n  v1 = iconst.i64 {GETPID}\n  v2 = syscall(v1)\n  ret v2\n}}\n"));
    assert_eq!(pid, Native::Returned(std::process::id() as i64));
    let same = native(
        "func @main(v0: ptr) -> i64 {
b0:
  v1 = threadptr
  v2 = load.ptr v1 + 0 align 8
  v3 = cmp.eq v1, v2
  v4 = cyclecount
  prefetch v0
  pause
  fence seqcst
  jump b1
b1:
  v5 = cyclecount
  v6 = cmp.ult v4, v5
  br v6, b2, b1
b2:
  v7 = and v3, v6
  v8 = zext.i64 v7
  ret v8
}
",
    );
    assert_eq!(same, Native::Returned(1));
    let bad = "func @main(v0: ptr) -> i64 {\nb0:\n  v1 = iconst.ptr 8\n  v2 = load.i64 v1 + 0 align 8 volatile\n  v3 = iconst.i64 0\n  ret v3\n}\n";
    assert!(matches!(native(bad), Native::Crashed(s) if s.starts_with(&format!("signal {UNMAPPED} at @main"))));
    let endless = "func @main(v0: ptr) -> i64 {\nb0:\n  jump b1\nb1:\n  jump b1\n}\n";
    assert!(matches!(native(endless), Native::Crashed(s) if s.contains("did not finish")));
}

#[test]
fn guard_pages_surround_the_memory() {
    for (offset, size) in [(1024, 1024), (1000, 1024), (8191, 8192), (8192, 8192)] {
        let text = format!("func @main(v0: ptr) -> i64 {{\nb0:\n  v1 = load.i32 v0 + {offset} align 1\n  v2 = zext.i64 v1\n  ret v2\n}}\n");
        let (m, main) = module(&text);
        let inside = offset + 4 <= size;
        let end = matches!(execute_at(&m, main, &mut vec![0; size], Edge::End), Native::Returned(0));
        assert_eq!(end, inside, "{offset} of {size}");
        let before = text.replace(&format!("+ {offset}"), "+ -1");
        let (m, main) = module(&before);
        assert!(matches!(execute_at(&m, main, &mut vec![0; size], Edge::Start), Native::Crashed(_)));
    }
}

#[test]
fn far_addresses() {
    for far in [1 << 20, 1 << 24, i32::MAX - 64, -(1 << 20) - 8, i32::MIN + 64] {
        for (table, slot) in [(far, 0), (0, far), (far, far)] {
            let (near_table, near_slot) = (-(table as i64) + 8, -(slot as i64) + 16);
            agrees(&format!(
                "global $t align 16 x000102030405060708090a0b0c0d0e0f1011121314151617
func @main(v0: ptr) -> i64 {{
  slot s0 64 align 16
b0:
  v1 = load.i64 v0 + 0 align 8
  v12 = iconst.i64 0
  v13 = and v1, v12
  v2 = global $t+{table}
  v3 = slotaddr s0+{slot}
  v14 = iconst.i64 {near_table}
  v15 = iconst.i64 {near_slot}
  v4 = or v13, v14
  v5 = or v13, v15
  v6 = addr v2 + v4 * 1 + 0
  v7 = addr v3 + v5 * 1 + 0
  store v1, v7 + 0 align 8
  v8 = slotaddr s0+0
  v9 = load.i64 v8 + 16 align 8
  v10 = load.i64 v6 + 0 align 8
  v11 = add v9, v10
  store v11, v0 + 8 align 8
  ret v11
}}
"
            ));
        }
    }
}

#[test]
fn scales_beyond_a_displacement() {
    for scale in [3u32, 24, 1 << 30, (1 << 31) - 1, 1 << 31, (1 << 31) + 1, u32::MAX] {
        for (shift, index) in [(0i64, 5), (1, 5), (5, 5), (-3, 5), (1, 4), (5, 4), (-3, 4)] {
            let back = -(scale as i64) * shift;
            agrees(&format!(
                "func @main(v0: ptr) -> i64 {{
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = iconst.i64 0
  v3 = and v1, v2
  v4 = iconst.i64 {shift}
  v5 = add v3, v4
  v6 = addr v0 + v{index} * {scale} + 8
  v7 = iconst.i64 {back}
  v8 = addr v6 + v7 * 1 + 0
  v9 = load.i64 v8 + 0 align 8
  store v9, v8 + 8 align 8
  ret v9
}}
"
            ));
        }
    }
}

#[test]
fn constant_addresses_in_spilled_parameters() {
    let count = 40;
    let list = |f: &dyn Fn(usize) -> String| (0..count).map(f).collect::<Vec<_>>().join(", ");
    let (first, param, loaded, summed) = (10, 100, 200, 300);
    let mut text = String::from("global $t align 8 x");
    (0..count * 8).for_each(|k| text += &format!("{:02x}", k * 7 % 251));
    text += "\nfunc @main(v0: ptr) -> i64 {\n  slot s0 320 align 8\nb0:\n  v1 = iconst.i64 0\n  v2 = iconst.i64 1\n  v3 = iconst.i64 9\n";
    for k in 0..count {
        text += &if k % 2 == 0 { format!("  v{} = global $t+{}\n", first + k, k * 8) } else { format!("  v{} = slotaddr s0+{}\n  store v{}, v{} + 0 align 8\n", first + k, k * 8, 3, first + k) };
    }
    text += &format!("  jump b1(v1, {})\n", list(&|k| format!("v{}", first + k)));
    text += &format!("b1(v4: i64, {}):\n", list(&|k| format!("v{}: ptr", param + k)));
    for k in 0..count {
        text += &format!("  v{} = load.i64 v{} + 0 align 8\n", loaded + k, param + k);
    }
    text += &format!("  v{} = add v4, v{loaded}\n", summed);
    for k in 1..count {
        text += &format!("  v{} = add v{}, v{}\n  v{} = mul v{}, v3\n", summed + 2 * k - 1, summed + 2 * k - 2, loaded + k, summed + 2 * k, summed + 2 * k - 1);
    }
    let last = summed + 2 * count - 2;
    text += &format!("  v5 = load.i64 v0 + 0 align 8\n  v6 = iconst.i64 3\n  v7 = and v5, v6\n  v8 = cmp.eq v7, v{}\n  store v{last}, v0 + 8 align 8\n", loaded + 1);
    text += &format!("  v9 = load.i64 v0 + 16 align 8\n  v500 = add v9, v2\n  store v500, v0 + 16 align 8\n  v501 = and v500, v3\n  v502 = cmp.ne v501, v3\n  br v502, b1(v{last}, {}), b2\nb2:\n  ret v{last}\n}}\n", list(&|k| format!("v{}", if k % 3 == 0 { first + k } else { param + (k + 1) % count })));
    agrees(&text);
}

#[test]
fn loops_that_overlap() {
    agrees(
        "func @main(v0: ptr) -> i64 {
b0:
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = load.i64 v0 + 0 align 8
  v4 = iconst.i64 3
  v5 = and v3, v2
  v6 = cmp.eq v5, v1
  br v6, b1(v1, v3), b3(v1, v3)
b1(v7: i64, v8: i64):
  v9 = add v7, v2
  v10 = mul v8, v4
  jump b2(v9, v10)
b2(v11: i64, v12: i64):
  v13 = xor v12, v11
  v14 = iconst.i64 40
  v15 = cmp.ult v11, v14
  br v15, b3(v11, v13), b5(v13)
b3(v16: i64, v17: i64):
  v18 = add v16, v2
  v19 = and v17, v4
  v20 = cmp.eq v19, v1
  br v20, b1(v18, v17), b4
b4:
  v21 = add v17, v18
  v22 = and v18, v2
  v23 = cmp.eq v22, v1
  br v23, b2(v18, v21), b3(v18, v21)
b5(v24: i64):
  store v24, v0 + 8 align 8
  ret v24
}
",
    );
}

#[test]
fn pieces_around_the_largest_displacement() {
    let bodies = [
        "  memcopy v9, v8, v11",
        "  memmove v9, v8, v11",
        "  memset v8, v13, v11",
        "  v20 = memeq v8, v9, v11\n  store v20, v0 + 128 align 1",
        "  v20 = load.i64x4 v8 + 0 align 1\n  store v20, v9 + 0 align 1",
        "  v20 = iconst.i64 1234605616436508552\n  store v20, v8 + 5 align 1",
    ];
    for body in bodies {
        for (far, count) in [(89478485i64, 24), (89478484, 120), (89478480, 64), (-89478485, 100), (44739242, 24), (44739243, 24)] {
            let back = -(far * 24);
            agrees(&format!(
                "func @main(v0: ptr) -> i64 {{
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = iconst.i64 3
  v3 = and v1, v2
  v4 = iconst.i64 {back}
  v5 = blackbox v4
  v6 = addr v0 + v5 * 1 + 0
  v10 = iconst.i64 {far}
  v7 = add v3, v10
  v8 = addr v6 + v7 * 24 + 0
  v9 = addr v0 + v2 * 1 + 256
  v11 = iconst.i64 {count}
  v13 = iconst.i8 7
{body}
  v12 = load.i64 v9 + 8 align 1
  ret v12
}}
"
            ));
        }
    }
}

#[test]
fn frames_that_never_fit_trap_where_they_are_entered() {
    let text = |n: i64| {
        format!(
            "func @huge(v0: i64, v1: ptr) -> i64, i64 fails i64 {{
  slot s0 1200000000 align 8
  slot s1 1200000000 align 32
b0:
  v2 = slotaddr s0+0
  v3 = addr v2 + v0 * 8 + 0
  store v0, v3 + 0 align 8
  v4 = load.i64 v3 + 0 align 8
  ret v4, v0
}}
func @main(v0: ptr) -> i64 {{
b0:
  v1 = iconst.i64 {n}
  v2 = iconst.i64 0
  v3 = blackbox v1
  v4 = cmp.eq v3, v2
  br v4, b1, b2
b1:
  ret v3
b2:
  invoke @huge(v3, v0) ok b3 err b4
b3(v5: i64, v6: i64):
  ret v5
b4(v7: i64):
  ret v7
}}
"
        )
    };
    assert_eq!(native(&text(0)), Native::Returned(0));
    assert_eq!(native(&text(5)), Native::Trapped(Some(TrapCode::StackOverflow)));
}

#[test]
fn slots_are_aligned_where_nothing_is_called() {
    for (align, size) in [(8, 8), (16, 16), (16, 24), (16, 40), (32, 8)] {
        for busy in [0usize, 14] {
            let loads: String = (0..busy).map(|k| format!("  v{} = load.i64 v0 + {} align 8\n", 20 + k, k * 8)).collect();
            let sums: String = (0..busy).map(|k| format!("  v{} = add v{}, v{}\n", 50 + k, if k == 0 { 9 } else { 49 + k }, 20 + k)).collect();
            agrees(&format!(
                "func @main(v0: ptr) -> i64 {{
  slot s0 {size} align {align}
  slot s1 8 align 8
b0:
{loads}  v1 = slotaddr s0+0
  v2 = slotaddr s1+0
  store v1, v2 + 0 align 8
  store v2, v1 + 0 align 8
  v3 = ptrtoint.i64 v1
  v4 = blackbox v3
  v5 = iconst.i64 {}
  v9 = and v4, v5
{sums}  store v9, v0 + 200 align 8
  ret v{}
}}
",
                align - 1,
                if busy == 0 { 9 } else { 49 + busy }
            ));
        }
    }
}

#[test]
fn masked_accesses_that_never_run() {
    agrees(
        "func @main(v0: ptr) -> i64 {
b0:
  v1 = iconst.i64 0
  ret v1
b1:
  v2 = vconst.i32x4 x00000000000000000000000000000000
  v3 = cmp.eq v2, v2
  v4 = maskload.i32x4 v3, v0 + 0 align 4
  maskstore v4, v3, v0 + 16 align 4
  jump b1
}
",
    );
}

#[test]
fn functions_beyond_the_reach_of_short_branches() {
    let blocks = 9000;
    let mut text = String::from("func @main(v0: ptr) -> i64 {\nb0:\n  v1 = load.i64 v0 + 0 align 8\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  jump b1(v2, v1)\nb1(v4: i64, v5: i64):\n  v6 = add v4, v3\n  v7 = and v5, v3\n  v8 = cmp.eq v7, v2\n  br v8, b2(v5), b3(v5)\n");
    let (first, after) = (3, 3 + 2 * blocks);
    let mut n = 100;
    text += &format!("b2(v9: i64):\n  jump b{}(v9)\n", first + blocks);
    for k in 0..2 * blocks {
        let leave = if k < blocks { "sadd" } else { "smul" };
        text += &format!("b{}(v{n}: i64):\n  v{} = iconst.i64 {}\n  v{} = xor v{n}, v{}\n  v{} = fconst.f64 {:#x}\n  v{} = bitcast.i64 v{}\n  v{} = lshr v{}, v3\n  v{} = iconst.i64 {}\n  v{} = ck.{leave} v{}, v{}\n", first + k, n + 1, k as i64 * 0x1234_5678_9abc, n + 2, n + 1, n + 3, (1.5f64 + k as f64).to_bits(), n + 4, n + 3, n + 5, n + 2, n + 6, k % 7, n + 7, n + 6, n + 6);
        text += &format!("  v{} = xor v{}, v{}\n  v{} = xor v{}, v{}\n  v{} = load.i8 v0 + {} align 1\n  v{} = iconst.i8 {}\n  v{} = cmp.eq v{}, v{}\n", n + 8, n + 5, n + 4, n + 9, n + 8, n + 7, n + 10, k % 1000, n + 11, k % 256, n + 12, n + 10, n + 11);
        let next = if k + 1 == blocks || k + 1 == 2 * blocks { after } else { first + k + 1 };
        text += &format!("  br v{}, b{after}(v{}), b{next}(v{})\n", n + 12, n + 9, n + 9);
        n += 20;
    }
    text += &format!("b{after}(v10: i64):\n  v11 = iconst.i64 40\n  v12 = cmp.ult v6, v11\n  br v12, b1(v6, v10), b{}\nb{}:\n  store v10, v0 + 8 align 8\n  ret v10\n}}\n", after + 1, after + 1);
    let start = std::time::Instant::now();
    agrees(&text);
    assert!(start.elapsed() < std::time::Duration::from_secs(400), "{:?}", start.elapsed());
}

#[test]
fn a_truth_spread_over_a_number_ends_where_the_number_ends() {
    let truths = [
        "  v5 = iconst.b1 1\n",
        "  v5 = iconst.b1 0\n",
        "  v5 = trunc.b1 v1\n",
        "  v4 = trunc.i32 v1\n  v5 = trunc.b1 v4\n",
        "  v3 = iconst.i64 45\n  v4 = lshr v1, v3\n  v5 = trunc.b1 v4\n",
        "  v3 = iconst.i64 9\n  v4 = lshr v1, v3\n  v5 = trunc.b1 v4\n",
        "  v3 = iconst.i64 35184372088832\n  v4 = and v1, v3\n  v6 = iconst.i64 0\n  v5 = cmp.ne v4, v6\n",
        "  v3 = iconst.i64 0\n  v5 = cmp.slt v1, v3\n",
        "  v3 = iconst.i64 512\n  v5 = cmp.ult v1, v3\n",
    ];
    for truth in truths {
        for ty in ["i8", "i16", "i32", "i64"] {
            let wide = if ty == "i64" { "add v7, v7" } else { "zext.i64 v7" };
            agrees(&format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.i64 v0 + 0 align 8\n{truth}  v7 = sext.{ty} v5\n  v8 = {wide}\n  v9 = xor v8, v1\n  ret v9\n}}\n"));
        }
    }
}

#[test]
fn a_comparison_repeated_within_a_chain() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
  slot s0 32 align 8
b0:
  v1 = slotaddr s0+0
  v20 = iconst.i16 3
  store v20, v1 + 10 align 2
  store v20, v1 + 12 align 2
  v2 = iconst.i8 1
  v3 = load.i8 v0 + 0 align 1
  v4 = cmp.sgt v2, v3
  v7 = zext.i64 v4
  v8 = addr v1 + v7 * 2 + 10
  v9 = load.i16 v8 + 0 align 2
  v10 = iconst.i16 0
  v11 = cmp.ne v9, v10
  v13 = or v4, v11
  v14 = zext.i64 v13
  ret v14
}
",
    );
}

#[test]
fn a_result_of_a_call_meets_a_mask_and_is_walked_bit_by_bit() {
    agrees(
        "func @some(v0: i64) -> i32 fails i8 {
b0:
  v1 = iconst.i64 90
  v2 = cmp.ult v0, v1
  br v2, b1, b2
b1:
  v3 = trunc.i32 v0
  v4 = iconst.i32 40503
  v5 = mul v3, v4
  v6 = iconst.i32 65535
  v7 = and v5, v6
  v8 = iconst.i32 256
  v9 = or v7, v8
  ret v9
b2 cold:
  v10 = iconst.i8 1
  fail v10
}
func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i64 0
  v2 = iconst.i32 0
  jump b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = addr v0 + v3 * 1 + 0
  v6 = load.i8x16 v5 + 0 align 1
  v7 = load.i8x16 v0 + 64 align 1
  v8 = cmp.sgt v6, v7
  v9 = movemask v8
  v11 = iconst.i64 1
  v12 = and v3, v11
  v13 = cmp.eq v12, v1
  br v13, b2, b3
b2:
  jump b5(v9, v4)
b3:
  invoke @some(v3) ok b5(v4) err b4
b4(v51: i8) cold:
  jump b6(v4)
b5(v20: i32, v21: i64):
  v22 = iconst.i32 -1
  v23 = iconst.i64 31
  v24 = cmp.ne v20, v2
  br v24, b7(v20, v21), b6(v21)
b7(v40: i32, v41: i64):
  v42 = add v40, v22
  v43 = and v40, v42
  v44 = ctz v40
  v45 = zext.i64 v44
  v46 = mul v41, v23
  v47 = add v46, v45
  v48 = cmp.ne v43, v2
  br v48, b7(v43, v47), b6(v47)
b6(v31: i64):
  v32 = add v3, v11
  v33 = iconst.i64 100
  v34 = cmp.ult v32, v33
  br v34, b1(v32, v31), b9
b9:
  ret v31
}
",
    );
}
#[test]
fn equal_splats_of_two_sizes_are_kept_whole_across_a_call() {
    for (few, many) in [("i8x4", "i8x8"), ("i8x8", "i8x4"), ("i16x2", "i16x4"), ("i8x8", "i8x16"), ("i32x2", "i32x4")] {
        let ty = &few[..few.find('x').unwrap()];
        let mut text = format!("func @away(v0: ptr) -> i64 noinline {{\nb0:\n  v1 = load.i64 v0 + 0 align 1\n  ret v1\n}}\nfunc @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = iconst.i64 0\n");
        for k in 0..40 {
            let v = 10 + 8 * k;
            text += &format!("  v{v} = load.{ty} v0 + {k} align 1\n  v{} = splat.{few} v{v}\n  v{} = splat.{many} v{v}\n", v + 1, v + 2);
            text += &format!("  store v{}, v0 + {} align 1\n  store v{}, v0 + {} align 1\n", v + 1, 704 + k, v + 2, 768 + k);
        }
        text += "  v2 = call @away(v0)\n";
        for k in 0..40 {
            let v = 10 + 8 * k;
            text += &format!("  store v{}, v0 + {} align 1\n  store v{}, v0 + {} align 1\n", v + 1, 128 + 8 * k, v + 2, 512 + 8 * k);
        }
        agrees(&(text + "  ret v2\n}\n"));
    }
}
#[test]
fn half_of_a_mask_is_stored_without_the_other_half() {
    for (whole, half) in [("i32x16", "i32x8"), ("i16x32", "i16x16"), ("i8x64", "i8x32"), ("i64x8", "i64x4"), ("i16x16", "i16x8")] {
        let n: u32 = half[half.find('x').unwrap() + 1..].parse().unwrap();
        for first in [0, n] {
            let lanes: String = (first..first + n).map(|k| format!("{k:02x}")).collect();
            agrees(&format!(
                "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = load.{whole} v0 + 0 align 1
  v2 = load.{whole} v0 + 64 align 1
  v3 = cmp.sgt v1, v2
  v4 = shuffle v3, v3, x{lanes}
  v5 = movemask v4
  store v5, v0 + 256 align 4
  v6 = load.{half} v0 + 128 align 1
  v7 = load.{half} v0 + 192 align 1
  v8 = select v4, v6, v7
  store v8, v0 + 320 align 1
  v9 = movemask v3
  store v9, v0 + 264 align 4
  v10 = iconst.i64 0
  ret v10
}}
"
            ));
        }
    }
}
#[test]
fn a_loop_that_ends_in_a_trap_long_before_its_count_does_not_end_by_it() {
    for (ty, first, step) in [("i32", 0i64, 1i64), ("i32x4", 0, 1), ("i32x4", 100, -1), ("i64x2", 0, 2), ("i16", 3, 1)] {
        let one = &ty[..ty.find('x').unwrap_or(ty.len())];
        let size: i64 = one[1..].parse::<i64>().unwrap() / 8;
        for away in [3 * step, 4 * step, 1 << 40] {
            let end = first + step.signum() * (1i64 << (64 - size.trailing_zeros()) >> 1) * 2 + away;
            let sum = if ty == one { "  v8 = zext.i64 v7\n".to_string() } else { format!("  v20 = extract v7, 0\n  v8 = {}\n", if one == "i64" { "or v20, v20" } else { "zext.i64 v20" }) };
            agrees(&format!(
                "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = iconst.i64 {first}
  v2 = iconst.i64 {end}
  v3 = blackbox v2
  v15 = iconst.i64 0
  jump b1(v1, v15)
b1(v4: i64, v5: i64):
  v6 = addr v0 + v4 * {size} + 0
  v7 = load.{ty} v6 + 0 align 1
{sum}  v16 = iconst.i64 7
  v17 = and v8, v16
  v18 = iconst.i64 10
  v19 = add v17, v18
  v9 = add v5, v19
  v10 = iconst.i64 100
  v11 = cmp.ult v9, v10
  check.assert v11
  v12 = iconst.i64 {step}
  v13 = add v4, v12
  v14 = cmp.eq v13, v3
  br v14, b2, b1(v13, v9)
b2:
  ret v9
}}
"
            ));
        }
    }
}
#[test]
fn walks_over_the_bits_of_a_mask() {
    let masks = [
        ("i8x16", 16, "cmp.eq v4, v5"),
        ("i8x16", 16, ""),
        ("i16x8", 8, "cmp.sgt v4, v5"),
        ("i16x8", 8, ""),
        ("i32x4", 4, "cmp.ult v4, v5"),
        ("f32x4", 4, ""),
        ("i64x2", 2, "cmp.ne v4, v5"),
        ("i8x8", 8, "cmp.eq v4, v5"),
        ("i8x2", 2, "cmp.ule v4, v5"),
        ("i8x2", 2, ""),
        ("i8x4", 4, "cmp.sgt v4, v5"),
        ("i8x4", 4, ""),
        ("i16x2", 2, "cmp.eq v4, v5"),
        ("i16x2", 2, ""),
        ("i16x4", 4, "cmp.ult v4, v5"),
        ("i32x2", 2, "cmp.ne v4, v5"),
        ("f32x2", 2, ""),
    ];
    for (ty, lanes, cmp) in masks {
        let all = (1u32 << lanes) - 1;
        let mask = if cmp.is_empty() {
            "  v7 = movemask v4\n".to_string()
        } else {
            format!("  v6 = {cmp}\n  v7 = movemask v6\n")
        };
        for flip in [false, true] {
            let start = if flip {
                format!("  v8 = not v7\n  v9 = iconst.i32 {all}\n  v10 = and v8, v9\n")
            } else {
                String::new()
            };
            let from = if flip { "v10" } else { "v7" };
            for clears in [false, true] {
                let next = if clears {
                    "  v24 = and v20, v23"
                } else {
                    "  v24 = iconst.i32 0"
                };
                agrees(&format!(
                    "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = iconst.i64 0
  v2 = iconst.i32 0
  v3 = iconst.i32 {all}
  jump b1(v1, v1)
b1(v11: i64, v12: i64):
  v13 = addr v0 + v11 * 1 + 0
  v4 = load.{ty} v13 + 0 align 1
  v5 = load.{ty} v0 + 64 align 1
{mask}{start}  v14 = cmp.eq {from}, v3
  v15 = zext.i64 v14
  v16 = add v12, v15
  v17 = cmp.ne {from}, v2
  br v17, b2({from}, v16), b3(v16)
b2(v20: i32, v21: i64):
  v22 = iconst.i32 -1
  v23 = add v20, v22
{next}
  v25 = ctz v20
  v26 = zext.i64 v25
  v27 = iconst.i64 31
  v28 = mul v21, v27
  v29 = add v28, v26
  v30 = cmp.ne v24, v2
  br v30, b2(v24, v29), b3(v29)
b3(v31: i64):
  v32 = iconst.i64 1
  v33 = add v11, v32
  v34 = iconst.i64 100
  v35 = cmp.ult v33, v34
  br v35, b1(v33, v31), b4
b4:
  ret v31
}}
"
                ));
            }
        }
    }
}

#[test]
fn low_bits_are_kept_for_every_count() {
    for int in ["i32", "i64"] {
        for (less, by) in [("add", -1), ("sub", 1), ("sub", 2)] {
            for order in ["v7, v2", "v2, v7"] {
                for keep in ["", "  v12 = add v11, v7\n"] {
                    let last = if keep.is_empty() { "v11" } else { "v12" };
                    agrees(&format!(
                        "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = iconst.{int} 0
  v13 = iconst.{int} 1
  v14 = iconst.{int} {by}
  v15 = iconst.{int} 140
  jump b1(v1, v1)
b1(v3: {int}, v4: {int}):
  v2 = load.{int} v0 + 8 align 1
  v6 = shl v13, v3
  v7 = {less} v6, v14
  v8 = and {order}
  v9 = iconst.{int} 33
  v10 = mul v4, v9
  v11 = xor v10, v8
{keep}  v16 = add v3, v13
  v17 = cmp.ult v16, v15
  br v17, b1(v16, {last}), b2
b2:
  store {last}, v0 + 16 align 1
  v20 = load.i64 v0 + 16 align 1
  ret v20
}}
"
                    ));
                }
            }
        }
    }
}

#[test]
fn wide_masks_are_joined_and_counted_only_where_they_are_wanted() {
    for (lanes, int) in [(32u32, "i32"), (64, "i64")] {
        let widened = if lanes == 32 { "  v27 = zext.i64 v28\n  v29 = add v21, v27" } else { "  v29 = add v21, v28" };
        let widen = if lanes == 32 { "  v19 = zext.i64 v18\n" } else { "  v19 = not v18\n" };
        for mask in ["  v6 = cmp.eq v4, v5\n  v7 = movemask v6\n", "  v7 = movemask v4\n", "  v6 = cmp.slt v4, v5\n  v8 = not v6\n  v7 = movemask v8\n", "  v6 = xor v4, v5\n  v7 = movemask v6\n"] {
            for (test, first, second) in [("ne", "b2(v7, v12)", "b3(v12)"), ("eq", "b3(v12)", "b2(v7, v12)")] {
                for next in [format!("  v22 = iconst.{int} -1\n  v23 = add v20, v22\n  v24 = and v20, v23"), format!("  v24 = iconst.{int} 0")] {
                    agrees(&format!(
                        "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = iconst.i64 0
  v2 = iconst.{int} 0
  jump b1(v1, v1)
b1(v11: i64, v12: i64):
  v13 = addr v0 + v11 * 1 + 0
  v4 = load.i8x{lanes} v13 + 0 align 1
  v5 = load.i8x{lanes} v0 + 64 align 1
{mask}  v17 = cmp.{test} v7, v2
  br v17, {first}, {second}
b2(v20: {int}, v21: i64):
{next}
  v25 = ctz v20
  v26 = iconst.{int} 31
  v28 = mul v25, v26
{widened}
  v30 = cmp.ne v24, v2
  br v30, b2(v24, v29), b3(v29)
b3(v31: i64):
  v32 = iconst.i64 1
  v33 = add v11, v32
  v34 = iconst.i64 100
  v35 = cmp.ult v33, v34
  br v35, b1(v33, v31), b4
b4:
  ret v31
}}
"
                    ));
                }
            }
            for (used, end) in [("  v18 = iconst.INT 0\n", "b5"), ("  v18 = popcnt v7\n", "b5"), ("  v18 = popcnt v7\n", "b6")] {
                let used = used.replace("INT", int);
                let (here, there) = if end == "b5" { (String::new(), used) } else { (used, String::new()) };
                agrees(&format!(
                    "func @main(v0: ptr) -> i64 export {{
b0:
  v2 = iconst.{int} 0
  v3 = iconst.{int} -1
  v4 = load.i8x{lanes} v0 + 0 align 1
  v5 = load.i8x{lanes} v0 + 3 align 1
{mask}  v17 = cmp.ne v7, v2
  v40 = iconst.i64 77
{here}  br v17, b5, b6
b5:
{there}{widen}  v41 = cmp.eq v7, v3
  v42 = zext.i64 v41
  v43 = add v19, v42
  jump b7(v43)
b6:
  jump b7(v40)
b7(v44: i64):
  ret v44
}}
"
                ));
            }
        }
    }
    for (first, second) in [(0, 16), (16, 0), (0, 0), (0, 8), (3, 16)] {
        for joined in ["or", "add"] {
            agrees(&format!(
                "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = load.i8x16 v0 + 0 align 1
  v2 = load.i8x16 v0 + 16 align 1
  v3 = load.i8x16 v0 + 5 align 1
  v4 = cmp.slt v1, v3
  v5 = movemask v4
  v6 = movemask v2
  v7 = iconst.i32 {first}
  v8 = iconst.i32 {second}
  v9 = shl v5, v7
  v10 = shl v6, v8
  v11 = {joined} v9, v10
  v12 = iconst.i32 0
  v13 = cmp.eq v11, v12
  br v13, b1, b2
b1:
  v14 = iconst.i64 5
  ret v14
b2:
  v15 = zext.i64 v11
  ret v15
}}
"
            ));
        }
    }
}

#[test]
fn masks_that_may_be_empty_or_go_elsewhere() {
    for (used, result) in [
        ("ctz v5", "v6"),
        ("popcnt v5", "v6"),
        ("add v5, v7", "v6"),
        ("clz v5", "v6"),
    ] {
        agrees(&format!(
            "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = load.i8x16 v0 + 0 align 1
  v2 = load.i8x16 v0 + 16 align 1
  v3 = cmp.eq v1, v2
  v5 = movemask v3
  v7 = iconst.i32 -1
  v6 = {used}
  v8 = and v5, v7
  v9 = iconst.i32 0
  v10 = cmp.ne v5, v9
  v11 = zext.i64 v10
  v12 = zext.i64 {result}
  v13 = add v11, v12
  ret v13
}}
"
        ));
    }
}

#[test]
fn halves_that_are_narrowed_and_widened() {
    let mask = |lanes: &mut dyn Iterator<Item = u32>| format!("x{}", lanes.map(|k| format!("{k:02x}")).collect::<Vec<_>>().into_iter().rev().collect::<String>());
    let concat = |n: u32| mask(&mut (0..n));
    let high = |n: u32| mask(&mut (n..2 * n));
    let even = |n: u32| mask(&mut (0..n).map(|k| 2 * k));
    let mut bodies = vec![];
    for (wide, narrow, whole, lanes) in [("i16x8", "i8x8", "i8x16", 8), ("i32x4", "i16x4", "i16x8", 4), ("i64x2", "i32x2", "i32x4", 2)] {
        let all = concat(2 * lanes);
        let bits = 128 / lanes;
        for shift in [0, 1, 3, bits / 2, bits / 2 + 1] {
            for by in ["lshr", "ashr"] {
                let splat = wide.split('x').next().unwrap();
                bodies.push(format!(
                    "  v1 = load.{wide} v0 + 0 align 1\n  v2 = load.{wide} v0 + 16 align 1\n  v3 = iconst.{splat} {shift}\n  v4 = splat.{wide} v3\n  v5 = {by} v1, v4\n  v6 = {by} v2, v4\n  v7 = trunc.{narrow} v5\n  v8 = trunc.{narrow} v6\n  v9 = shuffle v7, v8, {all}\n"
                ));
                bodies.push(format!(
                    "  v1 = load.{wide} v0 + 0 align 1\n  v2 = load.{wide} v0 + 16 align 1\n  v3 = iconst.{splat} {shift}\n  v4 = splat.{wide} v3\n  v5 = {by} v1, v4\n  v6 = {by} v2, v4\n  v7 = bitcast.{whole} v5\n  v8 = bitcast.{whole} v6\n  v9 = shuffle v7, v8, {}\n",
                    even(2 * lanes)
                ));
                bodies.push(format!(
                    "  v1 = load.{wide} v0 + 0 align 1\n  v2 = load.{wide} v0 + 16 align 1\n  v3 = iconst.{splat} {shift}\n  v4 = splat.{wide} v3\n  v5 = {by} v1, v4\n  v9 = add v2, v5\n"
                ));
            }
        }
        for how in ["zext", "sext"] {
            bodies.push(format!(
                "  v1 = load.{whole} v0 + 0 align 1\n  v2 = shuffle v1, v1, {}\n  v3 = shuffle v1, v1, {}\n  v4 = {how}.{wide} v2\n  v5 = {how}.{wide} v3\n  v6 = mul v4, v4\n  v7 = sub v6, v5\n  v8 = mul v5, v5\n  v9 = add v7, v8\n",
                concat(lanes),
                high(lanes)
            ));
        }
    }
    bodies.push("  v1 = load.f64x2 v0 + 0 align 1\n  v2 = load.f64x2 v0 + 16 align 1\n  v3 = fptrunc.f32x2 v1\n  v4 = fptrunc.f32x2 v2\n  v5 = shuffle v3, v4, x03020100\n  v6 = shuffle v5, v5, x0302\n  v7 = fpext.f64x2 v6\n  v8 = shuffle v5, v5, x0100\n  v10 = fpext.f64x2 v8\n  v9 = fsub v7, v10\n".to_string());
    for b in bodies {
        agrees(&format!("func @main(v0: ptr) -> i64 export {{\nb0:\n{b}  store v9, v0 + 64 align 1\n  v90 = iconst.i64 0\n  ret v90\n}}\n"));
    }
}

#[test]
fn products_with_one_lane_and_pairs_of_scalars() {
    for (of, vector, bytes, lanes) in [("f32", "f32x4", 4, 4), ("f64", "f64x2", 8, 2), ("f32", "f32x2", 4, 2)] {
        let start = format!("  v1 = load.{vector} v0 + 0 align 1\n  v2 = load.{vector} v0 + 16 align 1\n  v3 = load.{of} v0 + 32 align 1\n  v4 = load.{of} v0 + 40 align 1\n");
        let mut bodies = vec![];
        for lane in 0..lanes {
            bodies.push(format!("  v5 = extract v1, {lane}\n  v6 = fmul v3, v5\n  v7 = fmul v5, v4\n  v8 = splat.{vector} v5\n  v10 = fmul v2, v8\n  v11 = insert v10, v6, 0\n  v9 = insert v11, v7, 1\n"));
            bodies.push(format!("  v5 = extract v1, {lane}\n  v8 = splat.{vector} v5\n  v10 = fma v2, v8, v1\n  v9 = fma v8, v10, v2\n"));
            bodies.push(format!("  v5 = extract v1, {lane}\n  v6 = fmul v5, v5\n  v7 = fsub v5, v6\n  v9 = splat.{vector} v7\n"));
        }
        for (first, second) in [(0, 1), (1, 0)] {
            bodies.push(format!("  v5 = splat.{vector} v3\n  v6 = insert v5, v4, {first}\n  v7 = splat.{vector} v4\n  v8 = insert v7, v3, {second}\n  v9 = fsub v6, v8\n"));
            bodies.push(format!("  v5 = splat.{vector} v3\n  v6 = insert v5, v4, {first}\n  v9 = fmul v6, v5\n"));
        }
        bodies.push(format!("  v5 = splat.{vector} v3\n  v6 = fmul v5, v1\n  v7 = splat.{vector} v4\n  v8 = fmul v7, v5\n  v9 = fadd v6, v8\n"));
        for b in bodies {
            for at in [0, bytes] {
                let float = |k: u32| if of == "f64" { (1.25 - k as f64 * 0.7).to_bits() as i64 } else { (1.25 - k as f32 * 0.7).to_bits() as i32 as i64 };
                let fill: String = (0..48 / bytes).map(|k| format!("  v{} = iconst.i{} {}\n  store v{}, v0 + {} align 1\n", 100 + k, bytes * 8, float(k + at), 100 + k, k * bytes)).collect();
                agrees(&format!("func @main(v0: ptr) -> i64 export {{\nb0:\n{fill}{start}{b}  store v9, v0 + 64 align 1\n  v90 = iconst.i64 0\n  ret v90\n}}\n"));
            }
        }
    }
}

#[test]
fn sums_of_counted_bits() {
    for (vector, more) in [("i64x2", ""), ("i32x4", ""), ("i16x8", ""), ("i8x16", ""), ("i32x2", ""), ("i16x4", ""), ("i64x2", "  v5 = popcnt v6\n")] {
        for (first, second) in [("v4", "v3"), ("v3", "v4")] {
            agrees(&format!(
                "func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{vector} v0 + 0 align 1\n  v2 = load.{vector} v0 + 16 align 1\n  v6 = xor v1, v2\n  v3 = popcnt v6\n  v4 = sub v2, v1\n  v7 = add {first}, {second}\n{more}  store v7, v0 + 64 align 1\n  v8 = popcnt v7\n  store v8, v0 + 80 align 1\n  v90 = iconst.i64 0\n  ret v90\n}}\n"
            ));
        }
    }
}

#[test]
fn products_of_widened_lanes_with_one_factor() {
    let mask = |lanes: &mut dyn Iterator<Item = u32>| format!("x{}", lanes.map(|k| format!("{k:02x}")).collect::<Vec<_>>().into_iter().rev().collect::<String>());
    for (wide, lane, narrow, whole, bits, lanes) in [("i16x8", "i16", "i8x8", "i8x16", 8, 8), ("i32x4", "i32", "i16x4", "i16x8", 16, 4), ("i64x2", "i64", "i32x2", "i32x4", 32, 2)] {
        let one = 1i64 << bits;
        let (low, high) = (mask(&mut (0..lanes)), mask(&mut (lanes..2 * lanes)));
        let limits = [3, 5, one / 2 - 1, one / 2, one - 1, one, one + 7, -1, -7, -one / 2, -one / 2 - 1, -one];
        for how in ["zext", "sext"] {
            let start = format!(
                "  v1 = load.{whole} v0 + 0 align 1\n  v2 = load.{wide} v0 + 16 align 1\n  v3 = shuffle v1, v1, {low}\n  v4 = shuffle v1, v1, {high}\n  v5 = {how}.{wide} v3\n  v6 = {how}.{wide} v4\n"
            );
            let end = "  v20 = mul v5, v11\n  v21 = mul v12, v6\n  v22 = add v2, v20\n  v23 = sub v21, v2\n  store v22, v0 + 64 align 1\n  store v23, v0 + 80 align 1\n  jump b2\nb2:\n  v90 = iconst.i64 0\n  ret v90\n";
            for k in limits.iter().filter(|k| bits < 32 || **k < i64::MAX) {
                agrees(&format!("func @main(v0: ptr) -> i64 export {{\nb0:\n{start}  v10 = iconst.{lane} {k}\n  v11 = splat.{wide} v10\n  v12 = splat.{wide} v10\n  jump b1\nb1:\n{end}}}\n"));
            }
            for scalar in [
                format!("  v8 = load.i{bits} v0 + 40 align 1\n  v10 = zext.{lane} v8\n"),
                format!("  v8 = load.i{bits} v0 + 40 align 1\n  v9 = zext.{lane} v8\n  v7 = iconst.{lane} {}\n  v10 = sub v7, v9\n", one - 1),
                format!("  v8 = load.{lane} v0 + 40 align 1\n  v7 = iconst.{lane} {}\n  v10 = and v8, v7\n", one / 2 - 1),
                format!("  v10 = load.{lane} v0 + 40 align 1\n"),
            ] {
                agrees(&format!("func @main(v0: ptr) -> i64 export {{\nb0:\n{scalar}  v11 = splat.{wide} v10\n  v12 = splat.{wide} v10\n  jump b1\nb1:\n{start}{end}}}\n"));
            }
        }
        for how in ["zext", "sext"] {
            for shift in [1, bits - 1, bits, 2 * bits - 1] {
                agrees(&format!(
                    "func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{whole} v0 + 0 align 1\n  v3 = shuffle v1, v1, {low}\n  v4 = shuffle v1, v1, {high}\n  v5 = {how}.{wide} v3\n  v6 = {how}.{wide} v4\n  v7 = iconst.{lane} {shift}\n  v8 = splat.{wide} v7\n  v9 = shl v5, v8\n  v10 = shl v6, v8\n  store v9, v0 + 64 align 1\n  store v10, v0 + 80 align 1\n  v90 = iconst.i64 0\n  ret v90\n}}\n"
                ));
            }
        }
        for by in ["lshr", "ashr"] {
            for shift in [1, 2, bits - 1, bits] {
                for off in [0, 1] {
                    let join = mask(&mut (0..2 * lanes));
                    let even = mask(&mut (0..2 * lanes).map(|k| 2 * k));
                    let start = format!(
                        "  v1 = load.{wide} v0 + 0 align 1\n  v2 = load.{wide} v0 + 16 align 1\n  v3 = iconst.{lane} {shift}\n  v4 = splat.{wide} v3\n  v5 = iconst.{lane} {}\n  v6 = splat.{wide} v5\n  v7 = add v1, v6\n  v8 = add v6, v2\n  v9 = {by} v7, v4\n  v10 = {by} v8, v4\n",
                        (1i64 << (shift - 1)) + off
                    );
                    let cut = format!("  v11 = trunc.{narrow} v9\n  v12 = trunc.{narrow} v10\n  v13 = shuffle v11, v12, {join}\n  store v13, v0 + 64 align 1\n");
                    let odd = format!("  v11 = bitcast.{whole} v9\n  v12 = bitcast.{whole} v10\n  v13 = shuffle v11, v12, {even}\n  store v13, v0 + 64 align 1\n");
                    for end in [cut, odd] {
                        agrees(&format!("func @main(v0: ptr) -> i64 export {{\nb0:\n{start}{end}  v90 = iconst.i64 0\n  ret v90\n}}\n"));
                    }
                }
            }
        }
    }
}

#[test]
fn shuffles_of_shuffles() {
    let mut r = dream_interp::rng::Rng::new(77);
    let mut hex = |n: usize| -> String { (0..n).map(|_| format!("{:02x}", r.below(2 * n))).collect() };
    for (vector, lanes) in [("i8x16", 16), ("i16x8", 8), ("i32x4", 4), ("f32x4", 4), ("i64x2", 2)] {
        for shape in 0..60 {
            let (p, q, s, t) = (hex(lanes), hex(lanes), hex(lanes), hex(lanes));
            let (from, last) = match shape % 4 {
                0 => ("v4, v3", "v5"),
                1 => ("v1, v4", "v5"),
                2 => ("v4, v4", "v5"),
                _ => ("v4, v6", "v5"),
            };
            let used = if shape % 7 == 6 { "  store v4, v0 + 80 align 1\n" } else { "" };
            agrees(&format!(
                "func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{vector} v0 + 0 align 1\n  v2 = load.{vector} v0 + 16 align 1\n  v3 = load.{vector} v0 + 32 align 1\n  v4 = shuffle v1, v2, x{p}\n  v6 = shuffle v3, v2, x{q}\n  v5 = shuffle {from}, x{s}\n  v7 = shuffle {last}, v3, x{t}\n  store v7, v0 + 64 align 1\n{used}  v90 = iconst.i64 0\n  ret v90\n}}\n"
            ));
        }
    }
}

#[test]
fn switches_on_loaded_keys_look_at_every_bit() {
    for (ty, bytes, keys) in [("i8", 1, [0i64, 3, -1, 100]), ("i16", 2, [0, 3, -1, 256]), ("i32", 4, [0, 3, -1, 1 << 16]), ("i64", 8, [0, 3, -1, 1 << 32]), ("i64", 8, [5, 1 << 40, i64::MIN, i64::MAX])] {
        for dense in [false, true] {
            let cases: Vec<String> = if dense { (0..12).map(|k| format!("{k}: b{}", 1 + k % 3)).collect() } else { vec!["0: b1".into(), "3: b2".into(), "5: b3".into()] };
            for key in keys.into_iter().flat_map(|k| [k, k ^ 1 << (bytes * 8 - 1), k ^ 1 << (bytes * 4)]) {
                let key = key << (64 - bytes * 8) >> (64 - bytes * 8);
                let text = format!(
                    "func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = iconst.{ty} {key}\n  store v1, v0 + {bytes} align {bytes}\n  jump b5\nb5:\n  v2 = load.{ty} v0 + {bytes} align {bytes}\n  switch v2 [{}, else b4]\nb1:\n  v3 = iconst.i64 1\n  ret v3\nb2:\n  v4 = iconst.i64 2\n  ret v4\nb3:\n  v5 = iconst.i64 3\n  ret v5\nb4:\n  v6 = iconst.i64 4\n  ret v6\n}}\n",
                    cases.join(", ")
                );
                agrees(&text);
            }
        }
    }
}

#[test]
fn a_reduced_condition_is_one_bit() {
    let uses = [
        "v5 = sitofp.f32 v4\n  v6 = bitcast.i32 v5\n  v7 = zext.i64 v6",
        "v5 = uitofp.f32 v4\n  v6 = bitcast.i32 v5\n  v7 = zext.i64 v6",
        "v5 = sitofp.f64 v4\n  v7 = bitcast.i64 v5",
        "v5 = uitofp.f64 v4\n  v7 = bitcast.i64 v5",
        "v7 = zext.i64 v4",
        "v7 = sext.i64 v4",
        "v5 = sext.i16 v4\n  v7 = zext.i64 v5",
        "v5 = iconst.i64 5\n  v6 = iconst.i64 9\n  v7 = select v4, v5, v6",
        "v5 = iconst.b1 1\n  v6 = cmp.slt v4, v5\n  v7 = zext.i64 v6",
        "v5 = iconst.b1 1\n  v6 = cmp.eq v4, v5\n  v7 = zext.i64 v6",
        "store v4, v0 + 0 align 1\n  v7 = load.i64 v0 + 0 align 1",
    ];
    for lanes in [2, 4, 8, 16] {
        for op in ["xor", "and", "or"] {
            for user in uses {
                for bytes in [0i64, 1, 0x0100, 0x0101_0101_0101_0101, 0x0001_0001_0101_0000, 0x0101_0001_0101_0100] {
                    agrees(&format!(
                        "func @main(v0: ptr) -> i64 export {{\nb0:\n  v9 = iconst.i64 {bytes}\n  store v9, v0 + 0 align 8\n  store v9, v0 + 8 align 8\n  v2 = load.i8x{lanes} v0 + 0 align 1\n  v3 = trunc.b1x{lanes} v2\n  v4 = reduce.{op} v3\n  {user}\n  ret v7\n}}\n"
                    ));
                }
            }
        }
    }
}

#[test]
fn a_call_that_may_fail_beside_a_dead_one_that_cannot() {
    agrees(
        "sig 0 (i64) -> i64
sig 1 (i64) -> i64 fails i64
global $plain align 8 x0000000000000000 reloc 0 @twice+0

func @twice(v0: i64) -> i64 noinline {
b0:
  v1 = add v0, v0
  ret v1
}
func @odd(v0: i64) -> i64 fails i64 noinline {
b0:
  v1 = iconst.i64 1
  v2 = and v0, v1
  v3 = iconst.i64 0
  v4 = cmp.ne v2, v3
  br v4, b1, b2
b1:
  fail v0
b2:
  ret v2
}
func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = iconst.i64 0
  v3 = cmp.ult v1, v2
  br v3, b1, b2
b1:
  v4 = global $plain+0
  v5 = load.ptr v4 + 0 align 8
  v6 = call v5:sig0(v1)
  jump b3(v6)
b2:
  v7 = funcaddr @odd
  invoke v7:sig1(v1) ok b3() err b4()
b3(v8: i64):
  ret v8
b4(v9: i64):
  v10 = iconst.i64 3
  v11 = add v9, v10
  ret v11
}
",
    );
}

#[test]
fn a_long_product_with_lanes_of_a_splat_and_others() {
    for (narrow, half, wide, scalar, lanes) in [("i8x16", "i8x8", "i16x8", "i8", 16usize), ("i16x8", "i16x4", "i32x4", "i16", 8), ("i32x4", "i32x2", "i64x2", "i32", 4)] {
        for cast in ["zext", "sext"] {
            for shape in 0..6 {
                let lane = |k: usize| match shape {
                    0 => k,
                    1 => k + lanes / 2,
                    2 => k + lanes,
                    3 => 2 * k,
                    4 => 2 * lanes - 1 - k,
                    _ => (k * 7 + lanes - 1) % (2 * lanes),
                };
                let mask: String = (0..lanes / 2).map(|k| format!("{:02x}", lane(k))).collect();
                for pair in ["v3, v4", "v4, v3"] {
                    for product in ["v7, v8", "v8, v7"] {
                        agrees(&format!(
                            "func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{half} v0 + 0 align 1\n  v2 = load.{scalar} v0 + 32 align 1\n  v3 = splat.{narrow} v2\n  v4 = load.{narrow} v0 + 48 align 1\n  v5 = shuffle {pair}, x{mask}\n  v7 = {cast}.{wide} v1\n  v8 = {cast}.{wide} v5\n  v9 = mul {product}\n  store v9, v0 + 64 align 1\n  v10 = iconst.i64 0\n  ret v10\n}}\n"
                        ));
                    }
                }
            }
        }
    }
}

#[test]
fn results_are_widened_whatever_stood_above_their_operands() {
    let whole = ["add", "sub", "mul", "udiv", "sdiv", "urem", "srem", "and", "or", "xor", "shl", "lshr", "ashr", "rotl", "rotr", "smin", "smax", "umin", "umax", "saddsat", "ssubsat", "uaddsat", "usubsat", "smulhi", "umulhi", "andnot", "ck.sadd", "ck.uadd", "ck.ssub", "ck.usub", "ck.smul", "ck.umul", "cmp.slt", "cmp.ult", "cmp.eq", "cmp.uge"];
    let single = ["neg", "not", "abs", "clz", "ctz", "popcnt", "bswap", "bitrev"];
    let uses = ["v9 = zext.i64 v7", "v9 = sext.i64 v7", "v8 = sitofp.f64 v7\n  v9 = bitcast.i64 v8", "v8 = uitofp.f32 v7\n  v10 = bitcast.i32 v8\n  v9 = zext.i64 v10", "v8 = zext.i64 v7\n  v10 = iconst.i64 3\n  v11 = shl v8, v10\n  v9 = add v11, v1", "v8 = cmp.ugt v7, v5\n  v9 = zext.i64 v8", "v8 = cmp.slt v7, v5\n  v9 = zext.i64 v8"];
    let mut defined = 0;
    for (ty, bits) in [("i8", 8), ("i16", 16), ("i32", 32)] {
        let constants = [0i64, 1, -1, 2, 7, 8, 1 << (bits - 1) >> 1, (1i64 << (bits - 1)) - 1, -(1i64 << (bits - 1)), bits - 1];
        let mut middles: Vec<String> = single.iter().map(|o| format!("  v6 = iconst.i8 0\n  v7 = {o} v4\n")).collect();
        for o in whole {
            middles.push(format!("  v7 = {o} v4, v5\n"));
            middles.push(format!("  v7 = {o} v4, v4\n"));
            for c in constants {
                middles.push(format!("  v6 = iconst.{ty} {c}\n  v7 = {o} v4, v6\n"));
                middles.push(format!("  v6 = iconst.{ty} {c}\n  v7 = {o} v6, v4\n"));
            }
        }
        for middle in middles {
            for user in uses {
                if middle.contains("cmp.") && user.contains("cmp.") {
                    continue;
                }
                let (m, main) = module(&format!(
                    "func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.i64 v0 + 0 align 8\n  v2 = load.i64 v0 + 8 align 8\n  v4 = trunc.{ty} v1\n  v5 = trunc.{ty} v2\n{middle}  {user}\n  ret v9\n}}\n"
                ));
                defined += (0..3).filter(|seed| agree(m.clone(), main, memory(*seed)).is_ok()).count();
            }
        }
    }
    assert!(defined > 30000, "only {defined} programs were defined");
}

#[test]
fn far_places_of_a_global_go_through_memory() {
    for far in [0i64, 1 << 19, 1 << 20, (1 << 24) - 16, 1 << 24, 50_000_000] {
        let count = 34;
        let mut text = String::from("global $big align 16 writable x zero 60000000\nfunc @main(v0: ptr) -> i64 {\nb0:\n  v1 = load.i64 v0 + 0 align 8\n  v2 = iconst.i64 1\n  v3 = and v1, v2\n  v4 = iconst.i64 0\n  v5 = cmp.eq v3, v4\n");
        let list = |first: usize, end: &str| (first..first + count).map(|v| format!("v{v}{end}")).collect::<Vec<_>>().join(", ");
        for k in 0..2 * count {
            text += &format!("  v{} = global $big+{}\n", 6 + k, far + 16 * (k * 3) as i64);
        }
        text += &format!("  br v5, b1({}), b1({})\n", list(6, ""), list(6 + count, ""));
        let first = 6 + 2 * count;
        text += &format!("b1({}):\n", list(first, ": ptr"));
        (first..first + count).for_each(|v| text += &format!("  store v1, v{v} + 0 align 8\n"));
        let mut v = first + count;
        text += &format!("  v{v} = global $big+0\n  v{} = ptrtoint.i64 v{v}\n  v{} = iconst.i64 31\n", v + 1, v + 2);
        let (start, by, mut sum) = (v + 1, v + 2, 4);
        v += 3;
        for k in first..first + count {
            text += &format!("  v{v} = ptrtoint.i64 v{k}\n  v{} = sub v{v}, v{start}\n  v{} = mul v{sum}, v{by}\n  v{} = add v{}, v{}\n", v + 1, v + 2, v + 3, v + 1, v + 2);
            sum = v + 3;
            v += 4;
        }
        agrees(&format!("{text}  ret v{sum}\n}}\n"));
    }
}

#[test]
fn vectors_stay_whole_when_a_callee_changes_stacks() {
    let (switch, entry) = (8192 - SWITCH, 8192 - SWITCH + RESUME);
    let mut text = format!(
        "global $back align 8 writable x0000000000000000
global $here align 8 writable x0000000000000000
func @worker(v0: i64) noinline {{
b0:
  v1 = global $back+0
  v2 = global $here+0
  v3 = splat.i64x2 v0
  v4 = call @noise(v3)
  v5 = load.ptr v1 + 0 align 8
  v6 = switchstack v2, v5, v4
  unreachable
}}
func @noise(v0: i64x2) -> i64 noinline {{
b0:
  v1 = mul v0, v0
"
    );
    for k in 2..40 {
        text += &format!("  v{k} = add v{}, v0\n", k - 1);
    }
    for k in 40..78 {
        text += &format!("  v{k} = xor v{}, v{}\n", k - 1, 79 - k);
    }
    text += &format!(
        "  v78 = reduce.add v77
  ret v78
}}
func @hop(v0: ptr) -> i64 noinline {{
b0:
  v1 = global $here+0
  v2 = global $back+0
  v3 = load.ptr v1 + 0 align 8
  v4 = iconst.i64 7
  v5 = switchstack v2, v3, v4
  ret v5
}}
func @main(v0: ptr) -> i64 {{
b0:
  v1 = addr v0 + {entry}
  v2 = funcaddr @worker
"
    );
    for k in 0..12 {
        text += &format!("  v{} = load.i64x2 v0 + {} align 1\n", 3 + k, 8 * k);
    }
    text += &format!("  store v2, v1 + 0 align 8\n  v15 = addr v0 + {switch}\n  v16 = global $here+0\n  store v15, v16 + 0 align 8\n  v17 = call @hop(v0)\n");
    for k in 0..12 {
        text += &format!("  store v{}, v0 + {} align 8\n", 3 + k, 512 + 16 * k);
    }
    text += "  ret v17\n}\n";
    let (m, main) = module(&text);
    let mut mem = vec![0u64; 1024];
    let bytes = unsafe { std::slice::from_raw_parts_mut(mem.as_mut_ptr() as *mut u8, 8192) };
    bytes[..128].copy_from_slice(&memory(5)[..128]);
    let expected: Vec<u8> = (0..12).flat_map(|k| bytes[8 * k..8 * k + 16].to_vec()).collect();
    assert!(matches!(execute(&m, main, bytes), Native::Returned(_)));
    assert_eq!(bytes[512..512 + expected.len()], expected);
}

#[test]
fn truths_side_by_side() {
    for lanes in [2, 4, 8, 16, 32] {
        for cc in ["eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"] {
            for second in ["load", "zero", "one"] {
                let other = match second {
                    "load" => format!("  v3 = load.i8x{lanes} v0 + 100 align 1\n  v4 = trunc.b1x{lanes} v3\n"),
                    "zero" => format!("  v3 = iconst.b1 0\n  v4 = splat.b1x{lanes} v3\n"),
                    _ => format!("  v3 = iconst.b1 1\n  v4 = splat.b1x{lanes} v3\n"),
                };
                agrees(&format!(
                    "func @main(v0: ptr) -> i64 {{
b0:
  v1 = load.i8x{lanes} v0 + 0 align 1
  v2 = trunc.b1x{lanes} v1
{other}  v5 = cmp.{cc} v2, v4
  v6 = select v5, v2, v4
  v7 = select v6, v1, v5
  store v5, v0 + 200 align 1
  store v6, v0 + 300 align 1
  store v7, v0 + 400 align 1
  v8 = extract v6, {}
  v9 = zext.i64 v8
  ret v9
}}
",
                    lanes - 1
                ));
            }
        }
    }
}

#[test]
fn no_change_is_lost_between_threads() {
    const THREADS: usize = 4;
    const ROUNDS: u64 = 20001;
    for bits in [8, 16, 32, 64] {
        let ty = format!("i{bits}");
        let part = |v: u32, of: &str| if bits == 64 { format!("  v{v} = bitcast.i64 {of}\n") } else { format!("  v{v} = trunc.{ty} {of}\n") };
        let cells: String = (0..9).map(|k| format!("  v{} = addr v0 + {}\n", 10 + k, 64 * k)).collect();
        let text = format!(
            "func @main(v0: ptr, v1: i64) -> i64 {{
b0:
{cells}  v20 = iconst.i64 1
  v21 = shl v20, v1
  v22 = add v1, v20
{}{}  v25 = iconst.{ty} -1
  v26 = xor v24, v25
  v27 = iconst.{ty} 1
  v28 = iconst.{ty} 0
  v29 = iconst.i64 0
  v30 = iconst.i64 {ROUNDS}
  jump b1(v29, v29, v23)
b1(v31: i64, v32: i64, v33: {ty}):
  v34 = armw.add v10, v27 relaxed
  v35 = armw.sub v11, v23 release
  v36 = armw.add v12, v23 acqrel
  v37 = armw.xor v13, v24 seqcst
  v38 = armw.xor v14, v24 seqcst
  v39 = and v38, v24
  v40 = cmp.ne v39, v28
  v41 = zext.i64 v40
  v42 = xor v41, v31
  v43 = and v42, v20
  v44 = armw.or v15, v24 acquire
  v45 = armw.and v15, v26 seqcst
  v46 = and v45, v24
  v47 = cmp.eq v46, v28
  v48 = zext.i64 v47
  v49 = armw.or v16, v24 seqcst
  v50 = and v49, v24
  v51 = cmp.ne v50, v28
  v52 = zext.i64 v51
  v53 = armw.and v16, v26 relaxed
  v54 = armw.xchg v17, v33 seqcst
  v55 = add v43, v48
  v56 = add v55, v52
  v57 = add v32, v56
  v58 = blackbox v36
  jump b2
b2:
  v60 = aload.{ty} v18 acquire
  v61 = add v60, v27
  v62, v63 = cmpxchg v18, v60, v61 seqcst
  br v63, b3, b2
b3:
  v64 = add v31, v20
  v65 = cmp.ult v64, v30
  br v65, b1(v64, v57, v54), b4
b4:
  v66 = addr v0 + v1 * 8 + 1024
  store v54, v66 + 0 align 8
  ret v57
}}
",
            part(23, "v22"),
            part(24, "v21"),
        );
        let (m, main) = module(&text);
        on_threads(&m, main, THREADS, 256, &|cells, wrong| {
            assert_eq!(wrong, [0; THREADS], "{ty}: a thread saw its own bit changed");
            let low = |v: u64| v & u64::MAX >> (64 - bits);
            let all = (1..=THREADS as u64).sum::<u64>();
            let held: u64 = cells[128..128 + THREADS].iter().sum();
            let found = [cells[0], cells[8], cells[16], cells[24], cells[32], cells[40], cells[48], cells[56].wrapping_add(held), cells[64]].map(low);
            let every = (1 << THREADS) - 1;
            assert_eq!(found, [ROUNDS * THREADS as u64, (all * ROUNDS).wrapping_neg(), all * ROUNDS, every, every, 0, 0, all, ROUNDS * THREADS as u64].map(low), "{ty}");
        });
    }
}

#[test]
fn one_of_two_threads_sees_the_store_of_the_other() {
    const ROUNDS: usize = 400;
    let emulated = cfg!(all(target_arch = "aarch64", target_os = "linux"));
    for (store, load, fence) in [("relaxed", "relaxed", "  fence seqcst\n"), ("seqcst", "seqcst", "")].into_iter().take(if emulated { 1 } else { 2 }) {
        let text = format!(
            "func @main(v0: ptr, v1: i64) -> i64 {{
b0:
  v2 = iconst.i64 1
  v3 = xor v1, v2
  v4 = iconst.i64 0
  v5 = iconst.i64 {ROUNDS}
  v6 = addr v0 + 64
  jump b1(v4)
b1(v7: i64):
  v8 = add v7, v2
  v9 = add v8, v8
  v10 = armw.add v6, v2 seqcst
  jump b2
b2:
  v11 = aload.i64 v6 seqcst
  v12 = cmp.ult v11, v9
  br v12, b2, b3
b3:
  v13 = addr v0 + v7 * 128 + 1024
  v14 = addr v13 + v1 * 64
  v15 = addr v13 + v3 * 64
  astore v2, v14 {store}
{fence}  v16 = aload.i64 v15 {load}
  store v16, v14 + 8 align 8
  v17 = cmp.ult v8, v5
  br v17, b1(v8), b4
b4:
  ret v4
}}
"
        );
        let (m, main) = module(&text);
        on_threads(&m, main, 2, 128 + 16 * ROUNDS, &|cells, _| {
            let neither = (0..ROUNDS).filter(|r| cells[128 + 16 * r + 1] + cells[128 + 16 * r + 9] == 0).count();
            assert_eq!(neither, 0, "{store}: both threads read before either store was seen");
        });
    }
}

#[test]
fn copies_and_fills_of_every_size_over_themselves() {
    for body in ["  memcopy v20, v21, v11 align 1", "  memmove v22, v21, v11 align 1", "  memset v22, v13, v11 align 1"] {
        agrees(&format!(
            "func @main(v0: ptr) -> i64 {{
b0:
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 480
  v4 = iconst.i64 37
  v5 = iconst.i64 41
  jump b1(v1, v1)
b1(v11: i64, v12: i64):
  v13 = trunc.i8 v11
  v14 = mul v11, v4
  v15 = urem v14, v5
  v20 = addr v0 + v15 * 1 + 500
  v21 = addr v0 + v2 * 1 + 19
  v22 = addr v0 + v15 * 1 + 0
{body}
  v23 = load.i64 v22 + 400 align 1
  v24 = xor v12, v23
  v25 = mul v24, v4
  v26 = add v11, v2
  v27 = cmp.ult v26, v3
  br v27, b1(v26, v25), b2
b2:
  ret v25
}}
"
        ));
    }
}

#[test]
fn lanes_added_one_after_the_other() {
    let sums = [
        ("f32x4", "fadd", vec![0, 1, 2, 3]),
        ("f32x4", "fsub", vec![0, 1, 2, 3]),
        ("f32x4", "fadd", vec![0, 2, 1, 3]),
        ("f32x4", "fadd", vec![0, 1, 2, 2]),
        ("f32x4", "fadd", vec![1, 2, 3]),
        ("f32x4", "fadd", vec![3, 0, 1, 2, 3]),
        ("f32x8", "fadd", (0..8).collect()),
        ("f32x16", "fsub", (0..16).collect()),
        ("f64x2", "fadd", vec![0, 1]),
        ("f64x2", "fsub", vec![1, 0]),
        ("f64x4", "fadd", vec![0, 1, 2, 3, 0, 1, 2, 3]),
        ("f64x8", "fadd", (0..8).collect()),
    ];
    for (ty, op, picks) in sums {
        let (lane, n) = ty.split_once('x').unwrap();
        let (bits, half) = (if lane == "f32" { "i32" } else { "i64" }, if lane == "f32" { "i16" } else { "i32" });
        let mut v = 10;
        let mut added = String::new();
        let mut sum = 9;
        for part in [6, 7] {
            for k in &picks {
                added += &format!("  v{v} = extract v{part}, {k}\n  v{} = {op} v{sum}, v{v}\n", v + 1);
                sum = v + 1;
                v += 2;
            }
        }
        agrees(&format!(
            "func @main(v0: ptr) -> i64 {{\nb0:\n  v1 = load.{half}x{n} v0 + 0 align 1\n  v2 = load.{half}x{n} v0 + 64 align 1\n  v3 = sitofp.{ty} v1\n  v4 = sitofp.{ty} v2\n  v5 = fconst.{lane} 0x{}\n  v6 = fdiv v3, v{v}\n  v7 = fdiv v4, v{v}\n  v8 = load.{half} v0 + 128 align 1\n  v9 = sitofp.{lane} v8\n{added}  v{x} = bitcast.{bits} v{sum}\n  v{} = {}\n  ret v{}\n}}\n",
            if lane == "f32" { "40400000" } else { "4008000000000000" },
            v + 2,
            if lane == "f32" { format!("zext.i64 v{}", v + 1) } else { format!("add v{0}, v{0}", v + 1) },
            v + 2,
            x = v + 1,
        ).replace("  v6 = fdiv", &format!("  v{v} = splat.{ty} v5\n  v6 = fdiv")));
    }
}

#[test]
fn more_wide_vectors_than_groups_of_registers() {
    for ty in ["i32x16", "i32x8", "i8x64", "i16x32", "i64x8"] {
        for live in [2, 6, 9, 17] {
            let list = |from: usize| (0..live).map(|k| format!("v{}", from + k)).collect::<Vec<_>>().join(", ");
            let params = (0..live).map(|k| format!("v{}: {ty}", 20 + k)).collect::<Vec<_>>().join(", ");
            let starts: String = (0..live).map(|k| format!("  v{} = load.{ty} v0 + {} align 1\n", 200 + k, k * 24)).collect();
            let turns: String = (0..live)
                .map(|k| {
                    let (at, other) = (60 + 4 * k, 20 + (k + 1) % live);
                    format!("  v{at} = addr v11 + {}\n  v{} = load.{ty} v{at} + 0 align 1\n  v{} = mul v{}, v{}\n  v{} = xor v{}, v{other}\n", k * 40, at + 1, at + 2, 20 + k, at + 1, at + 3, at + 2)
                })
                .collect();
            let next = (0..live).map(|k| format!("v{}", 63 + 4 * k)).collect::<Vec<_>>().join(", ");
let ends: String = (1..live).map(|k| format!("  v{} = add v{}, v{}\n", 300 + k, if k == 1 { 63 } else { 299 + k }, 63 + 4 * k)).collect();
            let last = 299 + live;
            agrees(&format!(
                "func @main(v0: ptr) -> i64 {{\nb0:\n  v1 = iconst.i64 0\n  v2 = iconst.i64 1\n  v3 = iconst.i64 9\n{starts}  jump b1(v1, {})\nb1(v10: i64, {params}):\n  v11 = addr v0 + v10 * 8 + 0\n{turns}  v12 = add v10, v2\n  v13 = cmp.ult v12, v3\n  br v13, b1(v12, {next}), b2\nb2:\n{ends}  store v{last}, v0 + 960 align 1\n  ret v1\n}}\n",
                list(200)
            ));
        }
    }
}

#[test]
fn a_mask_of_every_bit_keeps_the_sign() {
    agrees(
        "func @main(v0: ptr) -> i64 {
b0:
  v1 = load.i32 v0 + 16 align 4
  v2 = iconst.i32 0
  v3 = lshr v1, v2
  v4 = iconst.i32 -1
  v5 = and v3, v4
  v6 = sext.i64 v5
  v7 = load.i32 v0 + 20 align 4
  v8 = iconst.i32 4
  v9 = ashr v7, v8
  v10 = and v9, v4
  v11 = sext.i64 v10
  v12 = iconst.i32 268435455
  v13 = lshr v7, v8
  v14 = and v13, v12
  v15 = sext.i64 v14
  v16 = add v6, v11
  v17 = xor v16, v15
  ret v17
}
",
    );
}

#[test]
fn lanes_loaded_at_equal_distances() {
    let lists: [(&str, u32, Vec<i32>); 12] = [
        ("i8x16", 1, (0..16).map(|k| 3 * k).collect()),
        ("i8x16", 1, (0..16).map(|k| 60 - 3 * k).collect()),
        ("i16x8", 2, (0..8).map(|k| 10 * k).collect()),
        ("i32x4", 4, vec![0, 12, 24, 36]),
        ("i32x4", 4, vec![0, 12, 24, 40]),
        ("i32x4", 4, vec![8, 12, 24, 36]),
        ("i32x4", 4, vec![16, 16, 16, 16]),
        ("i32x8", 4, (0..8).map(|k| 20 * k).collect()),
        ("f32x16", 4, (0..16).map(|k| 8 * k).collect()),
        ("i64x2", 8, vec![0, 24]),
        ("f64x4", 8, vec![64, 40, 16, -8]),
        ("i64x8", 8, (0..8).map(|k| 40 * k).collect()),
    ];
    for (ty, size, places) in lists {
        for changed in [false, true] {
            let lane = ty.split_once('x').unwrap().0;
            let mut body = format!("  v1 = addr v0 + 128\n  v2 = load.{lane} v1 + {} align 1\n  v3 = splat.{ty} v2\n", places[0]);
            let mut v = 4;
            let mut all = 3;
            for (k, at) in places.iter().enumerate().skip(1) {
                if changed && k == places.len() / 2 {
                    body += &format!("  v{v} = iconst.i32 {}\n  store v{v}, v1 + {} align 1\n", 7 * size, places[k]);
                    v += 1;
                }
                body += &format!("  v{v} = addr v1 + {at}\n  v{} = load.{lane} v{v} + 0 align 1\n  v{} = insert v{all}, v{}, {k}\n", v + 1, v + 2, v + 1);
                all = v + 2;
                v += 3;
            }
            agrees(&format!("func @main(v0: ptr) -> i64 {{\nb0:\n{body}  store v{all}, v0 + 640 align 1\n  v{v} = iconst.i64 0\n  ret v{v}\n}}\n"));
        }
    }
}

#[test]
fn members_of_records_in_one_wide_vector() {
    for (ty, lanes) in [("i8", 64), ("i16", 32), ("i32", 16), ("i64", 8), ("i8", 32), ("i16", 16), ("i32", 8)] {
        for factor in [2, 4] {
            let n = lanes / factor;
            for from in 0..factor {
                let picks: Vec<String> = (0..n).map(|t| format!("{:02x}", from + t * factor)).collect();
                let woven: Vec<String> = (0..2 * n).map(|t| format!("{:02x}", t / 2 + t % 2 * n)).collect();
                let (picks, woven) = (picks.concat(), woven.concat());
                agrees(&format!(
                    "func @main(v0: ptr) -> i64 {{\nb0:\n  v1 = load.{ty}x{lanes} v0 + 0 align 1\n  v2 = load.{ty}x{lanes} v0 + 100 align 1\n  v3 = shuffle v1, v1, x{picks}\n  v4 = shuffle v2, v2, x{picks}\n  v5 = sub v3, v4\n  store v5, v0 + 512 align 1\n  v6 = shuffle v3, v4, x{woven}\n  store v6, v0 + 640 align 1\n  v7 = iconst.i64 0\n  ret v7\n}}\n"
                ));
            }
        }
    }
}

#[cfg(target_arch = "aarch64")]
#[test]
fn assembly_that_changes_a_vector_register_changes_all_of_it() {
    for (changes, text) in [("v8", "movi v8.16b, #54"), ("v9,g19,v15", "movi v9.16b, #1 ; mov x19, #7 ; movi v15.16b, #2"), ("v8,v9,v10,v11,v12,v13,v14,v15", "movi v8.2d, #0 ; movi v9.2d, #0 ; movi v10.2d, #0 ; movi v11.2d, #0 ; movi v12.2d, #0 ; movi v13.2d, #0 ; movi v14.2d, #0 ; movi v15.2d, #0")] {
        let name = format!("\"asm.n.arm64.0.x`g8`-`i,q`g8`-`o0|{changes}||add q, x, x ; {text}\"");
        agrees(&format!(
            "func @{name}(v0: i64) -> i64 noinline {{
b0:
  v1 = add v0, v0
  ret v1
}}
func @other(v0: f64) -> f64 noinline {{
b0:
  v1 = fadd v0, v0
  ret v1
}}
func @alone(v0: i64) -> i64 noinline {{
b0:
  v1 = call @{name}(v0)
  ret v1
}}
func @main(v0: ptr) -> i64 {{
b0:
  v1 = load.i64 v0
  v2 = sitofp.f64 v1
  v3 = load.i64 v0 + 8
  v4 = sitofp.f64 v3
  v5 = call @other(v2)
  v6 = call @{name}(v1)
  v7 = call @alone(v6)
  v8 = call @other(v4)
  v9 = fadd v5, v2
  v10 = fadd v8, v4
  store v9, v0 + 256
  store v10, v0 + 264
  ret v7
}}
"
        ));
    }
}

#[test]
fn what_is_left_of_a_float_past_its_whole_part_becomes_whole() {
    let odd = [0.0f64, -0.0, 0.75, -0.25, 7.5, -7.5, -1e-20, 1e9, -3e9, 5e9, 1e30, -1e30, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, 0.999999];
    for (ty, bytes) in [("f32", 4), ("f64", 8)] {
        let of = |x: f64| if bytes == 4 { (x as f32).to_le_bytes().to_vec() } else { x.to_le_bytes().to_vec() };
        for lanes in [1, 2, 4] {
            for (to, wide) in [("i32", 4), ("i64", 8)] {
                for op in ["fptosi", "fptoui"] {
                    let own = |t: &str| if lanes == 1 { t.to_string() } else { format!("{t}x{lanes}") };
                    let many = of(255.0).iter().map(|b| format!("{b:02x}")).collect::<String>();
                    let many = if lanes == 1 { format!("fconst.{ty} {}", if bytes == 4 { "0x437f0000" } else { "0x406fe00000000000" }) } else { format!("vconst.{} x{}", own(ty), many.repeat(lanes)) };
                    for at in (0..odd.len()).step_by(lanes) {
                        let text = format!(
                            "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = load.{} v0 + 0 align {bytes}
  v2 = ffloor v1
  v3 = fsub v1, v2
  v4 = {many}
  v5 = fmul v3, v4
  v6 = {op}.{} v5
  store v6, v0 + 64 align {wide}
  v7 = iconst.i64 0
  ret v7
}}
",
                            own(ty),
                            own(to)
                        );
                        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
                        let mut mem: Vec<u8> = odd[at..at + lanes].iter().flat_map(|x| of(*x)).collect();
                        mem.resize(128, 0);
                        agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("{e}\n{text}"));
                    }
                }
            }
        }
    }
}
