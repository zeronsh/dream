#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

mod common;
use common::{agree, compile_all, valid};
use dream_cpu::Cpu;
use dream_ir::*;
use dream_ir::parse::parse_module;

const SHAPES: [(&str, &str); 11] = [
    (
        "early_exit",
        "
  v1 = iconst.i64 100
  v2 = cmp.slt v0, v1
  br v2, b1(v0), b2
b2:
  v3 = call @leaf(v0)
  v4 = call @leaf(v3)
  v5 = mul v4, v0
  jump b1(v5)
b1(v6: i64):
  v7 = add v6, v0
  ret v7
",
    ),
    (
        "loop_before_calls",
        "
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v20 = iconst.i64 63
  v21 = and v0, v20
  jump b1(v1, v0)
b1(v3: i64, v4: i64):
  v5 = add v3, v2
  v6 = xor v4, v5
  v7 = cmp.slt v5, v21
  br v7, b1(v5, v6), b2
b2:
  v8 = and v6, v2
  v9 = cmp.eq v8, v2
  br v9, b3, b4(v6)
b3:
  v10 = call @leaf(v6)
  v11 = add v10, v6
  v12 = add v11, v0
  jump b4(v12)
b4(v13: i64):
  ret v13
",
    ),
    (
        "two_separate_regions",
        "
  v1 = iconst.i64 7
  v2 = and v0, v1
  switch v2 [0: b1, 1: b2, else b3(v2)]
b1:
  v3 = call @leaf(v0)
  v4 = add v3, v0
  jump b3(v4)
b2:
  v5 = call @leaf(v2)
  v6 = sub v5, v0
  jump b3(v6)
b3(v7: i64):
  v8 = add v7, v0
  ret v8
",
    ),
    (
        "cold_calls_inside_a_loop",
        "
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 31
  v20 = and v0, v3
  v21 = cmp.eq v20, v1
  br v21, b9(v1), b1(v1, v0)
b1(v4: i64, v5: i64):
  v6 = add v4, v2
  v7 = and v5, v3
  v8 = cmp.eq v7, v3
  br v8, b2, b3(v5) unlikely
b2:
  v9 = call @leaf(v5)
  v10 = add v9, v0
  jump b3(v10)
b3(v11: i64):
  v12 = add v11, v6
  v13 = cmp.slt v6, v20
  br v13, b1(v6, v12), b9(v12)
b9(v14: i64):
  ret v14
",
    ),
    (
        "tail_call_without_a_frame",
        "
  v1 = iconst.i64 500
  v2 = cmp.slt v0, v1
  br v2, b1, b2
b1:
  tailcall @leaf(v0)
b2:
  v3 = call @leaf(v0)
  v4 = call @leaf(v3)
  v5 = add v4, v0
  tailcall @leaf(v5)
",
    ),
    (
        "stack_slot_on_one_path",
        "
  slot s0 16 align 8
  v1 = iconst.i64 300
  v2 = cmp.slt v0, v1
  br v2, b1(v0), b2
b2:
  v3 = slotaddr s0
  store v0, v3 + 0 align 8
  store v1, v3 + 8 align 8
  v4 = call @through(v3)
  v5 = load.i64 v3 + 0 align 8
  v6 = add v4, v5
  jump b1(v6)
b1(v7: i64):
  ret v7
",
    ),
    (
        "nested_exits",
        "
  v1 = iconst.i64 3
  v2 = and v0, v1
  v3 = iconst.i64 0
  v4 = cmp.eq v2, v3
  br v4, b9(v0), b1
b1:
  v5 = call @leaf(v0)
  v6 = cmp.eq v2, v1
  br v6, b9(v5), b2
b2:
  v7 = call @leaf(v5)
  v8 = add v7, v5
  v9 = add v8, v0
  jump b9(v9)
b9(v10: i64):
  v11 = xor v10, v2
  ret v11
",
    ),
    (
        "rare_calls_that_come_back",
        "
  v1 = iconst.i64 60
  v2 = iconst.i64 63
  v3 = and v0, v2
  v4 = cmp.sgt v3, v1
  br v4, b1, b2(v0) unlikely
b1:
  v5 = call @leaf(v0)
  v6 = add v5, v3
  jump b2(v6)
b2(v7: i64):
  v8 = xor v7, v3
  v9 = and v8, v2
  v10 = cmp.sgt v9, v1
  br v10, b3, b4(v8) unlikely
b3:
  v11 = call @leaf(v8)
  v12 = call @leaf(v9)
  v13 = add v11, v12
  v14 = xor v13, v7
  jump b4(v14)
b4(v15: i64):
  v16 = add v15, v7
  v17 = add v16, v3
  ret v17
",
    ),
    (
        "a_rare_call_with_much_alive",
        "
  v1 = iconst.i64 3
  v2 = mul v0, v1
  v3 = add v2, v1
  v4 = xor v3, v0
  v5 = mul v4, v3
  v6 = sub v5, v2
  v7 = mul v6, v4
  v8 = add v7, v5
  v9 = iconst.i64 31
  v10 = and v8, v9
  v11 = cmp.eq v10, v1
  br v11, b1, b2(v0) unlikely
b1:
  v12 = call @leaf(v8)
  v13 = call @leaf(v12)
  jump b2(v13)
b2(v14: i64):
  v15 = add v14, v2
  v16 = xor v15, v3
  v17 = add v16, v4
  v18 = xor v17, v5
  v19 = add v18, v6
  v20 = xor v19, v7
  v21 = add v20, v8
  ret v21
",
    ),
    (
        "a_rare_call_with_more_alive_than_registers",
        "
  v1 = iconst.i64 3
  v2 = mul v0, v1
  v3 = add v2, v1
  v4 = xor v3, v0
  v5 = mul v4, v3
  v6 = sub v5, v2
  v7 = mul v6, v4
  v8 = add v7, v5
  v9 = xor v8, v6
  v10 = mul v9, v7
  v11 = add v10, v8
  v12 = iconst.i64 31
  v13 = and v11, v12
  v14 = cmp.eq v13, v1
  br v14, b1, b2(v0, v1) unlikely
b1:
  v15 = call @leaf(v11)
  v16 = call @leaf(v15)
  jump b2(v15, v16)
b2(v17: i64, v18: i64):
  v19 = add v17, v2
  v20 = xor v19, v3
  v21 = add v20, v4
  v22 = xor v21, v5
  v23 = add v22, v6
  v24 = xor v23, v7
  v25 = add v24, v8
  v26 = xor v25, v9
  v27 = add v26, v10
  v28 = xor v27, v11
  v29 = add v28, v18
  ret v29
",
    ),
    (
        "a_rare_loop_of_calls",
        "
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 7
  v4 = and v0, v3
  v5 = cmp.eq v4, v3
  br v5, b1(v1, v0), b3(v0, v1) unlikely
b1(v6: i64, v7: i64):
  v8 = call @leaf(v7)
  v9 = add v8, v0
  v10 = add v6, v2
  v11 = cmp.slt v10, v3
  br v11, b1(v10, v9), b2
b2:
  v12 = xor v9, v10
  jump b3(v12, v8)
b3(v13: i64, v14: i64):
  v15 = mul v13, v3
  v16 = add v15, v14
  v17 = xor v16, v4
  ret v17
",
    ),
];

fn module(name: &str, body: &str) -> Module {
    let (slots, body) = match body.trim_start_matches('\n').split_once('\n') {
        Some((s, rest)) if s.trim().starts_with("slot ") => (format!("{s}\n"), rest.to_string()),
        _ => (String::new(), body.trim_start_matches('\n').to_string()),
    };
    let text = format!(
        "
func @leaf(v0: i64) -> i64 noinline {{
b0:
  v1 = iconst.i64 -7046029254386353131
  v2 = mul v0, v1
  v3 = iconst.i64 29
  v4 = lshr v2, v3
  ret v4
}}
func @through(v0: ptr) -> i64 noinline {{
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = load.i64 v0 + 8 align 8
  v3 = add v1, v2
  store v3, v0 + 0 align 8
  ret v1
}}
func @{name}(v0: i64) -> i64 noinline {{
{slots}b0:
{body}}}
func @main(v0: ptr) -> i64 {{
b0:
  v1 = iconst.i64 0
  v2 = iconst.i64 8
  v3 = iconst.i64 512
  v4 = iconst.i64 1023
  v12 = iconst.i64 31
  jump b1(v1, v1)
b1(v5: i64, v6: i64):
  v7 = addr v0 + v5*1
  v8 = load.i64 v7 + 0 align 8
  v9 = and v8, v4
  v10 = call @{name}(v9)
  v11 = add v10, v5
  v13 = mul v6, v12
  v14 = xor v13, v11
  v15 = add v5, v2
  v16 = cmp.slt v15, v3
  br v16, b1(v15, v14), b2
b2:
  ret v14
}}
"
    );
    let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap_or_else(|e| panic!("{e}\n{text}"));
    m
}

#[test]
fn frame_sizes_cover_the_return_address_and_what_is_pushed() {
    for (name, body) in SHAPES {
        let m = module(name, body);
        let code = compile_all(&m, Cpu::baseline(), 0);
        let frame = |f: &str| code[m.find(f).unwrap().0 as usize].as_ref().unwrap().frame_size;
        assert_eq!(frame("leaf"), 8, "{name}");
        assert_eq!(frame(name) % 16, 0, "{name}");
        valid(&m);
    }
}

#[test]
fn a_rare_call_that_comes_back_costs_nothing_where_it_is_not_made() {
    for name in ["rare_calls_that_come_back", "a_rare_call_with_much_alive", "a_rare_loop_of_calls", "cold_calls_inside_a_loop"] {
        let body = SHAPES.iter().find(|s| s.0 == name).unwrap().1;
        let m = module(name, body);
        let code = compile_all(&m, Cpu::baseline(), 0)[m.find(name).unwrap().0 as usize].clone().unwrap();
        let bare = code.unframed[0];
        assert_eq!(bare, (0, code.prologue), "{name}");
        let hot = dream_x64::decode::disassemble(&code.bytes[..bare.1 as usize]).unwrap();
        assert!(hot.iter().any(|i| code.bytes[i.at as usize] == 0xc3), "{name} returns without a frame");
    }
}

#[test]
fn expanded_memory_operations_are_valid_and_equivalent() {
    for op in ["memcopy v0, v1, v2 align 1", "memmove v0, v1, v2 align 1", "memset v0, v3, v2 align 1", "v9 = memeq v0, v1, v2", "v9 = memcmp v0, v1, v2"] {
        let m = parse_module(&format!("func @main(v0: ptr, v1: ptr, v2: i64, v3: i8) {{\nb0:\n  {op}\n  ret\n}}\n")).unwrap();
        let expanded = dream_codegen::expand(m.bodies[m.find("main").unwrap()].as_ref().unwrap(), &dream_codegen::Ctx::default());
        if let Some(f) = expanded {
            verify::function(&m, &f).unwrap_or_else(|e| panic!("{op}: {e}\n{m}"));
        } else {
            assert!(op.starts_with("memset") || op.starts_with("memmove"), "{op} is expected to be expanded");
        }
    }
}

#[test]
fn frames_are_built_at_the_first_block_that_dominates_every_need() {
    for (name, body) in SHAPES {
        let m = module(name, body);
        for seed in 0..8u64 {
            let mem = (0..1024u64).map(|i| ((i + 3).wrapping_mul(seed * 0x1234_5677 + 0x9e37_79b9) >> 13) as u8).collect();
            agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("{name}: {e}"));
        }
        let code = compile_all(&m, Cpu::baseline(), 0)[m.find(name).unwrap().0 as usize].clone().unwrap();
        let late = code.prologue > 0 && code.unframed.first().is_some_and(|r| *r == (0, code.prologue));
        assert_eq!(late, !["two_separate_regions", "a_rare_call_with_more_alive_than_registers"].contains(&name), "{name}");
    }
}

#[test]
fn short_functions_begin_where_the_processor_begins_to_read() {
    let body = |sums: usize| {
        let steps: String = (0..sums).map(|k| format!("  v{} = mul v{}, v0\n", k + 1, k)).collect();
        format!("b0:\n{steps}  ret v{sums}\n}}\n")
    };
    let text = format!("func @short(v0: i64) -> i64 {{\n{}func @long(v0: i64) -> i64 {{\n{}func @seldom(v0: i64) -> i64 cold {{\n{}func @small(v0: i64) -> i64 {{\n{}", body(20), body(60), body(20), body(20));
    let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    let found: Vec<(bool, u8)> = compile_all(&m, Cpu::baseline(), 0).iter().flatten().map(|c| (c.bytes.len() <= 128, c.align_log2)).collect();
    assert_eq!(found, [(true, 5), (false, 4), (true, 1), (true, 1)]);
}
