mod common;
use common::{agree, assembled, baseline, optimizing};
use dream_base::{SourceMap, Span};
use dream_interp::diff::Native;
use dream_ir::parse::parse_module;
use dream_wasm::{Options, Program, write};

fn answers(text: &str, expected: i64) {
    let m = parse_module(text).unwrap();
    dream_ir::verify::module(&m).unwrap();
    let main = m.find("main").unwrap();
    for run in [baseline, optimizing] {
        match run(&m, main, &mut [0; 64]) {
            Native::Returned(got) => assert_eq!(got, expected),
            other => panic!("{other:?}"),
        }
    }
}

#[test]
fn addresses_of_a_narrow_module_take_four_bytes() {
    answers(
        r#"narrow
sig 0 (i64) -> i64
global $both align 4 x0000000000000000 reloc 0 @one+0 reloc 4 $seven+4
global $seven align 4 x0000000007000000

func @one(v0: i64) -> i64 {
b0:
  v1 = iconst.i64 1
  v2 = add v0, v1
  ret v2
}

func @main(v0: ptr32) -> i64 export {
b0:
  v1 = global $both+0
  v2 = load.ptr32 v1 + 0 align 4
  v3 = load.ptr32 v1 + 4 align 4
  store v3, v0 + 4 align 4
  v4 = load.ptr32 v0 + 4 align 4
  v5 = load.i32 v4 + 0 align 4
  v6 = zext.i64 v5
  v7 = call v2:sig0(v6)
  v8 = load.i32 v0 + 8 align 4
  v9 = zext.i64 v8
  v10 = add v7, v9
  ret v10
}
"#,
        8,
    );
}

#[test]
fn nothing_of_a_program_lies_in_the_first_page() {
    answers(
        r#"narrow
global $text align 1 x48656c6c6f

func @main(v0: ptr32) -> i64 export {
b0:
  v1 = global $text+0
  v2 = ptrtoint.i64 v1
  v3 = iconst.i64 4096
  v4 = cmp.uge v2, v3
  v5 = zext.i64 v4
  ret v5
}
"#,
        1,
    );
}

#[test]
fn an_index_below_zero_reaches_the_start_of_a_table() {
    answers(
        r#"narrow
global $table align 1 x0a0b0c0d0e0f

func @main(v0: ptr32) -> i64 export {
b0:
  v1 = global $table+0
  v2 = load.i32 v0 + 0 align 4
  v3 = iconst.i32 0
  v4 = cmp.eq v2, v3
  v5 = sext.i32 v4
  v6 = zext.i64 v5
  v7 = addr v1 + v6 * 1 + 4
  v8 = load.i8 v7 + 0 align 1
  v9 = zext.i64 v8
  ret v9
}
"#,
        13,
    );
}

#[test]
fn an_index_far_below_zero_reaches_a_table_by_the_offset_behind_it() {
    answers(
        r#"narrow
global $table align 4 x0a0000000b0000000c0000000d000000

func @main(v0: ptr32) -> i64 export {
b0:
  v1 = global $table+0
  v2 = load.i32 v0 + 0 align 4
  v3 = iconst.i32 -10000
  v4 = sub v3, v2
  v5 = sext.i64 v4
  v6 = addr v1 + v5 * 4 + 40008
  v7 = load.i32 v6 + 0 align 4
  v8 = zext.i64 v7
  ret v8
}
"#,
        12,
    );
}

#[test]
fn nothing_is_copied_or_filled_wherever_it_would_be() {
    answers(
        r#"narrow
func @main(v0: ptr32) -> i64 export {
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = iconst.i64 -100
  v3 = sub v2, v1
  v4 = iconst.i64 268435456
  v5 = mul v3, v4
  v6 = addr v0 + v5 * 1 + 0
  memcopy v6, v0, v1 align 1
  memmove v0, v6, v1 align 1
  v7 = iconst.i8 3
  memset v6, v7, v1 align 1
  v8 = iconst.i64 7
  ret v8
}
"#,
        7,
    );
}

#[test]
fn memory_grows_by_the_instructions_of_the_engine() {
    answers(
        r#"narrow
declare @"extern.memory.size@wasm"() wasm -> i32
declare @"extern.memory.grow@wasm"(i32) wasm -> i32

func @main(v0: ptr32) -> i64 export {
b0:
  v1 = call @"extern.memory.size@wasm"()
  v2 = iconst.i32 3
  v3 = call @"extern.memory.grow@wasm"(v2)
  v4 = call @"extern.memory.size@wasm"()
  v5 = cmp.eq v1, v3
  v6 = sub v4, v3
  v7 = zext.i64 v5
  v8 = zext.i64 v6
  v9 = add v7, v8
  ret v9
}
"#,
        4,
    );
}

#[test]
fn a_table_that_leads_back_to_the_header_of_a_loop() {
    answers(
        r#"
func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i64 v0 + 0
  v2 = iconst.i64 0
  v6 = cmp.eq v1, v2
  br v6, b1, b4
b1:
  jump b2
b2:
  v3 = load.i64 v0 + 8
  v4 = iconst.i64 1
  v5 = add v3, v4
  store v5, v0 + 8
  switch v5 [0: b2, 1: b2, 2: b2, 3: b2, else b3]
b3:
  ret v5
b4:
  ret v2
}
"#,
        4,
    );
}

#[test]
fn hello_is_small() {
    let m = parse_module(
        r#"narrow
global $text align 1 x48656c6c6f2c20576f726c64210a
declare @"extern.write@dream"(ptr32, i32) wasm

func @main() export {
b0:
  v0 = global $text+0
  v1 = iconst.i32 14
  call @"extern.write@dream"(v0, v1)
  ret
}
entry @main
"#,
    )
    .unwrap();
    let bytes = write(&Program { module: &m, sources: &SourceMap::default() }, Options { names: false, ..Options::default() }).unwrap().module;
    assert!(bytes.len() <= 120, "{} bytes", bytes.len());
}

#[test]
fn a_command_starts_under_the_name_engines_call() {
    let m = parse_module("narrow\nfunc @main() export {\nb0:\n  ret\n}\nentry @main\n").unwrap();
    let made = |is_command| write(&Program { module: &m, sources: &SourceMap::default() }, Options { names: false, is_command, ..Options::default() }).unwrap().module;
    let has = |bytes: &[u8], name: &[u8]| bytes.windows(name.len()).any(|w| w == name);
    assert!(has(&made(true), b"\x05start\0") && has(&made(true), b"\x06_start\0"));
    assert!(has(&made(false), b"\x05start\0") && !has(&made(false), b"\x06_start\0"));
}

#[test]
fn a_source_map_changes_no_code() {
    let mut sources = SourceMap::default();
    sources.add("a \"b\".dream", "a", "first\n  second\nthird\n");
    let mut m = parse_module(
        r#"narrow
func @main(v0: i32) -> i32 export {
b0:
  v1 = iconst.i32 3
  jump b1(v0)
b1(v2: i32):
  v3 = sub v2, v1
  v4 = cmp.slt v3, v0
  br v4, b2, b1(v3)
b2:
  ret v3
}
"#,
    )
    .unwrap();
    let base = sources.files[0].base;
    let main = m.find("main").unwrap();
    m.decls[main].name = "export.main".into();
    let f = m.bodies[main].as_mut().unwrap();
    for (k, s) in f.spans.iter_mut().enumerate() {
        let at = base + [0, 8, 15, 8][k % 4];
        *s = Span::new(at, at + 1);
    }
    let made = |map| write(&Program { module: &m, sources: &sources }, Options { names: false, map, ..Options::default() }).unwrap();
    let (plain, mapped) = (made(None), made(Some("a.map")));
    assert!(mapped.module.starts_with(&plain.module));
    let map = mapped.map.unwrap();
    assert!(plain.map.is_none() && map.starts_with(r#"{"version":3,"sources":["a \"b\".dream"],"sourcesContent":["first\n  second\nthird\n"],"names":[],"mappings":""#), "{map}");
    assert!(map.contains(",") && map.ends_with("\"}"));
}

#[test]
fn vector_constants_are_made_before_the_loop() {
    let text = r#"
func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i64 0
  v2 = load.i32x4 v0 + 0 align 4
  jump b1(v1, v2)
b1(v3: i64, v4: i32x4):
  v5 = vconst.i32x4 x01000000020000000300000004000000
  v6 = add v4, v5
  v7 = bitcast.i8x16 v6
  v8 = shuffle v7, v7, x03020100070605040b0a09080f0e0d0c
  v9 = load.i8x16 v0 + 16 align 1
  v10 = shuffle v8, v9, x00110314051607180900110b1c0d1e0f
  v11 = bitcast.i32x4 v10
  v12 = iconst.i64 1
  v13 = add v3, v12
  v14 = iconst.i64 9
  v15 = cmp.ult v13, v14
  br v15, b1(v13, v11), b2
b2:
  v16 = extract v11, 2
  v17 = zext.i64 v16
  ret v17
}
"#;
    let m = parse_module(text).unwrap();
    let main = m.find("main").unwrap();
    agree(m.clone(), main, (0..64).map(|i| (i * 37 + 11) as u8).collect()).unwrap();
    let bytes = assembled(&m, main, 64).unwrap();
    let start = bytes.windows(2).position(|w| w == [0x03, 0x40]).expect("a loop");
    for built_in_place in [0x0c, 0x0d] {
        assert!(!bytes[start..].windows(2).any(|w| w == [0xfd, built_in_place]));
    }
}

#[test]
fn a_module_without_a_function_in_its_table_can_call_by_it() {
    answers(
        r#"narrow
sig 0 (i64) -> i64

func @main(v0: ptr32) -> i64 export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = iconst.i32 0
  v3 = cmp.eq v1, v2
  br v3, b1, b2
b1:
  v4 = iconst.i64 5
  ret v4
b2:
  v5 = load.ptr32 v0 + 0 align 4
  v6 = iconst.i64 1
  v7 = call v5:sig0(v6)
  ret v7
}
"#,
        5,
    );
}

#[test]
fn copies_of_a_function_for_several_types_lie_side_by_side() {
    let times = |name: &str, n: u32| format!("func @\"{name}\"(v0: i64) -> i64 noinline {{\nb0:\n  v1 = iconst.i64 {n}\n  v2 = mul v0, v1\n  ret v2\n}}\n\n");
    let main = r#"func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = call @"put<u8>"(v1)
  v3 = call @"other"(v2)
  v4 = call @"put<List<u16>>"(v3)
  ret v4
}
"#;
    let m = parse_module(&(times("put<u8>", 1003) + &times("other", 1005) + &times("put<List<u16>>", 1007) + main)).unwrap();
    let main = m.find("main").unwrap();
    agree(m.clone(), main, (0..64).collect()).unwrap();
    let bytes = assembled(&m, main, 64).unwrap();
    let at = |low: u8| bytes.windows(3).position(|w| w == [0x42, low, 0x07]).expect("a factor");
    let (first, other, second) = (at(0xeb), at(0xed), at(0xef));
    assert!((other < first) == (other < second), "{first} {other} {second}");
}

#[test]
fn a_place_far_in_a_frame_is_named_by_the_instruction() {
    let text = r#"
func @main(v0: ptr) -> i64 export {
  slot s0 9000 align 8
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = slotaddr s0+4992
  store v1, v2 + 8 align 8
  v3 = slotaddr s0+8992
  store v1, v3 + 0 align 8
  v4 = load.i64 v2 + 8 align 8
  v5 = load.i64 v3 + 0 align 8
  v6 = add v4, v5
  ret v6
}
"#;
    let m = parse_module(text).unwrap();
    let main = m.find("main").unwrap();
    agree(m.clone(), main, (0..64).collect()).unwrap();
    let bytes = assembled(&m, main, 64).unwrap();
    for offset in [[0x88, 0x27], [0xa0, 0x46]] {
        assert!(bytes.windows(2).any(|w| w == offset));
    }
}

#[test]
fn values_joined_along_a_chain_lie_in_one_local() {
    let text = r#"narrow

func @kernel(v0: ptr32, v1: ptr32, v2: ptr32, v3: ptr32, v4: i64, v5: i64, v6: i32, v7: i32, v8: i64, v9: f64) -> i64, f64, f64 noinline {
b0:
  v10 = iconst.i64 0
  v11 = fconst.f64 0x3ff0000000000000
  v12 = fconst.f64 0x0
  v13 = iconst.i64 1
  v14 = cmp.ult v10, v4
  br v14, b1, b3(v11, v12)
b1:
  v15 = iconst.i32 0
  jump b2(v15, v11, v12)
b2(v16: i32, v17: f64, v18: f64):
  v19 = zext.i64 v16
  v20 = fconst.f64 0x0
  v21 = fmin v17, v20
  v22 = fmin v21, v20
  v23 = fsub v18, v9
  v24 = add v19, v13
  v25 = iconst.i64 4294967296
  v26 = cmp.ult v24, v25
  check.overflow v26
  v27 = exact.i32 v24
  v28 = zext.i64 v27
  v29 = cmp.slt v28, v4
  br v29, b2(v27, v22, v23), b3(v22, v23)
b3(v30: f64, v31: f64):
  v32 = iconst.i64 0
  ret v32, v30, v31
}

func @main(v0: ptr32) noinline export {
b0:
  v1 = iconst.ptr32 0
  v2 = iconst.ptr32 0
  v3 = iconst.ptr32 0
  v4 = load.i64 v0 + 0 align 8
  v5 = iconst.i64 0
  v6 = iconst.i32 0
  v7 = iconst.i32 0
  v8 = iconst.i64 0
  v9 = fconst.f64 0x3ff0000000000000
  v10, v11, v12 = call @kernel(v1, v2, v3, v0, v4, v5, v6, v7, v8, v9)
  store v11, v0 + 8 align 8
  store v12, v0 + 16 align 8
  ret
}

"#;
    let mut m = parse_module(text).unwrap();
    dream_opt::optimize(&mut m, &dream_opt::Opts { cpu: dream_cpu::CpuName::WASM.get(), ..Default::default() });
    let main = m.find("main").unwrap();
    for turns in 0..6 {
        let mut bytes = vec![0; 256];
        bytes[0] = turns;
        agree(m.clone(), main, bytes).unwrap();
    }
}

#[test]
fn short_copies_of_unknown_length_move_what_they_should() {
    let text = r#"
func @main(v0: ptr) export {
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = load.i64 v0 + 8 align 8
  v3 = load.i64 v0 + 16 align 8
  v4 = addr v0 + v1
  v5 = addr v0 + v2
  memmove v4, v5, v3 align 1
  ret
}
"#;
    let m = parse_module(text).unwrap();
    let main = m.find("main").unwrap();
    for count in (0..=36).chain([64, 65]) {
        for (to, from) in [(24, 100), (60, 61), (61, 60), (70, 59)] {
            let mut bytes: Vec<u8> = (0..176).collect();
            for (at, word) in [to, from, count].into_iter().enumerate() {
                bytes[at * 8..][..8].copy_from_slice(&u64::to_le_bytes(word));
            }
            agree(m.clone(), main, bytes).unwrap();
        }
    }
}

#[test]
fn a_product_and_a_sum_are_rounded_once() {
    let text = r#"
func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = iconst.i64 0
  jump b1(v2, v1, v2)
b1(v3: i64, v4: i64, v5: i64):
  v6 = iconst.i64 6364136223846793005
  v7 = iconst.i64 1442695040888963407
  v8 = mul v4, v6
  v9 = add v8, v7
  v10 = mul v9, v6
  v11 = add v10, v7
  v12 = iconst.i64 -9079256848778919937
  v13 = iconst.i64 4539628424389459968
  v14 = and v9, v12
  v15 = or v14, v13
  v16 = bitcast.f64 v15
  v17 = and v11, v12
  v18 = or v17, v13
  v19 = bitcast.f64 v18
  v20 = fmul v16, v19
  v21 = bitcast.i64 v20
  v22 = iconst.i64 3
  v23 = and v3, v22
  v24 = iconst.i64 -9223372036854775807
  v25 = add v21, v24
  v26 = sub v25, v23
  v27 = iconst.i64 2
  v28 = lshr v3, v27
  v29 = and v28, v22
  v30 = iconst.i64 0
  v31 = cmp.eq v29, v30
  v32 = iconst.i64 52
  v33 = and v3, v32
  v34 = shl v33, v32
  v35 = sub v21, v34
  v36 = select v31, v26, v35
  v37 = bitcast.f64 v36
  v38 = fma v16, v19, v37
  v39 = bitcast.i64 v38
  v40 = mul v5, v6
  v41 = xor v40, v39
  v42 = iconst.i64 1
  v43 = add v3, v42
  v44 = iconst.i64 4000
  v45 = cmp.ult v43, v44
  br v45, b1(v43, v11, v41), b2
b2:
  ret v41
}
"#;
    let m = parse_module(text).unwrap();
    let main = m.find("main").unwrap();
    for seed in [1, 77] {
        let mut bytes = vec![0; 256];
        bytes[0] = seed;
        agree(m.clone(), main, bytes).unwrap();
    }
}

#[test]
fn a_vector_is_extended_or_repeated_by_the_load_that_reads_it() {
    let text = r#"
func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i16x4 v0 + 0 align 2
  v2 = load.i16x4 v0 + 8 align 2
  v3 = load.f32 v0 + 16 align 4
  v4 = load.i8 v0 + 20 align 1
  v5 = sext.i32x4 v1
  v6 = zext.i32x4 v2
  v7 = mul v5, v6
  store v7, v0 + 32 align 4
  v8 = splat.f32x4 v3
  store v8, v0 + 48 align 4
  v9 = sext.i64 v4
  ret v9
}
"#;
    let m = parse_module(text).unwrap();
    let main = m.find("main").unwrap();
    agree(m.clone(), main, (0..64).map(|i| (i * 37 + 11) as u8).collect()).unwrap();
    let bytes = assembled(&m, main, 64).unwrap();
    let has = |code: &[u8]| bytes.windows(code.len()).any(|w| w == code);
    for joined in [&[0xfd, 3, 1][..], &[0xfd, 4, 1], &[0xfd, 9, 2], &[0x30, 0]] {
        assert!(has(joined), "{joined:x?} is missing");
    }
}
