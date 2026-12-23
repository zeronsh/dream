mod common;
use common::{baseline, optimizing};
use dream_base::SourceMap;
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
    let bytes = write(&Program { module: &m, sources: &SourceMap::default() }, Options { names: false, ..Options::default() }).unwrap();
    assert!(bytes.len() <= 120, "{} bytes", bytes.len());
}
