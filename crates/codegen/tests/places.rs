use dream_codegen::{Ctx, compile};
use dream_ir::parse::parse_module;
use dream_obj::Target;

const HEAD: &str = "(v0: i64, v1: i64) -> i64 {\nb0:\n  v50 = iconst.i64 24\n  v51 = iconst.i64 3\n  v52 = iconst.i64 -56\n";

const PAIRS: [(&str, &str, &str); 6] = [
    ("an offset", "  v2 = add v0, v50\n  v3 = inttoptr.ptr v2\n", "  v2 = inttoptr.ptr v0\n  v3 = addr v2 + 24\n"),
    ("an offset below", "  v2 = add v0, v52\n  v3 = inttoptr.ptr v2\n", "  v2 = inttoptr.ptr v0\n  v3 = addr v2 + -56\n"),
    ("an index", "  v2 = shl v1, v51\n  v4 = add v0, v2\n  v3 = inttoptr.ptr v4\n", "  v2 = inttoptr.ptr v0\n  v3 = addr v2 + v1 * 8 + 0\n"),
    ("an index first", "  v2 = shl v1, v51\n  v4 = add v2, v0\n  v3 = inttoptr.ptr v4\n", "  v2 = inttoptr.ptr v0\n  v3 = addr v2 + v1 * 8 + 0\n"),
    ("an index and an offset", "  v2 = shl v1, v51\n  v4 = add v0, v2\n  v5 = add v4, v50\n  v3 = inttoptr.ptr v5\n", "  v2 = inttoptr.ptr v0\n  v3 = addr v2 + v1 * 8 + 24\n"),
    ("an offset below an index", "  v2 = shl v1, v51\n  v4 = add v0, v50\n  v5 = add v4, v2\n  v3 = inttoptr.ptr v5\n", "  v2 = inttoptr.ptr v0\n  v3 = addr v2 + v1 * 8 + 24\n"),
];

const USES: [(&str, &str); 4] = [
    ("load", "  v6 = load.i64 v3 + 0 align 8\n  ret v6\n"),
    ("store", "  store v1, v3 + 0 align 8\n  ret v1\n"),
    ("change", "  v6 = load.i64 v3 + 0 align 8\n  v7 = add v6, v1\n  store v7, v3 + 0 align 8\n  ret v7\n"),
    ("two", "  v6 = load.i64 v3 + 8 align 8\n  v7 = load.i64 v3 + 16 align 8\n  v8 = xor v6, v7\n  ret v8\n"),
];

#[test]
fn a_place_found_by_adding_numbers_costs_what_one_found_from_a_pointer_does() {
    for target in [Target::X64_LINUX, Target::A64_LINUX, Target::RV64_LINUX] {
        for (what, by_numbers, by_pointer) in PAIRS {
            for (kind, used) in USES {
                let code = |way: &str| {
                    let m = parse_module(&format!("func @main{HEAD}{way}{used}}}\n")).unwrap();
                    let id = m.find("main").unwrap();
                    compile(&m, id, m.bodies[id].as_ref().unwrap(), &Ctx { cpu: target.baseline(), check: true, target, ..Ctx::default() }).bytes
                };
                let (numbers, pointer) = (code(by_numbers), code(by_pointer));
                assert!(numbers.len() <= pointer.len(), "{target:?}: {what}, {kind}: {numbers:02x?} {pointer:02x?}");
            }
        }
    }
}

const ROWS: &str = "func @main(v0: ptr, v1: i64, v2: i64, v3: i64) -> i64 {
b0:
  v4 = iconst.i64 0
  v5 = iconst.i64 1
BEFORE  jump b1(v4, v4)
b1(v8: i64, v9: i64):
WITHIN  v14 = load.i64 v12 + 0 align 8
  v15 = load.i64 v13 + 0 align 8
  v16 = mul v14, v15
  v17 = add v9, v16
  v18 = add v8, v5
  v19 = cmp.ult v18, v3
  br v19, b1(v18, v17), b2
b2:
  ret v17
}
";

fn size_on_x64(text: &str) -> usize {
    let m = parse_module(text).unwrap();
    let id = m.find("main").unwrap();
    let target = Target::X64_LINUX;
    compile(&m, id, m.bodies[id].as_ref().unwrap(), &Ctx { cpu: target.baseline(), check: true, target, ..Ctx::default() }).bytes.len()
}

#[test]
fn a_loop_through_rows_adds_where_they_begin_once() {
    let rows = |before: &str, within: &str| size_on_x64(&ROWS.replace("BEFORE", before).replace("WITHIN", within));
    let each_turn = rows("", "  v10 = add v1, v8\n  v11 = add v8, v2\n  v12 = addr v0 + v10 * 8 + 0\n  v13 = addr v0 + v11 * 8 + 0\n");
    let once = rows("  v6 = addr v0 + v1 * 8 + 0\n  v7 = addr v0 + v2 * 8 + 0\n", "  v12 = addr v6 + v8 * 8 + 0\n  v13 = addr v7 + v8 * 8 + 0\n");
    assert_eq!(each_turn, once);
}

#[test]
fn the_offset_of_a_field_is_added_where_it_is_read() {
    let of_field = |far: i64, near: i64| size_on_x64(&format!("func @main(v0: ptr, v1: i64, v2: i64) -> i8 {{\nb0:\n  v3 = addr v0 + v1 * 56 + {far}\n  v4 = addr v3 + v2 * 1 + {near}\n  v5 = load.i8 v4 + 0 align 1\n  ret v5\n}}\n"));
    assert_eq!(of_field(24, 0), of_field(0, 24));
    assert_eq!(of_field(24, 8), of_field(0, 32));
}
