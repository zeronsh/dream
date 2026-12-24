use dream_codegen::{Ctx, compile};
use dream_ir::parse::parse_module;
use dream_obj::Target;
use dream_x64::decode::{Arg, decode};

const USED: [(&str, &str); 3] = [
    ("and the number", "  v8 = add v6, v2\n  v7 = zext.i64 v8\n  ret v7\n"),
    ("as an index", "  v7 = zext.i64 v6\n  v8 = zext.i64 v2\n  v9 = addr v1 + v7 * 8 + 0\n  store v8, v9 + 0 align 8\n  ret v8\n"),
    ("with the first", "  v8 = and v2, v4\n  v9 = zext.i64 v8\n  v7 = zext.i64 v6\n  v10 = addr v1 + v7 * 8 + 0\n  v11 = load.i64 v10 + 0 align 8\n  v12 = add v11, v9\n  ret v12\n"),
];

#[test]
fn the_second_byte_of_a_number_is_taken_by_one_instruction() {
    for (what, used) in USED {
        let text = format!("func @main(v0: ptr, v1: ptr) -> i64 {{\nb0:\n  v2 = load.i32 v0 + 0 align 4\n  v3 = iconst.i32 8\n  v4 = iconst.i32 255\n  v5 = lshr v2, v3\n  v6 = and v5, v4\n{used}}}\n");
        let m = parse_module(&text).unwrap();
        let id = m.find("main").unwrap();
        let code = compile(&m, id, m.bodies[id].as_ref().unwrap(), &Ctx { cpu: Target::X64_LINUX.baseline(), check: true, target: Target::X64_LINUX, ..Ctx::default() }).bytes;
        let mut all = vec![];
        let mut at = 0;
        while (at as usize) < code.len() {
            all.push(decode(&code, at).unwrap());
            at = all.last().unwrap().end();
        }
        assert!(all.iter().any(|d| matches!(d.arg(1), Arg::SecondByte(_))), "{what}: {all:?}");
    }
}
