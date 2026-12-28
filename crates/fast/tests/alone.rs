use dream_fast::compile_for;
use dream_ir::parse::parse_module;
use dream_ir::*;
use dream_obj::{Arch, Target};

const CALLS_C: &str = "func @of_c(v0: i32) apple -> i32 noinline {
b0:
  ret v0
}
func @asks(v0: i32) -> i32 noinline {
b0:
  v1 = call @of_c(v0)
  ret v1
}
";

fn turns_values_round(ty: &str) -> String {
    let list = |of: &dyn Fn(usize) -> String| (0..48).map(of).collect::<Vec<_>>().join(", ");
    let params = list(&|k| format!("v{}: {ty}", 10 + k));
    let first = list(&|k| format!("v{}", 1 + k % 2));
    let next = list(&|k| format!("v{}", 10 + (k + 1) % 48));
    let kept: String = (0..48).map(|k| format!("  v{} = zext.i64 v{}\n  store v{}, v0 + {} align 8\n", 100 + k, 10 + k, 100 + k, 8 * k)).collect();
    format!("func @{ty}(v0: ptr, v1: {ty}, v2: {ty}, v3: i64) {{\nb0:\n  jump b1(v3, {first})\nb1(v4: i64, {params}):\n  v5 = iconst.i64 1\n  v6 = sub v4, v5\n  v7 = iconst.i64 0\n  v8 = cmp.eq v6, v7\n  br v8, b2, b1(v6, {next})\nb2:\n{kept}  ret\n}}\n")
}

fn bytes(target: Target, m: &Module, id: FuncId) -> Option<Vec<u8>> {
    let f = m.bodies[id].as_ref()?;
    Some(compile_for(target, m, id, f).bytes.to_vec())
}

#[test]
fn a_function_is_compiled_the_same_after_any_other() {
    let text = CALLS_C.to_owned() + &["i8", "i16", "b1", "i32"].map(turns_values_round).concat();
    for target in Target::MACHINES {
        let m = parse_module(&if target.arch == Arch::A64 { text.clone() } else { text.replace(" apple", "") }).unwrap();
        verify::module(&m).unwrap();
        let alone: Vec<_> = m.decls.ids().map(|id| std::thread::scope(|s| s.spawn(|| bytes(target, &m, id)).join().unwrap())).collect();
        for before in m.decls.ids() {
            for id in m.decls.ids() {
                bytes(target, &m, before);
                assert!(bytes(target, &m, id) == alone[id.0 as usize], "@{} after @{} for {target}", m.decls[id].name, m.decls[before].name);
            }
        }
    }
}

#[test]
fn a_copy_of_a_few_bytes_stays_out_of_the_vector_registers() {
    let target = Target::MACHINES.into_iter().find(|t| t.arch == Arch::X64).unwrap();
    for n in 1..4 {
        let m = parse_module(&format!("func @copies(v0: ptr, v1: ptr) {{\nb0:\n  v2 = iconst.i64 {n}\n  memcopy v0, v1, v2 align 1\n  ret\n}}\n")).unwrap();
        verify::module(&m).unwrap();
        let code = bytes(target, &m, m.decls.ids().next().unwrap()).unwrap();
        assert!(!code.iter().any(|b| matches!(b, 0xc4 | 0xc5)), "{n} bytes are copied by {code:02x?}");
    }
}
