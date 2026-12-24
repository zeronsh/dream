use dream_ir::parse::parse_module;
use dream_ir::{Inst, Sym};

#[test]
fn a_function_that_moved_is_reached_through_the_data_that_names_it() {
    let source = "narrow\n
global $table align 4 x00000000 reloc 0 @export.work+0
func @export.work(v0: ptr32) -> i64 export {
b0:
  v1 = iconst.i64 0
  v2 = switchstack v0, v0, v1
  ret v2
}
func @other(v0: ptr32) -> i64 {
b0:
  v1 = funcaddr @export.work
  v2 = call @export.work(v0)
  ret v2
}
";
    let mut m = parse_module(source).unwrap();
    dream_opt::pause::make_pausable(&mut m, false);
    let name = |f| m.decls[f].name.as_str();
    let named: Vec<&str> = m.globals.iter().flat_map(|g| &g.relocs).filter_map(|(_, s, _)| if let Sym::Func(f) = s { Some(name(*f)) } else { None }).collect();
    let taken: Vec<&str> = m.bodies.iter().flatten().flat_map(|f| f.insts.iter()).filter_map(|i| if let Inst::FuncAddr(f) = i.op { Some(name(f)) } else { None }).filter(|n| n.contains("work") && !n.contains("resumed")).collect();
    assert_eq!(named, ["work.inside"]);
    assert!(!taken.is_empty() && taken.iter().all(|n| *n == "work.inside"), "{taken:?}");
}
