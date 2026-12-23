use dream_ir::{parse, verify};
use dream_opt::{Opts, optimize};

const HANDLERS: &str = r#"
func @leaf(v0: i64) {
b0:
  ret
}

func @ends(v0: i64, v1: i64) {
b0:
  v2 = iconst.i64 7
  call @leaf(v2)
  unreachable
}

func @counts(v0: i64) {
b0:
  v1 = inttoptr.ptr v0
  v2 = load.i64 v1
  v3 = iconst.i64 1
  v4 = add v2, v3
  store v4, v1
  ret
}

func @first(v0: i64) interrupt export {
b0:
  call @leaf(v0)
  ret
}

func @second(v0: i64, v1: i64) interrupt export {
b0:
  call @ends(v0, v1)
  ret
}

func @third(v0: i64) interrupt export {
b0:
  call @counts(v0)
  ret
}
"#;

#[test]
fn the_entry_of_an_interrupt_stays_a_call() {
    let mut m = parse::parse_module(HANDLERS).unwrap();
    optimize(&mut m, &Opts { verify: true, ..Opts::default() });
    verify::module(&m).unwrap();
    for name in ["first", "second", "third"] {
        let f = m.bodies[m.find(name).unwrap()].as_ref().unwrap();
        let target = f.answers_interrupt().unwrap_or_else(|| panic!("{name} does more than to call:\n{m}"));
        assert_eq!(m.decls[target].sig.params.len(), f.sig.params.len());
    }
}
