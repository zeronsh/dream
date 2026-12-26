use dream_base::Span;
use dream_interp::{Limits, Machine, NoHost, Outcome, Val};
use dream_ir::{Function, Inst, Module, Term, TrapCode};
use dream_opt::{Opts, optimize_with, pass_named};

#[test]
fn a_check_that_always_fails_keeps_its_position() {
    let mut m = dream_ir::parse::parse_module("func @f() {\nb0:\n  v0 = iconst.b1 0\n  check.bounds v0\n  ret\n}\n").unwrap();
    let f = m.bodies.iter_mut().flatten().next().unwrap();
    let span = Span::new(7, 9);
    let check = f.blocks[Function::ENTRY].insts.iter().copied().find(|i| matches!(f.insts[*i].op, Inst::Check(..))).unwrap();
    f.spans[check] = span;
    optimize_with(&mut m, &Opts::default(), &[pass_named("simplify").unwrap()]);
    let entry = &m.bodies.iter().flatten().next().unwrap().blocks[Function::ENTRY];
    assert!(matches!(entry.term, Term::Trap(_)));
    assert_eq!(entry.term_span, span);
}

const OF_TWO_ASSERTIONS: &str = "
func @moved(v0: i32, v1: i32) -> i32 {
b0:
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = iconst.i32 5
  jump b1(v2)
b1(v5: i32):
  v6 = mul v5, v5
  v7 = xor v6, v0
  v8 = cmp.ne v7, v4
  check.assert v8
  v9 = cmp.ne v1, v4
  check.assert v9
  v10 = add v5, v3
  v11 = cmp.slt v10, v0
  br v11, b1(v10), b2
b2:
  ret v5
}

func @counted(v0: i64, v1: i64, v2: i64) -> i64 {
b0:
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 5
  jump b1(v3)
b1(v6: i64):
  v7 = mul v6, v6
  v8 = xor v7, v1
  v9 = cmp.ne v8, v5
  check.assert v9
  v10 = cmp.ult v6, v2
  check.assert v10
  v11 = add v6, v4
  v12 = cmp.ult v11, v0
  br v12, b1(v11), b2
b2:
  ret v6
}

func @asserts(v0: i32) -> i32 noinline {
b0:
  v1 = iconst.i32 5
  v2 = cmp.ne v0, v1
  check.assert v2
  v3 = mul v0, v0
  ret v3
}

func @called(v0: i32, v1: i32) -> i32 {
b0:
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = iconst.i32 5
  jump b1(v2, v2)
b1(v5: i32, v6: i32):
  v7 = mul v5, v5
  v8 = xor v7, v0
  v9 = cmp.ne v8, v4
  check.assert v9
  v10 = call @asserts(v1)
  v11 = add v6, v10
  v12 = add v5, v3
  v13 = cmp.slt v12, v0
  br v13, b1(v12, v11), b2
b2:
  ret v11
}
";

#[test]
fn of_two_assertions_that_fail_the_first_is_told() {
    for (name, given, holds) in [("moved", vec![5, 5], vec![4, 5]), ("counted", vec![5, 5, 0], vec![4, 4, 0]), ("called", vec![5, 5], vec![4, 5])] {
        let mut m = dream_ir::parse::parse_module(OF_TWO_ASSERTIONS).unwrap();
        let mut at = 0;
        for f in m.bodies.iter_mut().flatten() {
            for s in f.spans.iter_mut() {
                at += 2;
                *s = Span::new(at, at + 1);
            }
        }
        let told = |m: &Module, given: &[i64]| {
            let f = m.decls.iter_enumerated().find(|d| d.1.name == name).unwrap().0;
            let args: Vec<Val> = given.iter().zip(&m.decls[f].sig.params).map(|(x, p)| Val::new(p.ty, *x as u64)).collect();
            Machine::with(m, Limits::default(), Box::new(NoHost)).unwrap().call(f, &args)
        };
        let wanted = [told(&m, &given), told(&m, &holds)];
        assert!(wanted.iter().all(|w| matches!(w, Outcome::Trapped(TrapCode::Assert, _))) && wanted[0] != wanted[1], "@{name}: {wanted:?}");
        optimize_with(&mut m, &Opts::default(), &["loops-early", "loops", "hoist-calls", "loops"].map(|p| pass_named(p).unwrap()));
        assert_eq!([told(&m, &given), told(&m, &holds)], wanted, "@{name}\n{m}");
        dream_opt::optimize(&mut m, &Opts::default());
        assert_eq!([told(&m, &given), told(&m, &holds)], wanted, "@{name}\n{m}");
    }
}
