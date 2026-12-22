use dream_base::Span;
use dream_ir::{Function, Inst, Term};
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
