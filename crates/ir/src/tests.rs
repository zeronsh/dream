use crate::cfg::{Cfg, Loops};
use crate::*;

pub const SAMPLE: &str = r#"
sig 0 (i64) -> i64 fails i32
global $msg align 1 x68690a
global $tab align 8 x0000000000000000 zero 8 reloc 0 @sum+0 reloc 8 $msg+1

func @sum(v0: ptr readonly nonnull, v1: i64) -> i64 pure {
b0:
  v2 = iconst.i64 0
  jump b1(v2, v2)
b1(v3: i64, v4: i64):
  v5 = cmp.ult v3, v1
  br v5, b2, b3 likely
b2:
  v6 = addr v0 + v3 * 8 + 0
  v7 = load.i64 v6 + 0 align 8 invariant
  v8 = ck.sadd v4, v7
  v9 = iconst.i64 1
  v10 = add v3, v9
  jump b1(v10, v8)
b3:
  ret v4
}

func @half(v0: i64) -> i64 fails i32 {
b0:
  v1 = iconst.i64 1
  v2 = and v0, v1
  v3 = trunc.b1 v2
  br v3, b1, b2 unlikely
b1 cold:
  v4 = iconst.i32 7
  fail v4
b2:
  v5 = ashr v0, v1
  ret v5
}

func @main(v0: ptr ctx) -> i64 noinline export {
  slot s0 32 align 8
  alias a0 domain 1
b0:
  v1 = slotaddr s0+8
  v31 = iconst.i64 8
  valid v1, v31
  v2 = fconst.f64 0x3ff8000000000000
  store v2, v1 + 0 align 8 alias a0
  v3 = iconst.i64 10
  v30 = funcaddr @half
  invoke v30:sig0(v3) ok b1(v3) err b2
b1(v4: i64, v5: i64):
  v6 = splat.i64x4 v4
  v7 = reduce.add v6
  v8 = vconst.i8x4 x00010203
  v9 = shuffle v8, v8, x07060504
  switch v7 [1: b3(v5), -2: b3(v4), else b4]
b2(v10: i32) cold:
  trap.panic
b3(v11: i64):
  ret v11
b4:
  v12, v13 = ovf.umul v4, v5
  tailcall @main(v0)
}
entry @main
"#;

#[test]
fn round_trip() {
    let m = parse::parse_module(SAMPLE).unwrap();
    verify::module(&m).unwrap();
    let s = m.to_string();
    let m2 = parse::parse_module(&s).unwrap_or_else(|e| panic!("{e}\n{s}"));
    verify::module(&m2).unwrap();
    assert_eq!(s, m2.to_string());
    assert_eq!(m.globals[GlobalId(1)].relocs.len(), 2);
}

#[test]
fn cfg() {
    let m = parse::parse_module(SAMPLE).unwrap();
    let f = m.bodies[m.find("sum").unwrap()].as_ref().unwrap();
    let c = Cfg::compute(f);
    let l = Loops::compute(f, &c);
    assert_eq!(l.loops.len(), 1);
    assert_eq!(l.depth(Block(2)), 1);
    assert_eq!(l.depth(Block(3)), 0);
    assert!(c.dominates(Block(1), Block(3)) && !c.dominates(Block(2), Block(3)));
}

#[test]
fn verifier_rejects() {
    for (bad, why) in [
        ("func @f() -> i64 {\nb0:\n ret\n}", "return types"),
        ("func @f(v0: i64) -> i64 {\nb0:\n v1 = cmp.eq v0, v0\n ret v1\n}", "return types"),
        ("func @f(v0: i64) {\nb0:\n jump b1\nb1:\n jump b0\n}", "entry block has predecessors"),
        ("func @f(v0: i64) {\nb0:\n fail v0\n}", "infallible"),
    ] {
        let m = parse::parse_module(bad).unwrap();
        let e = verify::module(&m).unwrap_err();
        assert!(e.contains(why), "{e}");
    }
}

#[test]
fn sizes() {
    assert!(std::mem::size_of::<Inst>() <= 24, "{}", std::mem::size_of::<Inst>());
}

#[test]
fn compact_keeps_meaning_and_drops_the_dead() {
    let mut m = parse::parse_module(SAMPLE).unwrap();
    for f in m.bodies.iter_mut().flatten() {
        f.compact();
    }
    verify::module(&m).unwrap();
    let once = m.to_string();
    for f in m.bodies.iter_mut().flatten() {
        f.compact();
    }
    assert_eq!(once, m.to_string());
    let mut m = parse::parse_module("func @f(v0: i64) -> i64 {\n slot s0 8 align 8\nb0:\n jump b2\nb1:\n v1 = slotaddr s0+0\n jump b2\nb2:\n ret v0\n}").unwrap();
    let f = m.bodies[FuncId(0)].as_mut().unwrap();
    f.compact();
    assert_eq!((f.blocks.len(), f.insts.len(), f.slots.len()), (2, 0, 0));
    verify::module(&m).unwrap();
}
