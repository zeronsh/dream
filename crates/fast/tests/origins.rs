use dream_fast::{Origin, compile_for, compile_with_origins};
use dream_ir::parse::parse_module;
use dream_ir::*;
use dream_obj::Target;

const WIDE: &str = "func @main(v0: ptr) -> i64 {
b0:
  v1 = load.i32x16 v0 + 0 align 4
  v2 = vconst.i32x4 x00000000000000000000000000000000
  v3 = load.i32x4 v0 + 64 align 4
  v4 = cmp.eq v3, v2
  v5 = maskload.i32x4 v4, v0 + 80 align 4
  v6 = add v1, v1
  maskstore v5, v4, v0 + 96 align 4
  store v6, v0 + 128 align 4
  v7 = load.i64 v0 + 0 align 8
  v8 = load.i64 v0 + 8 align 8
  v9 = ck.sadd v7, v8
  v10 = cmp.eq v9, v7
  br v10, b1, b2
b1:
  ret v7
b2:
  ret v9
}
";

#[test]
fn split_vectors_and_masked_accesses_come_from_their_instruction() {
    let m = parse_module(WIDE).unwrap();
    verify::module(&m).unwrap();
    let main = m.find("main").unwrap();
    let f = m.bodies[main].as_ref().unwrap();
    for target in Target::MACHINES {
        let (code, origins) = compile_with_origins(target, &m, main, f, false);
        assert_eq!(code.bytes, compile_for(target, &m, main, f).bytes);
        let mut insts = vec![0; f.insts.len()];
        let mut terms = vec![0; f.blocks.len()];
        for (_, from) in &origins.places {
            match *from {
                Origin::Inst(i) => insts[i.0 as usize] += 1,
                Origin::Term(b) => terms[b.0 as usize] += 1,
            }
        }
        assert!(terms.iter().all(|n| *n > 0), "{terms:?}");
        for (n, k) in f.insts.iter().zip(insts) {
            let least = match n.op {
                Inst::MaskLoad(..) | Inst::MaskStore(..) => 8,
                Inst::Vconst(..) => 0,
                Inst::Store(..) => 2,
                Inst::Bin(..) => 2,
                _ => 1,
            };
            assert!(k >= least, "{:?} has {k} places", n.op);
        }
    }
}
