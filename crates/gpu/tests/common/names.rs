use super::functions::{Program, WORDS, kernel_of};

const KEPT_FOR_THE_NEXT_TURN: &str = "
func @shader(v0: ptr noalias nonnull align 4, v1: ptr noalias readonly nonnull align 4, v2: ptr noalias nonnull deref 24 align 16) {
b0:
  v3 = load.i32 v2 + 0 align 4
  v4 = load.i32 v2 + 4 align 4
  v5 = iconst.i32 0
  v6 = iconst.i32 1
  v7 = load.i32 v2 + 8 align 4
  v8 = iconst.i32 63
  v9 = iconst.i32 5
  v14 = and v4, v8
  jump b1(v5, v14, v5)
b1(v10: i32, v11: i32, v12: i32):
  v13 = cmp.ult v10, v3
  br v13, b2(v5, v12), b7
b2(v20: i32, v21: i32):
  v22 = add v11, v20
  v23 = and v22, v8
  v24 = zext.i64 v23
  v25 = addr v1 + v24 * 4 + 0
  v26 = load.i32 v25 + 0 align 4
  v27 = add v21, v26
  v28 = and v27, v6
  v29 = cmp.ne v28, v5
  br v29, b3, b4(v11)
b3:
  store v27, v0 + 8 align 4
  v30 = mul v27, v9
  jump b4(v30)
b4(v31: i32):
  v32 = xor v27, v31
  v33 = add v20, v6
  v34 = cmp.ult v33, v7
  br v34, b2(v33, v32), b5
BEHINDb7:
  store v12, v0 + 0 align 4
  store v11, v0 + 4 align 4
  ret
}
";

const READ_BEHIND: [&str; 2] = [
    "b5:
  v35 = add v32, v10
  v36 = add v10, v6
  jump b1(v36, v35, v32)
",
    "b5:
  v39 = zext.i64 v11
  v40 = addr v1 + v39 * 4 + 0
  v35 = and v32, v6
  v36 = cmp.ne v35, v5
  br v36, b6, b8(v11)
b6:
  store v32, v0 + 12 align 4
  v37 = mul v32, v9
  jump b8(v37)
b8(v38: i32):
  v41 = load.i32 v40 + 0 align 4
  v42 = add v38, v41
  v43 = and v42, v8
  v44 = add v10, v6
  jump b1(v44, v43, v32)
",
];

pub fn generate(seed: u64) -> Program {
    let given: [[u32; WORDS]; 12] = std::array::from_fn(|k| [k as u32 % 5, k as u32 * 7, 9 - k as u32 / 2, 0, 0, 0]);
    let mut p = kernel_of(&KEPT_FOR_THE_NEXT_TURN.replace("BEHIND", READ_BEHIND[seed as usize % 2]), &given);
    p.cells = (0..64u32).flat_map(|k| (k * k % 23).to_le_bytes()).collect();
    p
}
