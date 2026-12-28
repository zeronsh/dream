pub const PARTS: [(u32, u32); 9] = [(5, 0), (0, 0), (u32::MAX, 0), (0, 5), (40, 8), (u32::MAX - 2, 3), (u32::MAX, 1), (u32::MAX - 2, 7), (u32::MAX - 1, 9)];

const HEAD: &str = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 192 align 4
  v2 = load.i32 v0 + 196 align 4
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = iconst.i32 31
  v6 = iconst.i32 48
  v7 = add v1, v2
";
const TAIL: &str = "b9(v90: i32, v91: i32):
  store v90, v0 + 200 align 4
  store v91, v0 + 204 align 4
  v92 = iconst.i64 0
  ret v92
}
";

fn turn(first: u32, place: &str, sum: &str, is_checked: bool, then: &str) -> String {
    let v = |k: u32| format!("v{}", first + k);
    let read = format!("  {} = zext.i64 {place}\n  {} = addr v0 + {} * 4 + 0\n  {} = load.i32 {} + 0 align 4\n", v(4), v(5), v(4), v(6), v(5));
    let asked = if is_checked { format!("  check.assert {}\n{read}  jump b5({})\n", v(3), v(6)) } else { format!("  br {}, b4, b5({place})\nb4:\n{read}  jump b5({})\n", v(3), v(6)) };
    format!("  {} = mul {sum}, v5\n  {} = add {}, {place}\n  {} = cmp.ult {place}, v6\n{asked}b5({}: i32):\n  {} = xor {}, {}\n{then}", v(0), v(1), v(0), v(3), v(7), v(8), v(1), v(7))
}

pub fn programs() -> Vec<(String, String)> {
    let mut all = vec![];
    for is_checked in [false, true] {
        let checked = if is_checked { ", asked for" } else { "" };
        for cc in ["ult v10, v2", "ne v10, v2"] {
            let body = turn(20, "v12", "v11", is_checked, "  v30 = add v10, v4\n  jump b1(v30, v28)\n");
            all.push((format!("{cc} above{checked}"), format!("{HEAD}  jump b1(v3, v3)\nb1(v10: i32, v11: i32):\n  v13 = cmp.{cc}\n  br v13, b2, b9(v11, v3)\nb2:\n  v12 = add v1, v10\n{body}{TAIL}")));
        }
        for cc in ["ult v30, v2", "ne v30, v2"] {
            let body = turn(20, "v12", "v11", is_checked, &format!("  v30 = add v10, v4\n  v31 = cmp.{cc}\n  br v31, b1(v30, v28), b9(v28, v3)\n"));
            all.push((format!("{cc} below{checked}"), format!("{HEAD}  v8 = cmp.ne v2, v3\n  br v8, b2, b9(v3, v3)\nb2:\n  jump b1(v3, v3)\nb1(v10: i32, v11: i32):\n  v12 = add v10, v1\n{body}{TAIL}")));
        }
        for cc in ["ult v10, v7", "ne v10, v7"] {
            let body = turn(20, "v10", "v11", is_checked, "  v30 = add v10, v4\n  jump b1(v30, v28)\n");
            all.push((format!("{cc} of places{checked}"), format!("{HEAD}  jump b1(v1, v3)\nb1(v10: i32, v11: i32):\n  v13 = cmp.{cc}\n  br v13, b2, b9(v11, v10)\nb2:\n{body}{TAIL}")));
        }
    }
    all
}

pub fn memory((from, count): (u32, u32)) -> Vec<u8> {
    let mut mem: Vec<u8> = (0..256u32).map(|k| (k * 37 + 11) as u8).collect();
    mem[192..196].copy_from_slice(&from.to_le_bytes());
    mem[196..200].copy_from_slice(&count.to_le_bytes());
    mem
}
