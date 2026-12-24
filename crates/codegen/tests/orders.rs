#![cfg(any(all(target_arch = "x86_64", target_os = "freebsd"), all(any(target_arch = "x86_64", target_arch = "riscv64"), target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{agree, valid};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use std::fmt::Write;

const KINDS: [(&str, i64); 4] = [("i8", 1), ("i16", 2), ("i32", 4), ("i64", 8)];

struct Text {
    text: String,
    next: usize,
}
impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, "  v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
}

struct Key {
    a: usize,
    b: usize,
    ty: &'static str,
    signed: bool,
}

fn compare(r: &mut Rng, t: &mut Text, k: &Key, cc: &str) -> usize {
    let cc = if k.signed { cc.replace('u', "s") } else { cc.into() };
    if r.below(2) == 0 {
        return t.put(format!("cmp.{cc} v{}, v{}", k.a, k.b));
    }
    let turned = match cc.as_str() {
        "ult" => "ugt",
        "ugt" => "ult",
        "ule" => "uge",
        "uge" => "ule",
        "slt" => "sgt",
        "sgt" => "slt",
        "sle" => "sge",
        "sge" => "sle",
        x => x,
    };
    t.put(format!("cmp.{turned} v{}, v{}", k.b, k.a))
}

fn turned(r: &mut Rng, t: &mut Text, v: usize) -> usize {
    if r.below(2) == 0 {
        return t.put(format!("not v{v}"));
    }
    let one = t.put("iconst.b1 1".into());
    t.put(format!("xor v{v}, v{one}"))
}

fn order(r: &mut Rng, t: &mut Text, keys: &[Key]) -> usize {
    let k = &keys[0];
    let Some(_) = keys.get(1) else {
        let cc = ["ult", "ult", "ule", "ugt", "uge", "eq", "ne"][r.below(7)];
        return compare(r, t, k, cc);
    };
    let rest = order(r, t, &keys[1..]);
    let less = r.below(2) == 0;
    let v = match r.below(6) {
        0 | 1 => {
            let first = compare(r, t, k, if less { "ult" } else { "ugt" });
            let same = compare(r, t, k, "eq");
            let both = t.put(format!("and v{same}, v{rest}"));
            t.put(format!("or v{first}, v{both}"))
        }
        2 => {
            let first = compare(r, t, k, if less { "ule" } else { "uge" });
            let other = compare(r, t, k, "ne");
            let either = t.put(format!("or v{rest}, v{other}"));
            t.put(format!("and v{either}, v{first}"))
        }
        3 => {
            let same = compare(r, t, k, "eq");
            let first = compare(r, t, k, if less { "ult" } else { "uge" });
            t.put(format!("select v{same}, v{rest}, v{first}"))
        }
        4 => {
            let (one, two) = (["ult", "ule", "ne", "ugt"][r.below(4)], ["eq", "uge", "ult"][r.below(3)]);
            let first = compare(r, t, k, one);
            let second = compare(r, t, k, two);
            let both = t.put(format!("and v{second}, v{rest}"));
            t.put(format!("{} v{first}, v{both}", ["or", "and", "xor"][r.below(3)]))
        }
        _ => {
            let first = compare(r, t, k, if less { "ult" } else { "ugt" });
            let other = compare(r, t, k, "ne");
            let wrong = turned(r, t, rest);
            let either = t.put(format!("or v{wrong}, v{other}"));
            let neither = t.put(format!("not v{either}"));
            t.put(format!("or v{neither}, v{first}"))
        }
    };
    if r.below(4) == 0 { turned(r, t, v) } else { v }
}

fn compared(r: &mut Rng) -> String {
    let mut t = Text { text: "func @main(v0: ptr) -> i64 export {\nb0:\n".into(), next: 1 };
    let mut sum = t.put("iconst.i64 0".into());
    let mut block = 0;
    for n in 0..8 {
        let mut keys = vec![];
        for level in 0..2 + r.below(2) {
            let (ty, size) = KINDS[[0, 1, 2, 2, 3, 3][r.below(6)]];
            let at = 64 * n + 16 * level as i64;
            let a = t.put(format!("load.{ty} v0 + {at} align {size}"));
            let b = if r.below(5) == 0 { t.put(format!("iconst.{ty} {}", [0, 1, -1, 5][r.below(4)])) } else { t.put(format!("load.{ty} v0 + {} align {size}", at + 8)) };
            keys.push(Key { a, b, ty, signed: r.below(3) == 0 });
        }
        let v = order(r, &mut t, &keys);
        let used = r.below(6);
        if used < 5 && r.below(4) == 0 {
            let k = &keys[r.below(keys.len())];
            let x = if k.ty == "i64" { k.a } else { t.put(format!("zext.i64 v{}", k.a)) };
            sum = t.put(format!("xor v{sum}, v{x}"));
        }
        sum = match used {
            0 => {
                let x = t.put(format!("zext.i64 v{v}"));
                t.put(format!("add v{sum}, v{x}"))
            }
            1 => {
                let x = t.put(format!("zext.i64 v{v}"));
                t.put(format!("sub v{sum}, v{x}"))
            }
            2 => {
                let k = t.put(format!("iconst.i64 {}", 77 + n));
                let other = t.put(format!("xor v{sum}, v{k}"));
                t.put(format!("select v{v}, v{sum}, v{other}"))
            }
            3 => {
                let x = t.put(format!("sext.i64 v{v}"));
                t.put(format!("xor v{sum}, v{x}"))
            }
            4 => {
                writeln!(t.text, "  store v{v}, v0 + {} align 1", 600 + n).unwrap();
                let x = t.put(format!("load.i8 v0 + {} align 1", 600 + n));
                let x = t.put(format!("zext.i64 v{x}"));
                t.put(format!("add v{sum}, v{x}"))
            }
            _ => {
                let param = t.next;
                t.next += 1;
                writeln!(t.text, "  br v{v}, b{}, b{}(v{sum})\nb{}:", block + 1, block + 2, block + 1).unwrap();
                let k = t.put(format!("iconst.i64 {}", 1000 + n));
                let more = t.put(format!("add v{sum}, v{k}"));
                writeln!(t.text, "  jump b{}(v{more})\nb{}(v{param}: i64):", block + 2, block + 2).unwrap();
                block += 2;
                param
            }
        };
        let three = t.put("iconst.i64 3".into());
        sum = t.put(format!("mul v{sum}, v{three}"));
    }
    t.text + &format!("  ret v{sum}\n}}\n")
}

#[test]
fn keys_compared_one_after_the_other_are_in_order() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(400);
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let text = compared(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        if seed % 40 == 0 {
            valid(&m);
        }
        for _ in 0..3 {
            let mut mem = vec![0u8; 1024];
            for cell in mem[..640].chunks_mut(8) {
                cell.copy_from_slice(&[0u64, 1, 1, 5, u64::MAX, 1 << 63, 128, 1 << 32, 1 << 31][r.below(9)].to_le_bytes());
            }
            for k in 0..40 {
                if r.below(3) != 0 {
                    mem.copy_within(16 * k..16 * k + 8, 16 * k + 8);
                }
            }
            agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        }
    }
}
