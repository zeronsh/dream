#![cfg(all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos")))]

mod common;
use common::{compile_all, compile_mixed, run_code};
use dream_fast::jit::{Edge, Jit};
use dream_interp::diff::check_native;
use dream_interp::fuzz::Case;
use dream_ir::foreign::{Agreement, Shape, Way, agree};
use dream_ir::parse::parse_module;
use dream_ir::*;
use dream_obj::Code;
use std::arch::aarch64::*;

const OF_THIS_SYSTEM: Conv = if cfg!(target_os = "macos") { Conv::Apple } else { Conv::Aapcs };

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Mixed {
    a: i64,
    b: f64,
}
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Large {
    a: i64,
    b: f64,
    c: i32,
}
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Three {
    x: f32,
    y: f32,
    z: f32,
}

fn record(size: u32, align: u32, scalars: &[(u32, Type)]) -> Shape {
    Shape { size, align, align_of_parts: align, is_record: true, has_gaps: false, stays_whole: false, narrow: None, scalars: scalars.to_vec(), fields: scalars.len() }
}
fn mixed() -> Shape {
    record(16, 8, &[(0, Type::I64), (8, Type::F64)])
}
fn large() -> Shape {
    Shape { has_gaps: true, ..record(24, 8, &[(0, Type::I64), (8, Type::F64), (16, Type::I32)]) }
}
fn three() -> Shape {
    record(12, 4, &[(0, Type::F32), (4, Type::F32), (8, Type::F32)])
}
fn wide() -> Shape {
    record(16, 16, &[(0, Type::I64), (8, Type::I64)])
}

fn module_of(text: &str) -> Module {
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap();
    m
}
fn mixtures(m: &Module) -> Vec<Vec<Option<Code>>> {
    let mut all: Vec<_> = common::runnable().into_iter().flat_map(|cpu| [0, 9].map(|held| compile_all(m, cpu, held))).collect();
    let cpu = *common::runnable().last().unwrap();
    all.extend((0..3).map(|k| compile_mixed(m, cpu, 0, &|f| k == 2 || f.0 % 2 == k)));
    all
}
fn sigs(all: &[&Agreement]) -> String {
    let mut m = Module::default();
    m.sigs.raw.extend(all.iter().map(|a| a.sig.clone()));
    m.to_string()
}

extern "C" fn many(a: i32, b: f64, m: Mixed, c: i64, t: Three, d: i64, w: u128, e: i64, n: Mixed, s: i16, u: Three, v: Three, l: Large, h: i8) -> i64 {
    let floats = b + m.b * 2.0 + n.b * 3.0 + l.b * 5.0 + (t.x + t.y * 2.0 + t.z * 3.0 + u.x * 4.0 + u.y * 5.0 + u.z * 6.0 + v.x * 7.0 + v.y * 8.0 + v.z * 9.0) as f64;
    a as i64 + m.a * 3 + c * 5 + d * 7 + (w >> 64) as i64 * 11 + w as i64 * 13 + e * 17 + n.a * 19 + s as i64 * 23 + l.a * 29 + l.c as i64 * 31 + h as i64 * 37 + floats as i64
}

struct Text {
    lines: String,
    next: usize,
}
impl Text {
    fn put(&mut self, op: String) -> String {
        self.next += 1;
        self.lines += &format!("  v{} = {op}\n", self.next - 1);
        format!("v{}", self.next - 1)
    }
}

#[test]
fn records_of_all_shapes_arrive_in_a_c_function() {
    let s = Shape::scalar;
    let args = [s(Type::I32), s(Type::F64), mixed(), s(Type::I64), three(), s(Type::I64), wide(), s(Type::I64), mixed(), s(Type::I16), three(), three(), large(), s(Type::I8)];
    let a = agree(OF_THIS_SYSTEM, &args, None, Some(&s(Type::I64))).unwrap();
    assert_eq!(a.args[12], Way::Address);
    let mut t = Text { lines: String::new(), next: 2 };
    let mut given = vec![];
    for (k, (way, shape)) in a.args.iter().zip(&args).enumerate() {
        let at = 32 * k;
        match way {
            Way::Address => given.push(t.put(format!("addr v1 + {at}"))),
            Way::Pieces(p) => {
                for p in p {
                    let small = shape.narrow.filter(|_| p.ty == Type::I32);
                    let x = t.put(format!("load.{} v1 + {} align 1", small.unwrap_or(p.ty), at + p.at as usize));
                    given.push(if small.is_some() { t.put(format!("sext.i32 {x}")) } else { x });
                }
            }
        }
    }
    let r = t.put(format!("call v0:sig0({})", given.join(", ")));
    let m = module_of(&format!("{}func @entry(v0: ptr, v1: ptr) {OF_THIS_SYSTEM} -> i64 {{\nb0:\n{}  ret {r}\n}}\n", sigs(&[&a]), t.lines));
    let (one, two) = (Mixed { a: 100, b: 2.5 }, Mixed { a: 200, b: 3.5 });
    let [x, y, z] = [1.0, 2.0, 3.0].map(|k| Three { x: k, y: k + 0.5, z: k * 4.0 });
    let l = Large { a: 300, b: 4.5, c: -3 };
    let w = 7u128 << 64 | 9;
    let mut mem = [0xeeu8; 32 * 14];
    let mut put = |k: usize, bytes: &[u8]| mem[32 * k..][..bytes.len()].copy_from_slice(bytes);
    let bits = |b: f64| b.to_le_bytes();
    let record = |parts: [[u8; 8]; 2]| parts.concat();
    put(0, &(-5i32).to_le_bytes());
    put(1, &bits(1.5));
    put(2, &record([one.a.to_le_bytes(), bits(one.b)]));
    put(3, &6i64.to_le_bytes());
    put(5, &7i64.to_le_bytes());
    put(6, &w.to_le_bytes());
    put(7, &8i64.to_le_bytes());
    put(8, &record([two.a.to_le_bytes(), bits(two.b)]));
    put(9, &(-77i16).to_le_bytes());
    for (k, t) in [(4, x), (10, y), (11, z)] {
        put(k, &[t.x, t.y, t.z].map(f32::to_le_bytes).concat());
    }
    put(12, &[record([l.a.to_le_bytes(), bits(l.b)]), l.c.to_le_bytes().to_vec()].concat());
    put(13, &(-9i8).to_le_bytes());
    let expected = many(-5, 1.5, one, 6, x, 7, w, 8, two, -77, y, z, l, -9);
    for code in mixtures(&m) {
        let jit = Jit::link(&m, &code);
        let entry: extern "C" fn(usize, *const u8) -> i64 = unsafe { std::mem::transmute(jit.address(m.find("entry").unwrap())) };
        assert_eq!(entry(many as *const () as usize, mem.as_ptr()), expected);
    }
}

extern "C" fn swapped(m: Mixed) -> Mixed {
    Mixed { a: m.b as i64, b: m.a as f64 }
}
extern "C" fn enlarged(a: i64, b: f64) -> Large {
    Large { a: a + 1, b: b + 1.0, c: 77 }
}
extern "C" fn turned(t: Three) -> Three {
    Three { x: t.z, y: t.x, z: t.y }
}

#[test]
fn records_come_back_from_a_c_function() {
    let s = Shape::scalar;
    let small = agree(OF_THIS_SYSTEM, &[mixed()], None, Some(&mixed())).unwrap();
    let big = agree(OF_THIS_SYSTEM, &[s(Type::I64), s(Type::F64)], None, Some(&large())).unwrap();
    let floats = agree(OF_THIS_SYSTEM, &[three()], None, Some(&three())).unwrap();
    assert_eq!((&small.sig.rets[..], &floats.sig.rets[..]), (&[Type::I64; 2][..], &[Type::F32; 3][..]));
    assert_eq!(big.result, Way::Address);
    let m = module_of(&format!(
        "{}
func @entry(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr) {OF_THIS_SYSTEM} {{
b0:
  v5 = load.i64 v3
  v6 = load.i64 v3 + 8
  v7, v8 = call v0:sig0(v5, v6)
  store v7, v3
  store v8, v3 + 8
  v9 = load.f64 v3 + 8
  call v1:sig1(v4, v5, v9)
  v10 = load.f32 v3 + 16
  v11 = load.f32 v3 + 20
  v12 = load.f32 v3 + 24
  v13, v14, v15 = call v2:sig2(v10, v11, v12)
  store v13, v3 + 16
  store v14, v3 + 20
  store v15, v3 + 24
  ret
}}",
        sigs(&[&small, &big, &floats])
    ));
    for code in mixtures(&m) {
        let jit = Jit::link(&m, &code);
        let entry: extern "C" fn(usize, usize, usize, &mut (Mixed, Three), &mut Large) = unsafe { std::mem::transmute(jit.address(m.find("entry").unwrap())) };
        let mut at = (Mixed { a: 5, b: 9.0 }, Three { x: 1.0, y: 2.0, z: 3.0 });
        let mut l = Large { a: 0, b: 0.0, c: 0 };
        entry(swapped as *const () as usize, enlarged as *const () as usize, turned as *const () as usize, &mut at, &mut l);
        assert_eq!(at, (Mixed { a: 9, b: 5.0 }, Three { x: 3.0, y: 1.0, z: 2.0 }));
        assert_eq!(l, Large { a: 6, b: 6.0, c: 77 });
    }
}

#[test]
fn a_function_called_by_c_keeps_what_c_has_in_registers() {
    let m = module_of(&format!(
        "func @inner(v0: i64) -> i64 noinline {{
b0:
  v1 = threadptr
  v2 = load.i64 v1 + 128
  v3 = blackbox v0
  v4 = iconst.i64 3
  v5 = mul v3, v4
  v6 = sub v2, v2
  v7 = add v5, v6
  ret v7
}}
func @called(v0: i64, v1: f64) {OF_THIS_SYSTEM} -> f64 {{
b0:
  v2 = call @inner(v0)
  v3 = sitofp.f64 v2
  v4 = fmul v3, v1
  ret v4
}}
"
    ));
    for code in mixtures(&m) {
        let jit = Jit::link(&m, &code);
        let called: extern "C" fn(i64, f64) -> f64 = unsafe { std::mem::transmute(jit.address(m.find("called").unwrap())) };
        let called = std::hint::black_box(called);
        let sum: f64 = (0..10).map(|k| called(k, k as f64 + 0.5) * (k + 1) as f64).sum();
        let expected: f64 = (0..10).map(|k| (3 * k) as f64 * (k as f64 + 0.5) * (k + 1) as f64).sum();
        assert_eq!(sum, expected);
    }
}

extern "C" fn of_vectors(a: int32x4_t, b: float32x2_t, c: float64x2_t) -> int32x4_t {
    unsafe { vaddq_s32(vaddq_s32(a, vcombine_s32(vcvt_s32_f32(b), vdup_n_s32(1))), vreinterpretq_s32_s64(vcvtq_s64_f64(c))) }
}

#[test]
fn vectors_travel_in_registers_and_come_back() {
    let s = Shape::scalar;
    let (i, f, d) = (Type::I32.vec(4), Type::F32.vec(2), Type::F64.vec(2));
    let a = agree(OF_THIS_SYSTEM, &[s(i), s(f), s(d)], None, Some(&s(i))).unwrap();
    let m = module_of(&format!("{}func @entry(v0: ptr, v1: ptr) {OF_THIS_SYSTEM} {{\nb0:\n  v2 = load.i32x4 v1 align 4\n  v3 = load.f32x2 v1 + 16 align 4\n  v4 = load.f64x2 v1 + 24 align 4\n  v5 = call v0:sig0(v2, v3, v4)\n  v6 = add v5, v2\n  store v6, v1 align 4\n  ret\n}}\n", sigs(&[&a])));
    for code in mixtures(&m) {
        let jit = Jit::link(&m, &code);
        let entry: extern "C" fn(usize, *mut u32) = unsafe { std::mem::transmute(jit.address(m.find("entry").unwrap())) };
        let [x, y] = [5.0f64, 6.0].map(f64::to_bits);
        let mut at = [1, 2, 3, 4, 7f32.to_bits(), 8f32.to_bits(), x as u32, (x >> 32) as u32, y as u32, (y >> 32) as u32];
        entry(of_vectors as *const () as usize, at.as_mut_ptr());
        assert_eq!(at[..4], [14, 12, 13, 9]);
    }
}

fn agrees_in_all_mixtures(text: &str) {
    let m = module_of(text);
    let entry = m.find("main").unwrap();
    let all = mixtures(&m);
    for seed in 1..=4u64 {
        let mem = (0..1024u64).map(|k| (k.wrapping_mul(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) >> 40) as u8).collect();
        let c = Case { module: m.clone(), entry, mem };
        for code in &all {
            check_native(&c, &|m, f, mem| run_code(m, code, f, mem, Edge::End)).unwrap_or_else(|e| panic!("{m}\n{e}"));
        }
    }
}

#[test]
fn what_lies_packed_on_the_stack_is_read_as_it_was_written() {
    let types = ["i8", "i16", "i8", "i32", "f32", "i8", "f64", "b1", "i64", "i16", "f32x2", "i8", "i32x4", "i8", "i32"];
    let bytes = |t: &str| [("i8", 1), ("b1", 1), ("i16", 2), ("i32", 4), ("f32", 4), ("i32x4", 16)].iter().find(|x| x.0 == t).map_or(8, |x| x.1);
    let all = if cfg!(target_os = "macos") { &["apple"][..] } else { &["apple", "aapcs"] };
    for &conv in all {
        let align = |t: &str| if conv == "apple" { bytes(t) } else { bytes(t).max(8) };
        let onstack: Vec<String> = types.iter().enumerate().map(|(k, t)| format!("v30{k}: {t} onstack align {}", align(t))).collect();
        let names = |shift: usize| (0..types.len()).map(|k| if types[k] == "i8" { [0, 2, 5, 11, 13][([0, 2, 5, 11, 13].iter().position(|x| *x == k).unwrap() + shift) % 5] } else { k }).map(|k| format!("v30{k}")).collect::<Vec<_>>().join(", ");
        let stores: String = types.iter().enumerate().map(|(k, _)| format!("  store v30{k}, v400 + {} align 1\n", 16 * k)).collect();
        let loads: String = types.iter().enumerate().map(|(k, t)| if *t == "b1" { format!("  v50{k} = load.i8 v0 + {}\n  v30{k} = trunc.b1 v50{k}\n", 16 * k) } else { format!("  v30{k} = load.{t} v0 + {} align 1\n", 16 * k) }).collect();
        agrees_in_all_mixtures(&format!(
            "func @last(v400: ptr, {params}) {conv} -> i64 noinline {{
b0:
{stores}  v401 = sext.i64 v302
  ret v401
}}
func @between(v400: ptr, {params}) {conv} -> i64 noinline {{
b0:
  v402 = addr v400 + 256
  tailcall @last(v402, {turned})
}}
func @main(v0: ptr) -> i64 {{
b0:
{loads}  v1 = addr v0 + 256
  v2 = call @last(v1, {same})
  v3 = addr v0 + 512
  v4 = call @between(v1, {same})
  v5 = add v2, v4
  ret v5
}}
",
            params = onstack.join(", "),
            turned = names(1),
            same = names(0),
        ));
    }
}
