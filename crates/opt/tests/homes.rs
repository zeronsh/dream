use dream_opt::{Opts, optimize_with, pass_named};

fn places(slots: [&str; 2], body: &str) -> Vec<(u32, u8)> {
    let text = format!("func @other(v0: ptr) -> i64 noinline {{\nb0:\n  v1 = load.i64 v0 + 0 align 8\n  ret v1\n}}\n\nfunc @keep(v0: ptr, v1: ptr) noinline {{\nb0:\n  astore v0, v1 release\n  ret\n}}\n\nfunc @f(v0: i64, v1: ptr) -> i64 export {{\n  slot s0 {}\n  slot s1 {}\n{body}}}\n", slots[0], slots[1]);
    let mut m = dream_ir::parse::parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("{e}\n{text}"));
    let opts = Opts { verify: true, cpu: dream_cpu::CpuName::WASM.get(), ..Opts::default() };
    optimize_with(&mut m, &opts, &[pass_named("share-homes").unwrap()]);
    dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("{e}\n{m}"));
    m.bodies.iter().flatten().last().unwrap().slots.iter().map(|s| (s.size, s.align_log2)).collect()
}

fn places_after(body: &str) -> usize {
    places(["16 align 8"; 2], body).len()
}

const BEGIN: &str = "b0:
  v4 = slotaddr s0+0
  v5 = slotaddr s1+0
  v6 = iconst.i64 7
";

#[test]
fn what_is_needed_one_after_the_other_shares_a_place() {
    assert_eq!(places_after(&format!("{BEGIN}  store v0, v4 + 0 align 8
  v7 = load.i64 v4 + 0 align 8
  store v7, v5 + 0 align 8
  v8 = load.i64 v5 + 0 align 8
  ret v8
")), 1);
}

#[test]
fn a_shared_place_is_large_enough_for_all_it_holds() {
    let body = format!("{BEGIN}  store v0, v4 + 0 align 8
  v7 = load.i64 v4 + 0 align 8
  store v7, v5 + 0 align 8
  v8 = load.i64 v5 + 0 align 8
  ret v8
");
    assert_eq!(places(["16 align 16", "64 align 8"], &body), [(64, 4)]);
    assert_eq!(places(["64 align 8", "16 align 16"], &body), [(64, 4)]);
    assert_eq!(places(["64 align 16", "16 align 8"], &body), [(64, 4)]);
}

#[test]
fn a_load_that_reads_beyond_its_place_stays_one() {
    assert_eq!(places_after(&format!("{BEGIN}  store v0, v4 + 0 align 8
  store v0, v4 + 8 align 8
  v7 = load.i64 v4 + 12 align 1 ahead plain
  v8 = iconst.i64 4294967295
  v9 = and v7, v8
  store v9, v5 + 0 align 8
  v10 = load.i64 v5 + 0 align 8
  ret v10
")), 1);
}

#[test]
fn what_is_needed_at_the_same_time_does_not() {
    assert_eq!(places_after(&format!("{BEGIN}  store v0, v4 + 0 align 8
  store v6, v5 + 0 align 8
  v7 = load.i64 v5 + 0 align 8
  v8 = load.i64 v4 + 0 align 8
  v9 = add v7, v8
  ret v9
")), 2);
}

#[test]
fn what_a_later_turn_reads_keeps_its_place() {
    assert_eq!(places_after(&format!("{BEGIN}  store v0, v4 + 0 align 8
  jump b1
b1:
  v7 = load.i64 v4 + 0 align 8
  store v6, v5 + 0 align 8
  v8 = load.i64 v5 + 0 align 8
  v9 = cmp.eq v7, v8
  br v9, b1, b2
b2:
  ret v7
")), 2);
}

#[test]
fn what_is_written_in_part_keeps_the_rest() {
    assert_eq!(places_after(&format!("{BEGIN}  store v0, v4 + 0 align 8
  store v0, v4 + 8 align 8
  store v6, v5 + 0 align 8
  v7 = load.i64 v5 + 0 align 8
  store v7, v4 + 0 align 8
  v8 = load.i64 v4 + 8 align 8
  ret v8
")), 2);
}

#[test]
fn what_others_know_keeps_its_place() {
    assert_eq!(places_after(&format!("{BEGIN}  store v0, v4 + 0 align 8
  call @keep(v1, v4)
  store v6, v5 + 0 align 8
  v7 = load.i64 v5 + 0 align 8
  v8 = aload.ptr v1 acquire
  v9 = call @other(v8)
  ret v9
")), 2);
    assert_eq!(places_after(&format!("{BEGIN}  store v0, v4 + 0 align 8
  jump b1(v4)
b1(v10: ptr):
  store v6, v5 + 0 align 8
  v7 = load.i64 v5 + 0 align 8
  v8 = load.i64 v10 + 0 align 8
  v9 = add v7, v8
  ret v9
")), 2);
    assert_eq!(places_after(&format!("{BEGIN}  store v0, v4 + 0 align 8
  store v6, v5 + 0 align 8
  v7 = load.i64 v5 + 0 align 8
  v9 = cmp.eq v7, v0
  v10 = select v9, v4, v1
  v8 = load.i64 v10 + 0 align 8
  ret v8
")), 2);
}
