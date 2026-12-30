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
fn the_multiple_a_function_begins_at_is_kept_in_words() {
    let m = parse::parse_module("func @f(v0: i64) -> i64 noinline cold align 64 {\nb0:\n ret v0\n}\nfunc @g() align 4096 {\nb0:\n ret\n}\nfunc @h() {\nb0:\n ret\n}\n").unwrap();
    let again = parse::parse_module(&m.to_string()).unwrap();
    for m in [&m, &again] {
        assert_eq!(["f", "g", "h"].map(|f| m.decls[m.find(f).unwrap()].attrs.align_log2), [6, 12, 0]);
        assert!(m.decls[m.find("f").unwrap()].attrs.cold);
    }
    assert_eq!(m.to_string(), again.to_string());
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

#[test]
fn masked_accesses_round_trip_and_are_checked() {
    let text = |ty: &str, sig: &str, load: &str, store: &str| format!("func @f(v0: ptr, v1: {sig}) -> i64 {{\n  alias a0 domain 1\nb0:\n  v2 = splat.{ty} v1\n  v3 = cmp.slt v2, v2\n  v4 = {load}\n  {store}\n  v5 = iconst.i64 0\n  ret v5\n}}\n");
    let good = text("i32x16", "i32", "maskload.i32x16 v3, v0 + 8 align 4 deref alias a0", "maskstore v4, v3, v0 + -64 align 4");
    let m = parse::parse_module(&good).unwrap();
    verify::module(&m).unwrap();
    let s = m.to_string();
    assert_eq!(s, parse::parse_module(&s).unwrap().to_string());
    assert!(s.contains("maskload.i32x16 v3, v0 + 8 align 4 deref alias a0") && s.contains("maskstore v4, v3, v0 + -64 align 4"), "{s}");
    let f = m.bodies.raw[0].as_ref().unwrap();
    let ops: Vec<Inst> = f.insts.raw.iter().map(|n| n.op).collect();
    let load = ops.iter().find(|o| matches!(o, Inst::MaskLoad(..))).unwrap();
    let store = ops.iter().find(|o| matches!(o, Inst::MaskStore(..))).unwrap();
    assert!(load.reads_mem() && !load.writes_mem() && !load.has_effect() && !load.is_pure());
    assert!(store.writes_mem() && !store.reads_mem() && store.has_effect());
    for (load, store) in [
        ("maskload.f32x16 v3, v0 + 0 align 4", "maskstore v4, v3, v0 + 0 align 4 volatile"),
        ("maskload.i64x8 v3, v0 + 0 align 4", "maskstore v2, v3, v0 + 0 align 4"),
        ("maskload.i32x8 v3, v0 + 0 align 4", "maskstore v2, v3, v0 + 0 align 4"),
        ("maskload.i32x16 v3, v3 + 0 align 4", "maskstore v2, v3, v0 + 0 align 4"),
    ] {
        let m = parse::parse_module(&text("i32x16", "i32", load, store)).unwrap();
        assert!(verify::module(&m).is_err(), "{load} {store}");
    }
}

#[test]
fn wide_vectors_stay_inside_functions() {
    let ok = "func @f(v0: ptr) {\nb0:\n  v1 = load.i8x64 v0 + 0 align 1\n  store v1, v0 + 64 align 1\n  jump b1(v1)\nb1(v2: i8x64):\n  ret\n}\n";
    verify::module(&parse::parse_module(ok).unwrap()).unwrap();
    for bad in [
        "func @f(v0: i8x64) {\nb0:\n  ret\n}\n",
        "func @f(v0: ptr) -> f64x8 {\nb0:\n  v1 = load.f64x8 v0 + 0 align 1\n  ret v1\n}\n",
        "func @f(v0: ptr) {\nb0:\n  v1 = load.i16x64 v0 + 0 align 1\n  ret\n}\n",
    ] {
        assert!(verify::module(&parse::parse_module(bad).unwrap()).is_err(), "{bad}");
    }
}

pub const NARROW: &str = r#"
narrow
sig 0 (ptr32, i32) -> i32
global $word align 4 x00000000 reloc 0 @first+0

func @first(v0: ptr32 readonly nonnull deref 8 align 4, v1: i32) -> i32 {
b0:
  v2 = zext.i64 v1
  v3 = addr v0 + v2 * 4 + 4
  v4 = load.ptr32 v3 + 0 align 4
  v5 = ptrtoint.i64 v4
  v6 = trunc.i32 v5
  ret v6
}

declare @extern.now(ptr32) wasm -> f64
"#;

#[test]
fn pointers_of_four_bytes_go_through_the_text_form() {
    let m = parse::parse_module(NARROW).unwrap();
    verify::module(&m).unwrap();
    assert!(m.narrow && m.pointer() == Type::PTR32 && m.bodies[FuncId(0)].as_ref().unwrap().pointer().bytes() == 4);
    let again = parse::parse_module(&m.to_string()).unwrap();
    verify::module(&again).unwrap();
    assert_eq!(m.to_string(), again.to_string());
    assert_eq!(m.bodies.raw, again.bodies.raw);
}

#[test]
fn a_module_has_pointers_of_one_size() {
    let wide = NARROW.replacen("narrow", "", 1);
    assert!(verify::module(&parse::parse_module(&wide).unwrap()).is_err());
    let mixed = NARROW.replacen("load.ptr32", "load.ptr", 1);
    assert!(verify::module(&parse::parse_module(&mixed).unwrap()).is_err());
}

#[test]
fn a_scalar_type_has_the_size_and_name_it_says() {
    let sizes = [1, 1, 2, 4, 8, 4, 8, 8, 4];
    for (n, bytes) in sizes.into_iter().enumerate() {
        let t = Type(n as u8);
        assert_eq!((t.bytes(), t.to_string().as_str()), (bytes, Type::NAMES[n]));
        assert_eq!(t.is_gpr(), !t.is_float());
        assert_eq!(t.vec(4).bytes(), 4 * bytes);
        assert_eq!(t.is_ptr(), n >= 7);
    }
}

#[test]
fn the_second_half_of_an_access_at_the_last_offset_stays_in_place() {
    let text = "func @f(v0: ptr) -> i32x8 {\nb0:\n  v1 = load.i32x8 v0 + 2147483640 align 4\n  store v1, v0 + 2147483640 align 4\n  ret v1\n}\n";
    let m = parse::parse_module(text).unwrap();
    let mut m = m;
    m.bodies[FuncId(0)] = Some(m.bodies[FuncId(0)].as_ref().unwrap().halved_to(16, true, &|_, _| true));
    let text = m.to_string();
    assert_eq!(text.matches("+ 2147483640").count(), 2, "{text}");
    assert_eq!(text.matches("+ 16").count(), 2, "{text}");
}

#[test]
fn a_function_that_only_passes_wide_results_on_returns_them_in_halves() {
    let text = "func @f(v0: ptr) -> i32x16, i32x8 {\nb0:\n  v1 = load.i32x16 v0 + 0 align 4\n  v2 = load.i32x8 v0 + 0 align 4\n  ret v1, v2\n}\n\nfunc @g(v0: ptr) -> i32x16, i32x8 {\nb0:\n  tailcall @f(v0)\n}\n";
    let m = parse::parse_module(text).unwrap().halved_to(16);
    for (id, f) in m.bodies.iter_enumerated() {
        let f = f.as_ref().unwrap();
        verify::function(&m, f).unwrap();
        assert_eq!(f.sig.rets, vec![Type::I32.vec(4); 6]);
        assert_eq!(f.sig.rets, m.decls[id].sig.rets);
    }
}

const HANDLER: &str = r#"
func @tick(v0: i64) {
b0:
  v1 = privileged.in8 0, v0, v0
  v2 = privileged.stihlt 0, v1, v1
  v3 = privileged.mrs 16912, v2, v2
  ret
}

func @entry(v0: i64) interrupt {
b0:
  call @tick(v0)
  ret
}
"#;

#[test]
fn the_entry_of_an_interrupt_only_calls() {
    let m = parse::parse_module(HANDLER).unwrap();
    verify::module(&m).unwrap();
    assert_eq!(m.to_string(), parse::parse_module(&m.to_string()).unwrap().to_string());
    let entry = m.bodies[m.find("entry").unwrap()].as_ref().unwrap();
    assert_eq!(entry.answers_interrupt(), m.find("tick").map(|target| InterruptAnswer { target, code: false, line: None }));
    for (from, to) in [("  call @tick(v0)\n  ret", "  ret"), ("  call @tick(v0)\n  ret", "  call @tick(v0)\n  call @tick(v0)\n  ret"), ("(v0: i64) interrupt", "(v0: i64, v1: i64) interrupt")] {
        let m = parse::parse_module(&HANDLER.replace(from, to)).unwrap();
        assert!(verify::module(&m).is_err(), "{to}");
    }
}

#[test]
fn a_masked_access_that_nothing_reaches_is_not_split_for_ever() {
    let text = "func @f(v0: ptr) {\nb0:\n  ret\nb1:\n  v1 = load.i32x16 v0 + 0 align 4\n  v2 = cmp.eq v1, v1\n  maskstore v1, v2, v0 + 0 align 4\n  ret\n}\n";
    let m = parse::parse_module(text).unwrap();
    let mut f = m.bodies[FuncId(0)].clone().unwrap();
    let mut turns = 0;
    while f.has_wider_or_masked(16) {
        f = f.halved_to((32 >> turns).max(16), true, &|_, _| false);
        turns += 1;
        assert!(turns < 4);
    }
}

#[test]
fn a_graph_whose_dominators_are_wrong_at_any_place_does_not_fit() {
    let mut state = 7u32;
    let mut below = |n: usize| {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        (state >> 16) as usize % n
    };
    let (mut wrong, mut found) = (0, 0);
    for round in 0..400 {
        let blocks = 2 + round % 11;
        let mut text = "func @f(v0: i64) {\nb0:\n v1 = cmp.eq v0, v0\n".to_owned();
        for b in 0..blocks {
            let head = if b == 0 { String::new() } else { format!("b{b}:\n") };
            let mut to = || format!("b{}", 1 + below(blocks - 1));
            let (one, other) = (to(), to());
            text += &match below(5) {
                0 if b > 0 => format!("{head} ret\n"),
                1 => format!("{head} jump {one}\n"),
                _ => format!("{head} br v1, {one}, {other}\n"),
            };
        }
        let m = parse::parse_module(&(text + "}")).unwrap();
        let f = m.bodies[m.find("f").unwrap()].as_ref().unwrap();
        let right = Cfg::compute(f);
        assert!(right.fits(f), "{}", print::function(None, "f", f));
        for &b in &right.rpo {
            for (from, to) in [(1, 0), (u32::MAX, 0), (0, 1), (0, u32::MAX), (1, 1)] {
                let mut other = right.clone();
                other.below[b] = (right.below[b].0.wrapping_add(from), right.below[b].1.wrapping_add(to));
                let differs = right.rpo.iter().any(|a| right.rpo.iter().any(|c| right.dominates(*a, *c) != other.dominates(*a, *c)));
                let is_told = !other.fits(f);
                assert!(is_told || !differs, "{b} {from} {to}\n{}", print::function(None, "f", f));
                (wrong, found) = (wrong + differs as usize, found + is_told as usize);
            }
        }
    }
    assert!(wrong > 2_000 && found >= wrong, "{wrong} {found}");
}

#[test]
fn a_graph_is_kept_only_while_every_way_leads_where_it_led() {
    fn after(f: &Function, b: Block, met: &mut Vec<Block>, out: &mut Vec<Block>) {
        met.push(b);
        let mut ways = vec![];
        f.successors(b, |t| ways.push(t.block));
        while let Some(t) = ways.pop() {
            if !met.contains(&t) {
                after(f, t, met, out);
            }
        }
        out.push(b);
    }
    let mut state = 11u32;
    let mut below = |n: usize| {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        (state >> 16) as usize % n
    };
    let (mut kept, mut left, mut looped) = (0, 0, 0);
    for round in 0..3000 {
        let blocks = 2 + round % 13;
        let mut way = |b: usize| {
            let mut to = || format!("b{}", 1 + below(blocks - 1));
            let (one, two, three) = (to(), to(), to());
            match below(7) {
                0 if b > 0 => " ret\n".to_owned(),
                1 | 2 => format!(" jump {one}\n"),
                3 => format!(" switch v0 [3: {one}, 5: {three}, else {two}]\n"),
                _ => format!(" br v1, {one}, {two}\n"),
            }
        };
        let mut lines: Vec<String> = (0..blocks).map(&mut way).collect();
        let made = |lines: &[String]| {
            let text: String = lines.iter().enumerate().map(|(b, l)| if b == 0 { l.clone() } else { format!("b{b}:\n{l}") }).collect();
            parse::parse_module(&format!("func @f(v0: i64) {{\nb0:\n v1 = cmp.eq v0, v0\n{text}}}")).unwrap().bodies[FuncId(0)].clone().unwrap()
        };
        let f = made(&lines);
        let graph = Cfg::compute(&f);
        let mut order = vec![];
        after(&f, Function::ENTRY, &mut vec![], &mut order);
        order.reverse();
        assert_eq!(graph.rpo, order, "{}", print::function(None, "f", &f));
        assert!(graph.fits(&f) && graph.is_still_of(&f));
        let loops = format!("{:?}", Loops::compute(&f, &graph));
        let mut looked_at = graph.clone();
        looked_at.turns = true;
        assert_eq!(loops, format!("{:?}", Loops::compute(&f, &looked_at)));
        looped += graph.turns as usize;
        for b in 0..blocks {
            let old = std::mem::replace(&mut lines[b], way(b));
            let other = made(&lines);
            let now = Cfg::compute(&other);
            let ways = |f: &Function, c: &Cfg| -> Vec<(Block, Vec<Block>)> {
                let of = |b: Block| {
                    let mut ways = vec![];
                    f.successors(b, |t| ways.push(t.block));
                    ways
                };
                c.rpo.iter().map(|b| (*b, of(*b))).collect()
            };
            assert_eq!(graph.is_still_of(&other), ways(&f, &graph) == ways(&other, &now), "{}", print::function(None, "f", &other));
            if graph.is_still_of(&other) {
                assert_eq!(format!("{graph:?}"), format!("{now:?}"));
                kept += 1;
            } else {
                left += 1;
            }
            lines[b] = old;
        }
        let mut longer = f.clone();
        longer.add_block();
        assert!(!graph.is_still_of(&longer));
    }
    assert!(kept > 2_000 && left > 10_000 && looped > 1_000, "{kept} {left} {looped}");
}

#[test]
fn every_function_comes_back_as_it_was_packed() {
    use crate::compact::{pack, unpack};
    let mut x = 9u64;
    let mut random = move |n: u32| {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (x >> 33) as u32 % n
    };
    let kept: Vec<Function> = parse::parse_module(SAMPLE).unwrap().bodies.iter().flatten().cloned().collect();
    for f in &kept {
        assert_eq!(unpack(&pack(f)), *f);
    }
    for round in 0..4000 {
        let mut f = kept[random(kept.len() as u32) as usize].clone();
        for _ in 0..random(12) {
            let (values, insts, blocks) = (f.values.len() as u32 + 1, f.insts.len() as u32 + 1, f.blocks.len() as u32);
            let far = [Value::NONE, Value(0), Value(u32::MAX - 1), Value(1 << 31)][random(4) as usize];
            let v = if random(8) == 0 { far } else { Value(random(values)) };
            let list = List::new([0, random(9), u32::MAX - 3][random(3) as usize], random(4));
            let block = [Block(random(blocks)), Block::NONE][(random(9) == 0) as usize];
            let span = [Span::NONE, Span { lo: random(1 << 30), hi: random(1 << 30) }][random(2) as usize];
            let mem = Mem { align_log2: random(7) as u8, flags: random(1 << 16) as u16, alias: AliasId(random(3).wrapping_sub(1)) };
            let ops = [Inst::Nop, Inst::Store(v, v, -5, mem), Inst::Load(Type::F32, v, 9, mem), Inst::Call(Callee::Func(FuncId(3)), list), Inst::Ovf(CkOp::SAdd, v, v), Inst::Un(UnOp::Not, v), Inst::Check(v, TrapCode::Unreachable)];
            match random(9) {
                0 => {
                    let node = InstNode { op: ops[random(7) as usize], first: v, count: random(4) };
                    f.insts.push(node);
                    f.spans.push(span);
                }
                1 => _ = f.values.push(ValueData { ty: Type(random(256) as u8), def: Def::Inst(InstId(random(insts)), random(3)) }),
                2 => _ = f.values.push(ValueData { ty: Type::PTR, def: Def::Param(block, random(3)) }),
                3 => f.blocks[Block(random(blocks))].insts.push(InstId(random(insts))),
                4 => f.blocks[Block(random(blocks))].insts.reverse(),
                5 => f.blocks[Block(random(blocks))].params.push(v),
                6 => {
                    let b = &mut f.blocks[Block(random(blocks))];
                    (b.cold, b.term_span) = (random(2) == 0, span);
                    b.term = Term::Br { cond: v, then: Target { block, args: list }, els: Target { block: Block(0), args: List::EMPTY }, hint: Hint::None };
                }
                7 => {
                    let i = InstId(random(f.insts.len() as u32));
                    (f.insts[i].first, f.insts[i].count) = ([v, Value::NONE][random(2) as usize], random(3));
                }
                _ => {
                    let i = Value(random(f.values.len() as u32));
                    f.values[i].ty = Type(random(9) as u8);
                }
            }
        }
        assert_eq!(unpack(&pack(&f)), f, "round {round}");
    }
}
