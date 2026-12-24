use dream_cpu::Cpu;
use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Type, parse::parse_module, verify};
use std::fmt::Write;

struct Text {
    text: String,
    next: usize,
}
impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, " v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
}

enum Tree {
    Read { from: usize, of: Vec<usize> },
    Fixed(Vec<usize>),
    Two { ops: Vec<&'static str>, crossed: Vec<bool>, args: Box<[Tree; 2]> },
    One(&'static str, Box<Tree>),
}

struct Shape {
    ty: &'static str,
    bytes: usize,
    members: [usize; 2],
    written: Vec<bool>,
}

fn one_of<'a>(r: &mut Rng, of: &[&'a str]) -> &'a str {
    of[r.below(of.len())]
}

fn tree(r: &mut Rng, s: &Shape, depth: usize) -> Tree {
    let n = s.members[0];
    let float = s.ty.starts_with('f');
    if depth == 0 || r.below(5) == 0 {
        if r.below(4) == 0 {
            let first = r.below(4);
            let same = r.below(2) == 0;
            return Tree::Fixed((0..n).map(|_| if same { first } else { r.below(4) }).collect());
        }
        let from = r.below(2);
        let most = s.members[from];
        let (first, way) = (r.below(most), r.below(4));
        let of = (0..n).map(|m| match way {
            0 => (first + m) % most,
            1 => first,
            2 => m.min(most - 1),
            _ => r.below(most),
        });
        return Tree::Read { from, of: of.collect() };
    }
    if r.below(6) == 0 {
        return Tree::One(if float { one_of(r, &["fneg", "fabs"]) } else { one_of(r, &["neg", "not"]) }, Box::new(tree(r, s, depth - 1)));
    }
    let kinds: &[&str] = if float { &["fadd", "fsub", "fmul", "mixed"] } else { &["add", "sub", "mul", "and", "xor", "umin", "smax", "mixed"] };
    let kind = one_of(r, kinds);
    let odd = r.below(12) == 0;
    let ops = (0..n)
        .map(|m| match kind {
            "mixed" if float => if m % 2 == 0 { "fsub" } else { "fadd" },
            "mixed" => one_of(r, &["add", "sub"]),
            _ if odd && m == 1 => if float { "fadd" } else { "xor" },
            k => k,
        })
        .collect();
    let crossed = (0..n).map(|_| r.below(3) == 0).collect();
    Tree::Two { ops, crossed, args: Box::new([tree(r, s, depth - 1), tree(r, s, depth - 1)]) }
}

fn emit(t: &mut Text, s: &Shape, x: &Tree, m: usize, at: [usize; 2]) -> usize {
    match x {
        Tree::Read { from, of } => t.put(format!("load.{} v{} + {} align 1", s.ty, at[*from], of[m] * s.bytes)),
        Tree::Fixed(of) => 3 + of[m],
        Tree::One(op, a) => {
            let a = emit(t, s, a, m, at);
            t.put(format!("{op} v{a}"))
        }
        Tree::Two { ops, crossed, args } => {
            let commutes = !matches!(ops[m], "sub" | "fsub");
            let [a, b] = [0, 1].map(|k| emit(t, s, &args[k], m, at));
            let (a, b) = if crossed[m] && commutes { (b, a) } else { (a, b) };
            t.put(format!("{} v{a}, v{b}", ops[m]))
        }
    }
}

fn members(r: &mut Rng) -> (String, [usize; 2], usize) {
    let (ty, bytes) = [("f32", 4), ("f32", 4), ("f64", 8), ("i32", 4), ("i64", 8), ("i16", 2), ("i8", 1)][r.below(7)];
    let n = 2 + r.below(7);
    let all = r.below(3) > 0;
    let written: Vec<bool> = (0..n).map(|_| all || r.below(3) > 0).collect();
    let s = Shape { ty, bytes, members: [n, 1 + r.below(8)], written };
    let params: String = (3..7).map(|k| format!(", v{k}: {ty}")).collect();
    let apart = ["noalias ", "noalias ", "noalias ", "noalias ", "unshared "][r.below(5)];
    let mut t = Text { text: format!("func @f(v0: ptr {apart}nonnull, v1: ptr noalias nonnull, v2: i64{params}) {{\nb0:\n"), next: 7 };
    let zero = t.put("iconst.i64 0".into());
    let one = t.put("iconst.i64 1".into());
    writeln!(t.text, " jump b1(v{zero})\nb1(v{}: i64):", t.next).unwrap();
    let i = t.next;
    t.next += 1;
    let c = t.put(format!("cmp.ult v{i}, v2"));
    writeln!(t.text, " br v{c}, b2, b3\nb2:").unwrap();
    let at = [0, 1].map(|k| t.put(format!("addr v{k} + v{i} * {} + 0", s.members[k] * bytes)));
    let depth = 1 + r.below(3);
    let x = tree(r, &s, depth);
    let late = r.below(3) > 0;
    let mut stores = vec![];
    for m in 0..n {
        if !s.written[m] {
            continue;
        }
        let v = emit(&mut t, &s, &x, m, at);
        let store = format!(" store v{v}, v{} + {} align 1", at[0], m * bytes);
        if late { stores.push(store) } else { writeln!(t.text, "{store}").unwrap() }
    }
    if r.below(2) == 0 {
        stores.reverse();
    }
    for store in stores {
        writeln!(t.text, "{store}").unwrap();
    }
    let next = t.put(format!("add v{i}, v{one}"));
    write!(t.text, " jump b1(v{next})\nb3:\n ret\n}}").unwrap();
    (t.text, s.members, bytes)
}

#[test]
fn members_that_are_computed_alike_are_computed_side_by_side() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(600);
    let cpus = ["znver5", "x86-64-v3", "apple-m1"].map(|n| Cpu::named(n).unwrap());
    let mut vectors = 0;
    for seed in 0..count {
        let mut r = Rng::new(seed);
        let (text, lengths, bytes) = members(&mut r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let id = m.find("f").unwrap();
        let ty = m.decls[id].sig.params[3].ty;
        for cpu in cpus {
            let mut after = m.clone();
            let mut f = after.bodies[id].take().unwrap();
            dream_opt::loops::optimize_for(&mut f, &m, cpu);
            f.compact();
            verify::function(&m, &f).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
            vectors += f.values.iter().any(|v| v.ty.is_vector()) as u64;
            after.bodies[id] = Some(f);
            for turns in [1, 17, 90, 530] {
                let mut r = Rng::new(seed ^ turns);
                let mut value = || if ty.is_float() { r.below(9) as f64 - 3.0 } else { r.below(300) as f64 - 60.0 };
                let mut bits = || match ty {
                    Type::F32 => (value() as f32).to_bits() as u64,
                    Type::F64 => value().to_bits(),
                    _ => value() as i64 as u64,
                };
                let data: Vec<Vec<u8>> = lengths.iter().map(|n| (0..turns as usize * n).flat_map(|_| bits().to_le_bytes()[..bytes].to_vec()).collect()).collect();
                let fixed: Vec<Val> = (0..4)
                    .map(|_| match ty {
                        Type::F32 => Val::f32(f32::from_bits(bits() as u32)),
                        Type::F64 => Val::f64(f64::from_bits(bits())),
                        Type::I8 => Val::i8(bits() as i8),
                        Type::I16 => Val::i16(bits() as i16),
                        Type::I32 => Val::i32(bits() as i32),
                        _ => Val::i64(bits() as i64),
                    })
                    .collect();
                let run = |m| {
                    let mut k = Machine::new(m);
                    let p = [0, 1].map(|b| k.buffer(&data[b], 32).unwrap());
                    let args: Vec<Val> = p.iter().copied().chain([Val::i64(turns as i64)]).chain(fixed.iter().copied()).collect();
                    match k.call(id, &args) {
                        Outcome::Returned(_) => k.read(p[0], data[0].len() as u64).unwrap().0,
                        o => panic!("seed {seed}: {o:?}\n{text}"),
                    }
                };
                let (x, y) = (run(&m), run(&after));
                assert!(x == y, "seed {seed}, {turns} turns, {}\n{text}\n{after}", cpu.name);
            }
        }
    }
    assert!(vectors > count, "only {vectors} of {} were vectorized", 3 * count);
}

#[test]
fn members_that_no_turn_touches_are_not_written_where_others_may_see_them() {
    let global = ("global $table align 64 writable x zero 16384\n", "", "v1 = global $table+0\n");
    let kept = ("", " slot s0 16384 align 64\n", "v1 = slotaddr s0+0\n call @keep(v1)\n");
    let own = ("", " slot s0 16384 align 64\n", "v1 = slotaddr s0+0\n");
    let read = " v16 = load.i32 v6 + 8 align 4\n v17 = cmp.ne v16, v4\n assume v17\n";
    for (at, (outer, slot, base), left_out, whole) in [("global", global, "", false), ("global", global, read, true), ("kept", kept, "", false), ("kept", kept, read, true), ("own", own, "", true)] {
        let text = format!(
            "{outer}declare @keep(ptr)\nfunc @f(v0: i64) -> i32 {{\n{slot}b0:\n {base} v2 = iconst.i64 0\n v3 = iconst.i64 1\n v4 = iconst.i32 7\n jump b1(v2)\nb1(v5: i64):\n v6 = addr v1 + v5 * 16 + 0\n v7 = load.i32 v6 + 0 align 4\n v8 = load.i32 v6 + 4 align 4\n v9 = load.i32 v6 + 12 align 4\n{left_out} v10 = add v7, v4\n v11 = add v8, v4\n v12 = add v9, v4\n store v10, v6 + 0 align 4\n store v11, v6 + 4 align 4\n store v12, v6 + 12 align 4\n v13 = add v5, v3\n v14 = cmp.ult v13, v0\n br v14, b1(v13), b2\nb2:\n v15 = load.i32 v1 + 0 align 4\n ret v15\n}}"
        );
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let mut f = m.bodies[m.find("f").unwrap()].clone().unwrap();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named("x86-64-v3").unwrap());
        f.compact();
        let wide = f.insts.iter().any(|i| matches!(i.op, dream_ir::Inst::Store(v, ..) if f.ty(v).is_vector()));
        assert_eq!(wide, whole, "{at}\n{text}");
    }
}
