use crate::fuzz::Case;
use crate::rng::Rng;
use dream_ir::parse::parse_module;
use std::fmt::Write;

const ELEMENTS: usize = 160;
const OUT: usize = 4 * 8 * ELEMENTS;
const BYTES: usize = 2 * OUT;

struct Law {
    name: &'static str,
    ty: &'static str,
    parts: usize,
    laws: &'static str,
    unit: &'static str,
    body: &'static str,
}

const LAWS: &[Law] = &[
    Law { name: "capped", ty: "i32", parts: 1, laws: "law associative alike law commutative alike", unit: "law left_identity alike law identity 0", body: "v2 = uaddsat v0, v1\n ret v2" },
    Law { name: "narrow", ty: "i8", parts: 1, laws: "law associative law commutative", unit: "law right_identity law identity 0", body: "v2 = uaddsat v0, v1\n ret v2" },
    Law {
        name: "checked",
        ty: "i32",
        parts: 1,
        laws: "law associative alike law commutative alike",
        unit: "law left_identity alike law right_identity alike law identity 0",
        body: "v2 = ck.uadd v0, v1\n ret v2",
    },
    Law {
        name: "affine",
        ty: "i64",
        parts: 2,
        laws: "law associative alike",
        unit: "law left_identity law right_identity law identity 1 0",
        body: "v4 = mul v0, v2\n v5 = mul v1, v2\n v6 = add v5, v3\n ret v4, v6",
    },
    Law { name: "short_affine", ty: "i16", parts: 2, laws: "law associative", unit: "law left_identity law identity 1 0", body: "v4 = mul v0, v2\n v5 = mul v1, v2\n v6 = add v5, v3\n ret v4, v6" },
    Law { name: "first", ty: "i32", parts: 1, laws: "law associative law idempotent", unit: "law right_identity law identity 3", body: "ret v0" },
    Law { name: "last", ty: "i32", parts: 2, laws: "law associative law idempotent", unit: "law left_identity law identity 5 9", body: "ret v2, v3" },
    Law {
        name: "extent",
        ty: "i32",
        parts: 2,
        laws: "law associative law commutative law idempotent",
        unit: "law left_identity law right_identity law identity 2147483647 -2147483648",
        body: "v4 = smin v0, v2\n v5 = smax v1, v3\n ret v4, v5",
    },
    Law {
        name: "matrix",
        ty: "i32",
        parts: 4,
        laws: "law associative",
        unit: "law left_identity law right_identity law identity 1 0 0 1",
        body: "v8 = mul v0, v4\n v9 = mul v1, v6\n v10 = add v8, v9\n v11 = mul v0, v5\n v12 = mul v1, v7\n v13 = add v11, v12\n v14 = mul v2, v4\n v15 = mul v3, v6\n v16 = add v14, v15\n v17 = mul v2, v5\n v18 = mul v3, v7\n v19 = add v17, v18\n ret v10, v13, v16, v19",
    },
    Law {
        name: "best",
        ty: "i32",
        parts: 2,
        laws: "law associative law idempotent",
        unit: "",
        body: "v4 = cmp.slt v0, v2\n br v4, b1(v2, v3), b1(v0, v1)\nb1(v5: i32, v6: i32):\n ret v5, v6",
    },
    Law {
        name: "modular",
        ty: "i32",
        parts: 1,
        laws: "law associative law commutative",
        unit: "",
        body: "v2 = zext.i64 v0\n v3 = zext.i64 v1\n v4 = mul v2, v3\n v5 = iconst.i64 10007\n v6 = urem v4, v5\n v7 = trunc.i32 v6\n ret v7",
    },
    Law {
        name: "units",
        ty: "i32",
        parts: 1,
        laws: "law associative alike law commutative alike",
        unit: "",
        body: "v2 = zext.i64 v0\n v3 = zext.i64 v1\n v4 = mul v2, v3\n v5 = iconst.i64 251\n v6 = urem v4, v5\n v7 = iconst.i64 0\n v8 = cmp.ne v6, v7\n check.bounds v8\n v9 = trunc.i32 v6\n ret v9",
    },
    Law { name: "newest", ty: "i32", parts: 2, laws: "law associative", unit: "law left_identity law identity 7 1", body: "v4 = mul v1, v3\n ret v2, v4" },
    Law { name: "oldest", ty: "i32", parts: 2, laws: "law associative", unit: "law right_identity law identity 7 1", body: "v4 = mul v1, v3\n ret v0, v4" },
    Law { name: "bits", ty: "i64", parts: 2, laws: "law associative law commutative", unit: "law left_identity law identity 0 -1", body: "v4 = xor v0, v2\n v5 = and v1, v3\n ret v4, v5" },
];

struct Text {
    r: Rng,
    s: String,
    next: u32,
    block: u32,
}

impl Text {
    fn def(&mut self, op: &str) -> String {
        let v = format!("v{}", self.next);
        self.next += 1;
        _ = writeln!(self.s, "  {v} = {op}");
        v
    }
    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("v{}", self.next - 1)
    }
    fn label(&mut self) -> u32 {
        self.block += 1;
        self.block
    }
    fn call(&mut self, l: &Law, x: &[String], y: &[String]) -> Vec<String> {
        let out: Vec<String> = (0..l.parts).map(|_| self.fresh()).collect();
        _ = writeln!(self.s, "  {} = call @{}({}, {})", out.join(", "), l.name, x.join(", "), y.join(", "));
        out
    }
    fn number(&mut self, ty: &str) -> String {
        let c = self.r.pick(&[0, 1, 1, 2, 3, 5, 7, -1, 100, 127, -128, 77]);
        self.def(&format!("iconst.{ty} {c}"))
    }
    fn element(&mut self, l: &Law, i: &str, constants: &[String]) -> Vec<String> {
        if self.r.chance(15) {
            return constants.to_vec();
        }
        let scale = self.r.pick(&[1usize, 1, 2, l.parts, 4]);
        let bytes: usize = l.ty[1..].parse::<usize>().unwrap() / 8;
        (0..l.parts)
            .map(|k| {
                let at = self.def(&format!("iconst.i64 {scale}"));
                let at = self.def(&format!("mul {i}, {at}"));
                let p = self.def(&format!("addr v0 + {at} * {bytes} + {}", k * bytes));
                let v = self.def(&format!("load.{} {p} + 0 align {bytes}", l.ty));
                match self.r.below(4) {
                    0 => {
                        let t = if l.ty == "i64" { i.to_string() } else { self.def(&format!("trunc.{} {i}", l.ty)) };
                        self.def(&format!("add {v}, {t}"))
                    }
                    1 => {
                        let c = self.def(&format!("iconst.{} 15", l.ty));
                        self.def(&format!("and {v}, {c}"))
                    }
                    _ => v,
                }
            })
            .collect()
    }
    fn updates(&mut self, l: &Law, mut acc: Vec<String>, i: &str, constants: &[String], only_constants: bool) -> Vec<String> {
        for _ in 0..self.r.pick(&[1, 1, 1, 2, 3]) {
            let y = if only_constants { constants.to_vec() } else { self.element(l, i, constants) };
            let swapped = l.laws.contains("commutative") && self.r.chance(30);
            acc = if swapped { self.call(l, &y, &acc) } else { self.call(l, &acc, &y) };
        }
        acc
    }
}

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x6c61_7773);
    let mem: Vec<u8> = {
        let style = r.below(3);
        (0..BYTES)
            .map(|k| match style {
                0 => r.next() as u8,
                1 if k % 4 == 0 => r.next() as u8,
                1 => 0,
                _ => r.next() as u8 & 0x3f,
            })
            .collect()
    };
    let can_fail = |k: &usize| LAWS[*k].body.contains("check") || LAWS[*k].body.contains("ck.");
    let failing: Vec<usize> = (0..LAWS.len()).filter(can_fail).collect();
    let failing = if r.chance(25) { failing } else { (0..LAWS.len()).collect() };
    let first = r.pick(&failing);
    let second = r.chance(25).then(|| r.pick(&failing)).filter(|s| *s != first);
    let used: Vec<&Law> = [Some(first), second].into_iter().flatten().map(|k| &LAWS[k]).collect();
    let mut t = Text { r, s: String::new(), next: 0, block: 0 };
    for l in &used {
        let params: Vec<String> = (0..2 * l.parts).map(|k| format!("v{k}: {}", l.ty)).collect();
        let rets = vec![l.ty; l.parts].join(", ");
        let unit = if t.r.chance(60) { l.unit } else { "" };
        _ = writeln!(t.s, "func @{}({}) -> {rets} {} {unit} law name {} {{\nb0:\n {}\n}}\n", l.name, params.join(", "), l.laws, 100 + l.parts, l.body);
    }
    let count = t.r.pick(&[1i64, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 47, 63, 64, 65, 66, 97, 129, 130, 160]);
    let fails = [Some(first), second].iter().flatten().any(can_fail);
    let count = if fails && t.r.chance(40) { t.r.pick(&[3000, 20000]) } else { count };
    let nested = t.r.chance(20);
    let rets: Vec<String> = used.iter().flat_map(|l| vec![l.ty.to_string(); l.parts]).chain(["i64".to_string()]).collect();
    let (ptrs, results) = (t.r.pick(&["ptr nonnull", "ptr readonly nonnull", "ptr noalias nonnull"]), rets.join(", "));
    let stores = !ptrs.contains("readonly") && t.r.chance(25);
    _ = writeln!(t.s, "func @reduce(v0: {ptrs}, v1: i64) -> {results} noinline {{\nb0:");
    t.next = 2;
    let mut start: Vec<Vec<String>> = vec![];
    let mut constants: Vec<Vec<String>> = vec![];
    for l in &used {
        let from_memory = t.r.chance(30);
        start.push((0..l.parts).map(|_| t.number(l.ty)).collect());
        constants.push((0..l.parts).map(|_| t.number(l.ty)).collect());
        if from_memory {
            let zero = t.def("iconst.i64 0");
            let (last, own) = (start.last().unwrap().clone(), l);
            *constants.last_mut().unwrap() = t.element(own, &zero, &last);
        }
    }
    let zero = t.def("iconst.i64 0");
    let types: Vec<&str> = used.iter().flat_map(|l| vec![l.ty; l.parts]).collect();
    let params = |t: &mut Text| -> (Vec<String>, String) {
        let names: Vec<String> = types.iter().map(|_| t.fresh()).collect();
        let text = names.iter().zip(&types).map(|(n, ty)| format!("{n}: {ty}, ")).collect::<String>();
        (names, text)
    };
    let outer = nested.then(|| {
        let b = t.label();
        _ = writeln!(t.s, "  jump b{b}({}, {zero}, {zero})", start.concat().join(", "));
        let (names, text) = params(&mut t);
        let (turn, other) = (t.fresh(), t.fresh());
        _ = writeln!(t.s, "b{b}({text}{turn}: i64, {other}: i64):");
        (b, names, turn, other)
    });
    let (into, other) = match &outer {
        Some((_, names, _, other)) => (names.clone(), other.clone()),
        None => (start.concat(), zero.clone()),
    };
    let (head, done) = (t.label(), t.label());
    let down = t.r.chance(20);
    let first_i = if down {
        let one = t.def("iconst.i64 1");
        t.def(&format!("sub v1, {one}"))
    } else {
        zero.clone()
    };
    _ = writeln!(t.s, "  jump b{head}({}, {first_i}, {other})", into.join(", "));
    let (names, text) = params(&mut t);
    let (i, sum) = (t.fresh(), t.fresh());
    _ = writeln!(t.s, "b{head}({text}{i}: i64, {sum}: i64):");
    let only_constants = t.r.chance(15);
    let mut next: Vec<String> = vec![];
    let mut at = 0;
    for (l, constants) in used.iter().zip(&constants) {
        let acc = names[at..at + l.parts].to_vec();
        at += l.parts;
        if t.r.chance(25) {
            let (yes, join) = (t.label(), t.label());
            let c = if t.r.chance(40) {
                let edge = t.r.pick(&[1, 3, 8, 20, 40]);
                let edge = t.def(&format!("iconst.i64 {edge}"));
                let cc = t.r.pick(&["ult", "ult", "ugt"]);
                t.def(&format!("cmp.{cc} {i}, {edge}"))
            } else {
                let bit = t.r.pick(&[1, 2, 3, 8]);
                let mask = t.def(&format!("iconst.i64 {bit}"));
                let x = t.def(&format!("and {i}, {mask}"));
                t.def(&format!("cmp.ne {x}, {zero}"))
            };
            let forgets = t.r.chance(20);
            let early = if forgets { t.updates(l, acc.clone(), &i, constants, only_constants) } else { acc.clone() };
            _ = writeln!(t.s, "  br {c}, b{yes}, b{join}({})\nb{yes}:", acc.join(", "));
            let made = if forgets { early } else { t.updates(l, early, &i, constants, only_constants) };
            _ = writeln!(t.s, "  jump b{join}({})", made.join(", "));
            let out: Vec<String> = made.iter().map(|_| t.fresh()).collect();
            let text: Vec<String> = out.iter().map(|n| format!("{n}: {}", l.ty)).collect();
            _ = writeln!(t.s, "b{join}({}):", text.join(", "));
            next.extend(out);
        } else {
            next.extend(t.updates(l, acc, &i, constants, only_constants));
        }
    }
    if stores {
        let p = t.def(&format!("addr v0 + {i} * 8 + {OUT}"));
        _ = writeln!(t.s, "  store {i}, {p} + 0 align 8");
    }
    let step = t.def("iconst.i64 1");
    let by = if t.r.chance(30) { i.clone() } else { step.clone() };
    let more = t.def(&format!("add {sum}, {by}"));
    let (up, stay) = if down {
        let up = t.def(&format!("sub {i}, {step}"));
        let stay = t.def(&format!("cmp.sge {up}, {zero}"));
        (up, stay)
    } else {
        let up = t.def(&format!("add {i}, {step}"));
        let stay = t.def(&format!("cmp.ult {up}, v1"));
        (up, stay)
    };
    let escapes = t.r.chance(10);
    _ = writeln!(t.s, "  br {stay}, b{head}({}, {up}, {more}), b{done}\nb{done}:", next.join(", "));
    let mut results = if escapes { names } else { next };
    let mut total = more;
    if let Some((b, _, turn, _)) = outer {
        let one = t.def("iconst.i64 1");
        let end = t.def("iconst.i64 3");
        let up = t.def(&format!("add {turn}, {one}"));
        let again = t.def(&format!("cmp.ult {up}, {end}"));
        let after = t.label();
        _ = writeln!(t.s, "  br {again}, b{b}({}, {up}, {total}), b{after}\nb{after}:", results.join(", "));
    }
    results.push(std::mem::take(&mut total));
    _ = writeln!(t.s, "  ret {}\n}}\n", results.join(", "));
    let names: Vec<String> = (0..rets.len()).map(|k| format!("v{}", k + 3)).collect();
    let mut main = format!("func @main(v0: ptr nonnull deref {BYTES} align 32) noinline export {{\nb0:\n  v1 = iconst.i64 {count}\n");
    _ = writeln!(main, "  {} = call @reduce(v0, v1)", names.join(", "));
    for (k, n) in names.iter().enumerate() {
        _ = writeln!(main, "  store {n}, v0 + {} align 8", k * 8);
    }
    main += "  ret\n}\n";
    t.s += &main;
    let module = parse_module(&t.s).unwrap_or_else(|e| panic!("{e}\n{}", t.s));
    let entry = module.find("main").unwrap();
    Case { module, entry, mem }
}
