use crate::fuzz::Case;
use crate::rng::Rng;
use dream_ir::parse::parse_module;
use std::fmt::Write;

const INPUTS: usize = 256;
const OUT: usize = 256;
const LOG: usize = 512;
const BYTES: usize = 1024;

#[derive(Clone)]
struct Member {
    params: Vec<&'static str>,
    fuel: usize,
    memory: usize,
}
impl Member {
    fn types(&self) -> String {
        self.params.join(", ")
    }
}

struct Text {
    r: Rng,
    s: String,
    next: u32,
    block: u32,
    ring: Vec<Member>,
    fails: bool,
    rets: usize,
    pool: Vec<(String, &'static str)>,
    own: usize,
}

impl Text {
    fn def(&mut self, op: &str) -> String {
        let v = format!("v{}", self.next);
        self.next += 1;
        _ = writeln!(self.s, "  {v} = {op}");
        v
    }
    fn number(&mut self, ty: &'static str) -> String {
        let n = self.r.pick(&[0i64, 1, -1, 2, 7, 8, 255, 4096, 65537, 1 << 20]);
        match ty {
            "f64" => {
                let n = self.def(&format!("iconst.i64 {}", n.wrapping_mul(0x10_0001)));
                self.def(&format!("bitcast.f64 {n}"))
            }
            "ptr" => unreachable!("memory is always handed on"),
            _ => self.def(&format!("iconst.{ty} {n}")),
        }
    }
    fn wide(&mut self, v: &str, ty: &str) -> String {
        match ty {
            "i64" => v.to_string(),
            "f64" => self.def(&format!("bitcast.i64 {v}")),
            _ => self.def(&format!("zext.i64 {v}")),
        }
    }
    fn some(&mut self, ty: &'static str) -> String {
        let of: Vec<usize> = (0..self.pool.len()).filter(|k| self.pool[*k].1 == ty).collect();
        if of.is_empty() || ty != "ptr" && self.r.chance(12) {
            return self.number(ty);
        }
        let own: Vec<usize> = of.iter().copied().filter(|k| *k < self.own).collect();
        let k = if !own.is_empty() && self.r.chance(70) { self.r.pick(&own) } else { self.r.pick(&of) };
        let v = self.pool[k].0.clone();
        if ty.starts_with('i') && self.r.chance(15) {
            let other = self.pool[self.r.pick(&of)].0.clone();
            let op = self.r.pick(&["add", "xor", "sub", "mul"]);
            return self.def(&format!("{op} {v}, {other}"));
        }
        v
    }
    fn args(&mut self, to: &Member, from: Option<&Member>, fuel: &str) -> String {
        let mut out = vec![];
        for (k, ty) in to.params.iter().enumerate() {
            let same = from.is_some_and(|f| f.params.get(k) == Some(ty) && k != f.fuel) && self.r.chance(45);
            out.push(if k == to.fuel { fuel.to_string() } else if same { self.pool[k].0.clone() } else { self.some(ty) });
        }
        out.join(", ")
    }
    fn mixed(&mut self) -> String {
        let mut sum = self.def("iconst.i64 17");
        let by = self.def("iconst.i64 31");
        for (v, ty) in self.pool.clone().into_iter().filter(|x| x.1 != "ptr") {
            if self.r.chance(75) {
                let v = self.wide(&v, ty);
                let turned = self.def(&format!("mul {sum}, {by}"));
                sum = self.def(&format!("xor {turned}, {v}"));
            }
        }
        sum
    }
    fn results(&mut self) -> String {
        (0..self.rets).map(|_| self.mixed()).collect::<Vec<_>>().join(", ")
    }
    fn log(&mut self, memory: &str) {
        let v = self.mixed();
        let at = LOG + 8 * self.r.below(32);
        let old = self.def(&format!("load.i64 {memory} + {at} align 8"));
        let new = self.def(&format!("add {old}, {v}"));
        _ = writeln!(self.s, "  store {new}, {memory} + {at} align 8");
    }
    fn callee(&mut self, k: usize) -> String {
        if self.r.chance(20) {
            let at = self.def(&format!("funcaddr @r{k}"));
            return format!("{at}:sig{k}");
        }
        format!("@r{k}")
    }
    fn call(&mut self, me: Option<&Member>, fuel: &str) {
        let k = self.r.below(self.ring.len());
        let to = self.ring[k].clone();
        let args = self.args(&to, me, fuel);
        let callee = self.callee(k);
        let got: Vec<String> = (0..self.rets).map(|k| format!("v{}", self.next + k as u32)).collect();
        self.next += self.rets as u32;
        if self.fails {
            let (ok, bad) = (self.block + 1, self.block + 2);
            self.block += 2;
            _ = writeln!(self.s, "  invoke {callee}({args}) ok b{ok} err b{bad}");
            let error = format!("v{}", self.next);
            self.next += 1;
            _ = writeln!(self.s, "b{bad}({error}: i64){}:", if self.r.chance(50) { " cold" } else { "" });
            if me.is_some() && self.r.chance(60) {
                _ = writeln!(self.s, "  fail {error}");
            } else {
                let given = vec![error; self.rets];
                if me.is_some() {
                    _ = writeln!(self.s, "  ret {}", given.join(", "));
                } else {
                    _ = writeln!(self.s, "  ret {}", given[0]);
                }
            }
            let named: Vec<String> = got.iter().map(|v| format!("{v}: i64")).collect();
            _ = writeln!(self.s, "b{ok}({}):", named.join(", "));
        } else {
            _ = writeln!(self.s, "  {} = call {callee}({args})", got.join(", "));
        }
        self.pool.extend(got.into_iter().map(|v| (v, "i64")));
    }
    fn member(&mut self, k: usize) {
        let me = self.ring[k].clone();
        let params: Vec<String> = me.params.iter().enumerate().map(|(k, ty)| format!("v{k}: {ty}{}", if *ty == "ptr" { " nonnull" } else { "" })).collect();
        let fails = if self.fails { " fails i64" } else { "" };
        let rets = vec!["i64"; self.rets].join(", ");
        let attrs = self.r.pick(&[" noinline", " noinline", " noinline small", ""]);
        _ = writeln!(self.s, "func @r{k}({}) -> {rets}{fails}{attrs} {{\nb0:", params.join(", "));
        self.next = me.params.len() as u32;
        self.block = 2;
        self.pool = me.params.iter().enumerate().map(|(k, ty)| (format!("v{k}"), *ty)).collect();
        self.own = self.pool.len();
        let zero = self.def("iconst.i64 0");
        let done = self.def(&format!("cmp.sle v{}, {zero}", me.fuel));
        _ = writeln!(self.s, "  br {done}, b1, b2\nb1:");
        let out = self.results();
        let end = if self.fails && self.r.chance(30) { format!("fail {}", out.split(", ").next().unwrap()) } else { format!("ret {out}") };
        _ = writeln!(self.s, "  {end}\nb2:");
        let less = self.r.pick(&[1, 1, 2]);
        let less = self.def(&format!("iconst.i64 {less}"));
        let fuel = self.def(&format!("sub v{}, {less}", me.fuel));
        let memory = format!("v{}", me.memory);
        for _ in 0..self.r.weighted(&[10, 40, 35, 15]) {
            if self.r.chance(30) {
                self.log(&memory);
            }
            if self.r.chance(25) {
                let (yes, join) = (self.block + 1, self.block + 2);
                self.block += 2;
                let x = self.some("i64");
                let one = self.def("iconst.i64 1");
                let bit = self.def(&format!("and {x}, {one}"));
                let c = self.def(&format!("cmp.ne {bit}, {zero}"));
                _ = writeln!(self.s, "  br {c}, b{yes}, b{join}({x})\nb{yes}:");
                let mark = self.pool.len();
                self.call(Some(&me), &fuel);
                let last = self.pool.last().unwrap().0.clone();
                self.pool.truncate(mark);
                let v = format!("v{}", self.next);
                self.next += 1;
                _ = writeln!(self.s, "  jump b{join}({last})\nb{join}({v}: i64):");
                self.pool.push((v, "i64"));
            } else {
                self.call(Some(&me), &fuel);
            }
        }
        if self.r.chance(40) {
            let k = self.r.below(self.ring.len());
            let to = self.ring[k].clone();
            let args = self.args(&to, Some(&me), &fuel);
            _ = writeln!(self.s, "  tailcall @r{k}({args})\n}}\n");
            return;
        }
        let out = self.results();
        _ = writeln!(self.s, "  ret {out}\n}}\n");
    }
}

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x7269_6e67);
    let mem: Vec<u8> = (0..BYTES).map(|k| if k < INPUTS && k % 8 < 4 { r.next() as u8 } else { 0 }).collect();
    let most = r.pick(&[4, 7, 8, 9, 12]);
    let ring: Vec<Member> = (0..r.range(2, 7))
        .map(|_| {
            let mut params: Vec<&'static str> = (0..r.range(0, most)).map(|_| r.pick(&["i64", "i64", "i64", "i32", "i8", "f64"])).collect();
            let fuel = r.below(params.len() + 1);
            params.insert(fuel, "i64");
            let memory = r.below(params.len() + 1);
            params.insert(memory, "ptr");
            Member { params, fuel: fuel + (memory <= fuel) as usize, memory }
        })
        .collect();
    let (fails, rets) = (r.chance(50), r.pick(&[1, 1, 2, 3]));
    let mut t = Text { r, s: String::new(), next: 0, block: 0, ring, fails, rets, pool: vec![], own: 0 };
    let results = vec!["i64"; rets].join(", ");
    for (k, m) in t.ring.iter().enumerate() {
        _ = writeln!(t.s, "sig {k} ({}) -> {results}{}", m.types(), if fails { " fails i64" } else { "" });
    }
    (0..t.ring.len()).for_each(|k| t.member(k));
    _ = writeln!(t.s, "func @main(v0: ptr nonnull deref {BYTES} align 32) -> i64 noinline export {{\nb0:");
    (t.next, t.block, t.own) = (1, 0, 0);
    t.pool = vec![("v0".into(), "ptr")];
    for k in 0..12 {
        let ty = ["i64", "i32", "i8", "f64"][k % 4];
        let align = ["8", "4", "1", "8"][k % 4];
        let v = t.def(&format!("load.{ty} v0 + {} align {align}", 8 * k));
        t.pool.push((v, ty));
    }
    for k in 0..t.r.range(1, 5) {
        let fuel = t.r.range(1, 6);
        let fuel = t.def(&format!("iconst.i64 {fuel}"));
        t.call(None, &fuel);
        let v = t.pool.last().unwrap().0.clone();
        _ = writeln!(t.s, "  store {v}, v0 + {} align 8", OUT + 8 * k);
    }
    let out = t.mixed();
    _ = writeln!(t.s, "  ret {out}\n}}");
    let module = parse_module(&t.s).unwrap_or_else(|e| panic!("{e}\n{}", t.s));
    let entry = module.find("main").unwrap();
    Case { module, entry, mem }
}
