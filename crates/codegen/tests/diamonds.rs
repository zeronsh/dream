#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{agree, compile_all, valid};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use dream_obj::Target;
use std::fmt::Write;

struct Text {
    text: String,
    next: usize,
    block: usize,
}
impl Text {
    fn name(&mut self) -> usize {
        self.next += 1;
        self.next - 1
    }
    fn block(&mut self) -> usize {
        self.block += 1;
        self.block
    }
    fn put(&mut self, op: String) -> usize {
        let v = self.name();
        writeln!(self.text, "  v{v} = {op}").unwrap();
        v
    }
    fn step(&mut self, r: &mut Rng, all: &[usize]) -> usize {
        let (a, b) = (all[r.below(all.len())], all[r.below(all.len())]);
        match r.below(9) {
            0 => {
                let k = self.put("iconst.i64 63".into());
                let by = self.put(format!("and v{b}, v{k}"));
                self.put(format!("{} v{a}, v{by}", ["shl", "lshr", "ashr"][r.below(3)]))
            }
            1 => {
                let k = self.put("iconst.i64 1".into());
                let by = self.put(format!("or v{b}, v{k}"));
                self.put(format!("{} v{a}, v{by}", ["udiv", "urem"][r.below(2)]))
            }
            2 => self.put(format!("umulhi v{a}, v{b}")),
            3 => {
                writeln!(self.text, "  store v{a}, v0 + {} align 8", 512 + 8 * r.below(32)).unwrap();
                self.put(format!("load.i64 v0 + {} align 8", 512 + 8 * r.below(32)))
            }
            k => self.put(format!("{} v{a}, v{b}", ["add", "sub", "xor", "and", "mul"][k - 4])),
        }
    }
}

fn listed(all: &[usize]) -> String {
    all.iter().map(|v| format!("v{v}")).collect::<Vec<_>>().join(", ")
}
fn typed(all: &[usize]) -> String {
    all.iter().map(|v| format!("v{v}: i64")).collect::<Vec<_>>().join(", ")
}

fn diamonds(r: &mut Rng) -> String {
    let mut t = Text { text: "func @main(v0: ptr) -> i64 export {\nb0:\n".into(), next: 1, block: 0 };
    let values = r.below(14) + if Target::host().arch == dream_obj::Arch::A64 { 18 } else { 6 };
    let mut all: Vec<usize> = (0..values).map(|k| t.put(format!("load.i64 v0 + {} align 8", 8 * k))).collect();
    let zero = t.put("iconst.i64 0".into());
    let head = t.block();
    writeln!(t.text, "  jump b{head}(v{zero}, {})", listed(&all)).unwrap();
    let turn = t.name();
    all.iter_mut().for_each(|v| *v = t.name());
    writeln!(t.text, "b{head}(v{turn}: i64, {}):", typed(&all)).unwrap();
    for _ in 0..1 + r.below(5) {
        let bit = t.put(format!("iconst.i64 {}", 1u64 << r.below(4)));
        let from = [turn, all[r.below(values)]][r.below(2)];
        let some = t.put(format!("and v{from}, v{bit}"));
        let is = t.put(format!("cmp.eq v{some}, v{zero}"));
        let changed: Vec<usize> = (0..1 + r.below(3)).map(|_| r.below(values)).collect();
        let (a, b, end) = (t.block(), t.block(), t.block());
        writeln!(t.text, "  br v{is}, b{a}, b{b}").unwrap();
        for arm in [a, b] {
            writeln!(t.text, "b{arm}:").unwrap();
            let mut own = all.clone();
            for &k in &changed {
                for _ in 0..r.below(3) {
                    own[k] = t.step(r, &own);
                }
            }
            let handed: Vec<usize> = changed.iter().map(|k| own[*k]).collect();
            writeln!(t.text, "  jump b{end}({})", listed(&handed)).unwrap();
        }
        let params: Vec<usize> = changed.iter().map(|_| t.name()).collect();
        writeln!(t.text, "b{end}({}):", typed(&params)).unwrap();
        changed.iter().zip(&params).for_each(|(k, p)| all[*k] = *p);
    }
    let one = t.put("iconst.i64 1".into());
    let next = t.put(format!("add v{turn}, v{one}"));
    let limit = t.put(format!("iconst.i64 {}", 3 + r.below(20)));
    let on = t.put(format!("cmp.ult v{next}, v{limit}"));
    let done = t.block();
    writeln!(t.text, "  br v{on}, b{head}(v{next}, {}), b{done}\nb{done}:", listed(&all)).unwrap();
    let mut sum = zero;
    for v in all {
        let k = t.put("iconst.i64 31".into());
        let more = t.put(format!("mul v{sum}, v{k}"));
        sum = t.put(format!("add v{more}, v{v}"));
    }
    t.text + &format!("  ret v{sum}\n}}\n")
}

fn moves(code: &[u8]) -> usize {
    match Target::host().arch {
        dream_obj::Arch::A64 => code.chunks(4).filter(|w| w[3] == 0xaa && w[2] & 0xe0 == 0 && w[1] >> 2 == 0 && w[1] & 3 == 3 && w[0] >> 5 == 7).count(),
        _ => code.windows(3).filter(|w| w[0] & 0xfa == 0x48 && matches!(w[1], 0x87 | 0x89) && w[2] >= 0xc0).count(),
    }
}

#[test]
fn both_ways_round_a_diamond_keep_their_registers() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(300);
    let (mut moved, mut size) = (0, 0);
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let text = diamonds(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        if seed % 8 == 0 {
            valid(&m);
        }
        for _ in 0..2 {
            let mem: Vec<u8> = (0..128).flat_map(|_| (r.next() >> r.below(64)).to_le_bytes()).collect();
            agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        }
        let code = compile_all(&m, Target::host().baseline(), 0)[0].clone().unwrap();
        moved += moves(&code.bytes);
        size += code.bytes.len();
    }
    let most = if Target::host().arch == dream_obj::Arch::A64 { 50 } else { 15 };
    assert!(moved * 10_000 < size * most, "{moved} moves in {size} bytes");
}
