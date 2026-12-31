use dream_interp::rng::Rng;
use dream_ir::{BinOp, Callee, Inst, Module};

const HALVES: [u32; 7] = [0x3e800000, 0x41a00000, 0xbf000000, 0x3f800000, 0x3dccc000, 0x477fe000, 0x33800000];
const OTHERS: [u32; 3] = [0x3dcccccd, 0x4e6e6b28, 0x2f000000];
const LOADED: usize = 8;
pub const STORED: usize = 6;

struct Text {
    lines: String,
    names: u32,
    halves: Vec<u32>,
    floats: Vec<u32>,
}

impl Text {
    fn put(&mut self, what: String) -> u32 {
        self.names += 1;
        self.lines += &format!("  v{} = {what}\n", self.names);
        self.names
    }
    fn wide(&mut self, r: &mut Rng) -> u32 {
        let h = self.a_half(r);
        self.put(format!("call @gpu.half_wide(v{h})"))
    }
    fn a_half(&self, r: &mut Rng) -> u32 {
        let from = if r.chance(50) { self.halves.len().saturating_sub(3) } else { 0 };
        self.halves[from + r.below(self.halves.len() - from)]
    }
    fn number(&mut self, r: &mut Rng) -> u32 {
        match r.below(10) {
            0 | 1 => {
                let bits = r.pick(&HALVES);
                self.put(format!("fconst.f32 {bits:#x}"))
            }
            2 => {
                let bits = r.pick(&OTHERS);
                self.put(format!("fconst.f32 {bits:#x}"))
            }
            3 if !self.floats.is_empty() => r.pick(&self.floats),
            _ => self.wide(r),
        }
    }
    fn worked_out(&mut self, r: &mut Rng, depth: u32) -> u32 {
        if depth == 0 || r.chance(30) {
            return self.number(r);
        }
        if r.chance(15) {
            let (x, y, z) = (self.wide(r), self.number(r), self.number(r));
            let product = self.put(format!("fmul v{x}, v{y}"));
            let sum = self.put(format!("fadd v{product}, v{z}"));
            let h = self.put(format!("call @gpu.half_near(v{sum})"));
            return self.put(format!("call @gpu.half_wide(v{h})"));
        }
        if r.chance(20) {
            let op = r.pick(&["fsqrt", "ffloor", "fceil", "ftrunc", "fround", "fneg", "fabs"]);
            let x = self.worked_out(r, depth - 1);
            return self.put(format!("{op} v{x}"));
        }
        let op = r.pick(&["fadd", "fsub", "fmul", "fdiv", "fmul", "fadd"]);
        let (x, y) = (self.worked_out(r, depth - 1), self.worked_out(r, depth - 1));
        let v = self.put(format!("{op} v{x}, v{y}"));
        if r.chance(75) {
            let h = self.put(format!("call @gpu.half_near(v{v})"));
            if r.chance(20) {
                self.halves.push(h);
            }
            return self.put(format!("call @gpu.half_wide(v{h})"));
        }
        v
    }
}

pub fn write_out(m: &mut Module) {
    dream_gpu::half::write_out(m);
    let of = |name: &str| if name == "gpu.max" { Some(BinOp::FMax) } else { (name == "gpu.min").then_some(BinOp::FMin) };
    let known: Vec<Option<BinOp>> = m.decls.iter().map(|d| of(&d.name)).collect();
    for f in m.bodies.iter_mut().flatten() {
        for k in f.insts.ids().collect::<Vec<_>>() {
            if let Inst::Call(Callee::Func(g), args) = f.insts[k].op
                && let Some(op) = known[g.0 as usize]
            {
                f.insts[k].op = Inst::Bin(op, f.vals[args][0], f.vals[args][1]);
            }
        }
    }
}

pub fn generate(seed: u64) -> String {
    let mut r = Rng::new(seed ^ 0x6861_6c66);
    let mut t = Text { lines: String::new(), names: 0, halves: vec![], floats: vec![] };
    for k in 0..LOADED {
        let h = t.put(format!("load.i16 v0 + {} align 2", 128 + k * 2));
        t.halves.push(h);
    }
    for _ in 0..r.range(2, 7) {
        if r.chance(15) {
            let (w, quarter) = (t.wide(&mut r), t.put("fconst.f32 0x3e800000".into()));
            let moved = t.put(format!("fadd v{w}, v{quarter}"));
            let near = t.put(format!("call @gpu.half_near(v{moved})"));
            let (x, none, one) = (t.put(format!("call @gpu.half_wide(v{near})")), t.put("fconst.f32 0x0".into()), t.put("fconst.f32 0x3f800000".into()));
            let most = t.put(format!("call @gpu.max(v{x}, v{none})"));
            let held = if r.chance(70) { t.put(format!("call @gpu.min(v{most}, v{one})")) } else { most };
            let h = t.put(format!("call @gpu.half_near(v{held})"));
            t.halves.push(h);
            continue;
        }
        if r.chance(35) {
            let is_held = r.chance(40);
            let x = t.a_half(&mut r);
            let steps: Vec<(&str, u32, u32)> = if is_held { vec![("ogt", 0, 0), ("olt", 0x3f800000, 15360)] } else { vec![(r.pick(&["ogt", "olt"]), 0, 0)] };
            let mut own = x;
            for (cc, k, bits) in steps {
                let w = t.put(format!("call @gpu.half_wide(v{own})"));
                let (o, b) = if is_held || r.chance(40) {
                    (t.put(format!("fconst.f32 {k:#x}")), t.put(format!("iconst.i16 {bits}")))
                } else {
                    let other = t.a_half(&mut r);
                    (t.put(format!("call @gpu.half_wide(v{other})")), other)
                };
                let c = t.put(format!("fcmp.{cc} v{w}, v{o}"));
                own = t.put(format!("select v{c}, v{own}, v{b}"));
            }
            t.halves.push(own);
            continue;
        }
        if r.chance(25) {
            let (x, y, a, b) = (t.wide(&mut r), t.number(&mut r), t.a_half(&mut r), t.a_half(&mut r));
            let c = t.put(format!("fcmp.olt v{x}, v{y}"));
            let h = t.put(format!("select v{c}, v{a}, v{b}"));
            t.halves.push(h);
            continue;
        }
        let depth = r.range(1, 4) as u32;
        let v = t.worked_out(&mut r, depth);
        if r.chance(20) {
            t.floats.push(v);
        }
        let h = t.put(format!("call @gpu.half_near(v{v})"));
        t.halves.push(h);
    }
    for k in 0..STORED {
        let h = t.halves[t.halves.len() - 1 - k];
        let x = t.put(format!("call @gpu.half_wide(v{h})"));
        let (is_none, none) = (t.put(format!("fcmp.une v{x}, v{x}")), t.put("iconst.i16 32256".into()));
        let v = t.put(format!("select v{is_none}, v{none}, v{h}"));
        t.lines += &format!("  store v{v}, v0 + {} align 2\n", 200 + k * 2);
    }
    let end = t.put("iconst.i64 0".into());
    format!("func @main(v0: ptr) -> i64 export {{\nb0:\n{}  ret v{end}\n}}\ndeclare @gpu.half_wide(i16) -> f32\ndeclare @gpu.half_near(f32) -> i16\ndeclare @gpu.max(f32, f32) -> f32\ndeclare @gpu.min(f32, f32) -> f32\n", t.lines)
}
