mod idioms;
mod masks;
mod rare;
mod shapes;
mod stacks;
mod tangles;

use crate::rng::Rng;
use dream_base::{FxHashMap, Span};
use dream_ir::*;
use std::sync::OnceLock;

#[derive(Clone, Debug)]
pub struct Config {
    pub functions: usize,
    pub statements: usize,
    pub dynamic: u64,
    pub floats: bool,
    pub vectors: bool,
    pub small_vectors: bool,
    pub calls: bool,
    pub memory: bool,
    pub loops: bool,
    pub traps: bool,
    pub atomics: bool,
    pub shuffle_blocks: bool,
    pub idioms: bool,
    pub shapes: bool,
    pub pressure: bool,
    pub edges: bool,
    pub tiny_vectors: bool,
    pub long_signatures: bool,
    pub wide_vectors: bool,
    pub masks: bool,
    pub digests: bool,
    pub newer: bool,
    pub stacks: bool,
    pub rare: bool,
    pub tangles: bool,
    pub huge: bool,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    X64,
    A64,
    Rv64,
}
#[derive(Clone, Copy, Debug)]
pub struct Machine {
    pub family: Family,
    pub digests: bool,
    pub newer: bool,
    pub sha512: bool,
}
impl Machine {
    #[cfg(target_arch = "x86_64")]
    fn here() -> Machine {
        use std::arch::is_x86_feature_detected as has;
        let digests = has!("sha") && has!("aes") && has!("vaes") && has!("pclmulqdq") && has!("vpclmulqdq") && has!("sse4.2");
        let first = has!("avx512f") && has!("avx512dq") && has!("avx512cd") && has!("avx512bw") && has!("avx512vl");
        let newer = first && has!("avx512ifma") && has!("avx512vbmi") && has!("avx512vbmi2") && has!("avx512vnni") && has!("avx512bitalg") && has!("avx512vpopcntdq") && has!("gfni") && digests;
        Machine { family: Family::X64, digests, newer, sha512: false }
    }
    #[cfg(target_arch = "aarch64")]
    fn here() -> Machine {
        use std::arch::is_aarch64_feature_detected as has;
        Machine { family: Family::A64, digests: has!("pmull") && has!("crc") && has!("aes") && has!("sha2"), newer: true, sha512: has!("sha3") }
    }
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    fn here() -> Machine {
        Machine { family: Family::Rv64, digests: false, newer: false, sha512: false }
    }
}
static MACHINE: OnceLock<Machine> = OnceLock::new();
pub fn generate_for(machine: Machine) {
    MACHINE.set(machine).expect("the machine is chosen before the first program");
}
fn machine() -> Machine {
    *MACHINE.get_or_init(Machine::here)
}
fn is(family: Family) -> bool {
    machine().family == family
}
pub fn machine_digests() -> bool {
    machine().digests
}
pub fn machine_knows(op: DigestOp, ty: Type) -> bool {
    use DigestOp::*;
    let known = match op {
        _ if is(Family::Rv64) => false,
        ClmulLow | ClmulHigh | Crc32c | ShaMsg1 => true,
        AesKeyed | AesKeyedLast | AesUnkeyed | AesUnkeyedLast => is(Family::A64),
        ShaMsg2 | AesEnc | AesEncLast | AesDec | AesDecLast | ExtractBits | DepositBits => is(Family::X64),
        MulLow52 | MulHigh52 | PackLanes => is(Family::X64) && machine().newer,
        Sha512Msg1 => machine_hashes().contains(&ShaOp::Hash512),
    };
    known && op.takes(ty) && (is(Family::X64) || ty.bytes() <= 16)
}
pub fn machine_hashes() -> &'static [ShaOp] {
    match () {
        _ if !is(Family::A64) => &[ShaOp::Rounds],
        _ if machine().sha512 => &[ShaOp::Hash, ShaOp::HashSecond, ShaOp::Schedule, ShaOp::Hash512, ShaOp::HashSecond512, ShaOp::Schedule512],
        _ => &[ShaOp::Hash, ShaOp::HashSecond, ShaOp::Schedule],
    }
}
impl Default for Config {
    fn default() -> Self {
        Config {
            functions: 5,
            statements: 14,
            dynamic: 4000,
            floats: true,
            vectors: true,
            small_vectors: true,
            calls: true,
            memory: true,
            loops: true,
            traps: true,
            atomics: true,
            shuffle_blocks: true,
            idioms: true,
            shapes: false,
            pressure: false,
            edges: false,
            tiny_vectors: false,
            long_signatures: false,
            wide_vectors: false,
            masks: false,
            digests: machine_digests(),
            newer: machine().newer,
            stacks: false,
            rare: false,
            tangles: false,
            huge: false,
        }
    }
}
impl Config {
    pub fn varied(seed: u64) -> Config {
        let mut r = Rng::new(seed ^ 0x5eed);
        let d = Config::default();
        Config {
            functions: r.range(1, 6),
            statements: r.range(3, 24),
            floats: r.chance(70),
            vectors: r.chance(50),
            small_vectors: r.chance(50),
            calls: r.chance(80),
            memory: r.chance(85),
            loops: r.chance(80),
            traps: r.chance(70),
            atomics: r.chance(30),
            shuffle_blocks: r.chance(20),
            idioms: r.chance(60),
            wide_vectors: r.chance(50),
            masks: r.chance(50),
            ..d
        }
    }
    pub fn native(seed: u64) -> Config {
        let mut r = Rng::new(seed ^ 0x6e61_7469);
        Config {
            functions: r.range(2, 8),
            statements: r.range(4, 26),
            dynamic: r.pick(&[600, 1200, 3000]),
            traps: r.chance(50),
            shapes: true,
            pressure: r.chance(45),
            edges: r.chance(80),
            tiny_vectors: r.chance(40),
            long_signatures: r.chance(40),
            stacks: Rng::new(seed ^ 0x7374_6163).chance(10),
            rare: Rng::new(seed ^ 0x7261_7265).chance(25),
            ..Config::varied(seed)
        }
    }
    pub fn tangled(seed: u64) -> Config {
        let mut r = Rng::new(seed ^ 0x7461_6e67);
        Config { functions: r.range(2, 6), statements: r.range(3, 10), dynamic: 6000, calls: true, tangles: true, rare: true, huge: r.chance(3), ..Config::native(seed) }
    }
    pub fn scalar(mut self) -> Config {
        self.vectors = false;
        self
    }
}

#[derive(Clone, Debug)]
pub struct Case {
    pub module: Module,
    pub entry: FuncId,
    pub mem: Vec<u8>,
}

pub const MEM_SIZE: usize = 1024;
pub const MEM_ALIGN: u32 = 32;
const OF_C_ON_ARM: Conv = if cfg!(target_os = "macos") { Conv::Apple } else { Conv::Aapcs };
const INPUT: u32 = 256;

#[derive(Clone, Copy, Debug)]
struct Region {
    ptr: Value,
    size: u32,
    align: u32,
    writable: bool,
    group: u32,
    local: bool,
    constant: bool,
}
#[derive(Clone, Copy, Debug)]
struct RegionParam {
    size: u32,
    align: u32,
    writable: bool,
    exclusive: bool,
}
#[derive(Clone, Debug)]
struct Proto {
    id: FuncId,
    sig: Sig,
    regions: Vec<Option<RegionParam>>,
    cost: u64,
    recursive: bool,
    writes: bool,
}
struct LoopCx {
    exit: Block,
    exit_tys: Vec<Type>,
    latch: Block,
    latch_tys: Vec<Type>,
}
#[derive(Clone, Copy)]
struct ConstTable {
    id: GlobalId,
    size: u32,
    align: u32,
    writable: bool,
}

struct Gen<'c> {
    r: Rng,
    c: &'c Config,
    m: Module,
    protos: Vec<Proto>,
    tables: Vec<ConstTable>,
    f: Function,
    cur: Block,
    vals: Vec<(Type, Value)>,
    bounds: FxHashMap<Value, (u64, bool)>,
    regions: Vec<Region>,
    vars: Vec<(Slot, i32, Type)>,
    ptr_slots: Vec<(Slot, Region)>,
    classes: FxHashMap<u32, AliasId>,
    headers: Vec<u32>,
    loops: Vec<LoopCx>,
    mult: u64,
    cost: u64,
    writes: bool,
    me: Option<Proto>,
    depth_left: Option<Value>,
    hands_on: bool,
    self_calls: u32,
    stacks: Option<stacks::Worker>,
    elsewhere: Option<stacks::Away>,
}

pub fn generate(seed: u64, c: &Config) -> Case {
    let mut g = Gen {
        r: Rng::new(seed),
        c,
        m: Module::default(),
        protos: vec![],
        tables: vec![],
        f: Function::default(),
        cur: Function::ENTRY,
        vals: vec![],
        bounds: FxHashMap::default(),
        regions: vec![],
        vars: vec![],
        ptr_slots: vec![],
        classes: FxHashMap::default(),
        headers: vec![],
        loops: vec![],
        mult: 1,
        cost: 0,
        writes: false,
        me: None,
        depth_left: None,
        hands_on: false,
        self_calls: 0,
        stacks: None,
        elsewhere: None,
    };
    g.globals();
    if c.stacks {
        if c.calls && g.r.chance(70) {
            g.function();
        }
        if g.r.chance(75) {
            g.worker();
        }
        if g.r.chance(60) {
            g.away();
        }
    }
    if c.calls {
        for _ in 0..g.r.below(c.functions + 1) {
            g.function();
            if c.idioms && g.r.chance(12) {
                g.twin();
            }
        }
    }
    let entry = g.main();
    let mut mem = vec![0; MEM_SIZE];
    let mut fill = Rng::new(seed ^ 0xfeed);
    for c in mem.chunks_mut(8) {
        let v = match fill.below(4) {
            0 => fill.next(),
            1 => fill.int(64),
            2 => fill.int(32) | fill.int(32) << 32,
            _ => fill.float_bits(false),
        };
        c.copy_from_slice(&v.to_le_bytes());
    }
    Case { module: g.m, entry, mem }
}

const INT_TYS: [Type; 4] = [Type::I64, Type::I32, Type::I8, Type::I16];

impl Gen<'_> {
    fn globals(&mut self) {
        for k in 0..self.r.below(3) {
            let odd = self.c.edges && self.r.chance(30);
            let size = (16 << self.r.below(4)) + if odd { self.r.below(16) as u32 } else { 0 };
            let (wide, most) = (self.r.pick(&[1, 2, 4, 8]), self.r.pick(&[255, 255, 255, 1, 7, 30]));
            let data = (0..size).map(|at| if most == 255 || at % wide == 0 { self.r.next() as u8 & most } else { 0 }).collect();
            let writable = k == 1;
            let align = 1u32 << if odd { self.r.below(3) } else { self.r.range(3, 5) };
            let id = self.m.globals.push(Global { name: format!("t{k}"), data, zeroed: 0, align_log2: align.trailing_zeros() as u8, writable, relocs: vec![] });
            self.tables.push(ConstTable { id, size, align, writable });
        }
    }
    fn vec_ty(&mut self) -> Type {
        loop {
            let s = self.r.pick(&[Type::I8, Type::I16, Type::I32, Type::I32, Type::I64, Type::F32, Type::F64]);
            let bytes = if self.c.tiny_vectors && self.r.chance(15) { self.r.pick(&[2, 4]) } else if self.c.small_vectors && self.r.chance(25) { 8 } else if self.c.wide_vectors && self.r.chance(40) { 64 } else { self.r.pick(&[16, 16, 32]) };
            let t = s.vec(bytes / s.scalar_bytes());
            if (self.c.floats || !s.is_float()) && t.lanes() > 1 && t.lanes().is_power_of_two() && bytes > s.scalar_bytes() {
                return t;
            }
        }
    }
    fn data_ty(&mut self) -> Type {
        let w = [60, if self.c.floats { 20 } else { 0 }, if self.c.vectors { 25 } else { 0 }];
        match self.r.weighted(&w) {
            0 => INT_TYS[self.r.weighted(&[40, 30, 15, 10])],
            1 => self.r.pick(&[Type::F64, Type::F32]),
            _ => self.vec_ty(),
        }
    }
    fn any_ty(&mut self) -> Type {
        if self.r.chance(8) { Type::B1 } else { self.data_ty() }
    }
    fn passed_ty(&mut self) -> Type {
        loop {
            let ty = self.any_ty();
            if ty.bytes() <= Type::MAX_PASSED_BYTES {
                return ty;
            }
        }
    }
    fn widest(&self) -> u32 {
        if self.c.wide_vectors { Type::MAX_BYTES } else { Type::MAX_PASSED_BYTES }
    }
    fn int_ty(&mut self) -> Type {
        INT_TYS[self.r.weighted(&[40, 30, 15, 10])]
    }

    fn b(&mut self) -> Builder<'_> {
        Builder::at(&mut self.f, self.cur)
    }
    fn raw(&mut self, op: Inst) -> Value {
        self.cost += self.mult;
        self.b().ins(op)
    }
    fn ins(&mut self, op: Inst) -> Value {
        let v = self.raw(op);
        self.vals.push((self.f.ty(v), v));
        v
    }
    fn eff(&mut self, op: Inst) {
        self.cost += self.mult;
        self.b().emit(op);
    }
    fn block_with(&mut self, tys: &[Type]) -> Block {
        let b = self.f.add_block();
        for t in tys {
            self.f.add_param(b, *t);
        }
        b
    }
    fn open(&mut self, b: Block) {
        self.cur = b;
        for k in 0..self.f.blocks[b].params.len() {
            let v = self.f.blocks[b].params[k];
            self.vals.push((self.f.ty(v), v));
        }
    }
    fn target(&mut self, b: Block, args: &[Value]) -> Target {
        self.b().target(b, args)
    }
    fn args(&mut self, tys: &[Type]) -> Vec<Value> {
        tys.iter().map(|t| self.val(*t)).collect()
    }
    fn go(&mut self, b: Block) {
        let tys: Vec<Type> = self.f.blocks[b].params.iter().map(|v| self.f.ty(*v)).collect();
        let a = self.args(&tys);
        self.b().jump(b, &a);
    }

    fn iconst(&mut self, ty: Type, v: i64) -> Value {
        self.b().iconst(ty, v)
    }
    fn lanes_const(&mut self, ty: Type, mut f: impl FnMut(&mut Rng) -> u64) -> Value {
        let mut b = vec![];
        for _ in 0..ty.lanes() {
            let v = f(&mut self.r);
            b.extend_from_slice(&v.to_le_bytes()[..ty.scalar_bytes() as usize]);
        }
        self.b().vconst(ty, &b)
    }
    fn constant(&mut self, ty: Type) -> Value {
        let s = ty.scalar();
        if ty.is_vector() {
            let same = self.r.chance(50);
            let first = if s.is_float() { self.r.float_bits(s == Type::F32) } else { self.r.int(s.scalar_bits()) };
            return self.lanes_const(ty, |r| {
                if same {
                    first
                } else if s.is_float() {
                    r.float_bits(s == Type::F32)
                } else {
                    r.int(s.scalar_bits())
                }
            });
        }
        if ty.is_float() {
            let v = self.r.float_bits(ty == Type::F32);
            return self.b().ins(Inst::Fconst(ty, v));
        }
        let v = self.r.int(ty.scalar_bits());
        self.iconst(ty, v as i64)
    }
    fn pick_val(&mut self, ty: Type) -> Option<Value> {
        let recent = if self.c.pressure { 60 } else { 12 };
        let of: Vec<Value> = self.vals.iter().rev().filter(|(t, _)| *t == ty).map(|(_, v)| *v).take(recent).collect();
        if of.is_empty() {
            return None;
        }
        let k = self.r.below(of.len());
        let k = if self.r.chance(60) { k / 2 } else { k };
        Some(of[k])
    }
    fn val(&mut self, ty: Type) -> Value {
        if self.r.chance(88) {
            if let Some(v) = self.pick_val(ty) {
                return v;
            }
            if ty != Type::B1 && self.r.chance(60) {
                if let Some(v) = self.convert_to(ty) {
                    return v;
                }
            }
        }
        if ty == Type::B1 && self.r.chance(70) {
            let t = self.int_ty();
            let (Some(a), b) = (self.pick_val(t), self.r.int(t.scalar_bits())) else { return self.constant(ty) };
            let b = self.iconst(t, b as i64);
            let cc = self.r.pick(Cc::ALL);
            return self.ins(Inst::Cmp(cc, a, b));
        }
        self.constant(ty)
    }
    fn convert_to(&mut self, ty: Type) -> Option<Value> {
        if ty.is_vector() {
            let v = self.pick_val(ty.scalar())?;
            return Some(self.ins(Inst::Splat(ty, v)));
        }
        let from = self.r.pick(&[Type::I64, Type::I32, Type::I8, Type::I16, Type::F64, Type::F32]);
        if from == ty {
            return None;
        }
        let v = self.pick_val(from)?;
        Some(self.convert(v, ty))
    }
    fn convert(&mut self, v: Value, to: Type) -> Value {
        let from = self.f.ty(v);
        let signed = self.r.chance(50);
        let op = match (from.is_float(), to.is_float()) {
            (false, false) if from.scalar_bits() > to.scalar_bits() => CastOp::Trunc,
            (false, false) => if signed { CastOp::Sext } else { CastOp::Zext },
            (false, true) => if signed { CastOp::SiToFp } else { CastOp::UiToFp },
            (true, false) => if signed { CastOp::FpToSi } else { CastOp::FpToUi },
            (true, true) if from.scalar_bits() < to.scalar_bits() => CastOp::FpExt,
            (true, true) => CastOp::FpTrunc,
        };
        self.ins(Inst::Cast(op, to, v))
    }
    fn canon(&mut self, v: Value) -> Value {
        let ty = self.f.ty(v);
        if !ty.is_float() {
            return v;
        }
        let bits = if ty.scalar() == Type::F32 { crate::sem::NAN32 } else { crate::sem::NAN64 };
        let nan = if ty.is_vector() { self.lanes_const(ty, |_| bits) } else { self.b().ins(Inst::Fconst(ty, bits)) };
        let u = self.raw(Inst::Fcmp(Fcc::Uno, v, v));
        self.raw(Inst::Select(u, nan, v))
    }
    fn to_i64(&mut self, v: Value) -> Value {
        let v = self.canon(v);
        let ty = self.f.ty(v);
        if ty.scalar() == Type::B1 && ty.is_vector() {
            let v = self.raw(Inst::Un(UnOp::MoveMask, v));
            return if ty.lanes() > 32 { v } else { self.raw(Inst::Cast(CastOp::Zext, Type::I64, v)) };
        }
        if ty.is_vector() && ty.bytes() < 8 {
            let v = self.raw(Inst::Cast(CastOp::Bitcast, Type::int_of_bytes(ty.bytes()), v));
            return self.raw(Inst::Cast(CastOp::Zext, Type::I64, v));
        }
        if ty.bytes() == 8 {
            return if ty == Type::I64 { v } else { self.raw(Inst::Cast(CastOp::Bitcast, Type::I64, v)) };
        }
        if ty.is_vector() {
            let t = Type::I64.vec(ty.bytes() / 8);
            let v = self.raw(Inst::Cast(CastOp::Bitcast, t, v));
            return self.raw(Inst::Reduce(RedOp::Xor, v));
        }
        let v = if ty == Type::F32 { self.raw(Inst::Cast(CastOp::Bitcast, Type::I32, v)) } else { v };
        let op = if self.r.chance(50) { CastOp::Zext } else { CastOp::Sext };
        self.raw(Inst::Cast(op, Type::I64, v))
    }
    fn mask_const(&mut self, ty: Type, v: u64) -> Value {
        if ty.is_vector() { self.lanes_const(ty, |_| v) } else { self.iconst(ty, v as i64) }
    }

    fn arith(&mut self) {
        let ty = self.data_ty();
        let vector = ty.is_vector();
        if ty.is_float() {
            match self.r.weighted(&[50, 18, 8, 12, 8]) {
                0 => {
                    let op = self.r.pick(&[BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FDiv, BinOp::FMin, BinOp::FMax, BinOp::FCopysign]);
                    let (a, mut b) = (self.val(ty), self.val(ty));
                    if op == BinOp::FCopysign {
                        b = self.canon(b);
                    }
                    self.ins(Inst::Bin(op, a, b));
                }
                1 => {
                    let op = self.r.pick(&[UnOp::FNeg, UnOp::FAbs, UnOp::FSqrt, UnOp::FFloor, UnOp::FCeil, UnOp::FTrunc, UnOp::FRound]);
                    let a = self.val(ty);
                    self.ins(Inst::Un(op, a));
                }
                2 => {
                    let (a, b, c) = (self.val(ty), self.val(ty), self.val(ty));
                    self.ins(Inst::Fma(a, b, c));
                }
                3 => {
                    let (a, b) = (self.val(ty), self.val(ty));
                    let cc = self.r.pick(Fcc::ALL);
                    let c = self.ins(Inst::Fcmp(cc, a, b));
                    if self.r.chance(50) {
                        let (a, b) = if self.r.chance(50) { (a, b) } else { (self.val(ty), self.val(ty)) };
                        self.ins(Inst::Select(c, a, b));
                    }
                }
                _ => {
                    let a = self.val(ty);
                    let a = self.canon(a);
                    let t = Type::int_of_bytes(ty.scalar_bytes());
                    self.ins(Inst::Cast(CastOp::Bitcast, if vector { t.vec(ty.lanes()) } else { t }, a));
                }
            }
            return;
        }
        match self.r.weighted(&[56, 14, 14, 8, 6, 5, if vector { 0 } else { 7 }, if vector { 0 } else { 5 }, if vector { 0 } else { 5 }]) {
            0 => {
                let op = self.r.pick(&BinOp::ALL[..23]);
                let op = if self.r.chance(6) { BinOp::AndNot } else { op };
                if op.is_div() {
                    return self.divide(op, ty);
                }
                let (a, b) = (self.val(ty), self.val(ty));
                self.ins(Inst::Bin(op, a, b));
            }
            1 => {
                let op = self.r.pick(&[UnOp::Neg, UnOp::Not, UnOp::Abs, UnOp::Clz, UnOp::Ctz, UnOp::Popcnt, UnOp::Bswap, UnOp::Bitrev]);
                let a = self.val(ty);
                self.ins(Inst::Un(op, a));
            }
            2 => {
                if ty.scalar() != Type::B1 && self.r.chance(15) {
                    return self.members(ty);
                }
                let (a, b) = (self.val(ty), self.val(ty));
                let cc = self.r.pick(Cc::ALL);
                self.ins(Inst::Cmp(cc, a, b));
            }
            3 => {
                let c = if vector {
                    let (a, b) = (self.val(ty), self.val(ty));
                    let cc = self.r.pick(Cc::ALL);
                    self.ins(Inst::Cmp(cc, a, b))
                } else {
                    self.val(Type::B1)
                };
                let (mut a, b) = (self.val(ty), self.val(ty));
                if vector && self.r.chance(40) {
                    let op = self.r.pick(&[BinOp::Add, BinOp::Or, BinOp::Xor, BinOp::Sub]);
                    let (x, y) = if self.r.chance(50) { (a, b) } else { (b, a) };
                    a = self.raw(Inst::Bin(op, x, y));
                }
                let (a, b) = if self.r.chance(50) { (a, b) } else { (b, a) };
                self.ins(Inst::Select(c, a, b));
            }
            4 => {
                let c = self.val(Type::B1);
                let d = self.val(Type::B1);
                match self.r.below(4) {
                    0 => self.ins(Inst::Un(UnOp::Not, c)),
                    1 => self.ins(Inst::Select(c, d, d)),
                    _ => {
                        let op = self.r.pick(&[BinOp::And, BinOp::Or, BinOp::Xor, BinOp::AndNot]);
                        self.ins(Inst::Bin(op, c, d))
                    }
                };
            }
            5 => {
                let a = self.val(ty);
                let t = if vector {
                    let s = self.r.pick(&[Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64]);
                    if ty.bytes() <= s.scalar_bytes() || !self.c.floats && s.is_float() { ty } else { s.vec(ty.bytes() / s.scalar_bytes()) }
                } else if self.c.floats && ty == Type::I64 {
                    Type::F64
                } else if self.c.floats && ty == Type::I32 {
                    Type::F32
                } else {
                    ty
                };
                self.ins(Inst::Cast(CastOp::Bitcast, t, a));
            }
            6 => {
                let (a, b) = (self.val(ty), self.val(ty));
                let op = self.r.pick(CkOp::ALL);
                let (v, o) = self.b().ins2(Inst::Ovf(op, a, b));
                self.vals.push((ty, v));
                self.vals.push((Type::B1, o));
            }
            7 => {
                for _ in 0..1 + self.r.below(4) {
                    let (a, b, c) = (self.val(Type::I64), self.val(Type::I64), self.val(Type::B1));
                    let subtracts = self.r.chance(50);
                    let (v, o) = self.b().ins2(Inst::Carry(subtracts, a, b, c));
                    self.vals.push((Type::I64, v));
                    self.vals.push((Type::B1, o));
                }
            }
            _ => {
                let (a, b) = (self.val(Type::I64), self.val(Type::I64));
                let s = self.r.chance(50);
                let (l, h) = self.b().ins2(Inst::MulWide(s, a, b));
                self.vals.push((Type::I64, l));
                self.vals.push((Type::I64, h));
            }
        }
    }
    fn divide(&mut self, op: BinOp, ty: Type) {
        let bits = ty.scalar_bits();
        let a = self.val(ty);
        let b = self.val(ty);
        let signed = matches!(op, BinOp::SDiv | BinOp::SRem);
        let b = match self.r.below(4) {
            0 | 1 => {
                let mut v = self.r.int(bits);
                if v == 0 || signed && v == crate::sem::mask(bits) {
                    v = 7;
                }
                self.mask_const(ty, v)
            }
            2 if self.c.traps && !ty.is_vector() && !signed => {
                let z = self.iconst(ty, 0);
                let c = self.raw(Inst::Cmp(Cc::Ne, b, z));
                self.eff(Inst::Check(c, TrapCode::DivZero));
                b
            }
            _ => {
                let m = self.mask_const(ty, crate::sem::mask(bits) >> 1);
                let b = if signed { self.raw(Inst::Bin(BinOp::And, b, m)) } else { b };
                let one = self.mask_const(ty, 1);
                self.raw(Inst::Bin(BinOp::Or, b, one))
            }
        };
        self.ins(Inst::Bin(op, a, b));
    }
    fn hardware_digest(&mut self) {
        let words = Type::I32.vec(4);
        if self.r.chance(15) {
            let op = self.r.pick(machine_hashes());
            let (a, b, c) = (self.val(op.words()), self.val(op.words()), self.val(op.words()));
            self.ins(Inst::Sha(op, a, b, c));
            return;
        }
        let all = [Type::I32, Type::I64, words, Type::I64.vec(2), Type::I64.vec(4), Type::I8.vec(16), Type::I8.vec(32), Type::I64.vec(8), Type::I8.vec(64), Type::I32.vec(8), Type::I32.vec(16), Type::F32.vec(4), Type::F32.vec(8), Type::F32.vec(16), Type::F64.vec(2), Type::F64.vec(4), Type::F64.vec(8)];
        let widest = self.widest();
        let fits = |op: DigestOp| all.into_iter().filter(move |t| t.bytes() <= widest && machine_knows(op, *t));
        let known: Vec<DigestOp> = DigestOp::ALL.iter().copied().filter(|op| fits(*op).next().is_some()).collect();
        let op = self.r.pick(&known);
        let fit: Vec<Type> = fits(op).collect();
        let ty = self.r.pick(&fit);
        let a = self.val(ty);
        let b = if op == DigestOp::PackLanes { self.lane_mask(ty.mask(), 2) } else { self.val(ty) };
        let made = self.ins(Inst::Digest(op, a, b));
        if matches!(op, DigestOp::MulLow52 | DigestOp::MulHigh52) && self.r.chance(80) {
            let more = self.val(ty);
            self.ins(Inst::Bin(BinOp::Add, more, made));
        }
    }
    fn members(&mut self, ty: Type) {
        let x = self.val(ty);
        let (cc, op) = self.r.pick(&[(Cc::Eq, BinOp::Or), (Cc::Ne, BinOp::And)]);
        let (from, spread) = (self.r.pick(&[-70i64, -9, 0, 40, 100]), self.r.pick(&[8usize, 40, 90]));
        let mut all = None;
        for _ in 0..3 + self.r.below(4) {
            let k = from + self.r.below(spread) as i64;
            let k = if ty.is_vector() {
                let lane = &k.to_le_bytes()[..ty.scalar_bytes() as usize];
                let c = self.f.consts.push(lane.repeat(ty.lanes() as usize).into());
                self.raw(Inst::Vconst(ty, c))
            } else {
                self.iconst(ty, (k << (64 - ty.scalar_bits())) >> (64 - ty.scalar_bits()))
            };
            let c = self.raw(Inst::Cmp(cc, x, k));
            all = Some(match all {
                None => c,
                Some(all) => self.ins(Inst::Bin(op, all, c)),
            });
        }
    }
    fn vector_op(&mut self) {
        if self.c.masks && self.r.chance(50) {
            return self.masks();
        }
        let ty = self.vec_ty();
        let s = ty.scalar();
        let a = self.val(ty);
        match self.r.below(9) {
            0 => {
                let v = self.val(s);
                self.ins(Inst::Splat(ty, v));
            }
            1 => {
                let l = self.r.below(ty.lanes() as usize) as u8;
                self.ins(Inst::Extract(a, l));
            }
            2 => {
                let l = self.r.below(ty.lanes() as usize) as u8;
                let v = self.val(s);
                self.ins(Inst::Insert(a, v, l));
            }
            3 if self.r.chance(30) => {
                let n = ty.lanes() as usize;
                let zeros = self.f.consts.push(vec![0; ty.bytes() as usize].into());
                let zeros = self.raw(Inst::Vconst(ty, zeros));
                let first = self.r.chance(50);
                let group = 1 << self.r.below(n.ilog2() as usize);
                let (kind, by) = (self.r.below(3), self.r.below(n / group));
                let mut idx = vec![0; n];
                for (k, lanes) in idx.chunks_mut(group).enumerate() {
                    let from = match kind {
                        0 => k + by,
                        1 => k ^ by,
                        _ => self.r.below(n / group),
                    };
                    let zero = from >= n / group || self.r.chance(25);
                    let start = from % (n / group) * group + if zero == first { 0 } else { n };
                    lanes.iter_mut().enumerate().for_each(|(j, l)| *l = (start + j) as u8);
                }
                let c = self.f.consts.push(idx.into());
                let (x, y) = if first { (zeros, a) } else { (a, zeros) };
                self.ins(Inst::Shuffle(x, y, c));
            }
            3 | 4 => {
                let b = self.val(ty);
                let n = ty.lanes() as usize;
                let out = match self.r.below(4) {
                    0 if n > 2 && (n / 2) as u32 * ty.scalar_bytes() >= if self.c.tiny_vectors { 2 } else { 8 } && (self.c.small_vectors || ty.bytes() >= 32) => n / 2,
                    1 if ty.bytes() < self.widest() => n * 2,
                    _ => n,
                };
                let k = self.r.below(6);
                let base = self.r.below(n);
                let idx: Box<[u8]> = (0..out)
                    .map(|i| match k {
                        0 => i % n,
                        1 => n - 1 - i % n,
                        2 => i / 2 + (i % 2) * n,
                        3 => (i + base) % (2 * n),
                        4 => base,
                        _ => self.r.below(2 * n),
                    } as u8)
                    .collect();
                let c = self.f.consts.push(idx);
                if s.is_int() && self.r.chance(25) {
                    let mut places = self.f.consts[c].clone();
                    if self.r.chance(30) {
                        places.reverse();
                    }
                    let other = self.f.consts.push(places);
                    let parts = [(a, c), (b, other)].map(|(x, c)| self.raw(Inst::Shuffle(x, x, c)));
                    let op = self.r.pick(&[BinOp::And, BinOp::AndNot]);
                    self.ins(Inst::Bin(op, parts[0], parts[1]));
                    return;
                }
                self.ins(Inst::Shuffle(a, b, c));
            }
            5 => {
                let op = if s.is_float() { self.r.pick(&[RedOp::FAdd, RedOp::FMin, RedOp::FMax]) } else { self.r.pick(&RedOp::ALL[..9]) };
                self.ins(Inst::Reduce(op, a));
            }
            6 => {
                let a = self.canon(a);
                self.ins(Inst::Un(UnOp::MoveMask, a));
            }
            7 if self.c.digests && self.r.chance(40) => self.hardware_digest(),
            7 => {
                let t = Type::I8.vec(self.r.pick(if self.c.wide_vectors { &[16, 32, 64] } else { &[16, 32] }));
                let (a, b) = (self.val(t), self.val(t));
                if self.r.chance(50) {
                    self.ins(Inst::ShuffleBytes(a, b));
                    return;
                }
                let turned = self.r.below(16);
                let places: Vec<u8> = (0..t.lanes() as usize).map(|k| if self.r.chance(80) { (k + turned) as u8 & 127 } else { self.r.below(128) as u8 }).collect();
                let cleared: Vec<bool> = (0..places.len()).map(|k| if turned % 2 == 0 { k % 16 < turned } else { self.r.chance(50) }).collect();
                let strays = self.r.chance(20);
                let parts = [false, true].map(|second| {
                    let mask: Vec<u8> = (0..places.len()).map(|k| if cleared[k] == second || strays && self.r.chance(5) { places[k] } else { 128 | places[k] }).collect();
                    let c = self.f.consts.push(mask.into());
                    let mask = self.raw(Inst::Vconst(t, c));
                    self.raw(Inst::ShuffleBytes(if second { b } else { a }, mask))
                });
                let op = self.r.pick(&[BinOp::Or, BinOp::Or, BinOp::Xor]);
                self.ins(Inst::Bin(op, parts[0], parts[1]));
            }
            _ => {
                let to = self.r.pick(&[Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64]);
                let t = to.vec(ty.lanes());
                let min = if self.c.tiny_vectors { 2 } else if self.c.small_vectors { 8 } else { 16 };
                if to == s || t.bytes() > self.widest() || t.bytes() < min || !self.c.floats && to.is_float() {
                    return;
                }
                if s.is_int() && to.is_int() && to.bytes() > s.bytes() && self.r.chance(25) {
                    let b = self.val(ty);
                    let parts = [a, b].map(|x| self.raw(Inst::Cast(CastOp::Sext, t, x)));
                    let op = self.r.pick(&[BinOp::And, BinOp::AndNot]);
                    self.ins(Inst::Bin(op, parts[0], parts[1]));
                    return;
                }
                self.convert(a, t);
            }
        }
    }

    fn bounded(&mut self, count: u64) -> Option<(Value, bool)> {
        if count == 0 {
            return None;
        }
        let known: Vec<Value> = self.vals.iter().filter(|(t, v)| *t == Type::I64 && self.bounds.get(v).is_some_and(|b| b.0 < count)).map(|(_, v)| *v).collect();
        if !known.is_empty() && self.r.chance(75) {
            let v = self.r.pick(&known);
            return Some((v, self.bounds[&v].1));
        }
        let x = self.val(Type::I64);
        let pow = (count + 1).next_power_of_two() / 2;
        let (v, max, valid) = match self.r.below(5) {
            0 if count.is_power_of_two() || pow > 1 => {
                let m = self.iconst(Type::I64, pow as i64 - 1);
                (self.raw(Inst::Bin(BinOp::And, x, m)), pow - 1, true)
            }
            1 => {
                let m = self.iconst(Type::I64, count as i64);
                (self.raw(Inst::Bin(BinOp::URem, x, m)), count - 1, true)
            }
            2 if self.c.traps => {
                let m = self.iconst(Type::I64, count as i64);
                let small = if self.r.chance(85) { pow - 1 } else { 2 * pow - 1 };
                let small = self.iconst(Type::I64, small as i64);
                let x = if self.r.chance(95) { self.raw(Inst::Bin(BinOp::And, x, small)) } else { x };
                let c = self.raw(Inst::Cmp(Cc::Ult, x, m));
                self.eff(Inst::Check(c, TrapCode::Bounds));
                return Some((x, false));
            }
            _ => {
                let m = self.iconst(Type::I64, count as i64 - 1);
                (self.raw(Inst::Bin(BinOp::UMin, x, m)), count - 1, true)
            }
        };
        self.bounds.insert(v, (max, true));
        self.vals.push((Type::I64, v));
        if self.r.chance(15) {
            let m = self.iconst(Type::I64, max as i64);
            let c = self.raw(Inst::Cmp(Cc::Ule, v, m));
            self.eff(Inst::Assume(c));
        }
        Some((v, valid))
    }
    fn region(&mut self, write: bool, min: u32) -> Option<Region> {
        let ok: Vec<Region> = self.regions.iter().filter(|r| (!write || r.writable) && r.size >= min).copied().collect();
        if ok.is_empty() { None } else { Some(self.r.pick(&ok)) }
    }
    fn base(&mut self, r: Region) -> Value {
        if let Some(&(s, _)) = self.ptr_slots.iter().find(|(_, q)| q.ptr == r.ptr) {
            if self.r.chance(30) {
                let p = self.raw(Inst::SlotAddr(s, 0));
                let align = Mem::natural(Type::PTR);
                return self.raw(Inst::Load(Type::PTR, p, 0, align));
            }
        }
        r.ptr
    }
    fn place(&mut self, r: Region, bytes: u32, align: u32) -> (Value, i32, u32, bool) {
        let base = self.base(r);
        if self.r.chance(4) {
            let size = 1 + self.r.below(16) as u32;
            let n = self.r.below((r.size / size) as usize + 1) as i64;
            let n = self.iconst(Type::I64, n);
            self.eff(Inst::Valid(base, n, size));
        }
        let align = align.min(r.align);
        let last = (r.size - bytes) / align;
        if self.r.chance(45) || last == 0 {
            let off = self.r.below(last as usize + 1) as u32 * align;
            if self.r.chance(20) {
                let part = self.r.below(off as usize + 1) as i32;
                let p = self.raw(Inst::Addr { base, index: Value::NONE, scale: 1, disp: part });
                return (p, off as i32 - part, align, true);
            }
            return (base, off as i32, align, true);
        }
        let scale = align * self.r.pick(&[1, 1, 1, 2, 3]);
        let scale = if scale > last * align { align } else { scale };
        let disp = if self.r.chance(30) { self.r.below(last as usize) as u32 * align } else { 0 };
        let scale = if scale > last * align - disp { align } else { scale };
        let count = (last * align - disp) / scale + 1;
        let Some((ix, valid)) = self.bounded(count as u64) else { return (base, 0, align, true) };
        let split = if self.r.chance(50) { disp as i32 } else { 0 };
        let p = self.raw(Inst::Addr { base, index: ix, scale, disp: split });
        (p, disp as i32 - split, align, valid)
    }
    fn mem_attr(&mut self, r: Region, align: u32, valid: bool, load: bool) -> Mem {
        let mut m = Mem::align(if self.r.chance(85) { align } else { 1 });
        if load && r.constant && self.r.chance(40) {
            m = m.with(Mem::INVARIANT);
        }
        if load && valid && self.r.chance(30) {
            m = m.with(Mem::DEREF);
        }
        let header = self.headers.contains(&r.group);
        if header == load && self.r.chance(if load { 80 } else { 50 }) {
            m = m.with(if load { Mem::HEADER } else { Mem::PLAIN });
        }
        if self.r.chance(2) {
            m = m.with(Mem::VOLATILE);
            self.writes = true;
        }
        if let Some(a) = self.classes.get(&r.group) {
            if self.r.chance(80) {
                m = m.alias(*a);
            }
        }
        m
    }
    fn mem_ty(&mut self) -> Type {
        self.data_ty()
    }
    fn load(&mut self) {
        let ty = self.mem_ty();
        let Some(r) = self.region(false, ty.bytes()) else { return };
        let al = if self.r.chance(85) { ty.bytes() } else { 1 << self.r.below(4) };
        let (p, off, align, valid) = self.place(r, ty.bytes(), al);
        let m = self.mem_attr(r, align, valid, true);
        self.ins(Inst::Load(ty, p, off, m));
    }
    fn wrote(&mut self, r: Region) {
        self.writes |= !r.local;
    }
    fn store(&mut self) {
        let ty = self.mem_ty();
        let Some(r) = self.region(true, ty.bytes()) else { return };
        let v = self.val(ty);
        let v = self.canon(v);
        let al = if self.r.chance(85) { ty.bytes() } else { 1 << self.r.below(4) };
        let (p, off, align, valid) = self.place(r, ty.bytes(), al);
        let mut m = self.mem_attr(r, align, valid, false);
        if ty.is_vector() && align == ty.bytes() && ty.bytes() >= 16 && m.align_log2 == align.trailing_zeros() as u8 && self.r.chance(3) {
            m = m.with(Mem::NONTEMPORAL);
        }
        self.eff(Inst::Store(v, p, off, m));
        self.wrote(r);
    }
    fn var(&mut self) {
        if self.vars.is_empty() {
            return;
        }
        let (s, off, ty) = self.r.pick(&self.vars.clone());
        let p = self.raw(Inst::SlotAddr(s, 0));
        if self.r.chance(50) {
            let v = self.val(ty);
            self.eff(Inst::Store(v, p, off, Mem::natural(ty)));
        } else {
            self.ins(Inst::Load(ty, p, off, Mem::natural(ty)));
        }
    }
    fn bulk(&mut self) {
        let Some(d) = self.region(true, 8) else { return };
        let Some(s) = self.region(false, 8) else { return };
        let half = d.size.min(s.size) / 2;
        let n = self.r.range(0, half as usize) as u32;
        let len = if self.r.chance(50) {
            self.iconst(Type::I64, n as i64)
        } else {
            let Some((v, _)) = self.bounded(half as u64 + 1) else { return };
            v
        };
        self.cost += self.mult * half as u64 / 8;
        let at = |g: &mut Self, r: Region, off: u32| if off == 0 { r.ptr } else { g.raw(Inst::Addr { base: r.ptr, index: Value::NONE, scale: 1, disp: off as i32 }) };
        match self.r.below(6) {
            0 | 1 => {
                let (dp, sp) = if d.group == s.group {
                    let same_region = d.ptr == s.ptr;
                    if !same_region {
                        let (dp, sp) = (at(self, d, 0), at(self, s, 0));
                        self.eff(Inst::MemMove(dp, sp, len, 0));
                        self.wrote(d);
                        return;
                    }
                    let (dp, sp) = (at(self, d, d.size / 2), at(self, s, 0));
                    if self.r.chance(50) { (dp, sp) } else { (sp, dp) }
                } else {
                    (at(self, d, 0), at(self, s, 0))
                };
                self.eff(Inst::MemCopy(dp, sp, len, 0));
                self.wrote(d);
            }
            2 => {
                let k = self.r.below(d.size as usize / 2) as u32;
                let j = self.r.below(s.size as usize / 2) as u32;
                let (dp, sp) = (at(self, d, k), at(self, s, j));
                self.eff(Inst::MemMove(dp, sp, len, 0));
                self.wrote(d);
            }
            3 => {
                let b = self.val(Type::I8);
                let dp = at(self, d, 0);
                let al = if self.r.chance(50) { d.align.trailing_zeros() as u8 } else { 0 };
                self.eff(Inst::MemSet(dp, b, len, al));
                self.wrote(d);
            }
            4 => {
                self.ins(Inst::MemEq(d.ptr, s.ptr, len));
            }
            _ => {
                let v = self.raw(Inst::MemCmp(d.ptr, s.ptr, len));
                let z = self.iconst(Type::I32, 0);
                let cc = self.r.pick(&[Cc::Slt, Cc::Eq, Cc::Sgt, Cc::Sle]);
                self.ins(Inst::Cmp(cc, v, z));
            }
        }
    }
    fn atomic(&mut self) {
        let ty = self.r.pick(&[Type::I64, Type::I32, Type::I8, Type::I16]);
        let Some(r) = self.region(true, 8) else { return };
        let (p, off, align, _) = self.place(r, ty.bytes(), ty.bytes());
        if align < ty.bytes() {
            return;
        }
        let p = if off == 0 { p } else { self.raw(Inst::Addr { base: p, index: Value::NONE, scale: 1, disp: off }) };
        let o = self.r.pick(Order::ALL);
        self.writes = true;
        match self.r.below(5) {
            0 => {
                self.ins(Inst::AtomicLoad(ty, p, if matches!(o, Order::Release | Order::AcqRel) { Order::Acquire } else { o }));
            }
            1 => {
                let v = self.val(ty);
                self.eff(Inst::AtomicStore(v, p, if matches!(o, Order::Acquire | Order::AcqRel) { Order::Release } else { o }));
            }
            2 => {
                let v = self.val(ty);
                let op = self.r.pick(RmwOp::OF_PROCESSORS);
                self.ins(Inst::AtomicRmw(op, p, v, o));
            }
            3 => {
                let e = if self.r.chance(50) { self.raw(Inst::AtomicLoad(ty, p, Order::Relaxed)) } else { self.val(ty) };
                let v = self.val(ty);
                let (a, b) = self.b().ins2(Inst::CmpXchg(p, e, v, o));
                self.vals.push((ty, a));
                self.vals.push((Type::B1, b));
            }
            _ => self.eff(Inst::Fence(o)),
        }
    }
    fn check(&mut self) {
        match self.r.below(4) {
            0 | 1 => {
                let ty = self.int_ty();
                let (mut a, mut b) = (self.val(ty), self.val(ty));
                if self.r.chance(88) {
                    let k = self.iconst(ty, ty.scalar_bits() as i64 / 2 + 1);
                    a = self.raw(Inst::Bin(BinOp::LShr, a, k));
                    b = self.raw(Inst::Bin(BinOp::LShr, b, k));
                }
                let op = self.r.pick(&[CkOp::SAdd, CkOp::UAdd, CkOp::SSub, CkOp::SMul, CkOp::UMul, CkOp::USub]);
                if op == CkOp::USub && self.r.chance(90) {
                    let hi = self.raw(Inst::Bin(BinOp::UMax, a, b));
                    let lo = self.raw(Inst::Bin(BinOp::UMin, a, b));
                    (a, b) = (hi, lo);
                }
                self.ins(Inst::Ck(op, a, b));
            }
            _ => {
                let c = self.val(Type::B1);
                let t = Type::I64;
                let x = self.val(t);
                let m = self.iconst(t, 63);
                let x = self.raw(Inst::Bin(BinOp::And, x, m));
                let lim = self.r.range(1, 62) as i64;
                let k = self.iconst(t, lim);
                let ok = self.raw(Inst::Cmp(Cc::Ne, x, k));
                let c = if self.r.chance(20) { self.raw(Inst::Bin(BinOp::Or, ok, c)) } else { ok };
                let code = self.r.pick(&[TrapCode::Assert, TrapCode::Expect, TrapCode::Cast, TrapCode::Shift]);
                self.eff(Inst::Check(c, code));
                if self.r.chance(30) {
                    self.eff(Inst::Assume(c));
                }
            }
        }
    }

    fn call_args(&mut self, p: &Proto) -> Option<Vec<Value>> {
        let mut used: Vec<(u32, bool, bool)> = vec![];
        let mut args = vec![];
        for (k, sp) in p.sig.params.iter().enumerate() {
            let Some(rp) = p.regions[k] else {
                if p.recursive && k == 0 {
                    let own = self.me.as_ref().is_some_and(|m| m.id == p.id);
                    args.push(if own {
                        let one = self.iconst(Type::I64, 1);
                        let d = self.depth_left.unwrap();
                        self.raw(Inst::Bin(BinOp::Sub, d, one))
                    } else {
                        let k = self.r.below(4) as i64;
                        self.iconst(Type::I64, k)
                    });
                } else {
                    args.push(self.val(sp.ty));
                }
                continue;
            };
            let shared_global = |r: &Region| r.group < 100 && !r.constant;
            let ok: Vec<Region> = self
                .regions
                .iter()
                .filter(|r| r.size >= rp.size && r.align >= rp.align && (r.writable || !rp.writable) && !shared_global(r) && !self.headers.contains(&r.group))
                .filter(|r| used.iter().all(|(g, ex, w)| *g != r.group || !(*ex || rp.exclusive) && (*w == rp.writable || r.constant)))
                .copied()
                .collect();
            if ok.is_empty() {
                return None;
            }
            let r = self.r.pick(&ok);
            used.push((r.group, rp.exclusive, rp.writable));
            let slack = (r.size - rp.size) / rp.align;
            let off = if self.r.chance(30) { self.r.below(slack as usize + 1) as u32 * rp.align } else { 0 };
            args.push(if off == 0 { r.ptr } else { self.raw(Inst::Addr { base: r.ptr, index: Value::NONE, scale: 1, disp: off as i32 }) });
            if rp.writable {
                self.wrote(r);
            }
        }
        Some(args)
    }
    fn callable(&mut self, fallible: bool) -> Option<Proto> {
        let room = self.c.dynamic.saturating_sub(self.cost) / self.mult;
        let mut ok: Vec<Proto> = self.protos.iter().filter(|p| p.sig.errs.is_some() == fallible && p.cost < room).cloned().collect();
        if let (Some(me), true) = (&self.me, self.self_calls == 0 && self.mult == 1) {
            if me.recursive && me.sig.errs.is_some() == fallible {
                ok.push(me.clone());
            }
        }
        if ok.is_empty() {
            return None;
        }
        let k = self.r.below(ok.len());
        let p = ok.swap_remove(k);
        if self.me.as_ref().is_some_and(|m| m.id == p.id) {
            self.self_calls += 1;
        }
        Some(p)
    }
    fn sig_id(&mut self, s: &Sig) -> SigId {
        let known = self.m.sigs.iter_enumerated().find(|(_, x)| *x == s).map(|(i, _)| i);
        known.unwrap_or_else(|| self.m.sigs.push(s.clone()))
    }
    fn callee(&mut self, p: &Proto) -> Callee {
        self.cost += self.mult * p.cost;
        self.writes |= p.writes;
        if self.r.chance(80) {
            return Callee::Func(p.id);
        }
        let s = self.sig_id(&p.sig);
        let v = if self.r.chance(50) {
            self.raw(Inst::FuncAddr(p.id))
        } else {
            let places = if self.r.chance(50) { self.r.pick(&[2, 4, 8, 32]) } else { 1 };
            let mut m = Mem::natural(Type::PTR);
            let mut a = if self.r.chance(30) {
                let slot = self.b().slot(8 * places, 8);
                let a = self.raw(Inst::SlotAddr(slot, 0));
                let to = self.raw(Inst::FuncAddr(p.id));
                (0..places).for_each(|k| self.eff(Inst::Store(to, a, 8 * k as i32, m)));
                a
            } else {
                m = m.with(Mem::INVARIANT);
                let relocs = (0..places).map(|k| (8 * k, Sym::Func(p.id), 0)).collect();
                let g = Global { name: format!("fp{}", self.m.globals.len()), data: vec![0; 8 * places as usize], zeroed: 0, align_log2: 3, writable: false, relocs };
                let g = self.m.globals.push(g);
                self.raw(Inst::GlobalAddr(g, 0))
            };
            if places > 1 {
                let (k, most) = (self.val(Type::I64), self.iconst(Type::I64, places as i64 - 1));
                let index = self.raw(Inst::Bin(BinOp::And, k, most));
                a = self.raw(Inst::Addr { base: a, index, scale: 8, disp: 0 });
            }
            self.raw(Inst::Load(Type::PTR, a, 0, m))
        };
        Callee::Indirect(v, s)
    }
    fn self_guard(&mut self, p: &Proto) -> Option<(Block, usize)> {
        if self.me.as_ref().is_none_or(|m| m.id != p.id) {
            return None;
        }
        let d = self.depth_left.unwrap();
        let z = self.iconst(Type::I64, 0);
        let c = self.raw(Inst::Cmp(Cc::Ne, d, z));
        let (then, join) = (self.f.add_block(), self.f.add_block());
        self.b().br(c, then, &[], join, &[]);
        let mark = self.vals.len();
        self.cur = then;
        Some((join, mark))
    }
    fn end_guard(&mut self, g: Option<(Block, usize)>, live: bool) {
        if let Some((join, mark)) = g {
            if live {
                self.b().jump(join, &[]);
            }
            self.vals.truncate(mark);
            self.cur = join;
        }
    }
    fn call(&mut self) {
        let Some(p) = self.callable(false) else { return };
        let g = self.self_guard(&p);
        if let Some(args) = self.call_args(&p) {
            let c = self.callee(&p);
            let rs = self.b().call(c, &p.sig.rets, &args);
            for (t, v) in p.sig.rets.iter().zip(rs) {
                self.vals.push((*t, v));
            }
        }
        self.end_guard(g, true);
    }
    fn invoke(&mut self, depth: usize) -> bool {
        let Some(p) = self.callable(true) else { return true };
        let g = self.self_guard(&p);
        let live = match self.call_args(&p) {
            Some(args) => self.invoke_with(&p, args, depth),
            None => true,
        };
        let guarded = g.is_some();
        self.end_guard(g, live);
        live || guarded
    }
    fn invoke_with(&mut self, p: &Proto, args: Vec<Value>, depth: usize) -> bool {
        let callee = self.callee(p);
        let extra: Vec<Type> = (0..self.r.below(3)).map(|_| self.any_ty()).collect();
        let ex2: Vec<Type> = (0..self.r.below(2)).map(|_| self.any_ty()).collect();
        let (a1, a2) = (self.args(&extra), self.args(&ex2));
        let ok = self.block_with(&[&p.sig.rets[..], &extra].concat());
        let err = self.block_with(&[&p.sig.errs.clone().unwrap()[..], &ex2].concat());
        self.f.blocks[err].cold = self.r.chance(60);
        let ok_t = self.target(ok, &a1);
        let err_t = self.target(err, &a2);
        let args = self.b().list(&args);
        self.b().term(Term::Invoke { callee, args, ok: ok_t, err: err_t });
        let leave = self.r.chance(35);
        self.arms(&[ok, err], depth, |g, k| if k == 1 && leave { g.leave() } else { true })
    }
    fn arms(&mut self, blocks: &[Block], depth: usize, mut pre: impl FnMut(&mut Self, usize) -> bool) -> bool {
        let tys: Vec<Type> = (0..self.r.weighted(&[25, 40, 25, 10])).map(|_| self.any_ty()).collect();
        let join = self.block_with(&tys);
        let mark = self.vals.len();
        let mut live = false;
        let before = self.cost;
        let mut most = before;
        for (k, &b) in blocks.iter().enumerate() {
            self.cost = before;
            self.open(b);
            let n = self.r.below(4);
            if pre(self, k) && self.body(n, depth + 1) {
                self.go(join);
                live = true;
            }
            most = most.max(self.cost);
            self.vals.truncate(mark);
        }
        self.cost = most;
        if live {
            self.open(join);
        } else {
            let last = self.f.blocks.len() as u32 - 1;
            if join.0 == last && tys.is_empty() {
                self.f.blocks.raw.pop();
            } else {
                self.f.blocks[join].term = Term::Unreachable;
            }
        }
        live
    }
    fn leave(&mut self) -> bool {
        if let Some(turn) = self.stacks.and_then(|w| w.turn) {
            self.go(turn);
            return false;
        }
        match self.r.weighted(&[60, 30, if self.c.traps { 4 } else { 0 }, if self.f.sig.conv == Conv::Chain { 200 } else { 40 }]) {
            1 if self.f.sig.errs.is_some() => {
                let tys = self.f.sig.errs.clone().unwrap();
                let a = self.args(&tys);
                self.b().fail(&a);
            }
            2 => {
                let code = self.r.pick(TrapCode::ALL);
                self.b().term(Term::Trap(code));
            }
            3 if self.tail_call() => {}
            _ => {
                let tys = self.f.sig.rets.clone();
                let a = self.args(&tys);
                self.b().ret(&a);
            }
        }
        false
    }
    fn tail_call(&mut self) -> bool {
        if self.f.attrs.own_stack {
            return false;
        }
        let room = self.c.dynamic.saturating_sub(self.cost) / self.mult;
        let ok: Vec<Proto> = self.protos.iter().filter(|p| p.sig.rets == self.f.sig.rets && p.sig.errs == self.f.sig.errs && p.sig.conv == self.f.sig.conv && p.cost < room).cloned().collect();
        if ok.is_empty() {
            return false;
        }
        let k = if self.hands_on { (0..ok.len()).max_by_key(|k| ok[*k].sig.params.len()).unwrap() } else { self.r.below(ok.len()) };
        let p = &ok[k];
        let kept = self.regions.clone();
        self.regions.retain(|r| !r.local);
        let args = self.call_args(p);
        self.regions = kept;
        let Some(args) = args else { return false };
        let c = self.callee(p);
        let l = self.b().list(&args);
        self.b().term(Term::TailCall(c, l));
        true
    }

    fn branch(&mut self, depth: usize) -> bool {
        let c = self.val(Type::B1);
        let (t, e) = (self.f.add_block(), self.f.add_block());
        let hint = self.r.pick(&[Hint::None, Hint::None, Hint::Likely, Hint::Unlikely]);
        let (then, els) = (self.target(t, &[]), self.target(e, &[]));
        self.b().term(Term::Br { cond: c, then, els, hint });
        let exits = self.r.chance(20);
        let known = self.r.chance(10);
        let brk = !self.loops.is_empty() && self.r.chance(35);
        self.arms(&[t, e], depth, |g, k| {
            if k == 0 && known {
                g.eff(Inst::Assume(c));
            }
            if k == 0 && brk {
                return g.escape();
            }
            if k == 0 && exits { g.leave() } else { true }
        })
    }
    fn escape(&mut self) -> bool {
        let l = self.r.below(self.loops.len());
        let l = if self.r.chance(75) { self.loops.len() - 1 } else { l };
        let (b, tys) = if self.r.chance(60) { (self.loops[l].exit, self.loops[l].exit_tys.clone()) } else { (self.loops[l].latch, self.loops[l].latch_tys.clone()) };
        let a = self.args(&tys);
        self.b().jump(b, &a);
        false
    }
    fn switch(&mut self, depth: usize) -> bool {
        let ty = self.int_ty();
        let v = self.val(ty);
        let m = self.iconst(ty, 7);
        let v = if self.r.chance(80) { self.raw(Inst::Bin(BinOp::And, v, m)) } else { v };
        let n = self.r.range(1, 4);
        let blocks: Vec<Block> = (0..n).map(|_| self.f.add_block()).collect();
        let stride = self.r.pick(&[1, 1, 1, 2, -1, 1000]);
        let mut cases = vec![];
        for k in 0..self.r.range(1, 7) {
            let b = self.r.pick(&blocks);
            let t = self.target(b, &[]);
            let c = k as i64 * stride;
            let c = crate::sem::sx(c as u64, ty.scalar_bits());
            if cases.iter().all(|(x, _)| *x != c) {
                cases.push((c, t));
            }
        }
        let default = self.target(blocks[0], &[]);
        let used: Vec<Block> = blocks.iter().copied().filter(|b| *b == blocks[0] || cases.iter().any(|(_, t): &(i64, Target)| t.block == *b)).collect();
        for b in &blocks {
            if !used.contains(b) {
                self.f.blocks[*b].term = Term::Unreachable;
            }
        }
        let cases = self.f.cases.extend(cases);
        self.b().term(Term::Switch { val: v, cases, default });
        self.arms(&used, depth, |_, _| true)
    }
    fn trip_count(&mut self, max: u64) -> (Value, u64) {
        let n = self.r.range(1, max as usize) as u64;
        if self.r.chance(50) {
            return (self.iconst(Type::I64, n as i64), n);
        }
        let x = self.val(Type::I64);
        let m = n.next_power_of_two().max(2) - 1;
        let k = self.iconst(Type::I64, m as i64);
        (self.raw(Inst::Bin(BinOp::And, x, k)), m)
    }
    fn looped(&mut self, depth: usize) -> bool {
        let room = self.c.dynamic.saturating_sub(self.cost) / self.mult;
        if room < 60 {
            return true;
        }
        let max = (room / 40).clamp(1, 12);
        let (n, bound) = self.trip_count(max);
        let step = self.r.pick(&[1, 1, 1, 2, 3]);
        let down = self.r.chance(20);
        let rotated = !down && self.r.chance(35);
        let accs: Vec<Type> = (0..self.r.below(4)).map(|_| self.any_ty()).collect();
        let exit_tys: Vec<Type> = (0..self.r.below(3)).map(|_| self.any_ty()).collect();
        let head_tys = [&[Type::I64][..], &accs].concat();
        let head = self.block_with(&head_tys);
        let latch = self.block_with(&accs);
        let exit = self.block_with(&exit_tys);
        let zero = self.iconst(Type::I64, 0);
        let start = if down { n } else { zero };
        let mut a = vec![start];
        a.extend(self.args(&accs));
        self.b().jump(head, &a);
        let mark = self.vals.len();
        let outer = self.mult;
        self.mult = outer * (bound + 1);
        self.open(head);
        let i = self.f.blocks[head].params[0];
        let most = match (down, rotated) {
            (true, _) => bound,
            (_, true) => bound.saturating_sub(1),
            _ => bound.saturating_sub(1) + step as u64,
        };
        self.bounds.insert(i, (most, true));
        if !rotated {
            let c = if down { self.raw(Inst::Cmp(Cc::Ne, i, zero)) } else { self.raw(Inst::Cmp(Cc::Ult, i, n)) };
            let body = self.f.add_block();
            let ea = self.args(&exit_tys);
            self.b().br(c, body, &[], exit, &ea);
            self.cur = body;
            if !down && bound > 0 && self.r.chance(80) {
                let z = self.iconst(Type::I64, 0);
                let j = self.raw(Inst::Bin(BinOp::Add, i, z));
                self.bounds.insert(j, (bound - 1, false));
                self.vals.push((Type::I64, j));
            }
        }
        self.loops.push(LoopCx { exit, exit_tys: exit_tys.clone(), latch, latch_tys: accs.clone() });
        let k = self.r.range(1, 5);
        if self.body(k, depth + 1) {
            self.go(latch);
        }
        self.loops.pop();
        self.vals.truncate(mark);
        self.vals.extend(self.f.blocks[head].params.iter().map(|v| (self.f.values[*v].ty, *v)));
        self.open(latch);
        let nexts: Vec<Value> = self.f.blocks[latch].params.clone();
        let s = self.iconst(Type::I64, if down { -1 } else { step });
        let next = self.raw(Inst::Bin(BinOp::Add, i, s));
        let mut a = vec![next];
        a.extend(nexts);
        if rotated {
            let c = self.raw(Inst::Cmp(Cc::Ult, next, n));
            let ea = self.args(&exit_tys);
            self.b().br(c, head, &a, exit, &ea);
        } else {
            self.b().jump(head, &a);
        }
        self.mult = outer;
        self.vals.truncate(mark);
        self.open(exit);
        true
    }
    fn dispatch(&mut self, depth: usize) -> bool {
        let room = self.c.dynamic.saturating_sub(self.cost) / self.mult;
        if room < 120 {
            return true;
        }
        let (n, bound) = self.trip_count((room / 60).clamp(2, 24));
        let accs: Vec<Type> = (0..self.r.range(1, 3)).map(|_| self.any_ty()).collect();
        let head = self.block_with(&[&[Type::I64][..], &accs].concat());
        let (body, latch, exit) = (self.f.add_block(), self.block_with(&accs), self.block_with(&accs));
        let mut a = vec![self.iconst(Type::I64, 0)];
        a.extend(self.args(&accs));
        self.b().jump(head, &a);
        let mark = self.vals.len();
        let outer = self.mult;
        self.mult = outer * (bound + 1);
        self.open(head);
        let i = self.f.blocks[head].params[0];
        self.bounds.insert(i, (bound, true));
        let c = self.raw(Inst::Cmp(Cc::Ult, i, n));
        let state = self.f.blocks[head].params[1..].to_vec();
        self.b().br(c, body, &[], exit, &state);
        self.cur = body;
        let ty = self.r.pick(&[Type::I8, Type::I8, Type::I16, Type::I32, Type::I64]);
        let (odd, any) = (self.iconst(Type::I64, 0x9e37_79b9_7f4a_7c15u64 as i64), self.val(Type::I64));
        let mixed = self.raw(Inst::Bin(BinOp::Mul, i, odd));
        let mixed = self.raw(Inst::Bin(BinOp::Xor, mixed, any));
        let shift = self.iconst(Type::I64, 32);
        let mixed = self.raw(Inst::Bin(BinOp::LShr, mixed, shift));
        let word = if ty == Type::I64 { mixed } else { self.raw(Inst::Cast(CastOp::Trunc, ty, mixed)) };
        let most = self.r.pick(&[7, 15, 15, 31, 127]);
        let mask = self.iconst(ty, most);
        let key = if ty == Type::I8 && self.r.chance(30) { word } else { self.raw(Inst::Bin(BinOp::And, word, mask)) };
        let one = self.iconst(Type::I64, 1);
        let next = self.raw(Inst::Bin(BinOp::Add, i, one));
        self.vals.push((ty, word));
        for _ in 0..self.r.below(3) {
            self.arith();
        }
        let arms: Vec<Block> = (0..self.r.range(4, 10)).map(|_| self.f.add_block()).collect();
        let first = self.r.pick(&[0, 0, 0, 1, 3]);
        let holes = self.r.chance(30);
        let mut cases = vec![];
        for (k, b) in arms[1..].iter().chain(&arms[..self.r.below(3)]).enumerate() {
            if k == 0 || !holes || self.r.chance(80) {
                let t = self.target(*b, &[]);
                cases.push((first + k as i64, t));
            }
        }
        let default = self.target(arms[0], &[]);
        let used: Vec<Block> = arms.iter().copied().filter(|b| *b == arms[0] || cases.iter().any(|(_, t): &(i64, Target)| t.block == *b)).collect();
        for b in arms.iter().filter(|b| !used.contains(b)) {
            self.f.blocks[*b].term = Term::Unreachable;
        }
        let cases = self.f.cases.extend(cases);
        self.b().term(Term::Switch { val: key, cases, default });
        self.loops.push(LoopCx { exit, exit_tys: accs.clone(), latch, latch_tys: accs.clone() });
        let (start, shared) = (self.cost, self.vals.len());
        let mut dearest = start;
        for (k, b) in used.into_iter().enumerate() {
            self.cost = start;
            self.open(b);
            let more = if self.r.chance(20) { self.body(1, depth + 2) } else { true };
            if more && k == 0 && self.r.chance(50) {
                self.go(exit);
            } else if more {
                for _ in 0..self.r.below(3) {
                    self.arith();
                }
                let mut a = vec![next];
                a.extend(self.args(&accs));
                self.b().jump(head, &a);
            }
            dearest = dearest.max(self.cost);
            self.vals.truncate(shared);
        }
        self.cost = dearest;
        self.loops.pop();
        self.open(latch);
        let mut a = vec![next];
        a.extend(self.f.blocks[latch].params.clone());
        self.b().jump(head, &a);
        self.mult = outer;
        self.vals.truncate(mark);
        self.open(exit);
        true
    }
    fn array_loop(&mut self) {
        let room = self.c.dynamic.saturating_sub(self.cost) / self.mult;
        let ty = if self.c.floats && self.r.chance(35) { self.r.pick(&[Type::F32, Type::F64]) } else { self.int_ty() };
        let w = ty.bytes();
        let Some(d) = self.region(true, 32) else { return };
        let srcs: Vec<Region> = (0..self.r.range(1, 3)).filter_map(|_| self.region(false, 32)).collect();
        let shift = self.r.below(3) as u32;
        let least = srcs.iter().chain([&d]).map(|r| r.size).min().unwrap();
        let max = (least / w - shift).min((room / 24) as u32) as u64;
        if max < 2 {
            return;
        }
        let (n, bound) = if self.r.chance(60) {
            (self.iconst(Type::I64, max as i64), max)
        } else {
            let x = self.val(Type::I64);
            let k = self.iconst(Type::I64, max as i64);
            (self.raw(Inst::Bin(BinOp::UMin, x, k)), max)
        };
        let acc_ty = ty;
        let head = self.block_with(&[Type::I64, acc_ty]);
        let (body, exit) = (self.f.add_block(), self.block_with(&[acc_ty]));
        let z = self.iconst(Type::I64, 0);
        let a0 = self.val(acc_ty);
        self.b().jump(head, &[z, a0]);
        let mark = self.vals.len();
        let outer = self.mult;
        self.mult *= bound;
        self.cur = head;
        let (i, acc) = (self.f.blocks[head].params[0], self.f.blocks[head].params[1]);
        let c = self.raw(Inst::Cmp(Cc::Ult, i, n));
        self.b().br(c, body, &[], exit, &[acc]);
        self.cur = body;
        self.bounds.insert(i, (bound - 1, false));
        let natural = |r: Region| w.min(r.align);
        for (k, r) in srcs.iter().enumerate() {
            let base = self.base(*r);
            let p = self.raw(Inst::Addr { base, index: i, scale: w, disp: 0 });
            let off = if k == 0 { shift * w } else { 0 };
            let m = self.mem_attr(*r, natural(*r), false, true);
            self.ins(Inst::Load(ty, p, off as i32, m));
        }
        for _ in 0..self.r.below(4) {
            if self.r.chance(50) || ty.is_float() {
                let (a, b) = (self.val(ty), self.val(ty));
                let op = if ty.is_float() { self.r.pick(&[BinOp::FAdd, BinOp::FMul, BinOp::FSub, BinOp::FMin]) } else { self.r.pick(&[BinOp::Add, BinOp::Mul, BinOp::Xor, BinOp::SMin, BinOp::UMax, BinOp::Sub, BinOp::Shl]) };
                self.ins(Inst::Bin(op, a, b));
            } else {
                self.arith();
            }
        }
        if self.r.chance(70) {
            let v = self.val(ty);
            let v = self.canon(v);
            let base = self.base(d);
            let p = self.raw(Inst::Addr { base, index: i, scale: w, disp: 0 });
            let m = self.mem_attr(d, natural(d), false, false);
            self.eff(Inst::Store(v, p, 0, m));
            self.wrote(d);
        }
        let next_acc = if self.r.chance(70) {
            let v = self.val(ty);
            let op = if ty.is_float() { self.r.pick(&[BinOp::FAdd, BinOp::FMin]) } else { self.r.pick(&[BinOp::Add, BinOp::Xor, BinOp::UMin, BinOp::SMax, BinOp::And]) };
            self.raw(Inst::Bin(op, acc, v))
        } else {
            self.val(ty)
        };
        let one = self.iconst(Type::I64, 1);
        let next = self.raw(Inst::Bin(BinOp::Add, i, one));
        self.b().jump(head, &[next, next_acc]);
        self.mult = outer;
        self.vals.truncate(mark);
        self.open(exit);
    }

    fn body(&mut self, n: usize, depth: usize) -> bool {
        for _ in 0..n {
            if self.f.insts.len() > 1500 {
                break;
            }
            if !self.stmt(depth) {
                return false;
            }
        }
        true
    }
    fn stmt(&mut self, depth: usize) -> bool {
        if self.c.tangles && depth < 4 && self.r.chance(20) {
            return self.tangle();
        }
        if self.stacks.is_some_and(|w| w.turn.is_none()) && self.r.chance(12) {
            self.change_stacks();
        }
        if self.elsewhere.is_some() && self.r.chance(12) {
            self.go_away();
        }
        if self.c.rare && self.r.chance(12) {
            return self.rare(depth);
        }
        if self.c.shapes && self.r.chance(45) {
            return self.shape(depth);
        }
        let c = self.c;
        let on = |b: bool, w: usize| if b { w } else { 0 };
        let nest = depth < 4 && self.f.blocks.len() < 120;
        let w = [
            60,
            on(c.vectors, 18),
            on(c.memory, 16),
            on(c.memory, 14),
            on(c.memory, 14),
            on(c.memory, 4),
            on(c.atomics, 4),
            on(c.traps, 6),
            on(c.calls, 10),
            on(nest && c.calls, 9),
            on(nest, 11),
            on(nest, 4),
            on(nest && c.loops, 8),
            on(nest && c.loops && self.f.blocks.len() < 120, 2),
            on(c.loops && c.memory && self.f.blocks.len() < 120, 5),
            on(c.idioms, 45),
            2,
        ];
        match self.r.weighted(&w) {
            0 => {
                for _ in 0..self.r.range(1, 3) {
                    self.arith();
                }
            }
            1 => self.vector_op(),
            2 => self.load(),
            3 => self.store(),
            4 => self.var(),
            5 => self.bulk(),
            6 => self.atomic(),
            7 => self.check(),
            8 => self.call(),
            9 => return self.invoke(depth),
            10 => return self.branch(depth),
            11 => return self.switch(depth),
            12 => return self.looped(depth),
            13 => return self.dispatch(depth),
            14 => self.array_loop(),
            15 => self.idiom(),
            _ => {
                let t = self.any_ty();
                let v = self.val(t);
                self.ins(Inst::BlackBox(v));
            }
        }
        true
    }

    fn reset(&mut self, sig: Sig) {
        self.f = Function { sig, ..Function::default() };
        Builder::start(&mut self.f);
        self.cur = Function::ENTRY;
        self.vals.clear();
        self.bounds.clear();
        self.regions.clear();
        self.vars.clear();
        self.ptr_slots.clear();
        self.classes.clear();
        self.headers.clear();
        self.loops.clear();
        self.mult = 1;
        self.cost = 0;
        self.writes = false;
        self.me = None;
        self.depth_left = None;
        self.hands_on = false;
        self.self_calls = 0;
    }
    fn prologue(&mut self) {
        if !self.c.memory {
            return;
        }
        for t in self.tables.clone() {
            if self.r.chance(60) {
                let ptr = self.raw(Inst::GlobalAddr(t.id, 0));
                self.regions.push(Region { ptr, size: t.size, align: t.align, writable: t.writable, group: t.id.0, local: false, constant: !t.writable });
            }
        }
        for _ in 0..self.r.below(3) {
            let size = self.r.pick(&[16, 32, 32, 64, 128]);
            let align = if self.c.edges { self.r.pick(&[8, 16, 32, 64, 256, 4096]) } else { self.r.pick(&[8, 8, 16, 32]) };
            let beside = align <= 64 && self.r.chance(50);
            let lead = if beside { align.max(self.widest()) } else { 0 };
            let behind = if beside { (lead + size).next_multiple_of(lead) } else { size };
            let slot = self.b().slot(behind + lead, align.max(lead));
            let ptr = self.raw(Inst::SlotAddr(slot, lead as i32));
            for off in [0, behind].into_iter().filter(|_| beside) {
                let ty = self.any_ty();
                let whole = self.raw(Inst::SlotAddr(slot, 0));
                let v = self.val(ty);
                self.eff(Inst::Store(v, whole, off as i32, Mem::natural(ty)));
                self.vars.push((slot, off as i32, ty));
            }
            let n = self.iconst(Type::I64, size as i64);
            if self.r.chance(60) || self.regions.iter().all(|r| r.size < size) {
                let b = self.val(Type::I8);
                self.eff(Inst::MemSet(ptr, b, n, 3));
            } else {
                let src = *self.regions.iter().find(|r| r.size >= size).unwrap();
                self.eff(Inst::MemCopy(ptr, src.ptr, n, src.align.min(align).trailing_zeros() as u8));
            }
            self.regions.push(Region { ptr, size, align, writable: true, group: 1000 + slot.0, local: true, constant: false });
            if self.r.chance(40) {
                self.headers.push(1000 + slot.0);
            }
        }
        for _ in 0..self.r.below(4) {
            let (slot, off) = match self.vars.last() {
                Some(&(s, o, t)) if self.r.chance(50) => (s, o + t.bytes().max(8) as i32),
                _ => (self.b().slot(0, 8), 0),
            };
            let ty = self.any_ty();
            let align = ty.bytes().max(8);
            let off = (off as u32).next_multiple_of(align);
            let sd = &mut self.f.slots[slot];
            sd.size = off + ty.bytes().max(8);
            sd.align_log2 = sd.align_log2.max(align.trailing_zeros() as u8);
            let p = self.raw(Inst::SlotAddr(slot, 0));
            let v = self.val(ty);
            self.eff(Inst::Store(v, p, off as i32, Mem::natural(ty)));
            self.vars.push((slot, off as i32, ty));
        }
        if !self.regions.is_empty() && self.r.chance(30) {
            let r = self.r.pick(&self.regions.clone());
            let slot = self.b().slot(8, 8);
            let p = self.raw(Inst::SlotAddr(slot, 0));
            self.eff(Inst::Store(r.ptr, p, 0, Mem::natural(Type::PTR)));
            self.ptr_slots.push((slot, r));
        }
        if self.r.chance(50) {
            let mut groups: Vec<u32> = self.regions.iter().map(|r| r.group).collect();
            groups.sort();
            groups.dedup();
            for g in groups {
                if self.r.chance(80) {
                    let a = self.f.add_alias(7);
                    self.classes.insert(g, a);
                }
            }
        }
    }
    fn function(&mut self) {
        let recursive = self.r.chance(20);
        let mut sig = Sig::default();
        let mut regions = vec![];
        if recursive {
            sig.params.push(Param::new(Type::I64));
            regions.push(None);
        }
        let long = if self.c.long_signatures && self.r.chance(25) { self.protos.iter().rev().find(|p| p.sig.params.len() > 10).map(|p| p.sig.clone()) } else { None };
        let hands_on = long.is_some();
        let chained = self.r.chance(25);
        let mut count = self.r.weighted(&[5, 20, 25, 20, 10, 5, 5, 3, 3, 2, 2]);
        if hands_on {
            count = self.r.range(1, 6);
        } else if chained && self.r.chance(50) {
            count = self.r.range(8, 24);
        } else if self.c.long_signatures && self.r.chance(50) {
            count = self.r.range(6, 28);
        }
        for _ in 0..count {
            if self.c.memory && self.r.chance(35) {
                let size = self.r.pick(&[8, 16, 32, 32, 64]);
                let align: u32 = self.r.pick(&[1, 8, 8, 16]);
                let writable = self.r.chance(60);
                let exclusive = self.r.chance(50);
                let mut p = Param::new(Type::PTR);
                p.flags = Param::NONNULL | if exclusive { Param::NOALIAS } else { 0 } | if writable { 0 } else { Param::READONLY };
                if writable && size >= 32 {
                    p.flags |= Param::UNSHARED;
                }
                if !chained && !sig.params.iter().any(|p| p.has(Param::CTX)) && self.r.chance(15) {
                    p.flags |= Param::CTX;
                }
                p.align_log2 = align.trailing_zeros() as u8;
                p.deref = if self.r.chance(70) || p.has(Param::CTX) { size } else { 0 };
                sig.params.push(p);
                regions.push(Some(RegionParam { size, align, writable, exclusive }));
            } else {
                let t = self.passed_ty();
                sig.params.push(Param::new(t));
                regions.push(None);
            }
        }
        let rets = self.r.weighted(&[8, 60, 15, 8, 5, 4]);
        sig.rets = (0..rets).map(|_| self.passed_ty()).collect();
        if self.c.long_signatures && self.r.chance(30) {
            sig.rets = self.many_results();
        }
        if self.r.chance(35) {
            sig.errs = Some((0..self.r.below(3)).map(|_| self.passed_ty()).collect());
            if self.c.long_signatures && self.r.chance(20) {
                sig.errs = Some(self.many_results());
            }
        }
        let split = || Sig { params: [&sig.params[..], &[Param::new(Type::PTR)]].concat(), ..Sig::default() }.without_vectors().params;
        let has_room = Conv::chains(&sig.params) && (!is(Family::Rv64) || Conv::chains(&split()));
        if long.as_ref().map_or(chained, |l| l.conv == Conv::Chain) && !sig.params.iter().any(|p| p.has(Param::CTX)) && has_room {
            sig.conv = Conv::Chain;
        }
        if let Some(long) = long {
            (sig.rets, sig.errs) = (long.rets, long.errs);
        } else if self.r.chance(if sig.conv == Conv::Chain { 70 } else { 30 }) {
            if let Some(p) = self.protos.iter().rev().find(|p| p.sig.conv == sig.conv).or(self.protos.last()) {
                sig.rets = p.sig.rets.clone();
                sig.errs = p.sig.errs.clone();
            }
        }
        if self.c.long_signatures && self.r.chance(35) && of_c(&sig) {
            sig.conv = self.r.pick(if is(Family::A64) { &[OF_C_ON_ARM, Conv::Apple] } else { &[Conv::SysV, Conv::SysV, Conv::SysV, Conv::Win64][..] });
        }
        let id = self.m.declare(format!("f{}", self.protos.len()), sig.clone(), FuncAttrs::default());
        self.reset(sig.clone());
        let me = Proto { id, sig, regions, cost: 0, recursive, writes: false };
        self.me = Some(me.clone());
        self.hands_on = hands_on;
        for (k, rp) in me.regions.iter().enumerate() {
            let v = self.f.blocks[Function::ENTRY].params[k];
            match rp {
                Some(rp) => self.regions.push(Region {
                    ptr: v,
                    size: rp.size,
                    align: rp.align,
                    writable: rp.writable,
                    group: if rp.exclusive { 200 + k as u32 } else if rp.writable { 100 } else { 101 },
                    local: false,
                    constant: !rp.writable,
                }),
                None => self.vals.push((self.f.ty(v), v)),
            }
        }
        if recursive {
            let d = self.f.blocks[Function::ENTRY].params[0];
            let m = self.iconst(Type::I64, 3);
            self.depth_left = Some(self.raw(Inst::Bin(BinOp::And, d, m)));
        }
        self.prologue();
        let n = self.r.range(1, self.c.statements);
        if self.body(n, 0) {
            self.epilogue();
        }
        let mut me = self.me.take().unwrap();
        me.cost = (self.cost + 4) * if recursive { 4 } else { 1 };
        me.writes = self.writes;
        self.finish(me.id, !me.writes);
        self.protos.push(me);
    }
    fn twin(&mut self) {
        let mut p = self.protos.last().unwrap().clone();
        let mut f = self.m.bodies[p.id].clone().unwrap();
        let first = p.id;
        p.id = self.m.declare(format!("f{}", self.protos.len()), p.sig.clone(), f.attrs);
        let own = |c: &mut Callee| if *c == Callee::Func(first) { *c = Callee::Func(p.id) };
        for n in f.insts.iter_mut() {
            match &mut n.op {
                Inst::Call(c, _) => own(c),
                Inst::FuncAddr(g) if *g == first => *g = p.id,
                _ => {}
            }
        }
        for b in f.blocks.iter_mut() {
            if let Term::Invoke { callee, .. } | Term::TailCall(callee, _) = &mut b.term {
                own(callee);
            }
        }
        self.m.define(p.id, f);
        self.protos.push(p);
    }
    fn many_results(&mut self) -> Vec<Type> {
        let mut left = [8u32, 8];
        let tys: Vec<Type> = (0..self.r.range(2, 16)).map(|_| self.passed_ty()).collect();
        tys.into_iter()
            .filter(|t| {
                let n = &mut left[!t.is_gpr() as usize];
                let fits = *n > 0;
                *n -= fits as u32;
                fits
            })
            .collect()
    }
    fn epilogue(&mut self) {
        if self.hands_on && self.tail_call() {
            return;
        }
        if let (Some(errs), true) = (self.f.sig.errs.clone(), self.r.chance(60)) {
            let c = self.val(Type::B1);
            let (bad, good) = (self.f.add_block(), self.f.add_block());
            let (then, els) = (self.target(bad, &[]), self.target(good, &[]));
            self.b().term(Term::Br { cond: c, then, els, hint: Hint::Unlikely });
            self.cur = bad;
            let mark = self.vals.len();
            let a = self.args(&errs);
            self.b().fail(&a);
            self.vals.truncate(mark);
            self.cur = good;
        }
        if self.r.chance(25) {
            self.leave();
            return;
        }
        let tys = self.f.sig.rets.clone();
        let a: Vec<Value> = tys
            .iter()
            .map(|t| if *t == Type::I64 && self.r.chance(60) { let n = if self.c.pressure { 40 } else { 4 }; self.digest(n) } else { self.val(*t) })
            .collect();
        self.b().ret(&a);
    }
    fn digest(&mut self, n: usize) -> Value {
        let live: Vec<Value> = self.vals.iter().rev().take(n).map(|(_, v)| *v).collect();
        let mut h = self.iconst(Type::I64, 17);
        for v in live {
            let x = self.to_i64(v);
            let k = self.iconst(Type::I64, 0x100000001b3);
            h = self.raw(Inst::Bin(BinOp::Mul, h, k));
            h = self.raw(Inst::Bin(BinOp::Xor, h, x));
        }
        h
    }
    fn finish(&mut self, id: FuncId, pure_: bool) {
        let own_stack = self.f.attrs.own_stack;
        self.f.attrs = FuncAttrs {
            inline: if own_stack { Inline::Never } else { self.r.pick(&[Inline::Auto, Inline::Auto, Inline::Always, Inline::Never]) },
            insists: self.r.chance(30),
            pure_: pure_ && self.r.chance(60),
            cold: self.r.chance(8),
            task_entry: false,
            own_stack,
            newer: self.c.newer && self.r.chance(12),
            scalar: self.r.chance(12),
            small: self.r.chance(15),
            narrow: self.f.attrs.narrow,
            near: false,
            is_told_apart: false,
            block: None,
            grows: 0,
            align_log2: 0,
            export: false,
            laws: Laws::NONE,
        };
        let mut f = std::mem::take(&mut self.f);
        if self.c.shuffle_blocks {
            shuffle_blocks(&mut self.r, &mut f);
        }
        for (i, s) in f.spans.iter_mut().enumerate() {
            *s = Span::new(i as u32 * 2 + 1, i as u32 * 2 + 2);
        }
        let after = f.spans.len() as u32 * 2;
        for (k, b) in f.blocks.iter_mut().enumerate() {
            b.term_span = Span::new(after + k as u32 * 2 + 1, after + k as u32 * 2 + 2);
        }
        self.m.define(id, f);
    }
    fn main(&mut self) -> FuncId {
        let mut p = Param::new(Type::PTR);
        p.flags = Param::NONNULL;
        p.deref = MEM_SIZE as u32;
        p.align_log2 = MEM_ALIGN.trailing_zeros() as u8;
        let sig = Sig { params: vec![p], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
        let id = self.m.declare("main", sig.clone(), FuncAttrs::default());
        self.reset(sig);
        let mem = self.f.blocks[Function::ENTRY].params[0];
        let mut off = 0;
        for _ in 0..self.r.range(3, 7) {
            let ty = self.data_ty();
            let at = (off as u32).next_multiple_of(ty.bytes());
            off = at + ty.bytes();
            self.ins(Inst::Load(ty, mem, at as i32, Mem::align(ty.bytes().min(MEM_ALIGN))));
        }
        let mut at = INPUT;
        if self.c.edges {
            at = if self.r.chance(50) { 0 } else { INPUT };
            while at < MEM_SIZE as u32 {
                let left = MEM_SIZE as u32 - at;
                let size = self.r.pick(&[16, 33, 64, 100, 129, 256, 300]);
                let size = if left < size + 16 { left } else { size };
                let align = if at == 0 { MEM_ALIGN } else { 1 << at.trailing_zeros().min(5) };
                let ptr = self.raw(Inst::Addr { base: mem, index: Value::NONE, scale: 1, disp: at as i32 });
                self.regions.push(Region { ptr, size, align, writable: true, group: 200 + at, local: false, constant: false });
                at += size;
            }
        }
        while at < MEM_SIZE as u32 / 4 * 3 {
            let size = self.r.pick(&[64, 64, 128, 256]);
            let ptr = self.raw(Inst::Addr { base: mem, index: Value::NONE, scale: 1, disp: at as i32 });
            self.regions.push(Region { ptr, size, align: 32, writable: true, group: 200 + at, local: false, constant: false });
            at += size;
        }
        self.prologue();
        self.prepare_stack();
        let n = self.r.range(self.c.statements / 2 + 1, self.c.statements + 2);
        let mut live = self.body(n, 0);
        if live && self.c.calls {
            for _ in 0..2 {
                self.call();
                live = live && self.invoke(1);
                if !live {
                    break;
                }
            }
        }
        if live {
            for t in self.tables.clone() {
                if t.writable {
                    let (d, s) = (self.raw(Inst::Addr { base: mem, index: Value::NONE, scale: 1, disp: 16 }), self.raw(Inst::GlobalAddr(t.id, 0)));
                    let n = self.iconst(Type::I64, t.size as i64);
                    self.eff(Inst::MemCopy(d, s, n, 0));
                }
            }
            let h = self.digest(if self.c.pressure { 60 } else { 24 });
            self.eff(Inst::Store(h, mem, 0, Mem::natural(Type::I64)));
            self.b().ret(&[h]);
        }
        self.finish(id, false);
        self.m.bodies[id].as_mut().unwrap().attrs = FuncAttrs { export: true, inline: Inline::Never, ..FuncAttrs::default() };
        self.m.decls[id].attrs = self.m.bodies[id].as_ref().unwrap().attrs;
        id
    }
}

fn shuffle_blocks(r: &mut Rng, f: &mut Function) {
    let n = f.blocks.len();
    let mut order: Vec<u32> = (0..n as u32).collect();
    for i in (2..n).rev() {
        order.swap(i, r.range(1, i));
    }
    let mut to = vec![0; n];
    order.iter().enumerate().for_each(|(new, old)| to[*old as usize] = new as u32);
    for b in f.blocks.ids() {
        f.map_targets(b, |t| Target { block: Block(to[t.block.0 as usize]), ..t });
    }
    let mut old: Vec<Option<BlockData>> = std::mem::take(&mut f.blocks.raw).into_iter().map(Some).collect();
    f.blocks.raw = order.iter().map(|o| old[*o as usize].take().unwrap()).collect();
    for b in f.blocks.ids() {
        for k in 0..f.blocks[b].params.len() {
            let v = f.blocks[b].params[k];
            f.values[v].def = Def::Param(b, k as u32);
        }
    }
}

pub fn mutate(seed: u64, m: &mut Module) {
    let mut r = Rng::new(seed);
    for f in m.bodies.iter_mut().flatten() {
        for _ in 0..r.below(6) {
            let live: Vec<InstId> = f.blocks.iter().flat_map(|b| b.insts.iter().copied()).collect();
            if live.is_empty() {
                continue;
            }
            let i = r.pick(&live);
            match &mut f.insts[i].op {
                Inst::Iconst(ty, c) => *c = crate::sem::sx(r.int(ty.scalar_bits()), ty.scalar_bits().max(8)),
                Inst::Load(_, _, o, _) | Inst::Store(_, _, o, _) | Inst::SlotAddr(_, o) | Inst::GlobalAddr(_, o) => *o = r.int(32) as i32,
                Inst::Addr { scale, disp, .. } => {
                    *disp = r.int(32) as i32;
                    *scale = (r.int(20) as u32).max(1);
                }
                Inst::Check(c, _) => f.insts[i].op = Inst::Assume(*c),
                Inst::Ck(o, a, b) => f.insts[i].op = Inst::Bin(o.wrapping(), *a, *b),
                _ => {}
            }
        }
    }
}

fn of_c(sig: &Sig) -> bool {
    let words = sig.rets.iter().filter(|t| t.is_gpr()).count();
    let fits = words <= 2 && sig.rets.len() - words <= 2;
    !is(Family::Rv64) && sig.conv == Conv::Dream && sig.errs.is_none() && fits && !sig.params.iter().any(|p| p.has(Param::CTX))
}
