#![allow(dead_code)]
#[path = "../../../dream/tests/common/skipped.rs"]
mod told;
pub use told::skipped;

use dream_gpu::{Access, Code, Input, Interface, Ready, Stage, Target, Tongue, Vulkan, ready};
use dream_interp::diff::{Campaign, Native};
use dream_interp::fuzz::{self, Case, Family};
use dream_interp::{Machine, Outcome};
use dream_ir::parse::parse_module;
use dream_ir::*;
use std::cell::RefCell;
use std::io::{Read, Write};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{LazyLock, Mutex, Once};
use dream_gpu::simplified;
use dream_opt::ipo::inline;

pub mod around;
pub mod bounded;
pub mod functions;
pub mod half;
pub mod last;
pub mod lists;
pub mod names;
pub mod trees;
pub mod turns;
pub mod clamped;
pub mod corners;
pub mod ends;
pub mod rows;
pub mod plain;
pub mod signs;
pub mod slices;
pub mod strict;

pub const NAME: &str = "main";

pub struct Programs;

impl Programs {
    fn same_on_every_processor() {
        static CHOSEN: Once = Once::new();
        CHOSEN.call_once(|| fuzz::generate_for(fuzz::Machine { family: Family::X64, digests: true, newer: true, sha512: false }));
    }
    pub fn new(first: u64, count: u64) -> Campaign {
        Programs::same_on_every_processor();
        Campaign::new(first, count)
    }
    pub fn kernels(first: u64, count: u64) -> Campaign {
        Programs::same_on_every_processor();
        Campaign::kernels(first, count)
    }
    pub fn edges(first: u64, count: u64) -> Campaign {
        Programs::same_on_every_processor();
        Campaign::edges(first, count)
    }
    pub fn native(first: u64, count: u64) -> Campaign {
        Programs::same_on_every_processor();
        Campaign::native(first, count)
    }
}

fn single(ty: &mut Type) {
    if ty.scalar() == Type::F64 {
        *ty = Type::F32.vec(ty.lanes());
    }
}

pub fn singled(m: &mut Module) {
    let sigs = |s: &mut Sig| {
        s.params.iter_mut().for_each(|p| single(&mut p.ty));
        s.rets.iter_mut().chain(s.errs.iter_mut().flatten()).for_each(single);
    };
    m.decls.iter_mut().for_each(|d| sigs(&mut d.sig));
    m.sigs.iter_mut().for_each(sigs);
    for f in m.bodies.iter_mut().flatten() {
        sigs(&mut f.sig);
        let was: Vec<Type> = f.values.iter().map(|v| v.ty).collect();
        f.values.iter_mut().for_each(|v| single(&mut v.ty));
        for k in 0..f.insts.len() {
            let i = InstId(k as u32);
            let node = f.insts[i];
            let to = if node.first.is_some() { was[node.first.0 as usize] } else { Type::B1 };
            f.insts[i].op = match node.op {
                Inst::Fconst(Type::F64, bits) => Inst::Fconst(Type::F32, (f64::from_bits(bits) as f32).to_bits() as u64),
                Inst::Vconst(ty, c) if ty.scalar() == Type::F64 => {
                    let bytes: Vec<u8> = f.consts[c].chunks(8).flat_map(|b| (f64::from_le_bytes(b.try_into().unwrap()) as f32).to_le_bytes()).collect();
                    let c = f.consts.push(bytes.into());
                    Inst::Vconst(Type::F32.vec(ty.lanes()), c)
                }
                Inst::Cast(CastOp::FpExt | CastOp::FpTrunc, _, a) => Inst::Cast(CastOp::Bitcast, f.ty(node.first), a),
                Inst::Cast(CastOp::Bitcast, _, a) if to.scalar() == Type::F64 && was[a.0 as usize].is_int() && was[a.0 as usize].lanes() == to.lanes() => Inst::Cast(CastOp::SiToFp, f.ty(node.first), a),
                Inst::Cast(CastOp::Bitcast, _, a) if was[a.0 as usize].scalar() == Type::F64 && to.is_int() && was[a.0 as usize].lanes() == to.lanes() => Inst::Cast(CastOp::FpToSi, f.ty(node.first), a),
                mut op => {
                    match &mut op {
                        Inst::Load(ty, ..) | Inst::MaskLoad(ty, ..) | Inst::Cast(_, ty, _) | Inst::Splat(ty, _) | Inst::AtomicLoad(ty, ..) | Inst::Iconst(ty, _) => single(ty),
                        _ => {}
                    }
                    op
                }
            };
        }
    }
}

pub fn tamed(m: &mut Module, which: Engine) {
    numbers_at_the_border(m);
    if !matches!(which, Engine::Vulkan | Engine::Strict) {
        finite(m);
    }
}
fn numbers_at_the_border(m: &mut Module) {
    for f in m.bodies.iter_mut().flatten() {
        for b in f.blocks.ids() {
            let insts = std::mem::take(&mut f.blocks[b].insts);
            let term = std::mem::replace(&mut f.blocks[b].term, Term::None);
            for i in insts {
                let mut x = Builder::at(f, b);
                match x.f.insts[i].op {
                    Inst::Fma(p, q, r) if x.f.ty(p).scalar() == Type::F32 => {
                        let product = x.bin(BinOp::FMul, p, q);
                        x.f.insts[i].op = Inst::Bin(BinOp::FAdd, product, r);
                    }
                    Inst::Bin(BinOp::FDiv, p, q) if x.f.ty(q).scalar() == Type::F32 => {
                        let ty = x.f.ty(q);
                        let (zero, one) = (even(&mut x, ty, 0.0), even(&mut x, ty, 1.0));
                        let none = x.ins(Inst::Fcmp(Fcc::Eq, q, zero));
                        let q = x.ins(Inst::Select(none, one, q));
                        x.f.insts[i].op = Inst::Bin(BinOp::FDiv, p, q);
                    }
                    Inst::Store(v, p, o, m) if x.f.ty(v).scalar() == Type::F32 => {
                        let v = plain_number(&mut x, v);
                        x.f.insts[i].op = Inst::Store(v, p, o, m);
                    }
                    Inst::MaskStore(k, p, v, o, m) if x.f.ty(v).scalar() == Type::F32 => {
                        let v = plain_number(&mut x, v);
                        x.f.insts[i].op = Inst::MaskStore(k, p, v, o, m);
                    }
                    Inst::Cast(CastOp::Bitcast, to, v) if x.f.ty(v).scalar() == Type::F32 && x.f.insts[i].count == 1 => {
                        let v = plain_number(&mut x, v);
                        x.f.insts[i].op = Inst::Cast(CastOp::Bitcast, to, v);
                    }
                    _ => {}
                }
                f.blocks[b].insts.push(i);
                let node = f.insts[i];
                if matches!(node.op, Inst::Load(..) | Inst::MaskLoad(..) | Inst::Cast(CastOp::Bitcast, ..)) && f.ty(node.first).scalar() == Type::F32 {
                    let ty = f.ty(node.first);
                    let raw = f.make_inst(node.op, &[ty], dream_base::Span::NONE);
                    *f.blocks[b].insts.last_mut().unwrap() = raw;
                    let raw = f.insts[raw].first;
                    let mut x = Builder::at(f, b);
                    let v = plain_number(&mut x, raw);
                    let Def::Inst(last, _) = f.values[v].def else { unreachable!() };
                    f.insts[i].op = f.insts[last].op;
                    f.blocks[b].insts.pop();
                    f.blocks[b].insts.push(i);
                }
            }
            f.blocks[b].term = term;
        }
    }
}
fn even(x: &mut Builder, ty: Type, k: f32) -> Value {
    let one = x.f32(k);
    if ty.is_vector() { x.ins(Inst::Splat(ty, one)) } else { one }
}
fn plain_number(x: &mut Builder, v: Value) -> Value {
    let ty = x.f.ty(v);
    let (zero, least, other) = (even(x, ty, 0.0), even(x, ty, f32::MIN_POSITIVE), even(x, ty, 1.5));
    let size = x.un(UnOp::FAbs, v);
    let small = x.ins(Inst::Fcmp(Fcc::Lt, size, least));
    let flat = x.ins(Inst::Select(small, zero, v));
    let same = x.ins(Inst::Fcmp(Fcc::Eq, v, v));
    x.ins(Inst::Select(same, flat, other))
}

fn power_of_two(x: &mut Builder, ty: Type, v: Value) -> Value {
    let words = if ty.is_vector() { Type::I32.vec(ty.lanes()) } else { Type::I32 };
    let v = x.cast(CastOp::Bitcast, words, v);
    let mask = x.iconst(Type::I32, -0x80_0000);
    let mask = if ty.is_vector() { x.ins(Inst::Splat(words, mask)) } else { mask };
    let v = x.bin(BinOp::And, v, mask);
    x.cast(CastOp::Bitcast, ty, v)
}
fn digits_of_a_float(x: &mut Builder, v: Value, down: BinOp) -> Value {
    let ty = x.f.ty(v);
    let by = x.iconst(ty.scalar(), ty.scalar_bits() as i64 - 24);
    let by = if ty.is_vector() { x.ins(Inst::Splat(ty, by)) } else { by };
    x.bin(down, v, by)
}
fn is_kept_by_cards(x: f32) -> bool {
    x.is_finite() && !x.is_subnormal()
}

fn finite(m: &mut Module) {
    for f in m.bodies.iter_mut().flatten() {
        for i in f.insts.iter_mut() {
            if let Inst::Fconst(Type::F32, k) = &mut i.op
                && !is_kept_by_cards(f32::from_bits(*k as u32))
            {
                *k = 2.0f32.to_bits() as u64;
            }
        }
        for c in 0..f.insts.len() {
            if let Inst::Vconst(ty, c) = f.insts[InstId(c as u32)].op
                && ty.scalar() == Type::F32
            {
                for lane in f.consts[c].chunks_mut(4) {
                    if !is_kept_by_cards(f32::from_le_bytes(lane.try_into().unwrap())) {
                        lane.copy_from_slice(&2.0f32.to_le_bytes());
                    }
                }
            }
        }
        for b in f.blocks.ids() {
            let insts = std::mem::take(&mut f.blocks[b].insts);
            let term = std::mem::replace(&mut f.blocks[b].term, Term::None);
            for i in insts {
                let node = f.insts[i];
                let grows = match node.op {
                    Inst::Bin(op, ..) => matches!(op, BinOp::FAdd | BinOp::FSub | BinOp::FMul | BinOp::FDiv),
                    Inst::Cast(CastOp::SiToFp | CastOp::UiToFp, ..) | Inst::Cast(CastOp::Bitcast, ..) | Inst::Load(..) | Inst::MaskLoad(..) | Inst::Fma(..) | Inst::Un(UnOp::FSqrt, _) => true,
                    Inst::Reduce(op, _) => matches!(op, RedOp::FAdd),
                    _ => false,
                };
                if matches!(node.op, Inst::Bin(BinOp::FMin | BinOp::FMax, ..)) && f.ty(node.first).scalar() == Type::F32 {
                    let mut x = Builder::at(f, b);
                    let v = x.ins(node.op);
                    let v = plain_number(&mut x, v);
                    let Def::Inst(last, _) = f.values[v].def else { unreachable!() };
                    f.insts[i].op = f.insts[last].op;
                    f.blocks[b].insts.pop();
                    f.blocks[b].insts.push(i);
                    continue;
                }
                if !grows || f.ty(node.first).scalar() != Type::F32 {
                    f.blocks[b].insts.push(i);
                    continue;
                }
                let mut x = Builder::at(f, b);
                let ty = x.f.ty(node.first);
                let op = match node.op {
                    Inst::Un(o, a) => Inst::Un(o, x.un(UnOp::FAbs, a)),
                    Inst::Bin(BinOp::FDiv, a, b) => Inst::Bin(BinOp::FDiv, a, power_of_two(&mut x, ty, b)),
                    Inst::Cast(o @ (CastOp::SiToFp | CastOp::UiToFp), to, a) if x.f.ty(a).scalar_bits() >= 32 => Inst::Cast(o, to, digits_of_a_float(&mut x, a, if o == CastOp::SiToFp { BinOp::AShr } else { BinOp::LShr })),
                    op => op,
                };
                let v = x.ins(op);
                let (most, one) = (even(&mut x, ty, 1e18), even(&mut x, ty, 1.0));
                let size = x.un(UnOp::FAbs, v);
                let fits = x.ins(Inst::Fcmp(Fcc::Lt, size, most));
                x.f.insts[i].op = Inst::Select(fits, v, one);
                f.blocks[b].insts.push(i);
            }
            f.blocks[b].term = term;
        }
    }
}

pub fn has_doubles(m: &Module) -> bool {
    m.bodies.iter().flatten().any(|f| f.values.iter().any(|v| v.ty.scalar() == Type::F64))
}

pub fn has_floats(m: &Module) -> bool {
    m.bodies.iter().flatten().any(|f| f.values.iter().any(|v| v.ty.scalar().is_float()))
}

pub fn elements_fill_words(m: &mut Module, entry: FuncId, fill: bool) {
    let f = m.bodies[entry].as_mut().unwrap();
    f.sig.params.iter_mut().chain(&mut m.decls[entry].sig.params).for_each(|p| p.align_log2 = if fill { 2 } else { 0 });
}

pub fn wrapped(m: &Module, entry: FuncId) -> Result<Module, String> {
    let mut m = m.clone();
    let pointer = m.pointer();
    let align_log2 = m.decls[entry].sig.params.first().map_or(0, |p| p.align_log2);
    let sig = Sig { params: vec![Param { flags: Param::NOALIAS, align_log2, ..Param::new(pointer) }; 3], ..Sig::default() };
    let narrow = m.narrow;
    let id = m.declare("shader", sig.clone(), FuncAttrs::default());
    let mut f = Function { sig, attrs: FuncAttrs { narrow, ..FuncAttrs::default() }, ..Function::default() };
    let mut b = Builder::start(&mut f);
    let (mem, out) = (b.param(0), b.param(1));
    let rets = m.decls[entry].sig.rets.clone();
    let got = b.call(Callee::Func(entry), &rets, &[mem]);
    if let Some(v) = got.first() {
        b.store(*v, out, 0);
    }
    b.ret(&[]);
    m.define(id, f);
    let mut f = inline::joined(&m, id, &|own, _| own).map_err(|_| "calls itself".to_string())?;
    at_home(&m, &mut f);
    first_loads_are_given(&mut f);
    m.define(id, f);
    for g in m.decls.ids() {
        if g != id {
            m.bodies[g] = None;
        }
    }
    Ok(m)
}

const GIVEN: i32 = 128;
const EARLY: usize = 4;
const ALL_GIVEN: usize = GIVEN as usize + EARLY * 4;

fn with_what_is_early(m: &Module, given: &[u8]) -> Vec<u8> {
    let mut k = Machine::new(m);
    let block = k.buffer(given, 16).unwrap();
    let out = k.call(m.find("early").unwrap(), &[block]);
    assert!(matches!(out, Outcome::Returned(_)), "what is done early ends with {out:?}\n{m}");
    k.read(block, given.len() as u64).unwrap().0
}

fn first_loads_are_given(f: &mut Function) {
    let (mem, given) = (f.blocks[Function::ENTRY].params[0], f.blocks[Function::ENTRY].params[2]);
    for k in 0..f.blocks[Function::ENTRY].insts.len() {
        let i = f.blocks[Function::ENTRY].insts[k];
        match &mut f.insts[i].op {
            Inst::Load(ty, p, at, _) if *p == mem && *at >= 0 && *at % 4 == 0 && *at + ty.bytes() as i32 <= GIVEN && ty.bytes() >= 4 => *p = given,
            op if op.has_effect() && !matches!(op, Inst::Check(..) | Inst::Ck(..)) => return,
            _ => {}
        }
    }
}

fn at_home(m: &Module, f: &mut Function) {
    let mut homes: Vec<(GlobalId, Slot)> = vec![];
    for k in 0..f.insts.len() {
        let i = InstId(k as u32);
        if let Inst::GlobalAddr(g, o) = f.insts[i].op
            && m.globals[g].writable
            && m.globals[g].relocs.is_empty()
        {
            let slot = homes.iter().find(|h| h.0 == g).map(|h| h.1).unwrap_or_else(|| {
                let global = &m.globals[g];
                let size = global.data.len() as u32 + global.zeroed as u32;
                let slot = f.slots.push(SlotData { size, align_log2: global.align_log2.max(3), lent: false });
                homes.push((g, slot));
                slot
            });
            f.insts[i].op = Inst::SlotAddr(slot, o);
        }
    }
    let old = std::mem::take(&mut f.blocks[Function::ENTRY].insts);
    let term = std::mem::replace(&mut f.blocks[Function::ENTRY].term, Term::None);
    let mut x = Builder::at(f, Function::ENTRY);
    for (g, slot) in homes {
        let mut data = m.globals[g].data.clone();
        data.resize(data.len() + m.globals[g].zeroed as usize, 0);
        let p = x.ins(Inst::SlotAddr(slot, 0));
        for (k, b) in data.iter().enumerate() {
            let v = x.iconst(Type::I8, *b as i64);
            x.store(v, p, k as i32);
        }
    }
    f.blocks[Function::ENTRY].insts.extend(old);
    f.blocks[Function::ENTRY].term = term;
}

fn hide_constants(f: &mut Function) {
    let entry = Function::ENTRY;
    let out = f.blocks[entry].params[1];
    let load = f.make_inst(Inst::Load(Type::I32, out, 0, Mem::align(4)), &[Type::I32], dream_base::Span::NONE);
    f.blocks[entry].insts.insert(0, load);
    let zero = f.insts[load].first;
    for b in f.blocks.ids() {
        let Term::Jump(t) = f.blocks[b].term else { continue };
        for k in t.args.range() {
            let v = f.vals.raw[k];
            if f.ty(v) == Type::I32 && f.as_iconst(v).is_some() {
                let sum = f.make_inst(Inst::Bin(BinOp::Add, v, zero), &[Type::I32], dream_base::Span::NONE);
                f.blocks[b].insts.push(sum);
                f.vals.raw[k] = f.insts[sum].first;
            }
        }
    }
    for b in f.blocks.ids() {
        let all = std::mem::take(&mut f.blocks[b].insts);
        for i in all {
            if let Inst::Cmp(cc, x, y) = f.insts[i].op
                && f.ty(y) == Type::I32
                && f.as_iconst(y).is_some()
            {
                let sum = f.make_inst(Inst::Bin(BinOp::Add, y, zero), &[Type::I32], dream_base::Span::NONE);
                f.blocks[b].insts.push(sum);
                f.insts[i].op = Inst::Cmp(cc, x, f.insts[sum].first);
            }
            f.blocks[b].insts.push(i);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Way {
    Plain,
    Optimized,
    Hidden,
}

fn is_given(ready: &Ready) -> bool {
    let f = ready.function();
    let given = f.blocks[Function::ENTRY].params[2];
    let mut is_read = false;
    f.blocks.iter().flat_map(|b| &b.insts).for_each(|i| f.operands(&f.insts[*i].op, |v| is_read |= v == given));
    is_read
}

const SIZES: [u32; 6] = [4, 8, 12, 16, 24, 48];

pub fn interface(ready: &Ready) -> Interface {
    let uses = ready.uses();
    let place = |place: usize, size| Input::Buffer { place: place as u32, access: if uses[place] == Some(Access::Shares) { Access::Shares } else { Access::Writes }, size };
    let size = SIZES[ready.function().insts.len() % SIZES.len()];
    Interface { stage: Stage::Kernel(1), down: 1, group: 0, inputs: vec![place(0, size), place(1, 8), Input::Given], outputs: vec![], given: if is_given(ready) { ALL_GIVEN as u32 } else { 0 }, given_at: 3, count_at: None, trouble: Some(2) }
}

pub struct Prepared {
    pub ready: Ready,
    pub early: Option<Module>,
    pub otherwise: Option<(u32, Ready)>,
}

pub fn prepared(c: &Module, entry: FuncId, to: &Target, way: Way) -> Result<Prepared, String> {
    let mut m = wrapped(c, entry)?;
    let id = m.find("shader").unwrap();
    if way != Way::Plain {
        simplified(&mut m);
    }
    if way == Way::Hidden {
        hide_constants(m.bodies[id].as_mut().unwrap());
    }
    let mut ready = ready(&m, id, to).map_err(|e| e.message)?;
    let early = ready.done_early(2, GIVEN as u32, EARLY, false, true);
    let (early, otherwise) = early.map_or((None, None), |e| (Some(e.f), e.otherwise));
    let early = early.map(|f| {
        let mut m = Module::default();
        let id = m.declare("early", f.sig.clone(), FuncAttrs::default());
        m.define(id, f);
        verify::module(&m).unwrap_or_else(|e| panic!("what is done early is malformed: {e}"));
        m
    });
    verify::module(&ready.module).unwrap_or_else(|e| panic!("the legal module is malformed: {e}"));
    Ok(Prepared { ready, early, otherwise })
}

pub fn can_run(c: &Case, way: Way) -> bool {
    !has_doubles(&c.module) && prepared(&c.module, c.entry, &Target::Vulkan(Vulkan::default()), way).is_ok()
}

const SIGNED_REST: u32 = 138;
const SIGNED_MODULO: u32 = 139;

pub fn orders(code: &[u32]) -> impl Iterator<Item = u32> {
    let mut at = 5;
    std::iter::from_fn(move || {
        let head = *code.get(at)?;
        at += (head >> 16) as usize;
        Some(head & 0xffff)
    })
}

pub fn run_on(which: Engine, m: &Module, entry: FuncId, mem: &mut [u8], way: Way) -> Native {
    let to = match which {
        Engine::Vulkan | Engine::Strict => Target::Vulkan(Vulkan { exact: true, keeps_nan: true, ..Vulkan::default() }),
        Engine::Chrome => Target::Text(Tongue::Wgsl),
        Engine::Metal | Engine::Plain => Target::Text(Tongue::Metal),
        Engine::Direct => Target::Direct { exact: true },
    };
    let Prepared { mut ready, early, otherwise } = match prepared(m, entry, &to, way) {
        Ok(r) => r,
        Err(e) => return Native::Crashed(e),
    };
    let mut given = mem[..mem.len().min(GIVEN as usize)].to_vec();
    given.resize(ALL_GIVEN, 0);
    if let Some(m) = &early {
        given = with_what_is_early(m, &given);
    }
    if let Some((at, no)) = otherwise
        && given[at as usize..][..4] == [0; 4]
    {
        ready = no;
    }
    if !is_given(&ready) {
        given.clear();
    }
    let code = match ready.write(&interface(&ready), if matches!(which, Engine::Metal | Engine::Plain) { "shader" } else { NAME }, &to) {
        Ok(Code::Words(w)) => {
            assert!(!orders(&w).any(|o| [SIGNED_REST, SIGNED_MODULO].contains(&o)), "Vulkan leaves signed rests of numbers below zero open");
            w
        }
        Ok(Code::Bytes(b, _)) => match by_direct(&b, given.len()) {
            Ok(w) => w,
            Err(e) => return Native::Crashed(e),
        },
        Ok(Code::Text(t)) => {
            let mut bytes = t.into_bytes();
            bytes.resize(bytes.len().next_multiple_of(4), b' ');
            bytes.chunks(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect()
        }
        Err(e) => return Native::Crashed(e.message),
    };
    if let Some(dir) = std::env::var_os("DREAM_KEEP_SHADERS") {
        let bytes: Vec<u8> = code.iter().flat_map(|w| w.to_le_bytes()).collect();
        let name = kept(which, "last");
        std::fs::write(std::path::Path::new(&dir).join(name), bytes).unwrap();
        std::fs::write(std::path::Path::new(&dir).join("last.ir"), ready.module.to_string()).unwrap();
    }
    let mut elements = mem.to_vec();
    elements.resize(mem.len().next_multiple_of(48), 0);
    let mut buffers = [elements, vec![0; 8], vec![0; 4]];
    if let Some(dir) = std::env::var_os("DREAM_KEEP_SHADERS") {
        let first = std::path::Path::new(&dir).join(kept(which, "first"));
        if !first.exists() {
            std::fs::copy(std::path::Path::new(&dir).join(kept(which, "last")), &first).unwrap();
            std::fs::write(first.with_extension("memory"), &buffers[0]).unwrap();
            std::fs::write(first.with_extension("given"), &given).unwrap();
        }
    }
    if let Err(e) = on_card(which, &code, &given, [1, 1, 1], &mut buffers) {
        if let Some(dir) = std::env::var_os("DREAM_KEEP_SHADERS") {
            let (from, to) = (kept(which, "last"), kept(which, "crashed"));
            std::fs::copy(std::path::Path::new(&dir).join(from), std::path::Path::new(&dir).join(to)).unwrap();
        }
        return Native::Crashed(e);
    }
    let trouble = u32::from_le_bytes(buffers[2][..].try_into().unwrap());
    if trouble != 0 {
        return Native::Ended(Some(ready.troubles[trouble as usize - 1].code));
    }
    if let Some(dir) = std::env::var_os("DREAM_KEEP_SHADERS") {
        use std::io::Write;
        let mut all = std::fs::OpenOptions::new().append(true).create(true).open(std::path::Path::new(&dir).join("all.txt")).unwrap();
        writeln!(all, "=== {way:?} {:x}\n{m}\n{}", u64::from_le_bytes(buffers[1][..].try_into().unwrap()), ready.module).unwrap();
    }
    mem.copy_from_slice(&buffers[0][..mem.len()]);
    Native::Returned(i64::from_le_bytes(buffers[1][..].try_into().unwrap()))
}

pub fn written(text: &str, to: &Target, way: Way) -> Code {
    let mut m = parse_module(text).unwrap();
    elements_fill_words(&mut m, FuncId(0), true);
    let ready = prepared(&m, FuncId(0), to, way).unwrap().ready;
    ready.write(&interface(&ready), "shader", to).unwrap()
}

pub fn is_valid(code: &[u32]) -> Result<(), String> {
    thread_local!(static LAST: RefCell<Vec<u32>> = const { RefCell::new(vec![]) });
    if LAST.with_borrow(|last| last == code) {
        return Ok(());
    }
    let Some(tool) = std::env::var_os("DREAM_SPIRV_VAL") else {
        skipped_once("shaders by the checker of Khronos", "DREAM_SPIRV_VAL names no spirv-val");
        return Ok(());
    };
    let mut run = Command::new(tool).args(["--target-env", "vulkan1.3", "-"]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|e| e.to_string())?;
    let bytes: Vec<u8> = code.iter().flat_map(|w| w.to_le_bytes()).collect();
    let _ = run.stdin.take().unwrap().write_all(&bytes);
    let out = run.wait_with_output().map_err(|e| e.to_string())?;
    if out.status.success() {
        LAST.with_borrow_mut(|last| *last = code.to_vec());
        Ok(())
    } else {
        Err(format!("not valid: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    }
}

pub fn by_direct(code: &[u8], given: usize) -> Result<Vec<u32>, String> {
    static COUNT: AtomicUsize = AtomicUsize::new(0);
    let name = |kind: &str, k: usize| std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("direct-{}-{k}.{kind}", std::process::id()));
    let k = COUNT.fetch_add(1, Relaxed);
    let (from, to) = (name("dxil", k), name("spv", k));
    std::fs::write(&from, code).unwrap();
    if let Some(dir) = std::env::var_os("DREAM_KEEP_SHADERS") {
        std::fs::write(std::path::Path::new(&dir).join("last.dxil"), code).unwrap();
    }
    let run = |tool: &str, args: &[&str]| -> Result<(), String> {
        let out = Command::new(std::env::var(tool).unwrap()).arg(&from).args(args).output().map_err(|e| e.to_string())?;
        if out.status.success() { Ok(()) } else { Err(format!("{tool}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))) }
    };
    let words = (given as u32 / 4).to_string();
    let done = run("DREAM_DXV", &[]).and_then(|_| run("DREAM_DXIL_SPIRV", &["--ssbo-uav", "--ssbo-srv", "--root-constant", "0", "0", "0", &words, "--output", to.to_str().unwrap()]));
    let words = done.map(|_| std::fs::read(&to).unwrap().chunks(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect());
    let _ = std::fs::remove_file(&from);
    let _ = std::fs::remove_file(&to);
    words
}

fn kept(which: Engine, name: &str) -> String {
    let kind = match which {
        Engine::Vulkan | Engine::Strict => "spv",
        Engine::Chrome => "wgsl",
        Engine::Metal | Engine::Plain => "metal",
        Engine::Direct => "direct.spv",
    };
    format!("{name}.{kind}")
}

static METAL: LazyLock<Option<std::path::PathBuf>> = LazyLock::new(|| {
    let to = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("card-of-metal-{}", std::process::id()));
    let from = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common/card.m");
    let made = cfg!(target_os = "macos") && Command::new("clang").args(["-O1", "-w", "-fobjc-arc", "-framework", "Foundation", "-framework", "Metal", from, "-o"]).arg(&to).status().is_ok_and(|s| s.success());
    made.then_some(to)
});

static SERVER: LazyLock<std::path::PathBuf> = LazyLock::new(|| {
    let to = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("card-{}", std::process::id()));
    let from = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common/card.rs");
    let out = Command::new(std::env::var("RUSTC").unwrap_or("rustc".into())).args(["--edition", "2024", "-O", "-C", "target-feature=-crt-static", "-C", "panic=abort", from, "-o"]).arg(&to).output().expect("rustc runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    to
});

struct Card {
    child: Child,
    works: bool,
}
impl Drop for Card {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
impl Card {
    fn open(which: Engine) -> Card {
        assert!(OPENS_CARDS, "made up programs reset the driver of a real card, and people sit in front of a Windows machine");
        let mut start = match which {
            Engine::Vulkan | Engine::Strict | Engine::Plain => Command::new(&*SERVER),
            Engine::Direct => {
                let mut c = Command::new(&*SERVER);
                c.arg("newer");
                c
            }
            Engine::Metal => Command::new(METAL.as_deref().unwrap_or(std::path::Path::new("false"))),
            Engine::Chrome => {
                let mut c = Command::new(std::env::var("DREAM_NODE").unwrap_or("node".into()));
                c.arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common/page.mjs"));
                c
            }
        };
        let cache = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("made_for_a_card");
        std::fs::create_dir_all(&cache).unwrap();
        let mut child = start.env("MESA_SHADER_CACHE_DIR", cache).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        let mut one = [0];
        let answered = child.stdout.as_mut().unwrap().read_exact(&mut one).is_ok();
        assert!(answered || which != Engine::Chrome, "Chrome is on this system and did not open the page; why stands above");
        let works = answered && one[0] == 1;
        Card { child, works }
    }
    fn run(&mut self, code: &[u32], given: &[u8], groups: [u32; 3], buffers: &mut [Vec<u8>], places: usize) -> Option<Result<(), String>> {
        let mut all: Vec<u32> = vec![code.len() as u32];
        all.extend(groups);
        all.push(given.len() as u32);
        all.extend((0..places).map(|n| buffers.get(n).map_or(0, |b| b.len() as u32)));
        all.extend(code);
        let mut all: Vec<u8> = all.iter().flat_map(|w| w.to_le_bytes()).collect();
        all.extend(given);
        buffers.iter().for_each(|b| all.extend(b));
        let to = self.child.stdin.as_mut()?;
        to.write_all(&all).ok()?;
        to.flush().ok()?;
        let from = self.child.stdout.as_mut()?;
        let mut size = [0; 4];
        from.read_exact(&mut size).ok()?;
        let size = u32::from_le_bytes(size);
        if size > 0 {
            let mut text = vec![0; size as usize];
            from.read_exact(&mut text).ok()?;
            return Some(Err(String::from_utf8_lossy(&text).into_owned()));
        }
        for b in buffers {
            from.read_exact(b).ok()?;
        }
        Some(Ok(()))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Engine {
    Vulkan,
    Chrome,
    Metal,
    Direct,
    Strict,
    Plain,
}

const CHROMES: usize = 3;
const PLACES: usize = 10;
const OPENS_CARDS: bool = !cfg!(windows);

thread_local! {
    static CARDS: [RefCell<Option<Card>>; 4] = const { [const { RefCell::new(None) }; 4] };
}
static PAGES: [Mutex<Option<Card>>; CHROMES] = [const { Mutex::new(None) }; CHROMES];
static NEXT: AtomicUsize = AtomicUsize::new(0);

fn with_card<T>(which: Engine, f: impl FnOnce(&mut Option<Card>) -> T) -> T {
    let filled = |c: &mut Option<Card>| {
        c.get_or_insert_with(|| Card::open(which));
    };
    match which {
        Engine::Strict | Engine::Plain => unreachable!("{which:?} is no card"),
        Engine::Vulkan | Engine::Metal | Engine::Direct => CARDS.with(|c| {
            let mut c = c[which as usize].borrow_mut();
            filled(&mut c);
            f(&mut c)
        }),
        Engine::Chrome => {
            let mut c = PAGES[NEXT.fetch_add(1, Relaxed) % CHROMES].lock().unwrap_or_else(|e| e.into_inner());
            filled(&mut c);
            f(&mut c)
        }
    }
}

pub fn has_card(which: Engine) -> bool {
    let nameless = [("DREAM_DXV", "dxv"), ("DREAM_DXIL_SPIRV", "dxil-spirv")].into_iter().find(|(name, _)| which == Engine::Direct && std::env::var_os(name).is_none());
    let has = nameless.is_none() && (which == Engine::Strict || OPENS_CARDS && with_card(which, |c| c.as_ref().unwrap().works));
    if !has {
        let what = format!("shaders for {}", if which == Engine::Direct { "Direct3D".into() } else { format!("{which:?}") });
        skipped_once(&what, &nameless.map_or("it is not on this system".into(), |(name, tool)| format!("{name} names no {tool}")));
    }
    has
}

fn skipped_once(what: &str, why: &str) {
    static TOLD: Mutex<Vec<(String, Option<String>)>> = Mutex::new(vec![]);
    let told = (what.to_owned(), std::thread::current().name().map(str::to_owned));
    let mut all = TOLD.lock().unwrap_or_else(|e| e.into_inner());
    if !all.contains(&told) {
        all.push(told);
        skipped(what, why);
    }
}

pub fn on_card(which: Engine, code: &[u32], given: &[u8], groups: [u32; 3], buffers: &mut [Vec<u8>]) -> Result<(), String> {
    if which == Engine::Strict {
        is_valid(code)?;
        let mut all: Vec<strict::Buffer> = buffers.iter().enumerate().map(|(n, b)| strict::Buffer { place: n as u32, bytes: b.clone() }).collect();
        let done = strict::run(code, given, &mut all, [groups[0], groups[1]]);
        buffers.iter_mut().zip(all).for_each(|(to, from)| *to = from.bytes);
        return done;
    }
    if which == Engine::Plain {
        let text = String::from_utf8(code.iter().flat_map(|w| w.to_le_bytes()).collect()).unwrap();
        let given = (!given.is_empty()).then(|| (3, given.to_vec()));
        let buffers_of = buffers.iter().enumerate().map(|(n, b)| (n as u32, b.clone())).collect();
        let done = plain::answer(plain::Ask { text: text.trim_end_matches(' ').into(), runs: groups[0], group: 1, given, buffers: buffers_of })?;
        buffers.iter_mut().zip(done).for_each(|(to, from)| *to = from);
        return Ok(());
    }
    with_card(which, |c| {
        for _ in 0..if which == Engine::Metal { 2 } else { 1 } {
            let card = c.get_or_insert_with(|| Card::open(which));
            if !card.works {
                return Err("no graphics card".into());
            }
            if let Some(done) = card.run(code, given, groups, buffers, if matches!(which, Engine::Vulkan | Engine::Direct) { PLACES } else { 3 }) {
                return done;
            }
            *c = None;
        }
        Err("the driver crashed".into())
    })
}
