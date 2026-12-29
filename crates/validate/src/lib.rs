mod flow;
mod int;
mod lift;
mod masks;
mod state;
mod vector;

use dream_interp::validate as passes;
use dream_ir::{BlockOp, Callee, CastOp, Cc, FuncId, Function, Inst, Mem, Module, Order, RmwOp, SigId, Term, Type};
use dream_x64::abi::{self, Place};
use dream_x64::{Cond, RegSet};
use dream_x64::decode::{Arg, Decoded, Op};
use dream_x64::obj::{Code, Os, RelocTarget};
use lift::{Access, Lifted, Mark, Marks, Sites};
use std::collections::BTreeMap;
use std::sync::Mutex;

pub enum Stop {
    Bad(String),
    PartlyDefined(String),
    Unsupported(String),
}

pub struct Target<'a> {
    pub m: &'a Module,
    pub id: FuncId,
    pub f: &'a Function,
    pub code: &'a Code,
    pub clobbers: &'a dyn Fn(FuncId) -> RegSet,
    pub helpers: &'a [Vec<u8>],
    pub system: Os,
    pub before_avx: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Verdict {
    Proven,
    Tested(u32, String),
    Inconclusive(String),
    Failed(String),
}

fn numbered(f: &mut Function) {
    for b in f.blocks.ids() {
        let mut out = vec![];
        for i in std::mem::take(&mut f.blocks[b].insts) {
            if let Inst::Syscall(l) = f.insts[i].op {
                let mut args = f.vals[l].to_vec();
                for v in &mut args {
                    if !f.ty(*v).is_ptr() {
                        continue;
                    }
                    let c = f.make_inst(Inst::Cast(CastOp::PtrToInt, Type::I64, *v), &[Type::I64], dream_base::Span::NONE);
                    *v = f.insts[c].first;
                    out.push(c);
                }
                let l = f.vals.extend(args);
                f.insts[i].op = Inst::Syscall(l);
            }
            out.push(i);
        }
        f.blocks[b].insts = out;
    }
}

fn by_sign(f: &Function) -> Function {
    let mut f = f.clone();
    if f.attrs.block != Some(BlockOp::Order) {
        return f;
    }
    for b in f.blocks.ids() {
        let Term::Ret(all) = f.blocks[b].term else { continue };
        let v = f.vals[all][0];
        let mut add = |op: Inst, ty: Type| {
            let i = f.make_inst(op, &[ty], dream_base::Span::NONE);
            f.blocks[b].insts.push(i);
            f.insts[i].first
        };
        let [zero, one, less] = [0, 1, -1].map(|k| add(Inst::Iconst(Type::I32, k), Type::I32));
        let above = add(Inst::Cmp(Cc::Sgt, v, zero), Type::B1);
        let above = add(Inst::Select(above, one, zero), Type::I32);
        let below = add(Inst::Cmp(Cc::Slt, v, zero), Type::B1);
        let sign = add(Inst::Select(below, less, above), Type::I32);
        let all = f.vals.extend([sign]);
        f.blocks[b].term = Term::Ret(all);
    }
    f
}

fn normal(f: &Function) -> Function {
    let mut f = f.clone();
    numbered(&mut f);
    for i in 0..f.insts.len() {
        let i = dream_ir::InstId(i as u32);
        if let Inst::AtomicStore(v, p, Order::SeqCst) = f.insts[i].op {
            if f.ty(v).is_gpr() && f.ty(v) != Type::B1 {
                let ty = f.ty(v);
                let old = f.make_inst(Inst::AtomicRmw(RmwOp::Xchg, p, v, Order::SeqCst), &[ty], dream_base::Span::NONE);
                f.insts.raw.swap(i.0 as usize, old.0 as usize);
                let first = f.insts[i].first;
                f.values[first].def = dream_ir::Def::Inst(i, 0);
            }
        }
        match &mut f.insts[i].op {
            Inst::AtomicRmw(.., o) | Inst::CmpXchg(.., o) => *o = Order::SeqCst,
            Inst::Fence(o) if *o != Order::SeqCst => f.insts[i].op = Inst::Nop,
            Inst::Pause => f.insts[i].op = Inst::Nop,
            _ => {}
        }
    }
    let shown: Vec<(dream_ir::Value, dream_ir::Value)> = f.insts.iter().filter_map(|n| if let Inst::BlackBox(v) = n.op { Some((n.first, v)) } else { None }).collect();
    if shown.is_empty() {
        return f;
    }
    let find = |mut v: dream_ir::Value| {
        while let Some((_, w)) = shown.iter().find(|s| s.0 == v) {
            v = *w;
        }
        v
    };
    for i in 0..f.insts.len() {
        f.map_operands(dream_ir::InstId(i as u32), find);
    }
    for b in 0..f.blocks.len() {
        f.map_term_operands(dream_ir::Block(b as u32), find);
    }
    let Function { blocks, insts, .. } = &mut f;
    blocks.iter_mut().for_each(|b| b.insts.retain(|i| !matches!(insts[*i].op, Inst::BlackBox(_))));
    f
}

fn sites(f: &Function, code: &Code) -> Vec<Sites> {
    let sweep = flow::reachable(code);
    let known: Vec<u32> = code.relocs.iter().map(|r| r.offset).collect();
    let (mut calls, mut syscalls) = (vec![], vec![]);
    for (k, d) in sweep.iter().enumerate() {
        let direct = matches!(d.args().first(), Some((Arg::Code(_), _)));
        let table = d.address().is_some_and(|(m, _)| m.index.is_some() && known.contains(&m.at));
        let branches = matches!(sweep[k + 1..].iter().find(|d| !flow::keeps_flags(d)).map(|d| d.op), Some(Op::Jcc(Cond::B | Cond::Ae)));
        match d.op {
            Op::Call if !direct => calls.push((branches as u8, d.at)),
            Op::Jmp if !direct && !table => calls.push((2, d.at)),
            Op::Syscall => syscalls.push(d.at),
            _ => {}
        }
    }
    let rpo = dream_ir::cfg::reverse_postorder(f);
    let mut late = rpo.clone();
    late.sort_by_key(|b| f.blocks[*b].cold);
    let mut placed = rpo.clone();
    placed.sort();
    let mut out: Vec<Sites> = vec![];
    for order in [rpo, late, placed] {
        let (mut all, mut unknown, mut lens) = (vec![], vec![], vec![]);
        let mut callee = |shape: u8, c: &Callee| {
            if let Callee::Indirect(v, k) = c {
                all.push((shape, *k));
                if !matches!(f.def_inst(*v), Some(Inst::FuncAddr(_))) {
                    unknown.push((shape, *k));
                }
            }
        };
        for b in order {
            for i in &f.blocks[b].insts {
                match f.insts[*i].op {
                    Inst::Call(c, _) => callee(0, &c),
                    Inst::Syscall(l) => lens.push(f.vals[l].len()),
                    _ => {}
                }
            }
            match f.blocks[b].term {
                Term::Invoke { callee: c, .. } => callee(1, &c),
                Term::TailCall(c, _) => callee(2, &c),
                _ => {}
            }
        }
        let (indirect, guessed) = signatures(&calls, &unknown, &all);
        let is_certain = (0..3).all(|shape| calls.iter().filter(|c| c.0 == shape).count() == all.iter().filter(|s| s.0 == shape).count());
        let others = 0..if is_certain || calls.is_empty() { 0 } else { (all.len() + 1).saturating_sub(calls.len()) };
        let others = others.map(|first| (calls.iter().map(|c| c.1).zip(all[first..].iter().map(|s| s.1)).collect(), true));
        let varies = all.windows(2).any(|w| w[0].1 != w[1].1);
        for (indirect, guessed) in std::iter::once((indirect, guessed || varies && !is_certain && !calls.is_empty())).chain(others) {
            let s = Sites { kept: false, garbage: None, indirect, guessed, syscalls: lens.clone(), syscalls_at: syscalls.clone() };
            if !out.iter().any(|o: &Sites| (&o.indirect, &o.syscalls) == (&s.indirect, &s.syscalls)) {
                out.push(s);
            }
        }
    }
    out
}

fn signatures(calls: &[(u8, u32)], unknown: &[(u8, SigId)], all: &[(u8, SigId)]) -> (Vec<(u32, SigId)>, bool) {
    let mut out = vec![];
    let mut guessed = false;
    let shaped = |l: &[(u8, SigId)], shape: u8| l.iter().filter(|s| s.0 == shape).map(|s| s.1).collect::<Vec<_>>();
    let missing = (0..3).any(|shape| shaped(all, shape).len() < calls.iter().filter(|c| c.0 == shape).count());
    for shape in 0..3 {
        let places = calls.iter().filter(|c| c.0 == shape).map(|c| c.1);
        let mut every = shaped(all, shape);
        if missing {
            every = all.iter().map(|s| s.1).collect();
        }
        if every.windows(2).all(|w| w[0] == w[1]) {
            out.extend(places.zip(every.iter().cycle().copied()));
            continue;
        }
        let some = shaped(unknown, shape);
        let list = if some.len() == places.clone().count() { some } else { every };
        guessed |= places.clone().next().is_some();
        out.extend(places.zip(list));
    }
    (out, guessed)
}

fn special(f: &Function) -> Vec<(bool, u32, Option<Mark>)> {
    let mut out = vec![];
    for b in dream_ir::cfg::reverse_postorder(f) {
        for i in &f.blocks[b].insts {
            let volatile = |m: Mem, ty: Type| m.has(Mem::VOLATILE).then_some(Mark { ty, order: None });
            match f.insts[*i].op {
                Inst::Load(ty, _, _, m) => out.push((false, ty.bytes(), volatile(m, ty))),
                Inst::Store(v, _, _, m) => out.push((true, f.ty(v).bytes(), volatile(m, f.ty(v)))),
                Inst::AtomicLoad(ty, _, o) => out.push((false, ty.bytes(), Some(Mark { ty, order: Some(o) }))),
                Inst::AtomicStore(v, _, o) => out.push((true, f.ty(v).bytes(), Some(Mark { ty: f.ty(v), order: Some(o) }))),
                _ => {}
            }
        }
    }
    out
}

fn matched(ours: &[(bool, u32, Option<Mark>)], found: &[(Access, u32)]) -> Option<Marks> {
    let mut marks = Marks::default();
    let mut kinds: Vec<(bool, u32)> = ours.iter().filter(|o| o.2.is_some()).map(|o| (o.0, o.1)).collect();
    kinds.sort();
    kinds.dedup();
    for (write, bytes) in kinds {
        let mut list: Vec<Option<Mark>> = ours.iter().filter(|o| (o.0, o.1) == (write, bytes)).map(|o| o.2).collect();
        let mut places: Vec<Access> = vec![];
        for (a, n) in found {
            if (a.write, *n) == (write, bytes) && !places.contains(a) {
                places.push(*a);
            }
        }
        if list.len() != places.len() {
            list.retain(|m| m.is_some());
        }
        if list.len() != places.len() || list.iter().flatten().any(|m| write && m.order == Some(Order::SeqCst)) {
            return None;
        }
        marks.extend(places.into_iter().zip(list).filter_map(|(a, m)| Some((a, m?))));
    }
    Some(marks)
}

fn unmarked(f: &Function) -> Function {
    let mut f = f.clone();
    for n in f.insts.raw.iter_mut() {
        n.op = match n.op {
            Inst::Load(ty, p, o, m) => Inst::Load(ty, p, o, Mem { flags: m.flags & !Mem::VOLATILE, ..m }),
            Inst::Store(v, p, o, m) => Inst::Store(v, p, o, Mem { flags: m.flags & !Mem::VOLATILE, ..m }),
            Inst::AtomicLoad(ty, p, _) => Inst::Load(ty, p, 0, Mem::align(1)),
            Inst::AtomicStore(v, p, _) => Inst::Store(v, p, 0, Mem::align(1)),
            op => op,
        };
    }
    f
}

fn test(t: &Target, before: &Function, lifted: &Function) -> passes::Verdict {
    let nowhere = |f: &Function| {
        let mut f = f.clone();
        f.spans.raw.fill(dream_base::Span::NONE);
        f.blocks.iter_mut().for_each(|b| b.term_span = dream_base::Span::NONE);
        f
    };
    passes::test(t.m, t.id, &nowhere(before), &nowhere(lifted))
}

pub fn lifted(t: &Target) -> Result<Function, Stop> {
    let mut last = Err(Stop::Unsupported("no way to match the calls".into()));
    for s in sites(t.f, t.code) {
        last = lift_with(t, &s, &Marks::default()).map(|l| l.f);
        if last.is_ok() {
            break;
        }
    }
    last
}

fn lift_with(t: &Target, sites: &Sites, marks: &Marks) -> Result<Lifted, Stop> {
    let relocs = flow::relocs(t.code);
    let fallible = |d: &Decoded| match d.arg(0) {
        Arg::Code(_) => match relocs.get(&d.imm_at).map(|r| r.target) {
            Some(RelocTarget::Sym(dream_ir::Sym::Func(f))) => t.m.decls.get(f).is_some_and(|d| d.sig.errs.is_some()),
            _ => false,
        },
        _ => sites.signature(d.at).is_some_and(|s: SigId| t.m.sigs[s].errs.is_some()),
    };
    let flow = flow::build(t.code, &fallible)?;
    let l = lift::lift(t, &flow, sites, marks)?;
    match verified(t.m, &l.f) {
        Ok(()) => Ok(l),
        Err(e) => Err(Stop::Unsupported(format!("the lifted function is not valid: {e}"))),
    }
}

fn calls_that_keep_a_result_register(t: &Target) -> bool {
    t.code.relocs.iter().any(|r| {
        let RelocTarget::Sym(dream_ir::Sym::Func(f)) = r.target else { return false };
        let Some(d) = t.m.decls.get(f) else { return false };
        let lost = (t.clobbers)(f);
        [Some(&d.sig.rets), d.sig.errs.as_ref()].into_iter().flatten().any(|tys| abi::rets(d.sig.conv, tys).places.iter().any(|p| matches!(p, Place::Reg(r) if !lost.has(*r))))
    })
}

pub fn check(t: &Target) -> Verdict {
    let mut worst = None;
    let keeps = calls_that_keep_a_result_register(t);
    for mut s in sites(t.f, t.code) {
        let mut v = check_with(t, &s);
        if keeps && v != Verdict::Proven {
            s.kept = true;
            v = if check_with(t, &s) == Verdict::Proven { Verdict::Proven } else { v };
        }
        worst = match (worst, v) {
            (_, Verdict::Proven) => return Verdict::Proven,
            (None, v) => Some(v),
            (Some(Verdict::Failed(_)), v) => Some(v),
            (Some(w), _) => Some(w),
        };
    }
    match worst.unwrap() {
        Verdict::Failed(_) if sites(t.f, t.code).iter().any(|s| s.guesses()) => Verdict::Inconclusive("indirect calls whose signatures had to be guessed".into()),
        v => v,
    }
}

fn too_wide(f: &Function) -> bool {
    f.values.raw.iter().any(|v| v.ty.bytes() > Type::MAX_BYTES)
}

pub fn source<'a>(f: &'a Function, expanded: Option<&'a Function>) -> &'a Function {
    expanded.filter(|e| !too_wide(e)).unwrap_or(f)
}

fn test_with_garbage(t: &Target, sites: &Sites, why: String) -> Verdict {
    let before = by_sign(&normal(t.f));
    if special(&before).iter().any(|o| o.2.is_some()) {
        return Verdict::Inconclusive(why);
    }
    let mut runs = u32::MAX;
    for byte in [0, 0xff] {
        let l = match lift_with(t, &Sites { garbage: Some(byte), ..sites.clone() }, &Marks::default()) {
            Ok(l) => l,
            Err(Stop::Bad(why)) => return Verdict::Failed(why),
            Err(Stop::Unsupported(why) | Stop::PartlyDefined(why)) => return Verdict::Inconclusive(why),
        };
        match test(t, &before, &by_sign(&l.f)) {
            passes::Verdict::Failed(e) if !l.guessed => return Verdict::Failed(format!("{why}: {e}")),
            passes::Verdict::Failed(_) => return Verdict::Inconclusive(why),
            passes::Verdict::Tested(n) => runs = runs.min(n),
            passes::Verdict::Proven => {}
        }
    }
    Verdict::Tested(if runs == u32::MAX { 0 } else { runs }, why)
}

fn instructions_of_the_program() -> Verdict {
    Verdict::Inconclusive("instructions written in the program".into())
}

fn verified(m: &Module, f: &Function) -> Result<(), String> {
    dream_ir::verify::function(m, f).or_else(|e| if e.ends_with(dream_ir::verify::NO_ROOM_IN_A_CHAIN) { Ok(()) } else { Err(e) })
}

fn check_with(t: &Target, sites: &Sites) -> Verdict {
    if too_wide(t.f) {
        return Verdict::Inconclusive("vectors wider than the machine's".into());
    }
    if let Err(e) = verified(t.m, t.f) {
        return Verdict::Failed(format!("the input is not valid: {e}"));
    }
    let before = by_sign(&normal(t.f));
    let ours = special(&before);
    let marked = ours.iter().any(|o| o.2.is_some());
    let mut fits = true;
    let mut unpaired = None;
    let result = lift_with(t, sites, &Marks::default()).and_then(|l| {
        if !marked {
            return Ok(l);
        }
        let Some(marks) = matched(&ours, &l.accesses) else {
            fits = false;
            return Ok(l);
        };
        unpaired = Some(l.f);
        lift_with(t, sites, &marks)
    });
    let strays = lift::strays(t.f);
    let written = t.f.blocks.raw.iter().flat_map(|b| &b.insts).any(|i| matches!(t.f.insts[*i].op, Inst::Call(Callee::Func(g), ..) if dream_asm::Template::is_name(&t.m.decls[g].name)));
    let Lifted { f: after, guessed, .. } = match result {
        Ok(l) => Lifted { guessed: l.guessed || strays, ..l },
        Err(Stop::Bad(why)) if strays => return Verdict::Inconclusive(why),
        Err(Stop::Bad(why)) => return Verdict::Failed(why),
        Err(Stop::PartlyDefined(_)) if written => return instructions_of_the_program(),
        Err(Stop::PartlyDefined(why)) => return test_with_garbage(t, sites, why),
        Err(Stop::Unsupported(why)) => return Verdict::Inconclusive(why),
    };
    if written {
        return instructions_of_the_program();
    }
    let after = by_sign(&after);
    if marked {
        if fits && passes::prove_same_slots(t.m, &before, &after).is_ok() {
            return Verdict::Proven;
        }
        return match test(t, &unmarked(&before), &unmarked(unpaired.as_ref().unwrap_or(&after))) {
            passes::Verdict::Failed(e) if !guessed => Verdict::Failed(e),
            passes::Verdict::Tested(1..) => Verdict::Inconclusive("volatile or atomic accesses: the values were tested, not their order".into()),
            _ => Verdict::Inconclusive("volatile or atomic accesses".into()),
        };
    }
    let why = match passes::prove_same_slots(t.m, &before, &after) {
        Ok(()) => return Verdict::Proven,
        Err(why) => why,
    };
    match test(t, &before, &after) {
        passes::Verdict::Tested(n) => Verdict::Tested(n, why),
        passes::Verdict::Failed(e) if !guessed => Verdict::Failed(e),
        passes::Verdict::Failed(_) => Verdict::Inconclusive("an indexed access whose slot had to be guessed".into()),
        passes::Verdict::Proven => Verdict::Proven,
    }
}

pub type Expand<'a> = &'a (dyn Fn(&Function) -> Option<Function> + Sync);

pub struct Machine<'a> {
    pub m: &'a Module,
    pub code: &'a [Option<Code>],
    pub helpers: &'a [Vec<u8>],
    pub expand: Option<Expand<'a>>,
    pub system: Os,
    pub halved: Option<&'a Module>,
}
impl Machine<'_> {
    pub fn check(&self, report: &Report, backend: &str, id: FuncId) -> Result<Verdict, String> {
        let (Some(whole), Some(code)) = (&self.m.bodies[id], &self.code[id.0 as usize]) else { return Ok(Verdict::Proven) };
        let failed = |why: String| Err(format!("@{}: {why}", self.m.decls[id].name));
        let expanded = self.expand.and_then(|e| e(whole));
        let m = self.halved.unwrap_or(self.m);
        let f = m.bodies[id].as_ref().unwrap_or(whole);
        if let Some(e) = &expanded {
            if let Verdict::Failed(why) = report.check_expansion(m, id, f, e) {
                return failed(why);
            }
        }
        let clobbers = |f: FuncId| self.code.get(f.0 as usize).and_then(|c| c.as_ref()).map_or(abi::clobbers(self.m.decls[f].sig.conv), |c| RegSet::from_bits(c.clobbers));
        let t = Target { m, id, f: source(f, expanded.as_ref()), code, clobbers: &clobbers, helpers: self.helpers, system: self.system, before_avx: self.halved.is_some() };
        match report.check(backend, &t) {
            Verdict::Failed(why) => failed(why),
            v => Ok(v),
        }
    }
    pub fn check_all(&self, report: &Report, backend: &str) -> Result<(), String> {
        self.m.bodies.ids().try_for_each(|id| self.check(report, backend, id).map(|_| ()))
    }
}

#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Counts {
    pub proven: u64,
    pub tested: u64,
    pub inconclusive: u64,
    pub failed: u64,
}

#[derive(Default)]
pub struct Report {
    backends: Mutex<BTreeMap<String, Counts>>,
    reasons: Mutex<BTreeMap<String, u64>>,
    undecided: Mutex<BTreeMap<(String, String), u64>>,
}

impl Report {
    pub fn check(&self, backend: &str, t: &Target) -> Verdict {
        self.count(backend, check(t))
    }
    pub fn check_expansion(&self, m: &Module, id: FuncId, before: &Function, after: &Function) -> Verdict {
        if too_wide(after) {
            return self.count("expansion", Verdict::Inconclusive("vectors wider than the machine's".into()));
        }
        if let Err(e) = verified(m, after) {
            return self.count("expansion", Verdict::Failed(format!("the expansion is not valid: {e}")));
        }
        let (before, after) = (&by_sign(before), &by_sign(after));
        let halved = special(before).iter().any(|(_, bytes, mark)| *bytes > 32 && mark.is_some());
        let v = match passes::prove(m, before, after) {
            Ok(()) => Verdict::Proven,
            Err(why) => match if halved { passes::test(m, id, &unmarked(before), &unmarked(after)) } else { passes::test(m, id, before, after) } {
                passes::Verdict::Failed(e) => Verdict::Failed(e),
                passes::Verdict::Tested(n) => Verdict::Tested(n, why),
                passes::Verdict::Proven => Verdict::Proven,
            },
        };
        self.count("expansion", v)
    }
    fn count(&self, backend: &str, v: Verdict) -> Verdict {
        let kind = |why: &str| match why.split(" at 0x").next().unwrap_or(why) {
            w if w.starts_with("entering b") => "the ways through the function do not match".to_string(),
            w if w.starts_with("a result changed") => "a result has another form".into(),
            w if w.starts_with("the result needs") => "a promise about memory is missing".into(),
            w => w.to_string(),
        };
        let mut all = self.backends.lock().unwrap();
        let c = all.entry(backend.to_string()).or_default();
        let why = match &v {
            Verdict::Proven => {
                c.proven += 1;
                return v;
            }
            Verdict::Tested(0, why) | Verdict::Inconclusive(why) => {
                c.inconclusive += 1;
                *self.undecided.lock().unwrap().entry((backend.to_string(), kind(why))).or_default() += 1;
                why
            }
            Verdict::Tested(_, why) => {
                c.tested += 1;
                why
            }
            Verdict::Failed(why) => {
                c.failed += 1;
                why
            }
        };
        *self.reasons.lock().unwrap().entry(kind(why)).or_default() += 1;
        v
    }
    pub fn counts(&self, backend: &str) -> Counts {
        self.backends.lock().unwrap().get(backend).cloned().unwrap_or_default()
    }
    pub fn undecided(&self, backend: &str) -> BTreeMap<String, u64> {
        self.undecided.lock().unwrap().iter().filter(|((b, _), _)| b == backend).map(|((_, why), n)| (why.clone(), *n)).collect()
    }
    pub fn reasons(&self) -> Vec<(String, u64)> {
        let mut all: Vec<(String, u64)> = self.reasons.lock().unwrap().iter().map(|(k, n)| (k.clone(), *n)).collect();
        all.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
        all
    }
}

impl std::fmt::Display for Report {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(f, "{:<16} {:>9} {:>9} {:>12} {:>9} {:>8}", "machine code", "proven", "tested", "inconclusive", "failed", "proven%")?;
        for (n, c) in self.backends.lock().unwrap().iter() {
            let all = c.proven + c.tested + c.inconclusive + c.failed;
            writeln!(f, "{n:<16} {:>9} {:>9} {:>12} {:>9} {:>8.1}", c.proven, c.tested, c.inconclusive, c.failed, c.proven as f64 * 100.0 / all.max(1) as f64)?;
        }
        Ok(())
    }
}
