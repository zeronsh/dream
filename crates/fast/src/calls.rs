use crate::analyze::*;
use crate::edges::*;
use crate::regs::*;
use crate::Compiler;
use dream_base::List;
use dream_ir::*;
use dream_x64::abi::{Assigner, CALLEE_SAVED, CALLER_SAVED, CTX, Place};
use dream_x64::*;
use dream_x64::Mem;

const PUSH_ORDER: [Reg; 6] = [Reg::RBX, Reg::RBP, Reg::R12, Reg::R13, Reg::R14, Reg::R15];
pub const PROLOGUE_ROOM: usize = 96;
const EPILOGUE_ROOM: usize = 32;
const SYSCALL_CLOBBERS: RegSet =
    RegSet::of(&[Reg::RAX, Reg::RCX, Reg::R11, Reg::RDI, Reg::RSI, Reg::RDX, Reg::R10, Reg::R8, Reg::R9]);

#[derive(Clone, Copy)]
pub enum Jump {
    Sym(FuncId),
    Rax,
}

impl<'a> Compiler<'a> {
    pub fn lay_out_frame(&mut self) {
        let f = self.f;
        self.frame = self.out_area as i32;
        self.slot_at.clear();
        self.realign = 0;
        for s in f.slots.iter() {
            let align = 1i64 << s.align_log2.min(30);
            if align > 16 {
                self.realign = self.realign.max(align as i32);
            }
            let at = (self.frame as i64 + align - 1) & -align;
            let end = at + s.size as i64;
            assert!(end < INCOMING as i64, "stack frame of @{} is too large", self.m.decls[self.id].name);
            self.slot_at.push(at as i32);
            self.frame = end as i32;
        }
    }

    pub fn entry(&mut self) {
        let f = self.f;
        let sig = &f.sig;
        self.r = Regs::EMPTY;
        let params = &f.blocks[Function::ENTRY].params;
        let mut a = Assigner::default();
        let mut on_stack = false;
        for (&v, p) in params.iter().zip(&sig.params) {
            match a.arg(p) {
                Place::Reg(CTX) => self.inf_mut(v).kind = Kind::Ctx,
                Place::Reg(r) => self.define(v, r),
                Place::Stack(_) => on_stack = true,
            }
        }
        self.incoming_bytes = a.stack_bytes();
        if !on_stack {
            return;
        }
        let mut a = Assigner::default();
        for (&v, p) in params.iter().zip(&sig.params) {
            if let Place::Stack(o) = a.arg(p)
                && self.inf(v).uses != 0
            {
                let at = INCOMING + o as i32;
                if self.class_of(p.ty) & !self.r.occ != 0 {
                    let r = self.alloc_for(v);
                    self.load_slot(r, p.ty, at);
                    self.define(v, r);
                    self.unlock();
                } else {
                    let ty = Type::I8.vec(if p.ty.bytes() > 16 { 32 } else if p.ty.bytes() > 8 { 16 } else { 8 });
                    self.load_slot(V15, ty, at);
                    let s = self.slot_of(v);
                    self.store_slot(s, ty, V15);
                }
            }
        }
    }

    pub fn pushes(&self) -> impl DoubleEndedIterator<Item = Reg> + use<> {
        let used = self.used & CALLEE_SAVED.0 | if self.realign != 0 { bit(Reg::RBP) } else { 0 };
        PUSH_ORDER.into_iter().filter(move |r| used & bit(*r) != 0)
    }
    pub fn finish_frame(&mut self) -> (usize, u32) {
        let pushes = self.pushes().count() as i32;
        let mut size = (self.frame + 7) & !7;
        let aligned = self.makes_calls || self.out_area != 0 || self.f.slots.iter().any(|s| s.align_log2 == 4);
        if self.realign == 0 && aligned && (size + pushes * 8) % 16 != 8 {
            size += 8;
        }
        self.frame_bytes = size;
        let restores = size != 0 || pushes != 0 || self.realign != 0;
        if self.shares_epilogue {
            let l = self.epilogue;
            self.a.bind(l);
        }
        if self.shares_epilogue || self.returns_at_end {
            self.leave_frame();
            self.a.ret();
        }
        if !restores {
            for &at in &self.returns {
                self.a.buf[at as usize] = 0xc3;
            }
        }
        for k in 0..self.tails.len() {
            let (at, to) = self.tails[k];
            let end = self.a.buf.len();
            self.leave_frame();
            match to {
                Jump::Sym(f) => self.a.jmp_sym(Sym::Func(f)),
                Jump::Rax => self.a.jmp_rm(Reg::RAX),
            }
            let n = self.a.buf.len() - end;
            assert!(n <= EPILOGUE_ROOM);
            if let Jump::Sym(_) = to {
                self.a.relocs.last_mut().unwrap().offset -= end as u32 - at;
            }
            self.a.buf.copy_within(end.., at as usize);
            self.a.buf.truncate(end);
        }
        let end = self.a.buf.len();
        for r in self.pushes() {
            self.a.push(r);
        }
        if self.realign != 0 {
            self.a.mov(Sz::Q, Reg::RBP, Reg::RSP);
        }
        if size != 0 {
            self.a.alu_imm(Alu::Sub, Sz::Q, Reg::RSP, size);
        }
        self.a.probe_stack(size, self.realign);
        if self.realign != 0 {
            self.a.alu_imm(Alu::And, Sz::Q, Reg::RSP, -self.realign);
        }
        let n = self.a.buf.len() - end;
        assert!(n <= PROLOGUE_ROOM);
        let skip = PROLOGUE_ROOM - n;
        self.a.buf.copy_within(end.., skip);
        self.a.buf.truncate(end);
        let above = 8 + pushes * 8;
        for k in 0..self.incoming.len() {
            let at = self.incoming[k] as usize;
            let old = i32::from_le_bytes(self.a.buf[at..at + 4].try_into().unwrap());
            let new = old - INCOMING + if self.realign != 0 { above } else { above + size };
            self.a.buf[at..at + 4].copy_from_slice(&new.to_le_bytes());
        }
        (skip, (above + size + self.realign + self.extra_stack as i32) as u32)
    }
    fn leave_frame(&mut self) {
        if self.realign != 0 {
            self.a.mov(Sz::Q, Reg::RSP, Reg::RBP);
        } else if self.frame_bytes != 0 {
            if self.keeps_flags {
                self.a.lea(Sz::Q, Reg::RSP, Mem::base(Reg::RSP, self.frame_bytes));
            } else {
                self.a.alu_imm(Alu::Add, Sz::Q, Reg::RSP, self.frame_bytes);
            }
        }
        for r in self.pushes().rev() {
            self.a.pop(r);
        }
    }

    pub fn ret(&mut self, l: List<Value>, failed: bool) {
        let f = self.f;
        let mut moves = std::mem::take(&mut self.moves);
        moves.clear();
        let mut a = Assigner::default();
        for &v in &f.vals[l] {
            let Place::Reg(r) = a.ret(self.inf(v).ty) else { panic!("too many results for registers") };
            let m = self.move_from(v, r.0, -1);
            if m.src != m.dst {
                moves.push(m);
            }
        }
        self.moves = moves;
        self.run_moves();
        if f.sig.errs.is_some() {
            if failed { self.a.stc() } else { self.a.clc() }
        }
        if self.cur as usize + 1 == self.order.len() {
            self.returns_at_end = true;
        } else {
            self.shares_epilogue = true;
            self.returns.push(self.a.pos());
            let l = self.epilogue;
            self.a.jmp(l);
        }
        for v in &f.vals[l] {
            self.release(*v);
        }
    }

    fn save_across(&mut self, clobbers: RegSet) {
        let mut m = self.r.occ & clobbers.0;
        while m != 0 {
            let r = Reg(m.trailing_zeros() as u8);
            m &= m - 1;
            let v = Value(self.r.v[r.0 as usize]);
            let i = *self.inf(v);
            if i.uses > 0 || i.last > self.cur * 2 {
                if !r.is_vec() && i.flags & CROSSES_CALL != 0 && !i.kind.is_remat() {
                    let free = self.gprs & CALLEE_SAVED.0 & !self.r.occ;
                    if free != 0 {
                        let known = free & self.used;
                        let d = Reg(if known != 0 { known } else { free }.trailing_zeros() as u8);
                        self.used |= bit(d);
                        self.copy(d, r, i.ty);
                        let clean = self.r.clean & bit(r) != 0;
                        self.r.occ &= !bit(r);
                        self.place(v, d, clean);
                        continue;
                    }
                }
                self.spill(r);
            }
            self.r.occ &= !bit(r);
        }
    }
    fn settle_args(&mut self, vals: &[Value]) {
        for v in vals {
            self.inf_mut(*v).uses -= 1;
        }
    }
    pub fn bury_args(&mut self, vals: &[Value]) {
        for (k, v) in vals.iter().enumerate() {
            if self.inf(*v).uses == 0 && !vals[..k].contains(v) {
                self.dead(*v);
            }
        }
    }

    fn call(&mut self, callee: Callee, args: List<Value>) {
        let f = self.f;
        let sig = self.m.callee_sig(callee);
        self.makes_calls = true;
        self.unlock();
        let vals = &f.vals[args];
        let mut moves = std::mem::take(&mut self.moves);
        moves.clear();
        let mut a = Assigner::default();
        let mut own_ctx = true;
        for (&v, p) in vals.iter().zip(&sig.params) {
            let m = match a.arg(p) {
                Place::Reg(r) => self.move_from(v, r.0, -1),
                Place::Stack(o) => self.move_from(v, ON_STACK, o as i32),
            };
            if m.dst != ON_STACK && m.src == m.dst {
                continue;
            }
            own_ctx &= m.dst != CTX.0;
            moves.push(m);
        }
        let mut direct = None;
        let mut via = [Value::NONE; 1];
        match callee {
            Callee::Func(g) => direct = Some(g),
            Callee::Indirect(v, _) => {
                via[0] = v;
                if self.inf(v).kind == Kind::FuncAddr {
                    direct = Some(FuncId(self.inf(v).aux as u32));
                } else {
                    moves.push(self.move_from(v, Reg::RAX.0, -1));
                }
            }
        }
        if via[0].is_some() {
            self.settle_args(&via);
        }
        self.settle_args(vals);
        self.moves = moves;
        self.save_across(CALLER_SAVED);
        let mut ctx_slot = -1;
        if !own_ctx {
            ctx_slot = self.new_slot(0);
            self.store_slot(ctx_slot, Type::I64, CTX);
        }
        self.run_moves();
        match direct {
            Some(g) => {
                self.a.call(Sym::Func(g));
                if self.callees.last() != Some(&g) {
                    self.callees.push(g);
                }
            }
            None => {
                self.a.call_rm(Reg::RAX);
                self.indirect = true;
            }
        }
        if !own_ctx {
            self.load_slot(CTX, Type::I64, ctx_slot);
            self.free_slots[0].push(ctx_slot);
        }
        if via[0].is_some() && self.inf(via[0]).uses == 0 && !vals.contains(&via[0]) {
            self.dead(via[0]);
        }
        self.bury_args(vals);
    }
    pub fn call_inst(&mut self, callee: Callee, args: List<Value>, n: &InstNode) {
        self.call(callee, args);
        let mut a = Assigner::default();
        for v in n.results() {
            let Place::Reg(r) = a.ret(self.inf(v).ty) else { panic!("too many results for registers") };
            self.define(v, r);
        }
    }
    fn result_regs(tys: &[Type], out: &mut [Reg; 16]) -> usize {
        let mut a = Assigner::default();
        for (k, t) in tys.iter().enumerate() {
            let Place::Reg(r) = a.ret(*t) else { panic!("too many results for registers") };
            out[k] = r;
        }
        tys.len()
    }
    pub fn invoke(&mut self, callee: Callee, args: List<Value>, ok: Target, err: Target) {
        self.call(callee, args);
        let sig = self.m.callee_sig(callee);
        let (mut good, mut bad) = ([Reg::RAX; 16], [Reg::RAX; 16]);
        let n = Self::result_regs(&sig.rets, &mut good);
        let k = Self::result_regs(sig.errs.as_deref().unwrap_or(&[]), &mut bad);
        let then = Edge { to: err.block, args: err.args, lead: &bad[..k] };
        let els = Edge { to: ok.block, args: ok.args, lead: &good[..n] };
        self.branch(Cnd::One(Cond::C), then, els);
        self.release_args(ok);
        self.release_args(err);
    }

    pub fn tail_call(&mut self, callee: Callee, args: List<Value>) {
        let f = self.f;
        let sig = self.m.callee_sig(callee);
        let vals = &f.vals[args];
        let mut a = Assigner::default();
        let mut fits = true;
        for (&v, p) in vals.iter().zip(&sig.params) {
            if a.arg(p) == Place::Reg(CTX) && self.inf(v).kind != Kind::Ctx {
                fits = false;
            }
        }
        if !fits || a.stack_bytes() > self.incoming_bytes {
            self.call(callee, args);
            if self.cur as usize + 1 == self.order.len() {
                self.returns_at_end = true;
            } else {
                self.shares_epilogue = true;
                self.returns.push(self.a.pos());
                let l = self.epilogue;
                self.a.jmp(l);
            }
            return;
        }
        let mut moves = std::mem::take(&mut self.moves);
        moves.clear();
        let mut a = Assigner::default();
        for (&v, p) in vals.iter().zip(&sig.params) {
            let m = match a.arg(p) {
                Place::Reg(r) => self.move_from(v, r.0, -1),
                Place::Stack(o) => self.move_from(v, ON_STACK, INCOMING + o as i32),
            };
            if m.dst == ON_STACK || m.src != m.dst {
                moves.push(m);
            }
        }
        let to = match callee {
            Callee::Func(g) => Jump::Sym(g),
            Callee::Indirect(v, _) if self.inf(v).kind == Kind::FuncAddr => Jump::Sym(FuncId(self.inf(v).aux as u32)),
            Callee::Indirect(v, _) => {
                moves.push(self.move_from(v, Reg::RAX.0, -1));
                Jump::Rax
            }
        };
        match to {
            Jump::Sym(g) => self.callees.push(g),
            Jump::Rax => self.indirect = true,
        }
        self.moves = moves;
        self.run_moves();
        self.tails.push((self.a.pos(), to));
        self.a.nops(EPILOGUE_ROOM);
        if let Callee::Indirect(v, _) = callee {
            self.release(v);
        }
        for v in vals {
            self.release(*v);
        }
    }

    pub fn syscall(&mut self, args: List<Value>, result: Value) {
        const REGS: [Reg; 7] = [Reg::RAX, Reg::RDI, Reg::RSI, Reg::RDX, Reg::R10, Reg::R8, Reg::R9];
        let f = self.f;
        let vals = &f.vals[args];
        self.fixed_args(vals, &REGS, SYSCALL_CLOBBERS);
        self.a.syscall();
        self.bury_args(vals);
        self.define(result, Reg::RAX);
    }
    pub fn fixed_args(&mut self, vals: &[Value], regs: &[Reg], clobbers: RegSet) {
        self.unlock();
        let mut moves = std::mem::take(&mut self.moves);
        moves.clear();
        for (&v, r) in vals.iter().zip(regs) {
            let m = self.move_from(v, r.0, -1);
            if m.src != m.dst {
                moves.push(m);
            }
        }
        self.moves = moves;
        self.settle_args(vals);
        self.save_across(clobbers);
        self.run_moves();
    }
    pub fn switch_stack(&mut self, save: Value, to: Value, arg: Value, result: Value) {
        let vals = [save, to, arg];
        self.fixed_args(&vals, &[Reg::RCX, Reg::RDX, Reg::RAX], CALLER_SAVED);
        self.makes_calls = true;
        self.extra_stack = self.extra_stack.max(56);
        let resume = self.a.label();
        self.a.mov(Sz::Q, Reg::RDI, Reg::RAX);
        self.a.lea(Sz::Q, Reg::R8, Mem::label(resume));
        self.a.push(Reg::R8);
        for r in PUSH_ORDER {
            self.a.push(r);
        }
        self.a.mov_store(Sz::Q, Mem::base(Reg::RCX, 0), Reg::RSP);
        self.a.mov(Sz::Q, Reg::RSP, Reg::RDX);
        for r in PUSH_ORDER.into_iter().rev() {
            self.a.pop(r);
        }
        self.a.ret();
        self.a.bind(resume);
        self.bury_args(&vals);
        self.define(result, Reg::RAX);
    }

    pub fn switch(&mut self, val: Value, cases: List<(i64, Target)>, default: Target) {
        let f = self.f;
        let ty = self.inf(val).ty;
        let bits = ty.scalar_bits();
        let mut keys = std::mem::take(&mut self.keys);
        keys.clear();
        for (k, (c, _)) in f.cases[cases].iter().enumerate() {
            let c = if bits == 64 { *c } else { c << (64 - bits) >> (64 - bits) };
            keys.push((c, k as u32));
        }
        keys.sort_unstable();
        keys.dedup_by_key(|k| k.0);
        let targets = &f.cases[cases];
        let n = targets.len();
        let sz = Sz::of(ty);
        let mut value = self.reg(val);
        if ty == Type::B1 {
            let t = self.gpr_temp();
            self.a.movzx(Sz::B, t, value);
            self.a.unary(Un1::Neg, Sz::D, t);
            value = t;
        }
        let range = if keys.is_empty() { 0 } else { (keys[keys.len() - 1].0 as i128 - keys[0].0 as i128) as u128 };
        let dense = keys.len() >= 4 && range < 8 * keys.len() as u128;
        let wide = keys.iter().any(|k| k.0 != k.0 as i32 as i64);
        let t = if dense { self.gpr_temp() } else { value };
        let big = if wide { Some(self.gpr_temp()) } else { None };
        let mut labels = std::mem::take(&mut self.case_labels);
        labels.clear();
        for t in targets.iter().map(|(_, t)| t).chain([&default]) {
            self.prepare((*t).into());
            labels.push(if self.moves.is_empty() { self.block_label(t.block) } else { self.a.label() });
        }
        if dense {
            let (min, range) = (keys[0].0, range as i32);
            if sz == Sz::Q { self.a.mov(Sz::Q, t, value) } else { self.a.movsx(sz, Sz::Q, t, value) }
            if min == min as i32 as i64 {
                if min != 0 {
                    self.a.alu_imm(Alu::Sub, Sz::Q, t, min as i32);
                }
            } else {
                let m = big.unwrap();
                self.a.mov_imm(m, min);
                self.a.alu(Alu::Sub, Sz::Q, t, m);
            }
            self.a.alu_imm(Alu::Cmp, Sz::Q, t, range);
            self.a.jcc(Cond::A, labels[n]);
            let mut at = 0;
            let table = self.a.jump_table((0..=range as i64).map(|d| {
                if keys[at].0 - min == d {
                    at += 1;
                    labels[keys[at - 1].1 as usize]
                } else {
                    labels[n]
                }
            }));
            self.a.jmp_rm(Mem::index(t, 8, 0).linked_rodata(table));
        } else {
            self.search(&keys, value, sz, big, &labels);
        }
        self.keys = keys;
        self.unlock();
        for (l, t) in labels.iter().zip(targets.iter().map(|(_, t)| t).chain([&default])) {
            let to = self.block_label(t.block);
            if *l != to {
                self.a.bind(*l);
                self.prepare((*t).into());
                self.run_moves();
                self.a.jmp(to);
            }
        }
        self.case_labels = labels;
        self.release(val);
        for (_, t) in targets {
            self.release_args(*t);
        }
        self.release_args(default);
    }
    fn search(&mut self, keys: &[(i64, u32)], v: Reg, sz: Sz, t: Option<Reg>, labels: &[Label]) {
        if keys.len() <= 4 {
            for k in keys {
                self.compare_key(v, k.0, sz, t);
                self.a.jcc(Cond::E, labels[k.1 as usize]);
            }
            self.a.jmp(labels[labels.len() - 1]);
            return;
        }
        let mid = keys.len() / 2;
        let above = self.a.label();
        self.compare_key(v, keys[mid].0, sz, t);
        self.a.jcc(Cond::Ge, above);
        self.search(&keys[..mid], v, sz, t, labels);
        self.a.bind(above);
        self.search(&keys[mid..], v, sz, t, labels);
    }
    fn compare_key(&mut self, v: Reg, key: i64, sz: Sz, t: Option<Reg>) {
        if key == 0 {
            self.a.test(sz, v, v);
        } else if key == key as i32 as i64 {
            self.a.alu_imm(Alu::Cmp, sz, v, key as i32);
        } else {
            let t = t.unwrap();
            self.a.mov_imm(t, key);
            self.a.alu(Alu::Cmp, sz, v, t);
        }
    }
}
