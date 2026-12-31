use crate::Compiler;
use crate::analyze::*;
use crate::edges::*;
use crate::machine::*;
use crate::regs::*;
use dream_asm::Template;
use dream_base::List;
use dream_ir::*;
use dream_obj::{Height, Label};

const MOST_RESULTS: usize = 24;

impl<M: Machine> Compiler<'_, M>
where
    Self: Backend<M>,
{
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
            assert!(end < FRAME_HOME as i64, "stack frame of @{} is too large", self.m.decls[self.id].name);
            self.slot_at.push(at as i32);
            self.frame = end as i32;
        }
    }

    pub fn entry(&mut self) {
        let f = self.f;
        let sig = &f.sig;
        self.r = Regs::EMPTY;
        let params = &f.blocks[Function::ENTRY].params;
        let mut a = M::Assigner::of(sig.conv);
        let mut on_stack = false;
        let mut apart = Value::NONE;
        for (&v, p) in params.iter().zip(&sig.params) {
            match a.arg(p) {
                Place::Reg(_) if p.has(Param::CTX) => self.inf_mut(v).kind = Kind::Ctx,
                Place::Reg(r) if r == M::CTX => apart = v,
                Place::Reg(r) if self.is_frame(r) => on_stack = true,
                Place::Reg(r) => self.define(v, r),
                Place::Stack(_) => on_stack = true,
            }
        }
        if apart.is_some() && self.inf(apart).uses != 0 {
            let r = self.alloc_for(apart);
            self.copy(r, M::CTX, self.inf(apart).ty);
            self.define(apart, r);
            self.unlock();
        }
        self.incoming_bytes = if sig.conv == Conv::Chain { M::chain_stack(self.before_avx) } else { a.stack_bytes() };
        if !on_stack {
            return;
        }
        let mut a = M::Assigner::of(sig.conv);
        for (&v, p) in params.iter().zip(&sig.params) {
            let at = match a.arg(p) {
                Place::Stack(o) => INCOMING + o as i32,
                Place::Reg(r) if self.is_frame(r) => FRAME_HOME,
                Place::Reg(_) => continue,
            };
            if self.inf(v).uses != 0 {
                if self.class_of(p.ty) & !self.r.occ != 0 {
                    let r = self.alloc_for(v);
                    self.load_slot(r, p.ty, at);
                    self.define(v, r);
                    self.unlock();
                } else {
                    let ty = Type::I8.vec((p.ty.bytes().max(8)).next_power_of_two());
                    self.load_slot(M::VEC_SCRATCH, ty, at);
                    let s = self.slot_of(v);
                    self.store_slot(s, ty, M::VEC_SCRATCH);
                }
            }
        }
    }


    pub fn ret(&mut self, l: List<Value>, failed: bool) {
        let f = self.f;
        let mut moves = std::mem::take(&mut self.moves);
        moves.clear();
        let mut a = M::Assigner::of(f.sig.conv);
        for &v in &f.vals[l] {
            let Place::Reg(r) = a.ret(self.inf(v).ty) else { panic!("too many results for registers") };
            let m = self.move_from(v, r.n(), -1);
            if m.src != m.dst {
                moves.push(m);
            }
        }
        self.moves = moves;
        self.run_moves();
        if f.sig.errs.is_some() {
            self.outcome(failed);
        }
        self.before_return();
        self.leave();
        for v in &f.vals[l] {
            self.release(*v);
        }
    }

    fn leave(&mut self) {
        if self.cur as usize + 1 == self.order.len() {
            self.returns_at_end = true;
        } else {
            self.shares_epilogue = true;
            self.returns.push(self.a.pos());
            self.go_home();
        }
    }
    fn save_across(&mut self, clobbers: u64, keeps_halves: bool) {
        let sources = self.r.occ;
        let mut m = sources & clobbers;
        while m != 0 {
            let r = M::Reg::new(m.trailing_zeros() as u8);
            m &= m - 1;
            let v = Value(self.r.v.get(r.n() as usize));
            let i = *self.inf(v);
            if keeps_halves && M::keeps(r, i.ty) {
                continue;
            }
            if i.uses > 0 || i.last > self.cur * 2 {
                if i.flags & CROSSES_CALL != 0 && !i.kind.is_remat() {
                    let free = self.class_of(i.ty) & M::callee_saved_for(i.ty) & !(self.r.occ | sources | clobbers);
                    if free != 0 {
                        let known = free & self.used;
                        let d = M::Reg::new(if known != 0 { known } else { free }.trailing_zeros() as u8);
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
        let sig = &*M::signature(self.m.callee_sig(callee), self.before_avx);
        self.makes_calls = true;
        self.unlock();
        let vals = &f.vals[args];
        let mut moves = std::mem::take(&mut self.moves);
        moves.clear();
        let mut a = M::Assigner::of(sig.conv);
        let mut own_ctx = sig.conv != Conv::Chain;
        let mut rest = vals.iter();
        for p in &sig.params {
            for _ in 0..M::Assigner::parts(p.ty) {
                let v = *rest.next().unwrap();
                let m = match a.arg(p) {
                    Place::Reg(r) => self.move_from(v, r.n(), -1),
                    Place::Stack(o) => self.move_from(v, ON_STACK, o as i32),
                };
                if m.dst != ON_STACK && m.src == m.dst {
                    continue;
                }
                own_ctx &= m.dst != M::CTX.n();
                moves.push(m);
            }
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
                    moves.push(self.move_from(v, M::VIA.n(), -1));
                }
            }
        }
        if via[0].is_some() {
            self.settle_args(&via);
        }
        self.settle_args(vals);
        self.moves = moves;
        let clobbers = M::clobbers(sig.conv);
        self.used |= clobbers & M::CALLEE;
        self.save_across(clobbers, true);
        self.packs_args = sig.conv == Conv::Apple;
        let frame = M::FRAME.filter(|r| self.realign != 0 && clobbers & bit(*r) != 0);
        let kept = [(!own_ctx).then_some(M::CTX), frame].map(|r| {
            let r = r?;
            let slot = self.new_slot(0);
            self.store_slot(slot, Type::I64, r);
            Some((r, slot))
        });
        self.run_moves();
        self.call_to(direct, sig);
        match direct {
            Some(g) => {
                if self.callees.last() != Some(&g) {
                    self.callees.push(g);
                }
            }
            None if sig.conv == Conv::System => (self.asks_system, self.looks_outside) = (true, true),
            None => self.indirect = true,
        }
        for (r, slot) in kept.into_iter().flatten() {
            self.load_slot(r, Type::I64, slot);
            self.free_slots[0].push(slot);
        }
        if via[0].is_some() && self.inf(via[0]).uses == 0 && !vals.contains(&via[0]) {
            self.dead(via[0]);
        }
        self.bury_args(vals);
    }
    fn machine(&mut self, t: &Template, args: List<Value>, n: &InstNode) {
        let f = self.f;
        let regs = t.some_registers();
        self.looks_outside = true;
        let place = |r: dream_asm::Reg| M::Reg::new(r.n + M::FILES[r.file as usize]);
        self.makes_calls = true;
        self.machine_stack = self.machine_stack.max(t.stack);
        self.unlock();
        let vals = &f.vals[args];
        let mut moves = std::mem::take(&mut self.moves);
        moves.clear();
        for (k, v) in t.inputs().zip(vals) {
            let m = self.move_from(*v, place(regs[k]).n(), -1);
            if m.src != m.dst {
                moves.push(m);
            }
        }
        self.settle_args(vals);
        self.moves = moves;
        let lost = regs.iter().chain(&t.changes).filter(|r| r.file != dream_asm::File::Mask || M::FILES[2] > 0).fold(0, |all, r| all | bit(place(*r)));
        let mut m = self.r.occ & lost;
        while m != 0 {
            let r = M::Reg::new(m.trailing_zeros() as u8);
            m &= m - 1;
            let v = Value(self.r.v.get(r.n() as usize));
            let i = *self.inf(v);
            if i.uses > 0 || i.last > self.cur * 2 {
                self.spill(r);
            }
            self.r.occ &= !bit(r);
        }
        self.used |= lost & M::CALLEE;
        let frame = M::FRAME.filter(|r| self.realign != 0 && lost & bit(*r) != 0).map(|r| {
            let slot = self.new_slot(0);
            self.store_slot(slot, Type::I64, r);
            (r, slot)
        });
        self.run_moves();
        let code = t.encode(&regs).unwrap_or_else(|e| panic!("assembly that was checked is refused: {}", e.message));
        self.a.height(if t.stack > 0 || frame.is_some() { Height::UNKNOWN } else { Height::BODY });
        self.a.code(&code);
        self.bury_args(vals);
        let mut results: Vec<(Value, M::Reg)> = t.outputs().zip(n.results()).map(|(k, v)| (v, place(regs[k]))).collect();
        if let Some((r, slot)) = frame {
            if let Some(result) = results.iter_mut().find(|p| p.1 == r) {
                self.locked |= lost;
                let to = self.alloc(self.gprs);
                self.copy(to, r, self.inf(result.0).ty);
                result.1 = to;
            }
            self.load_slot(r, Type::I64, slot);
            self.free_slots[0].push(slot);
        }
        self.a.height(Height::BODY);
        for (v, r) in results {
            self.define(v, r);
        }
    }
    pub fn call_inst(&mut self, callee: Callee, args: List<Value>, n: &InstNode) {
        if let Callee::Func(id) = callee
            && let Some(t) = Template::read(&self.m.decls[id].name)
        {
            return self.machine(&t, args, n);
        }
        self.call(callee, args);
        let mut a = M::Assigner::of(self.m.callee_sig(callee).conv);
        for v in n.results() {
            let Place::Reg(r) = a.ret(self.inf(v).ty) else { panic!("too many results for registers") };
            self.define(v, r);
        }
    }
    fn result_regs(conv: Conv, tys: &[Type], out: &mut [M::Reg; MOST_RESULTS]) -> usize {
        let mut a = M::Assigner::of(conv);
        let mut n = 0;
        for t in tys {
            for _ in 0..M::Assigner::parts(*t) {
                let Place::Reg(r) = a.ret(*t) else { panic!("too many results for registers") };
                out[n] = r;
                n += 1;
            }
        }
        n
    }
    fn is_frame(&self, r: M::Reg) -> bool {
        self.realign != 0 && M::FRAME == Some(r)
    }
    pub fn invoke(&mut self, callee: Callee, args: List<Value>, ok: Target, err: Target) {
        self.call(callee, args);
        let sig = &*M::signature(self.m.callee_sig(callee), self.before_avx);
        let (mut good, mut bad) = ([M::VIA; MOST_RESULTS], [M::VIA; MOST_RESULTS]);
        let n = Self::result_regs(sig.conv, &sig.rets, &mut good);
        let k = Self::result_regs(sig.conv, sig.errs.as_deref().unwrap_or(&[]), &mut bad);
        let then = Edge { to: err.block, args: err.args, lead: &bad[..k] };
        let els = Edge { to: ok.block, args: ok.args, lead: &good[..n] };
        self.branch(M::Cnd::FAILED, then, els);
        self.release_args(ok);
        self.release_args(err);
    }

    pub fn tail_call(&mut self, callee: Callee, args: List<Value>) {
        let f = self.f;
        let sig = &*M::signature(self.m.callee_sig(callee), self.before_avx);
        let vals = &f.vals[args];
        let mut a = M::Assigner::of(sig.conv);
        let mut fits = f.sig.conv != Conv::Win64;
        let mut rest = vals.iter();
        for p in &sig.params {
            for _ in 0..M::Assigner::parts(p.ty) {
                let v = *rest.next().unwrap();
                a.arg(p);
                if p.has(Param::CTX) && self.inf(v).kind != Kind::Ctx {
                    fits = false;
                }
            }
        }
        if !fits || a.stack_bytes() > self.incoming_bytes {
            self.call(callee, args);
            self.before_return();
            return self.leave();
        }
        let mut moves = std::mem::take(&mut self.moves);
        moves.clear();
        let mut a = M::Assigner::of(sig.conv);
        let mut rest = vals.iter();
        for p in &sig.params {
            for _ in 0..M::Assigner::parts(p.ty) {
                let v = *rest.next().unwrap();
                let m = match a.arg(p) {
                    Place::Reg(r) if self.is_frame(r) => self.move_from(v, ON_STACK, FRAME_HOME),
                    Place::Reg(r) => self.move_from(v, r.n(), -1),
                    Place::Stack(o) => self.move_from(v, ON_STACK, INCOMING + o as i32),
                };
                if m.dst == ON_STACK || m.src != m.dst {
                    moves.push(m);
                }
            }
        }
        let to = match callee {
            Callee::Func(g) => Jump::Sym(g),
            Callee::Indirect(v, _) if self.inf(v).kind == Kind::FuncAddr => Jump::Sym(FuncId(self.inf(v).aux as u32)),
            Callee::Indirect(v, _) => {
                moves.push(self.move_from(v, M::VIA.n(), -1));
                Jump::Register
            }
        };
        match to {
            Jump::Sym(g) => self.callees.push(g),
            Jump::Register => self.indirect = true,
        }
        self.moves = moves;
        self.packs_args = sig.conv == Conv::Apple;
        self.run_moves();
        self.tails.push((self.a.pos(), to));
        self.reserve_tail(to);
        if let Callee::Indirect(v, _) = callee {
            self.release(v);
        }
        for v in vals {
            self.release(*v);
        }
    }

    pub fn fixed_args(&mut self, vals: &[Value], regs: &[M::Reg], clobbers: u64) {
        self.args_in(vals, regs, clobbers, true);
    }
    pub fn change_stack(&mut self, vals: [Value; 4], result: Value) {
        let vals = &vals[..if vals[3].is_some() { 4 } else { 3 }];
        let (regs, given) = M::CHANGES_STACK;
        self.args_in(vals, &regs[..vals.len()], M::CLOBBERS | M::CALLEE, false);
        self.used |= M::CALLEE;
        self.makes_calls = true;
        let [frame, context] = [M::FRAME.filter(|_| self.realign != 0), Some(M::CTX)].map(|r| {
            let r = r?;
            let slot = self.new_slot(0);
            self.store_slot(slot, Type::I64, r);
            Some((r, slot))
        });
        self.switch_stack(vals.len() == 4);
        if frame.is_some() {
            self.a.height(Height::UNKNOWN);
        }
        for (r, slot) in frame.into_iter().chain(context) {
            self.load_slot(r, Type::I64, slot);
            self.free_slots[0].push(slot);
            self.a.height(Height::BODY);
        }
        self.bury_args(vals);
        self.define(result, given);
    }
    fn args_in(&mut self, vals: &[Value], regs: &[M::Reg], clobbers: u64, keeps_halves: bool) {
        self.unlock();
        let mut moves = std::mem::take(&mut self.moves);
        moves.clear();
        for (&v, r) in vals.iter().zip(regs) {
            let m = self.move_from(v, r.n(), -1);
            if m.src != m.dst {
                moves.push(m);
            }
        }
        self.moves = moves;
        self.settle_args(vals);
        self.save_across(clobbers, keeps_halves);
        self.run_moves();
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
        let range = if keys.is_empty() { 0 } else { (keys[keys.len() - 1].0 as i128 - keys[0].0 as i128) as u128 };
        let dense = self.tables && keys.len() >= 4 && range < 8 * keys.len() as u128 && range < M::LARGEST_TABLE;
        let wide = keys.iter().any(|k| k.0 != k.0 as i32 as i64);
        let case = self.case_registers(val, ty, dense, wide);
        let mut labels = std::mem::take(&mut self.case_labels);
        labels.clear();
        for t in targets.iter().map(|(_, t)| t).chain([&default]) {
            self.prepare((*t).into());
            labels.push(if self.moves.is_empty() { self.block_label(t.block) } else { self.a.label() });
        }
        if dense {
            let min = keys[0].0;
            let mut at = 0;
            let table = (0..=range as i64).map(|d| {
                if keys[at].0 - min == d {
                    at += 1;
                    labels[keys[at - 1].1 as usize]
                } else {
                    labels[n]
                }
            });
            self.jump_table(case, ty, min, range as i64, labels[n], table);
        } else {
            self.search(&keys, case, ty, &labels);
        }
        self.keys = keys;
        self.unlock();
        for (l, t) in labels.iter().zip(targets.iter().map(|(_, t)| t).chain([&default])) {
            let to = self.block_label(t.block);
            if *l != to {
                self.a.bind(*l);
                self.prepare((*t).into());
                self.run_moves();
                self.a.jump(to);
            }
        }
        self.case_labels = labels;
        self.release(val);
        for (_, t) in targets {
            self.release_args(*t);
        }
        self.release_args(default);
    }
    fn search(&mut self, keys: &[(i64, u32)], case: M::Case, ty: Type, labels: &[Label]) {
        if keys.len() <= 4 {
            for k in keys {
                self.jump_key(case, ty, k.0, Cc::Eq, labels[k.1 as usize]);
            }
            self.a.jump(labels[labels.len() - 1]);
            return;
        }
        let mid = keys.len() / 2;
        let above = self.a.label();
        self.jump_key(case, ty, keys[mid].0, Cc::Sge, above);
        self.search(&keys[..mid], case, ty, labels);
        self.a.bind(above);
        self.search(&keys[mid..], case, ty, labels);
    }
}
