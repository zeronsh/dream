use crate::flags::{self, Flags};
use crate::flow::Flow;
use crate::frame::{self, Frame};
use crate::layout::{Apart, FrameState, Layout, NONE, Node, Place, Terminal, layout};
use crate::mir::*;
use crate::resolve::{Allocation, Loc, Step, Tie, tie};
use dream_base::{BitSet, Span};
use dream_cpu::Cpu;
use dream_ir::{FuncId, TrapCode};
use dream_obj::{Code, Label, Tail};

pub trait Assembler: 'static {
    fn clear(&mut self);
    fn labels(&mut self, n: usize) -> Label;
    fn label(&mut self) -> Label;
    fn bind(&mut self, l: Label);
    fn jump(&mut self, l: Label);
    fn line(&mut self, span: Span);
    fn trap(&mut self, code: TrapCode, span: Span);
    fn align(&mut self, log2: u8);
    fn align_loop(&mut self, log2: u8, end: Label);
    fn align_ahead(&mut self) {}
    fn mark_prologue(&mut self);
    fn mark_frame(&mut self, framed: bool);
    fn here(&self) -> u32;
    fn piece(&self, from: u32) -> Code;
    fn moved(&self) -> u32 {
        0
    }
    fn hold(&mut self) {}
    fn join_tails(&mut self, tails: &mut Vec<Tail>);
    fn go_straight(&mut self, _: bool) {}
    fn share_end(&mut self, _: Label, _: bool, _: Label) -> bool {
        false
    }
    fn has_changed_flags(&mut self, _: u32) -> bool {
        false
    }
    fn wall(&mut self) {}
    fn ends_here(&mut self) {}
    fn gap(&mut self) {}
    fn before_apart(&mut self) {}
    fn set_apart(&mut self, _: Apart) {}
}

const RARE: f32 = 0.05;

pub struct Emitter<'a, M: Machine> {
    pub f: &'a MFunc<M>,
    pub fl: &'a Flow,
    pub a: &'a Allocation,
    pub at: MBlock,
    pub cpu: &'a Cpu,
    pub small: bool,
    cold: bool,
    pub spreads: bool,
    pub half: bool,
    pub asm: &'a mut M::Asm,
    pub frame: Frame,
    blocks: Label,
    trap_labels: Vec<Label>,
    trap_of: Vec<u32>,
    trap_list: Vec<(u32, bool)>,
    traps_laid: usize,
    pub framed: bool,
    pub loc: [Loc; 24],
    pub callees: Vec<FuncId>,
    pub indirect: bool,
    pub asks_system: bool,
    pub extra_stack: u32,
    pub also_changed: RegSet,
    pub notes: M::Notes,
    tables: Vec<(MBlock, u32)>,
    addresses: Vec<(u32, Label)>,
    rest: std::ops::Range<u32>,
    asked: BitSet,
    flags: Flags,
    tails: Vec<Tail>,
    apart: bool,
    alone: Option<Label>,
    returned: bool,
    pub elsewhere: Vec<Option<FuncId>>,
    returns: Vec<((u8, i32), Label)>,
    pub seen: Option<crate::emitted::Seen>,
}

pub trait Emit<M: Machine> {
    const JUMPS_ARE_SHORTER_WHEN_NEAR: bool = false;
    fn begin(&mut self);
    fn prologue(&mut self);
    fn prologue_again(&mut self) {
        unreachable!("a frame is built once");
    }
    fn leave_frame(&mut self) {
        unreachable!("a frame stays until the function returns");
    }
    fn take_stack(&mut self);
    fn clear_first(&mut self) {}
    fn steps(&mut self, steps: &[Step], flags_live: bool);
    fn stack_offset(&self, l: Loc) -> i64;
    fn lanes_are(&self) -> Option<(u8, u16)> {
        None
    }
    fn inst(&mut self, i: &MInst<M>);
    fn branch(&mut self, last: &MInst<M>, t: u32, e: u32, next: Option<u32>);
    fn table(&mut self, x: Reg, targets: Vec<Label>) -> u32;
    fn table_again(&mut self, x: Reg, table: u32) -> bool;
    fn jump_from(&mut self, x: Reg, table: Reg);
    fn lay_table(&mut self, at: Label, targets: Vec<Label>);
    fn finish(&mut self) -> Code;
    fn jump_elsewhere(&mut self, _: FuncId) {
        unreachable!("only a tail call leaves the function")
    }
    fn plan(&mut self, _: &Layout) {}
    fn enter(&mut self, _: u32) {}
    fn leave(&mut self, _: u32, _: &Node, _: &Layout) {}
}

pub fn emit<M: Machine>(f: &MFunc<M>, fl: &Flow, a: &Allocation, cpu: &Cpu, small: bool, cold: bool, check: bool, tell: &dyn Fn(u64), asm: &mut M::Asm) -> Code
where
    for<'a> Emitter<'a, M>: Emit<M>,
{
    let (written, halves_lost, needs) = frame::demands(f, a);
    let lost = M::clobbered_by(f.conv);
    let changed = |also: RegSet| M::told(if f.chained() { lost } else { written.union(halves_lost).union(also).inter(lost) });
    let early = M::tells_early(f).then(|| changed(RegSet::default()));
    early.into_iter().for_each(tell);
    let frame = Frame::plan(f, a, written);
    let lay = layout(f, fl, a, &needs, small);
    let stands = crate::check::stands_throughout(&lay);
    if let Some(is_there) = stands {
        let lost = written.inter(f.kept()).iter().find(|r| !(is_there && frame.saved.contains(r)));
        let is_wanted = needs.blocks.iter().chain(&needs.edges).any(|n| *n);
        assert!(lost.is_none() && (is_there || !is_wanted), "the frame does not hold what the function needs of it: {lost:?} {is_there} {is_wanted}");
    }
    if check || stands.is_none() {
        crate::check::frames(f, a, &lay, &frame.saved).unwrap_or_else(|e| panic!("the frame comes and goes at the wrong places: {e}\n{}", crate::dump::dump(f, Some(a))));
    }
    asm.clear();
    let blocks = asm.labels(lay.nodes.len());
    let mut e = Emitter {
        f,
        fl,
        a,
        at: MBlock(0),
        cpu,
        small,
        cold,
        spreads: cpu.spreads_forwards && !small && (f.chained() || lay.nodes.iter().any(|n| matches!(n.term, Terminal::Table) && n.block.is_some_and(|b| fl.depth(b) > 0))),
        half: false,
        asm,
        frame,
        blocks,
        trap_labels: vec![],
        trap_of: vec![u32::MAX; 2 * f.traps.len()],
        trap_list: vec![],
        traps_laid: 0,
        framed: false,
        loc: [Loc::None; 24],
        callees: vec![],
        indirect: false,
        asks_system: false,
        extra_stack: 0,
        also_changed: RegSet::default(),
        notes: M::Notes::default(),
        tables: vec![],
        addresses: vec![],
        rest: 0..0,
        asked: flags::repeated(f, fl, a, &lay),
        flags: Flags::new(lay.nodes.len()),
        tails: vec![],
        elsewhere: lay.elsewhere.clone(),
        alone: None,
        returned: false,
        apart: false,
        returns: vec![],
        seen: check.then(Default::default),
    };
    e.begin();
    e.run(&lay);
    e.flags.agree(f, fl, &lay);
    let mut c = e.finish();
    let below = M::frame_bytes(&e.frame);
    c.frame_size = M::RETURN_ADDRESS + below + e.extra_stack;
    c.knows_slots = true;
    c.slots = e.frame.slots.iter().zip(&f.slots).map(|(at, s)| at.map(|at| (at as i32 - below as i32, s.0))).collect();
    c.callees = e.callees;
    c.callees.sort();
    c.callees.dedup();
    c.has_indirect_calls = e.indirect;
    c.asks_system = e.asks_system;
    c.clobbers = changed(e.also_changed);
    assert!(early.is_none_or(|told| told == c.clobbers), "callers were told that {:x?} registers change, but {:x} do", early, c.clobbers);
    c
}

impl<M: Machine> Emitter<'_, M>
where
    Self: Emit<M>,
{
    pub fn tie(&mut self, i: &MInst<M>, free: impl Fn(Reg) -> Reg, mov: impl Fn(&mut Self, Reg, Reg)) -> usize {
        let (n, nd) = (i.n(), i.ndefs as usize);
        let at = |e: &Self, k: usize| if let Loc::Reg(r) = e.loc[k] { r } else { panic!("operand {k} is in {:?}, not in a register", e.loc[k]) };
        let k = match tie(i, self.f.opnds(i), &self.loc[..n]) {
            Tie::Same(k) => k,
            Tie::Move(k) => {
                mov(self, at(self, 0), at(self, nd + k));
                k
            }
            Tie::Exchange(k) => {
                let (d, from) = (at(self, 0), at(self, nd + k));
                let t = free(d);
                self.also_changed.add(t);
                mov(self, t, d);
                mov(self, d, from);
                let held = self.loc[0];
                for l in &mut self.loc[nd..n] {
                    if *l == held {
                        *l = Loc::Reg(t);
                    }
                }
                k
            }
        };
        self.loc[nd + k] = self.loc[0];
        k
    }
    pub fn machine(&mut self, i: &MInst<M>) -> Vec<u8> {
        let m = &self.f.machined[i.imm as usize];
        self.extra_stack = self.extra_stack.max(m.template.stack);
        let regs: Vec<dream_asm::Reg> = m.places.iter().zip(&m.template.operands).map(|(p, o)| {
            let Loc::Reg(r) = self.loc[*p as usize] else { unreachable!("an operand of assembly is in a register") };
            dream_asm::Reg { file: o.file, n: r.0 - M::of_machine(dream_asm::Reg { file: o.file, n: 0 }).0 }
        }).collect();
        m.template.encode(&regs).unwrap_or_else(|e| panic!("assembly that was checked is refused: {}", e.message))
    }
    pub fn leave_program(&mut self, call: i32) {
        let to_system = self.f.calls[call as usize].asks_system;
        *(if to_system { &mut self.asks_system } else { &mut self.indirect }) = true;
    }
    fn run(&mut self, lay: &Layout) {
        self.plan(lay);
        let mut ends: Vec<(u32, Label)> = vec![];
        let mut unframed = false;
        let mut was_built = false;
        let mut goes_on = false;
        self.apart = lay.nodes.iter().any(|n| n.apart != Apart::No);
        for k in 0..lay.order.len() {
            let n = lay.order[k];
            let node = &lay.nodes[n as usize];
            let next = lay.order.get(k + 1).copied();
            let is_entered = std::mem::take(&mut goes_on) || k > 0 && lay.falls_into(lay.order[k - 1], n);
            if k > 0 && !is_entered {
                let is_in_a_loop = !self.small && node.freq > 1.0 && lay.nodes[lay.order[k - 1] as usize].freq > 1.0;
                if Self::JUMPS_ARE_SHORTER_WHEN_NEAR && !is_in_a_loop {
                    self.lay_traps(&mut unframed);
                }
                if self.apart {
                    self.asm.gap();
                }
            }
            if node.leads && !self.small {
                self.asm.align_ahead();
            }
            if node.place != Place::Any && !self.small {
                let log2 = match node.place {
                    Place::Aligned => self.cpu.align_loop.trailing_zeros() as u8,
                    Place::OnALine => M::LOG2_OF_HANDLERS,
                    _ => 0,
                };
                if node.repeats == NONE {
                    self.asm.align(log2);
                } else {
                    let end = self.asm.label();
                    self.asm.align_loop(log2, end);
                    ends.push((node.repeats, end));
                }
            }
            self.asm.bind(self.label(n));
            if k == 0 && self.f.own_stack {
                self.take_stack();
            }
            if k == 0 && self.f.clears_first {
                self.clear_first();
            }
            if (node.frame == FrameState::None) != unframed {
                unframed = !unframed;
                self.asm.mark_frame(!unframed);
            }
            self.framed = matches!(node.frame, FrameState::Built | FrameState::Ends);
            let start = self.asm.here();
            self.asm.has_changed_flags(start);
            self.flags.enter(n);
            if node.frame == FrameState::Starts {
                if std::mem::replace(&mut was_built, true) {
                    self.prologue_again();
                } else {
                    self.asm.mark_prologue();
                    self.prologue();
                }
                self.framed = true;
            }
            if node.frame == FrameState::Ends {
                self.leave_frame();
                self.framed = false;
                unframed = true;
                self.asm.mark_frame(false);
            }
            self.enter(n);
            self.flags_after(start, flags::NOBODY);
            let is_alone = k > 0 && !is_entered && (self.small || !node.leads);
            self.alone = is_alone.then(|| self.label(n));
            self.returned = false;
            let known = self.returns.len();
            self.node(n, next, lay);
            self.flags.leave(n);
            if self.returned && self.returns.len() == known && (self.small || node.freq <= RARE) {
                goes_on = self.asm.share_end(self.label(n), is_alone, next.map_or(self.label(n), |next| self.label(next)));
            }
            for (_, end) in ends.extract_if(.., |x| x.0 == k as u32) {
                self.asm.bind(end);
            }
        }
        let mut tails = std::mem::take(&mut self.tails);
        self.asm.join_tails(&mut tails);
        self.asm.go_straight(!self.small);
        self.lay_traps(&mut unframed);
    }
    fn lay_traps(&mut self, unframed: &mut bool) {
        for k in self.traps_laid..self.trap_list.len() {
            let (t, framed) = self.trap_list[k];
            let (code, span) = self.f.traps[t as usize];
            if framed == *unframed {
                *unframed = !framed;
                self.asm.mark_frame(framed);
            }
            self.asm.bind(self.trap_labels[k]);
            self.asm.trap(code, span);
        }
        self.traps_laid = self.trap_list.len();
    }
    fn edge(&mut self, e: u32) {
        let start = self.asm.here();
        self.moves(self.a.edge(e), false);
        self.flags_after(start, flags::NOBODY);
    }
    fn flags_after(&mut self, start: u32, by: u32) {
        if M::HAS_FLAGS && self.asm.has_changed_flags(start) {
            self.flags.are_of(by);
        }
    }
    pub fn flags_stay(&self) -> bool {
        self.flags_are_live(self.rest.clone())
    }
    fn flags_are_live(&self, mut coming: std::ops::Range<u32>) -> bool {
        let reads = |i: u32| self.f.insts[i as usize].reads_flags() || self.asked.contains(i as usize);
        coming.find(|i| reads(*i) || M::spoils_flags(&self.f.insts[*i as usize])).is_some_and(reads)
    }
    pub fn label(&self, n: u32) -> Label {
        Label(self.blocks.0 + n)
    }
    pub fn trap_label(&mut self, t: u32) -> Label {
        let place = 2 * t as usize + self.framed as usize;
        if self.trap_of[place] == u32::MAX {
            let key = (self.f.traps[t as usize], self.framed);
            let k = self.trap_list.iter().position(|&(x, framed)| (self.f.traps[x as usize], framed) == key).unwrap_or_else(|| {
                self.trap_list.push((t, self.framed));
                let l = self.asm.label();
                self.trap_labels.push(l);
                self.trap_list.len() - 1
            });
            self.trap_of[place] = k as u32;
        }
        self.trap_labels[self.trap_of[place] as usize]
    }

    fn checked<T>(&mut self, i: u32, write: impl FnOnce(&mut Self) -> T) -> T {
        let Some(seen) = &mut self.seen else { return write(self) };
        seen.catch_up(self.asm);
        let changed_before = std::mem::take(&mut self.also_changed);
        let out = write(self);
        let flags_stay = self.flags_stay();
        crate::emitted::check(self, i, flags_stay);
        self.also_changed = self.also_changed.union(changed_before);
        out
    }
    fn moves(&mut self, steps: &[Step], flags_live: bool) {
        if self.seen.is_none() || steps.is_empty() {
            return self.steps(steps, flags_live);
        }
        let lanes = self.lanes_are();
        let seen = self.seen.as_mut().unwrap();
        seen.catch_up(self.asm);
        seen.lanes = lanes;
        let changed_before = std::mem::take(&mut self.also_changed);
        self.steps(steps, flags_live);
        crate::moved::check(self, steps, flags_live);
        self.also_changed = self.also_changed.union(changed_before);
    }

    fn node(&mut self, n: u32, next: Option<u32>, lay: &Layout) {
        let (f, a, node) = (self.f, self.a, &lay.nodes[n as usize]);
        if let Some(e) = node.enter {
            self.edge(e);
        }
        if let Some(b) = node.block {
            self.at = b;
            self.asm.hold();
            let d = &f.blocks[b];
            let mut at = a.before.partition_point(|x| x.0 < d.insts.start);
            for i in d.insts.clone() {
                let ins = &f.insts[i as usize];
                while at < a.before.len() && a.before[at].0 == i {
                    let (_, from, to) = a.before[at];
                    let start = self.asm.here();
                    self.moves(&a.steps[from as usize..to as usize], self.flags_are_live(i..d.insts.end));
                    self.flags_after(start, flags::NOBODY);
                    at += 1;
                }
                if self.asked.contains(i as usize) {
                    self.flags.are_as_if_by(f, self.fl, i);
                    continue;
                }
                if ins.reads_flags() {
                    self.flags.are_read(f, self.fl, d.insts.start, i);
                }
                if ins.at != u32::MAX {
                    self.asm.line(f.spans[ins.at as usize]);
                }
                if ins.op == M::Op::JMP || ins.op == M::Op::JCC || ins.op == M::Op::TABLE {
                    break;
                }
                let n = ins.n();
                if n <= self.loc.len() {
                    self.loc[..n].copy_from_slice(&a.loc[ins.range()]);
                }
                self.rest = i + 1..d.insts.end;
                let last = ins.op == M::Op::TAIL_CALL_IND && node.apart != Apart::No;
                if last {
                    self.asm.before_apart();
                }
                if ins.op == M::Op::RET && node.freq <= RARE && self.apart && self.framed && self.frame.size > 0 {
                    let kind = (if ins.reads_flags() { u8::MAX } else { ins.sub }, ins.imm);
                    if let Some((_, first)) = self.returns.iter().find(|r| r.0 == kind) {
                        self.asm.jump(*first);
                        break;
                    }
                    let first = self.asm.label();
                    self.asm.bind(first);
                    self.returns.push((kind, first));
                }
                let start = self.asm.here();
                self.checked(i, |e| e.inst(ins));
                self.flags_after(start, i);
                if ins.op == M::Op::RET && ins.reads_flags() {
                    self.flags.are_not_of(i);
                }
                self.returned = ins.op == M::Op::RET;
                if last {
                    self.asm.set_apart(node.apart);
                }
                if ins.op.leaves() {
                    if self.cold || ins.op == M::Op::RET && (self.small || node.freq <= RARE) {
                        self.asm.ends_here();
                    }
                } else if ins.op.is_call() {
                    self.asm.wall();
                }
            }
        }
        if let Some(e) = node.leave {
            self.edge(e);
        }
        self.leave(n, node, lay);
        let last = || &f.insts[f.blocks[node.block.unwrap()].insts.end as usize - 1];
        match node.term {
            Terminal::None => {}
            Terminal::Jump(t) if next != Some(t) && self.only_returns(&lay.nodes[t as usize]) => self.node(t, None, lay),
            Terminal::Jump(t) if next != Some(t) && self.elsewhere[t as usize].is_some() => self.jump(t, next),
            Terminal::Jump(t) => {
                self.tails.push(Tail { alone: self.alone, target: t, end: self.asm.here(), jumps: next != Some(t), rare: self.small || node.freq <= RARE });
                self.jump(t, next);
            }
            Terminal::Branch(t, e) if t == e => self.jump(t, next),
            Terminal::Branch(t, e) => {
                let ins = last();
                if ins.reads_flags() {
                    let d = &f.blocks[node.block.unwrap()];
                    self.flags.are_read(f, self.fl, d.insts.start, d.insts.end - 1);
                }
                self.loc[..ins.n()].copy_from_slice(&a.loc[ins.range()]);
                let ways = &f.succs.raw[f.blocks[node.block.unwrap()].succs.range()];
                let at = f.blocks[node.block.unwrap()].insts.end - 1;
                if next != Some(t) && next != Some(e) && ways[1].prob > ways[0].prob {
                    self.checked(at, |x| x.branch(ins, t, e, Some(t)));
                    self.jump(t, next);
                } else {
                    self.checked(at, |x| x.branch(ins, t, e, next));
                }
            }
            Terminal::Table => {
                let Loc::Reg(x) = a.loc[last().ops as usize] else { unreachable!() };
                let b = node.block.unwrap();
                if last().nuses == 2 {
                    let at = last().ops as usize + 1;
                    let Loc::Reg(base) = a.loc[at] else { unreachable!() };
                    self.jump_from(x, base);
                    if !self.tables.iter().any(|t| t.0 == b) {
                        let label = self.table_label(f.vregs[f.ops[at].v].remat);
                        let targets = f.blocks[b].succs.range().map(|s| self.label(lay.target[s])).collect();
                        self.lay_table(label, targets);
                        self.tables.push((b, label.0));
                    }
                    return;
                }
                if node.apart != Apart::No {
                    self.asm.before_apart();
                }
                let known = self.tables.iter().rfind(|t| t.0 == b).map(|t| t.1);
                if !known.is_some_and(|table| self.table_again(x, table)) {
                    let targets: Vec<Label> = f.blocks[b].succs.range().map(|s| self.label(lay.target[s])).collect();
                    let table = self.checked(f.blocks[b].insts.end - 1, |e| e.table(x, targets));
                    self.tables.push((b, table));
                }
                if node.apart != Apart::No {
                    self.asm.set_apart(node.apart);
                }
            }
        }
    }
    pub fn table_label(&mut self, k: u32) -> Label {
        if let Some(known) = self.addresses.iter().find(|a| a.0 == k) {
            return known.1;
        }
        let label = self.asm.label();
        self.addresses.push((k, label));
        label
    }
    fn only_returns(&self, n: &Node) -> bool {
        let bare = !self.framed || self.frame.size == 0 && !self.frame.calls && self.frame.saved.is_empty();
        let Some(b) = n.block.filter(|_| bare && n.enter.is_none() && n.frame != FrameState::Starts) else { return false };
        let d = &self.f.blocks[b];
        let at = self.a.before.partition_point(|x| x.0 < d.insts.start);
        d.insts.len() == 1 && self.f.insts[d.insts.start as usize].op == M::Op::RET && self.a.before.get(at).is_none_or(|x| x.0 != d.insts.start || x.1 == x.2)
    }
    pub fn jump(&mut self, t: u32, next: Option<u32>) {
        match self.elsewhere[t as usize] {
            _ if next == Some(t) => {}
            Some(id) => self.jump_elsewhere(id),
            None => self.asm.jump(self.label(t)),
        }
    }

    pub fn load_tail(&mut self, i: &MInst<M>) -> usize {
        let r = i.range();
        let skipped = i.n().saturating_sub(self.loc.len());
        if skipped > 0 {
            self.loc.copy_from_slice(&self.a.loc[r.start + skipped..r.end]);
        }
        skipped
    }
}
