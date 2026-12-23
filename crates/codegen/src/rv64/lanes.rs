use super::{FREE, MInst, Op, Rv64};
use crate::emit::Emitter;
use crate::layout::{Layout, Node, Terminal};
use crate::machine::{Bits, Operation, Reg, RegSet};
use crate::words::layout;
use dream_ir::Type;
use dream_rv64::Encode;
use dream_rv64::abi::Reg as R;
use dream_rv64::op::*;

pub const V0: Reg = Reg(64);

pub fn withheld(way: u8) -> RegSet {
    let bases = |step: usize| (0..32 - step).step_by(step).fold(0, |m, k| m | 1u32 << k);
    RegSet(Bits::from(!bases(way.max(1) as usize)) << V0.0)
}
pub fn vector_scratch(way: u8) -> R {
    R::v(32 - way.max(1))
}

pub const FIRST: i32 = layout([7, 20]);
pub const SECOND: i32 = layout([7, 15]);
pub const FIRST_SECOND: i32 = layout([7, 20, 15]);
pub const FIRST_MASK: i32 = layout([7, 20, 0]);
pub const FIRST_SECOND_MASK: i32 = layout([7, 20, 15, 0]);
pub const ONTO: i32 = layout([7, 7, 15, 20]);
pub const UNDER_FIRST: i32 = layout([7, 7, 20]);
pub const UNDER_FIRST_SECOND: i32 = layout([7, 7, 20, 15]);
pub const UNDER_SECOND: i32 = layout([7, 7, 15]);
pub const UNDER_MASK_FIRST: i32 = layout([7, 7, 0, 20]);
pub const UNDER_MASK_FIRST_SECOND: i32 = layout([7, 7, 0, 20, 15]);
pub const ONTO_MASKED: i32 = UNDER_MASK_FIRST_SECOND;

const COUNT: i32 = 127;
const AT_ONCE: i32 = 31;
const EXACT: i32 = 1 << 8;
const ANY_COUNT: i32 = 1 << 9;
const ANY_SIZE: i32 = 1 << 10;
const WHOLE: i32 = 1 << 11;
const ALWAYS_VALID: i32 = ANY_COUNT | ANY_SIZE;

const TAIL: u8 = 0x40;
const OTHERS: u8 = 0x80;
const SIZE_AND_PART: u8 = 0x3f;

#[derive(Clone, Copy)]
pub struct Shape {
    pub kind: u8,
    pub lanes: i32,
}
impl Shape {
    pub fn of(self, lanes: u32) -> Shape {
        Shape { lanes: self.lanes & !COUNT | lanes as i32, ..self }
    }
    pub fn half(self) -> Shape {
        Shape { kind: self.kind & !REGISTERS | self.kind.wrapping_sub(1) & REGISTERS, ..self }
    }
    pub fn narrowed(self) -> Shape {
        Shape { kind: self.kind - 8, ..self }.half()
    }
    pub fn keeping_tail(self) -> Shape {
        Shape { kind: self.kind & !TAIL, ..self }
    }
    pub fn keeping_others(self) -> Shape {
        Shape { kind: self.kind & !OTHERS, ..self }
    }
    pub fn exactly(self) -> Shape {
        Shape { lanes: self.lanes | EXACT, ..self }
    }
    pub fn any_count(self) -> Shape {
        Shape { lanes: self.lanes | ANY_COUNT, ..self }
    }
    pub fn any_size(self) -> Shape {
        Shape { lanes: self.lanes | ANY_SIZE, ..self }
    }
    pub fn whole_or_exact(self) -> Shape {
        Shape { lanes: self.lanes | if covers(self.kind, self.lanes) != 0 { WHOLE } else { EXACT }, ..self }
    }
}
pub fn shape(ty: Type) -> Shape {
    Shape { kind: lanes_of(ty.scalar_bytes().ilog2()) | registers(ty.bytes()), lanes: ty.lanes() as i32 }
}
fn registers(bytes: u32) -> u8 {
    match bytes {
        0..=16 => 0,
        32 => TWO,
        64 => FOUR,
        _ => unreachable!("a vector of {bytes} bytes was not split"),
    }
}
pub fn numbered_by(o: V, c: i64) -> V {
    assert!((-16..32).contains(&c), "{c} does not fit into an instruction for vectors");
    V(o.0 | (c as u32 & 31) << 15)
}
fn covers(kind: u8, lanes: i32) -> u32 {
    let bytes = ((lanes & COUNT) as u32) << (kind >> 3 & 7);
    if kind & REGISTERS <= FOUR && bytes == 16 << (kind & REGISTERS) { bytes } else { 0 }
}
const fn width_of(kind: u8) -> u32 {
    [0, 5, 6, 7][(kind >> 3 & 3) as usize] << 12
}
pub const STEPPING: u32 = 2 << 26;
pub fn load_lanes(s: Shape) -> V {
    V(VLE8_V.0 | width_of(s.kind))
}
pub fn store_lanes(s: Shape) -> V {
    V(VSE8_V.0 | width_of(s.kind))
}

type State = Option<(u8, i32)>;

fn serves(now: State, kind: u8, wanted: i32) -> bool {
    let Some((has, lanes)) = now else { return false };
    if wanted & WHOLE != 0 {
        return covers(has, lanes) == covers(kind, wanted);
    }
    let n = wanted & COUNT;
    let count = if wanted & ANY_COUNT != 0 { true } else if wanted & EXACT != 0 { lanes == n } else { lanes >= n };
    let kept = has & !kind & (TAIL | OTHERS) == 0;
    count && kept && (wanted & ANY_SIZE != 0 || (has ^ kind) & SIZE_AND_PART == 0)
}

fn wish(i: &MInst) -> Option<(u8, i32)> {
    matches!(i.op, Op::Vector | Op::VLoad | Op::VStore).then_some((i.sub, i.imm))
}
pub fn whole_bytes(kind: u8, wanted: i32) -> Option<u32> {
    (wanted & WHOLE != 0).then(|| covers(kind, wanted))
}
pub fn registers_of(kind: u8) -> u32 {
    if kind & REGISTERS <= FOUR { 1 << (kind & REGISTERS) } else { 1 }
}
pub fn forgets(i: &MInst) -> bool {
    i.op.is_call() || i.op.is_machine() || matches!(i.op, Op::Syscall | Op::SwitchStack)
}

#[derive(Default)]
pub struct Lanes {
    pub now: State,
    starts: Vec<State>,
    ends: Vec<Option<State>>,
    before: Vec<Vec<u32>>,
}

struct Walk {
    first: State,
    end: State,
    through: bool,
}

impl Emitter<'_, Rv64> {
    pub fn lanes(&mut self, kind: u8, wanted: i32) {
        if serves(self.notes.now, kind, wanted) {
            return;
        }
        self.set_lanes((kind, wanted & COUNT));
    }
    pub fn any_lanes(&mut self) {
        self.lanes(lanes_of(3), 2 | ALWAYS_VALID);
    }
    pub fn has_whole(&self, bytes: u32) -> bool {
        self.notes.now.is_some_and(|(kind, lanes)| covers(kind, lanes) == bytes)
    }
    pub fn whole(&mut self, bytes: u32) -> u32 {
        self.lanes(lanes_of(3) | registers(bytes), bytes as i32 / 8 | WHOLE);
        width_of(self.notes.now.unwrap().0)
    }
    fn set_lanes(&mut self, (kind, lanes): (u8, i32)) {
        if lanes <= AT_ONCE {
            self.asm.word(VSETIVLI.0 | (lanes as u32) << 15 | (kind as u32) << 20);
        } else {
            self.asm.mov_imm(FREE, lanes as i64);
            self.asm.word(VSETVLI.0 | FREE.enc() << 15 | (kind as u32) << 20);
        }
        self.notes.now = Some((kind, lanes));
    }
    pub fn forget_lanes(&mut self) {
        self.notes.now = None;
    }

    fn walk(&self, n: &Node) -> Walk {
        let mut w = Walk { first: None, end: None, through: true };
        let mut whole = None;
        let Some(b) = n.block else { return w };
        let r = &self.f.blocks[b].insts;
        for i in &self.f.insts[r.start as usize..r.end as usize] {
            if forgets(i) {
                w.end = None;
                w.through = false;
                continue;
            }
            let Some((kind, wanted)) = wish(i) else { continue };
            let new = Some((kind, wanted & COUNT));
            if w.through {
                if wanted & (WHOLE | ANY_SIZE) != 0 {
                    whole = whole.or(new);
                    continue;
                }
                w.first = new;
                w.through = false;
                w.end = new;
            } else if !serves(w.end, kind, wanted) {
                w.end = new;
            }
        }
        if w.through && whole.is_some() {
            (w.first, w.end, w.through) = (whole, whole, false);
        }
        w
    }
    pub fn plan_lanes(&mut self, lay: &Layout) {
        const ROUNDS: usize = 3;
        if !self.f.wide {
            return;
        }
        let n = lay.nodes.len();
        let mut next: Vec<Vec<u32>> = vec![vec![]; n];
        let mut before: Vec<Vec<u32>> = vec![vec![]; n];
        for (k, node) in lay.nodes.iter().enumerate() {
            next[k] = targets(self, node, lay);
            next[k].iter().for_each(|t| before[*t as usize].push(k as u32));
        }
        let walks: Vec<Walk> = lay.nodes.iter().map(|n| self.walk(n)).collect();
        let mut starts: Vec<State> = walks.iter().map(|w| w.first).collect();
        for _ in 0..ROUNDS {
            for &k in lay.order.iter().rev() {
                let k = k as usize;
                if walks[k].through && starts[k].is_none() {
                    let most = next[k].iter().filter(|t| starts[**t as usize].is_some()).max_by(|a, b| lay.nodes[**a as usize].freq.total_cmp(&lay.nodes[**b as usize].freq));
                    starts[k] = most.and_then(|t| starts[*t as usize]);
                }
            }
        }
        starts[lay.order[0] as usize] = None;
        for _ in 0..ROUNDS {
            for list in &next {
                let most = list.iter().filter(|t| starts[**t as usize].is_some()).max_by(|a, b| lay.nodes[**a as usize].freq.total_cmp(&lay.nodes[**b as usize].freq));
                let Some(kept) = most.map(|t| starts[*t as usize]) else { continue };
                list.iter().for_each(|t| if starts[*t as usize] != kept { starts[*t as usize] = None });
            }
            let ends: Vec<State> = walks.iter().zip(&starts).map(|(w, s)| if w.through { *s } else { w.end }).collect();
            for k in 0..n {
                let asked: f32 = before[k].iter().filter(|p| ends[**p as usize] != starts[k]).map(|p| lay.nodes[*p as usize].freq).sum();
                if starts[k].is_some() && asked >= lay.nodes[k].freq {
                    starts[k] = None;
                }
            }
        }
        self.notes.starts = starts;
        self.notes.ends = vec![None; n];
        self.notes.before = before;
    }
    pub fn enter_lanes(&mut self, k: u32) {
        let l = &mut self.notes;
        let k = k as usize;
        if l.starts.is_empty() {
            return;
        }
        l.now = l.starts[k].or_else(|| {
            let mut all = l.before[k].iter().map(|p| l.ends[*p as usize].flatten());
            let first = all.next()?;
            if all.all(|s| s == first) { first } else { None }
        });
    }
    pub fn leave_lanes(&mut self, k: u32, node: &Node, lay: &Layout) {
        if self.notes.starts.is_empty() {
            return;
        }
        let wanted = targets(self, node, lay).into_iter().find_map(|t| self.notes.starts[t as usize]);
        if let Some(s) = wanted
            && self.notes.now != Some(s)
        {
            self.set_lanes(s);
        }
        self.notes.ends[k as usize] = Some(self.notes.now);
    }
}

fn targets(e: &Emitter<Rv64>, node: &Node, lay: &Layout) -> Vec<u32> {
    match node.term {
        Terminal::None => vec![],
        Terminal::Jump(t) => vec![t],
        Terminal::Branch(t, u) => vec![t, u],
        Terminal::Table => e.f.blocks[node.block.unwrap()].succs.range().map(|s| lay.target[s]).collect(),
    }
}
