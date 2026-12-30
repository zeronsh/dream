use crate::bits::Wide;
use dream_ir::FuncId;

pub const FLAGS: u8 = 126;
pub const CARRY: u8 = 127;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cell {
    pub base: u8,
    pub disp: i64,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Spot {
    Reg(u8),
    Cell(Cell),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Calc {
    AddWord(i64),
    Left(u32),
    Right(u32),
    Put { half: u16, at: u32 },
}
impl Calc {
    pub fn of(self, n: i64) -> i64 {
        match self {
            Calc::AddWord(by) => n.wrapping_add(by) as i32 as i64,
            Calc::Left(by) => n << by,
            Calc::Right(by) => (n as u64 >> by) as i64,
            Calc::Put { half, at } => n & !(0xffff << at) | (half as i64) << at,
        }
    }
}

pub const LANES_OF: u8 = 0xf0;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Do {
    Read(u8),
    Merge(u8),
    Set(u8),
    Part(u8),
    Know(u8, i64),
    Sum { to: u8, a: u8, b: u8, minus: bool },
    Round { to: u8, a: u8, b: u8 },
    Calc { to: u8, from: u8, how: Calc },
    Lanes { count: u8, from: Option<u8>, kind: u16 },
    ByLanes,
    Group { to: u8, wider: bool },
    Shorten(u8),
    Move { to: Spot, from: Spot, bytes: u8 },
    Exchange(u8, u8),
    Add { to: u8, from: u8, by: i64 },
    Align { to: u8, from: u8 },
    Down { to: u8, from: u8, by: i64 },
    Place { to: u8, at: u32 },
    Short { to: Spot, from: Spot, bytes: u8, signed: u8 },
    Look { at: Cell, bytes: u8 },
    Fill { at: Cell, bytes: u8 },
    FillLanes { at: Cell, bytes: u8, lane: u8, chosen_by: u8 },
    Clear { at: Cell, bytes: u8 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Callee {
    Func(FuncId),
    Here(u32),
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Only {
    pub a: u8,
    pub b: u8,
    pub is: fn(i64, i64) -> bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Goes {
    On,
    To(u32),
    Either { to: u32, when: Option<(u8, bool)>, only: Option<Only> },
    Grows { until: u8 },
    Table(Vec<u32>),
    Through(u8),
    Call(Callee),
    Leave(Callee),
    LeaveIf { to: Callee, when: Option<(u8, bool)> },
    Return,
    System,
    AskForThread { given: u8 },
    End,
    Resume(u32),
}

#[derive(Clone, Debug)]
pub struct Act {
    pub at: u32,
    pub len: u32,
    pub does: Vec<Do>,
    pub wide: Vec<Wide>,
    pub goes: Goes,
}
impl Act {
    pub fn end(&self) -> u32 {
        self.at + self.len
    }
}
