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
pub enum Do {
    Read(u8),
    Merge(u8),
    Set(u8),
    Part(u8),
    Know(u8, bool),
    Shorten(u8),
    Move { to: Spot, from: Spot, bytes: u8 },
    Exchange(u8, u8),
    Add { to: u8, from: u8, by: i64 },
    Align(u8, i64),
    Look { at: Cell, bytes: u8 },
    Fill { at: Cell, bytes: u8 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Callee {
    Func(FuncId),
    Here(u32),
    Unknown,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Goes {
    On,
    To(u32),
    Either { to: u32, if_carry: Option<bool> },
    Table(Vec<u32>),
    Call(Callee),
    Leave(Callee),
    LeaveIf { to: Callee, if_carry: Option<bool> },
    Return,
    System,
    End,
    Resume(u32),
}

#[derive(Clone, Debug)]
pub struct Act {
    pub at: u32,
    pub len: u32,
    pub does: Vec<Do>,
    pub goes: Goes,
}
impl Act {
    pub fn end(&self) -> u32 {
        self.at + self.len
    }
}
