use dream_base::Span;
use dream_ir::{Block, FuncId, GlobalId, SigId, TrapCode, Type};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Code(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
#[repr(u8)]
pub enum Num {
    I32 = 0x7f,
    I64 = 0x7e,
    F32 = 0x7d,
    F64 = 0x7c,
    V128 = 0x7b,
}
impl Num {
    pub fn of(ty: Type) -> Num {
        if ty.is_vector() {
            return Num::V128;
        }
        match ty {
            Type::I64 => Num::I64,
            Type::F32 => Num::F32,
            Type::F64 => Num::F64,
            _ => Num::I32,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Var(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Fun {
    Module(FuncId),
    Helper(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Label {
    After(Block),
    Loop(Block),
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Op {
    Plain(Code),
    I32(i32),
    I64(i64),
    F32(u32),
    F64(u64),
    V128(u32),
    Shuffle(u32),
    Get(Var),
    Set(Var),
    Tee(Var),
    Mem(Code, u32, u8),
    MemOfGlobal(Code, GlobalId, i32, u8),
    MemLane(Code, u32, u8, u8),
    MemLaneOfGlobal(Code, GlobalId, i32, u8, u8),
    Lane(Code, u8),
    Block(Label),
    Loop(Label),
    If,
    Else,
    End,
    Br(Label),
    BrIf(Label),
    Table(u32),
    TrapIf(TrapCode, Span),
    Trap(TrapCode, Span),
    Call(Fun),
    CallIndirect(SigId),
    ReturnCall(Fun),
    ReturnCallIndirect(SigId),
    Global(GlobalId, i32),
    Func(FuncId),
    ThreadBlock,
    StackLimit,
    GetStack,
    SetStack,
    GetHidden(Num, u8),
    SetHidden(Num, u8),
    MemorySize,
    MemoryGrow,
    At(Span),
}
