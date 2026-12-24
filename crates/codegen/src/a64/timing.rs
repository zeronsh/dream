use super::{MInst, Op, SETS};
use dream_a64::op::Access;
use dream_cpu::{Cost, Cpu, Feature, Features, FlagSetter, Kind, Width};

pub const USED: Features = Features::of(&[Feature::Lse, Feature::Rcpc, Feature::DotProd, Feature::Sha3]);
const SERIAL: u32 = 24;

pub fn kind(i: &MInst) -> Option<Kind> {
    Some(match i.op {
        Op::Copy => Kind::Move,
        Op::Plain | Op::Carry => Kind::ALL[i.sub as usize],
        Op::LoadThirds | Op::StoreThirds | Op::LookUp => Kind::VShufB,
        Op::Jcc | Op::TrapIf => Kind::Jcc,
        Op::Jmp => Kind::Jmp,
        _ => return None,
    })
}
pub fn is_vector_access(i: &MInst) -> bool {
    matches!(i.op, Op::Load | Op::Store) && Access(i.vop.0).0 >> 26 & 1 != 0
}
pub fn cost(i: &MInst, cpu: &Cpu) -> Option<Cost> {
    kind(i).map(|k| cpu.cost(k, Width::B16))
}
pub fn load(i: &MInst, cpu: &Cpu) -> Option<(Cost, u32)> {
    let is_vector = is_vector_access(i) || i.op == Op::LoadThirds;
    (matches!(i.op, Op::Load | Op::LoadThirds) && i.ndefs > 0).then(|| cpu.load(is_vector.then_some(Width::B16)))
}
pub fn store(i: &MInst, cpu: &Cpu) -> Option<Cost> {
    matches!(i.op, Op::Store | Op::StoreThirds).then(|| cpu.cost(if is_vector_access(i) || i.op == Op::StoreThirds { Kind::VStore } else { Kind::Store }, Width::B16))
}
pub fn latency(i: &MInst, cpu: &Cpu) -> u32 {
    let serial = matches!(i.op, Op::Syscall | Op::Privileged | Op::Call | Op::CallInd | Op::SwitchStack);
    let work = cost(i, cpu).map_or(0, |c| c.latency as u32) + load(i, cpu).map_or(0, |l| l.1);
    work + if serial { SERIAL } else { 0 }
}
pub fn fuses(first: &MInst, second: &MInst, cpu: &Cpu) -> bool {
    let sets = first.op == Op::Plain && first.has(SETS) && matches!(kind(first), Some(Kind::Alu | Kind::AluImm));
    sets && matches!(second.op, Op::Jcc | Op::TrapIf) && second.nuses == 0 && cpu.fuses(FlagSetter::Cmp)
}
