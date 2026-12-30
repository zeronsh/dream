use crate::dump;
use crate::emit::{Assembler, Emit, Emitter};
use crate::frame::writes;
use crate::mir::*;
use crate::resolve::Loc;
use dream_follow::{Act, CARRY, Cell, Do, FLAGS, Goes, LANES_OF, Spot};
use dream_obj::Code;

const BOTH_FLAGS: u128 = 1 << FLAGS | 1 << CARRY;

fn all(rs: impl Iterator<Item = u8>) -> u128 {
    rs.fold(0, |all, r| all | 1 << r)
}
fn names<M: Machine>(rs: u128) -> String {
    (0..128).filter(|r| rs >> r & 1 != 0).map(|r| if r == FLAGS || r == CARRY { "the flags".into() } else { M::name(Reg(r)) }).collect::<Vec<_>>().join(", ")
}
fn reads(act: &Act) -> u128 {
    let goes = match act.goes {
        Goes::Through(r) => 1 << r,
        Goes::Either { when: Some((r, _)), .. } | Goes::LeaveIf { when: Some((r, _)), .. } => 1 << r,
        _ => 0,
    };
    all(act.does.iter().flat_map(Do::reads).flatten()) | goes
}
fn merges(act: &Act) -> u128 {
    all(act.does.iter().filter_map(|d| if let Do::Merge(r) | Do::Part(r) = d { Some(*r) } else { None }))
}
fn writes_of(act: &Act) -> u128 {
    all(act.does.iter().flat_map(Do::writes).flatten())
}

const FAR_BACK: usize = 4096;

#[derive(Default)]
pub struct Seen {
    bytes: Vec<u8>,
    moved: u32,
    changed_at: usize,
    pub lanes: Option<(u8, u16)>,
}
impl Seen {
    pub fn catch_up(&mut self, asm: &impl Assembler) {
        let from = self.bytes.len().min(asm.here() as usize).saturating_sub(16).min(self.changed_at) & !3;
        self.changed_at = usize::MAX;
        self.bytes.truncate(from);
        self.bytes.extend(asm.piece(from as u32).bytes);
        self.moved = asm.moved();
    }
    pub fn around(&self, asm: &impl Assembler) -> (Code, Code) {
        let from = self.bytes.len();
        let last = from.saturating_sub(4);
        let with_last = asm.piece(last as u32);
        if from > 0 && from % 4 == 0 && asm.moved() == self.moved && with_last.bytes[..4] != self.bytes[last..] {
            return (Code { bytes: self.bytes[last..].to_vec(), ..Default::default() }, with_last);
        }
        (Code::default(), asm.piece(from as u32 + asm.moved() - self.moved))
    }
    fn changed(&self, asm: &impl Assembler) -> Option<(usize, Code)> {
        let from = self.bytes.len().saturating_sub(FAR_BACK) & !3;
        let now = asm.piece(from as u32);
        let at = (0..now.bytes.len() / 4).rev().map(|k| 4 * k).find(|k| now.bytes[*k..k + 4] != self.bytes[from + k..from + k + 4])?;
        Some((from + at, asm.piece((from + at) as u32)))
    }
}

pub struct Told {
    pub reads: u128,
    pub writes: u128,
    pub uses: u128,
    pub must_read: u128,
    pub must_write: u128,
    pub rooms: Vec<(i64, i64)>,
}

pub fn check<'a, M: Machine>(e: &mut Emitter<'a, M>, i: u32, flags_stay: bool)
where
    Emitter<'a, M>: Emit<M>,
{
    let (f, ins) = (e.f, &e.f.insts[i as usize]);
    if ins.op.leaves() || ins.op.is_call() {
        return crate::moved::check_leaving(e, i);
    }
    if ins.op == M::Op::ARGS || ins.op.is_machine() || ins.op.is_beyond_reading() || ins.op == M::Op::SWITCH_STACK {
        return;
    }
    let mut seen = e.seen.take().unwrap();
    let mut code = e.asm.piece(seen.bytes.len() as u32 + e.asm.moved() - seen.moved);
    let mut told = told(e, ins, flags_stay);
    let read = |code: &Code| dream_follow::acts(M::ARCH, code).map_err(|why| format!("nobody can read it: {why}"));
    let mut whole = || {
        if code.bytes.is_empty()
            && let Some((at, now)) = seen.changed(e.asm)
            && let (Ok(old), Ok(new)) = (read(&Code { bytes: seen.bytes[at..at + 4].to_vec(), ..Default::default() }), read(&now))
        {
            code = now;
            seen.changed_at = at;
            let (r, w) = (reads(&old[0]), writes_of(&old[0]));
            let (more_read, more_written) = (reads(&new[0]) & !r, writes_of(&new[0]) & !w);
            for after in &new[1..] {
                if (reads(after) | writes_of(after)) & more_written != 0 || writes_of(after) & more_read != 0 {
                    return Err(format!("{:#x} is between the two", after.at));
                }
            }
            told.rooms.extend(on_the_stack::<M>(&old[0]));
            told.reads |= r;
            told.writes |= w;
            told.must_read |= r;
            told.must_write |= w;
            return agrees::<M>(&told, &new[..1]);
        }
        let acts = read(&code)?;
        agrees::<M>(&told, &acts)?;
        #[cfg(test)]
        if ins.op != M::Op::SYSCALL {
            crate::tests::wrong_registers_are_found::<M>(&mut told, |told| agrees::<M>(told, &acts).is_err());
        }
        Ok(())
    };
    let agreed = whole();
    e.seen = Some(seen);
    if let Err(why) = agreed {
        let bytes: String = code.bytes.iter().map(|b| format!("{b:02x}")).collect();
        panic!("what is written for an instruction is not what it says of itself: {why}\n{bytes}\n{}", dump::inst(f, Some(e.a), i));
    }
}

fn rooms<'a, M: Machine>(e: &Emitter<'a, M>, ins: &MInst<M>) -> Vec<(i64, i64)>
where
    Emitter<'a, M>: Emit<M>,
{
    let a = e.a;
    let room = |at: i64, bytes: u32| (at, at + bytes as i64);
    let held = a.loc[ins.range()].iter().zip(e.f.opnds(ins)).filter_map(|(l, o)| match *l {
        Loc::Spill(k) => Some(room(e.stack_offset(*l), a.slots[k as usize].max(8) as u32)),
        Loc::In(_) => Some(room(e.stack_offset(*l), e.f.vregs[o.v].bytes.max(8) as u32)),
        _ => None,
    });
    let named = match ins.msym {
        MSym::Slot => Some(room(e.frame.slots[ins.mtarget as usize].unwrap() as i64 + ins.disp as i64, ins.size as u32)),
        MSym::Out => Some(room(ins.disp as i64, ins.size as u32)),
        _ => None,
    };
    held.chain(named).collect()
}
fn on_the_stack<M: Machine>(act: &Act) -> impl Iterator<Item = (i64, i64)> {
    act.does.iter().flat_map(|d| match *d {
        Do::Move { to, from, bytes } | Do::Short { to, from, bytes, .. } => [Some((to, bytes)), Some((from, bytes))],
        Do::Look { at, bytes } | Do::Fill { at, bytes } | Do::Clear { at, bytes } => [Some((Spot::Cell(at), bytes)), None],
        Do::FillLanes { at, .. } => [Some((Spot::Cell(at), 1)), None],
        _ => [None, None],
    }).flatten().filter_map(|(s, bytes)| match s {
        Spot::Cell(Cell { base, disp }) if base == M::STACK.0 => Some((disp, disp + if bytes < LANES_OF { bytes as i64 } else { 1 })),
        _ => None,
    })
}

fn told<'a, M: Machine>(e: &Emitter<'a, M>, ins: &MInst<M>, flags_stay: bool) -> Told
where
    Emitter<'a, M>: Emit<M>,
{
    let (f, a) = (e.f, e.a);
    let (locs, nd) = (&a.loc[ins.range()], ins.ndefs as usize);
    let reg = |k: &usize| if let Loc::Reg(r) = locs[*k] { Some(r.0) } else { None };
    let (defs, uses) = (all((0..nd).filter_map(|k| reg(&k))), all((nd..ins.n()).filter_map(|k| reg(&k))));
    let twice = all((nd..ins.n()).filter(|k| (nd..*k).any(|j| locs[j] == locs[*k])).filter_map(|k| reg(&k)));
    let temps = M::TEMPS.union(M::withheld(f.way)).0;
    let flags = |are: bool| if are { BOTH_FLAGS } else { 0 };
    Told {
        rooms: rooms(e, ins),
        uses,
        reads: uses | temps | M::THREAD.0 | 1 << M::STACK.0 | flags(ins.reads_flags()),
        writes: defs | writes(f, a, ins).0 | e.also_changed.0 | temps | flags(M::writes_flags(ins) || !flags_stay),
        must_read: uses & !twice,
        must_write: defs,
    }
}

fn agrees<M: Machine>(told: &Told, acts: &[Act]) -> Result<(), String> {
    let (mut written, mut read, mut waits) = (0u128, 0u128, false);
    for act in acts {
        let (r, w) = (reads(act), writes_of(act));
        let strange = r & !told.reads & !written;
        if strange != 0 {
            return Err(format!("{:#x} reads {}, which is none of its operands", act.at, names::<M>(strange)));
        }
        read |= if act.goes == Goes::System { !0 } else { (r | merges(act)) & !written };
        if written >> M::STACK.0 & 1 == 0
            && let Some((from, to)) = on_the_stack::<M>(act).find(|(from, to)| !told.rooms.iter().any(|r| r.0 <= *from && *to <= r.1))
        {
            return Err(format!("{:#x} asks for {from}..{to} of the stack, where none of its operands is", act.at));
        }
        let strange = w & !told.writes;
        if strange != 0 {
            return Err(format!("{:#x} changes {}, and nobody is told", act.at, names::<M>(strange)));
        }
        written |= w;
        waits |= matches!(act.goes, Goes::Either { .. });
    }
    let missing = told.must_read & !read & !if waits { told.must_write } else { told.must_write & !written };
    if missing != 0 {
        return Err(format!("{} is never read", names::<M>(missing)));
    }
    let missing = told.must_write & !written & !told.uses;
    if missing != 0 {
        return Err(format!("{} is never written", names::<M>(missing)));
    }
    Ok(())
}
