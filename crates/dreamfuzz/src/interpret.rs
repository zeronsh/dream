use crate::behaviour::{Behaviour, End};
use crate::{pipeline, system};
use dream_interp::{Host, HostMem, Limits, Machine, Outcome, Res, Stop, Val};
use dream_ir::Module;
use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;

const PAGE: u64 = 4096;
const PENDING_WORD: u64 = 7;
const ENTRY_STACK_WORD: u64 = 10;
const SECOND: u64 = 1_000_000_000;
const CLOCK_STEP: u64 = 1000;
const EVENTS_FD: i64 = 1000;

#[derive(Default)]
struct Streams {
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    left: Option<u8>,
    clock: u64,
    closed: HashSet<u64>,
}

struct System(Rc<RefCell<Streams>>);

impl Host for System {
    fn syscall(&mut self, mem: &mut dyn HostMem, args: &[i64]) -> Res<i64> {
        let arg = |i: usize| args.get(i).copied().unwrap_or(0) as u64;
        let mut streams = self.0.borrow_mut();
        Ok(match system::on_x64(args[0], pipeline::target().arch) {
            system::WRITE => {
                let bytes = mem.read(arg(2), arg(3))?;
                match arg(1) {
                    1 => streams.stdout.extend(&bytes),
                    2 => streams.stderr.extend(&bytes),
                    _ => return Ok(system::BAD_FILE),
                }
                bytes.len() as i64
            }
            system::READ if arg(1) == 0 => 0,
            system::MMAP if arg(2) >= 1 << 31 => -12,
            system::MMAP if arg(1) != 0 && arg(3) == 0 => {
                mem.unmap(arg(1), arg(2))?;
                streams.closed.insert(arg(1));
                args[1]
            }
            system::MUNMAP if streams.closed.remove(&arg(1)) => 0,
            system::MMAP => {
                let at = mem.alloc(arg(2), PAGE)?;
                mem.write(at, &vec![0; arg(2) as usize])?;
                at as i64
            }
            system::MUNMAP => {
                mem.unmap(arg(1), arg(2))?;
                0
            }
            system::MREMAP => {
                let (from, old, new) = (arg(1), arg(2), arg(3));
                let at = mem.alloc(new, PAGE)?;
                mem.write(at, &vec![0; new as usize])?;
                mem.carry(from, at, old.min(new))?;
                if arg(4) == system::MOVES_AND_LEAVES {
                    mem.write(from, &vec![0; old as usize])?;
                } else {
                    mem.free(from)?;
                }
                at as i64
            }
            system::MINCORE => {
                mem.write(arg(3), &vec![1; (arg(2) / PAGE) as usize])?;
                0
            }
            system::MADVISE if arg(3) == system::DONTNEED => {
                mem.write(arg(1), &vec![0; arg(2) as usize])?;
                0
            }
            system::MADVISE if arg(3) == system::INSTALLS_A_GUARD => system::NOT_AVAILABLE,
            system::MADVISE | system::MPROTECT | system::CLOSE => 0,
            system::CLOCK_GETTIME => {
                streams.clock += CLOCK_STEP;
                let parts = [SECOND + streams.clock / SECOND, streams.clock % SECOND];
                mem.write(arg(2), &parts.map(u64::to_le_bytes).concat())?;
                0
            }
            system::SCHED_GETAFFINITY => {
                mem.write(arg(3), &1u64.to_le_bytes())?;
                8
            }
            system::IO_URING_SETUP | system::PROCESS_MADVISE => system::NOT_AVAILABLE,
            system::EPOLL_CREATE => EVENTS_FD,
            system::EPOLL_PWAIT2 if arg(4) != 0 => {
                let limit = mem.read(arg(4), 16)?;
                let part = |i: usize| u64::from_le_bytes(limit[i * 8..][..8].try_into().unwrap());
                streams.clock += part(0) * SECOND + part(1);
                0
            }
            system::FUTEX if arg(2) & 1 == 0 && arg(4) != 0 && mem.read(arg(1), 4)? == (arg(3) as u32).to_le_bytes() => {
                let limit = mem.read(arg(4), 16)?;
                let part = |i: usize| u64::from_le_bytes(limit[i * 8..][..8].try_into().unwrap());
                streams.clock += part(0) * SECOND + part(1);
                system::TIME_IS_UP
            }
            system::EXIT | system::EXIT_GROUP => {
                streams.left = Some(arg(1) as u8);
                return Err(Stop::Unsupported("the program left".into()));
            }
            _ => return Err(Stop::Unsupported(format!("system call {}", args[0]))),
        })
    }
}

pub fn run(module: &Module, fuel: u64) -> Behaviour {
    let streams = Rc::new(RefCell::new(Streams::default()));
    let limits = Limits { fuel, ..Limits::default() };
    let mut machine = Machine::with(module, limits, Box::new(System(streams.clone()))).expect("the globals fit");
    let entry = module.entry.expect("an executable module has an entry");
    let args: Vec<Val> = module.decls[entry].sig.params.iter().map(|_| machine.buffer(&[0; 64], 16).expect("a small buffer fits")).collect();
    let block = machine.thread_block().expect("a thread block fits");
    let name = machine.buffer(b"program\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0", 32).expect("a small buffer fits");
    let mut words = [0; 64];
    words[0] = 1;
    let arguments = machine.buffer(&words, 16).expect("a small buffer fits");
    machine.mem.poke_ptr(arguments.w[0] + 8, &name).expect("the buffer has this word");
    machine.mem.poke_ptr(block.w[0] + ENTRY_STACK_WORD * 8, &arguments).expect("the thread block has this word");
    let (outcome, place) = machine.call_located(entry, &args);
    let left = streams.borrow().left;
    let end = match (outcome, left) {
        (_, Some(status)) => End::Exit(status),
        (Outcome::Trapped(code, _), None) => {
            let pending = pending_output(&mut machine);
            streams.borrow_mut().stdout.extend(pending);
            End::Trap(code)
        }
        (Outcome::OutOfFuel | Outcome::OutOfMemory, None) => End::TooLong,
        (Outcome::UndefinedBehaviour(why), None) => End::Undefined(format!("{why} in {place}")),
        (other, None) => End::Crash(format!("{other:?} in {place}")),
    };
    drop(machine);
    let Streams { stdout, stderr, .. } = streams.take();
    Behaviour { stdout, stderr, end }
}

fn pending_output(machine: &mut Machine) -> Vec<u8> {
    let read = |machine: &Machine, at: u64, len: u64| machine.mem.peek(at, len).map(|r| r.0).unwrap_or_default();
    let word = |machine: &Machine, at: u64| u64::from_le_bytes(read(machine, at, 8).try_into().unwrap_or_default());
    let Ok(block) = machine.thread_block() else { return vec![] };
    let mut at = word(machine, block.w[0] + PENDING_WORD * 8);
    let mut parts = vec![];
    while at > 1 {
        let handler = word(machine, at + 8);
        let (buffer, used) = (word(machine, handler), word(machine, handler + 8));
        parts.push(if used == 0 { vec![] } else { read(machine, buffer, used) });
        at = word(machine, at);
    }
    parts.into_iter().rev().flatten().collect()
}
