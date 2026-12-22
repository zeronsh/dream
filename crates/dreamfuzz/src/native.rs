use crate::behaviour::{Behaviour, End};
use crate::system;
use dream_fast::jit::{Exit, Jit, leave_with};
use dream_ir::{THREAD_BLOCK_WORDS, Block, Callee, CastOp, Def, Function, Inst, InstId, InstNode, Module, Param, Sig, SigId, Type, Value, ValueData};
use dream_x64::obj::Code;
use std::arch::naked_asm;
use std::cell::RefCell;
use std::time::Duration;

const ARGUMENTS: usize = 7;
const CPU_FEATURES_WORD: usize = 16;
const PENDING_WORD: usize = 7;
const ENTRY_STACK_WORD: usize = 10;
static NAME: [u8; 8] = *b"program\0";
const SCRATCH: usize = 64 << 20;
const MOST_OUTPUT: usize = 16 << 20;
const PROT_READ_WRITE: i64 = 3;
const PRIVATE_ANONYMOUS_LAZY: i64 = 0x4022;
const MAY_MOVE: i64 = 1;
const TIME_LIMIT: Duration = Duration::from_secs(10);

#[repr(C, align(64))]
struct ThreadBlock([u64; THREAD_BLOCK_WORDS]);

#[derive(Default)]
struct World {
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    maps: Vec<(i64, i64)>,
    files: Vec<i64>,
}

thread_local! {
    static BLOCK: RefCell<Option<Box<ThreadBlock>>> = const { RefCell::new(None) };
    static WORLD: RefCell<World> = RefCell::default();
    static ARGUMENTS_AT_ENTRY: [u64; 8] = [1, NAME.as_ptr() as u64, 0, 0, 0, 0, 0, 0];
}

unsafe fn kernel(n: i64, a: [i64; 6]) -> i64 {
    let result;
    unsafe {
        std::arch::asm!("syscall", inlateout("rax") n => result, in("rdi") a[0], in("rsi") a[1], in("rdx") a[2], in("r10") a[3], in("r8") a[4], in("r9") a[5],
            lateout("rcx") _, lateout("r11") _, options(nostack));
    }
    result
}

fn map(bytes: usize) -> i64 {
    unsafe { kernel(system::MMAP, [0, bytes as i64, PROT_READ_WRITE, PRIVATE_ANONYMOUS_LAZY, -1, 0]) }
}

#[unsafe(naked)]
unsafe extern "C" fn system_call_entry() {
    naked_asm!("push r10", "vzeroupper", "call {handle}", "add rsp, 8", "ret", handle = sym system_call)
}

unsafe extern "C" fn system_call(n: i64, a: i64, b: i64, c: i64, d: i64, _e: i64, _f: i64) -> i64 {
    match n {
        system::EXIT | system::EXIT_GROUP => unsafe { leave_with(a) },
        system::WRITE => WORLD.with_borrow_mut(|w| {
            let to = match a {
                1 => &mut w.stdout,
                2 => &mut w.stderr,
                _ => return system::BAD_FILE,
            };
            if to.len() + c as usize <= MOST_OUTPUT {
                to.extend(unsafe { std::slice::from_raw_parts(b as *const u8, c as usize) });
            }
            c
        }),
        system::MMAP => WORLD.with_borrow_mut(|w| {
            let at = map(b as usize);
            if at > 0 {
                w.maps.push((at, b));
            }
            at
        }),
        system::MUNMAP => WORLD.with_borrow_mut(|w| {
            w.maps.retain(|m| m.0 != a);
            unsafe { kernel(system::MUNMAP, [a, b, 0, 0, 0, 0]) }
        }),
        system::MREMAP => WORLD.with_borrow_mut(|w| {
            let at = unsafe { kernel(system::MREMAP, [a, b, c, MAY_MOVE, 0, 0]) };
            if at > 0 {
                w.maps.retain(|m| m.0 != a);
                w.maps.push((at, c));
            }
            at
        }),
        system::MADVISE => 0,
        system::EPOLL_CREATE => WORLD.with_borrow_mut(|w| {
            let fd = unsafe { kernel(n, [a, 0, 0, 0, 0, 0]) };
            w.files.push(fd);
            fd
        }),
        system::CLOSE => WORLD.with_borrow_mut(|w| {
            if !w.files.contains(&a) {
                return system::BAD_FILE;
            }
            w.files.retain(|f| *f != a);
            unsafe { kernel(n, [a, 0, 0, 0, 0, 0]) }
        }),
        system::SCHED_GETAFFINITY => {
            unsafe { (c as *mut u64).write_unaligned(1) };
            8
        }
        system::MPROTECT | system::CLOCK_GETTIME | system::EPOLL_PWAIT2 => unsafe { kernel(n, [a, b, c, d, 0, 0]) },
        _ => system::NOT_AVAILABLE,
    }
}

fn thread_block() -> u64 {
    BLOCK.with_borrow_mut(|slot| {
        let fresh = || {
            let scratch = map(SCRATCH);
            assert!(scratch > 0, "cannot map the scratch stacks");
            let mut block = Box::new(ThreadBlock([0; THREAD_BLOCK_WORDS]));
            block.0[11] = scratch as u64;
            block.0[12] = scratch as u64 + SCRATCH as u64 / 2;
            block
        };
        let block = slot.get_or_insert_with(fresh);
        let (first, second) = (block.0[11], block.0[12]);
        let address = &raw const **block as u64;
        block.0 = [0; THREAD_BLOCK_WORDS];
        for (word, value) in [(0, address), (1, first), (2, first + SCRATCH as u64), (6, second), (11, first), (12, second), (ENTRY_STACK_WORD, ARGUMENTS_AT_ENTRY.with(|a| a.as_ptr() as u64)), (CPU_FEATURES_WORD, dream_cpu::Features::of_this_machine().start_word())] {
            block.0[word] = value;
        }
        address
    })
}

struct Rewriter<'a> {
    f: &'a mut Function,
    out: Vec<InstId>,
    block: Block,
}
impl Rewriter<'_> {
    fn define(&mut self, op: Inst, ty: Type, old: InstId) -> Value {
        let id = InstId(self.f.insts.len() as u32);
        let first = self.f.values.push(ValueData { ty, def: Def::Inst(id, 0) });
        self.f.insts.push(InstNode { op, first, count: 1 });
        let span = self.f.spans[old];
        self.f.spans.push(span);
        self.out.push(id);
        first
    }
    fn run(mut self, block: u64, signature: SigId) {
        for id in std::mem::take(&mut self.f.blocks[self.block].insts) {
            match self.f.insts[id].op {
                Inst::ThreadPtr => {
                    let address = self.define(Inst::Iconst(Type::I64, block as i64), Type::I64, id);
                    self.f.insts[id].op = Inst::Cast(CastOp::IntToPtr, Type::PTR, address);
                }
                Inst::Syscall(given) => {
                    let target = self.define(Inst::Iconst(Type::I64, system_call_entry as *const () as i64), Type::I64, id);
                    let target = self.define(Inst::Cast(CastOp::IntToPtr, Type::PTR, target), Type::PTR, id);
                    let given = self.f.vals[given].to_vec();
                    let mut args = vec![];
                    for i in 0..ARGUMENTS {
                        args.push(match given.get(i) {
                            Some(v) if self.f.values[*v].ty == Type::PTR => self.define(Inst::Cast(CastOp::PtrToInt, Type::I64, *v), Type::I64, id),
                            Some(v) => *v,
                            None => self.define(Inst::Iconst(Type::I64, 0), Type::I64, id),
                        });
                    }
                    let args = self.f.vals.extend(args);
                    self.f.insts[id].op = Inst::Call(Callee::Indirect(target, signature), args);
                }
                _ => {}
            }
            self.out.push(id);
        }
        self.f.blocks[self.block].insts = self.out;
    }
}

pub fn hosted(module: &Module) -> Module {
    let mut m = module.clone();
    let signature = m.sigs.push(Sig { params: vec![Param::new(Type::I64); ARGUMENTS], rets: vec![Type::I64], errs: None, conv: Conv::Dream });
    let block = thread_block();
    for f in m.bodies.iter_mut().flatten() {
        for b in 0..f.blocks.len() {
            Rewriter { f, out: vec![], block: Block(b as u32) }.run(block, signature);
        }
    }
    m
}

pub fn run(module: &Module, code: &[Option<Code>]) -> Behaviour {
    let jit = Jit::link(module, code);
    let block = thread_block() as *const u64;
    WORLD.take();
    let entry = module.entry.expect("an executable module has an entry");
    let stack = [0u64; 8];
    let args = vec![[stack.as_ptr() as u64, 0, 0, 0]; module.decls[entry].sig.params.len()];
    let exit = unsafe { jit.call(module, entry, &args, Some(TIME_LIMIT)) };
    let end = match exit {
        Exit::Left(status) => End::Exit(status as u8),
        Exit::Trapped(code) => {
            let mut at = unsafe { block.add(PENDING_WORD).read_volatile() } as *const u64;
            let mut parts = vec![];
            while at as usize > 1 {
                let (outer, handler) = unsafe { (at.read_volatile(), at.add(1).read_volatile() as *const u64) };
                let (buffer, used) = unsafe { (handler.read_volatile(), handler.add(1).read_volatile()) };
                parts.push(unsafe { std::slice::from_raw_parts(buffer as *const u8, used as usize) });
                at = outer as *const u64;
            }
            parts.iter().rev().for_each(|part| WORLD.with_borrow_mut(|w| w.stdout.extend_from_slice(part)));
            End::Trap(code)
        }
        Exit::Crashed(why) => End::Crash(why),
        Exit::TimedOut => End::TooLong,
        Exit::Returned(_) | Exit::Failed(_) => End::Crash("the entry function returned".into()),
    };
    drop(jit);
    let World { stdout, stderr, maps, files } = WORLD.take();
    for file in files {
        unsafe { kernel(system::CLOSE, [file, 0, 0, 0, 0, 0]) };
    }
    for (at, bytes) in maps {
        unsafe { kernel(system::MUNMAP, [at, bytes, 0, 0, 0, 0]) };
    }
    Behaviour { stdout, stderr, end }
}
