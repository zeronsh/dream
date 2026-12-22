use dream_ir::{FuncId, Module, Sym, TrapCode, Type};
use dream_x64::abi::{Assigner, Place, Reg};
use dream_x64::obj::{Code, Reloc, RelocKind, RelocTarget};
use std::arch::{asm, naked_asm};
use std::cell::Cell;
use std::sync::{Mutex, Once};
use std::time::Duration;

const TIMER_SIGNAL: i32 = -2;
const PAGE: usize = 4096;
const MMAP: i64 = 9;
const MPROTECT: i64 = 10;
const MUNMAP: i64 = 11;
const SIGACTION: i64 = 13;
const READ_WRITE: i64 = 3;
const READ_ONLY: i64 = 1;
const NO_ACCESS: i64 = 0;
const READ_EXECUTE: i64 = 5;
const SHARED: i64 = 0x01;
const SHARED_LOW: i64 = 0x41;
const CLOSE: i64 = 3;
const FTRUNCATE: i64 = 77;
const MEMFD_CREATE: i64 = 319;
const LARGEST_KEPT: usize = 64 * PAGE;
const PRIVATE_ANONYMOUS: i64 = 0x22;
const TIMER_CREATE: i64 = 222;
const TIMER_SETTIME: i64 = 223;
const TIMER_DELETE: i64 = 226;
const GETTID: i64 = 186;
const THREAD_USER_TIME_CLOCK: i64 = -3;
const NOTIFY_THREAD: u32 = 4;
const SIGILL: u64 = 4;
const SIGALRM: i32 = 14;
const LEFT: u64 = u64::MAX;
const STACK_LEFT_UNDISTURBED: usize = 32 << 10;
const SIGNALS: [i32; 5] = [SIGILL as i32, 7, 8, 11, SIGALRM];
const SA_SIGINFO: u64 = 4;
const SA_RESTORER: u64 = 0x0400_0000;
const SA_ONSTACK: u64 = 0x0800_0000;
const CONTEXT_R14: usize = 40 + 6 * 8;
const CONTEXT_RIP: usize = 40 + 16 * 8;

pub type Word = [u64; 4];

#[derive(Clone, Debug, PartialEq)]
pub enum Exit {
    Returned(Vec<Word>),
    Failed(Vec<Word>),
    Trapped(TrapCode),
    Crashed(String),
    TimedOut,
    Left(i64),
}

#[derive(Clone, Copy, PartialEq)]
struct Shape {
    readonly: usize,
    data: usize,
    size: usize,
}

struct Mapping {
    base: usize,
    alias: usize,
    shape: Shape,
}
static IDLE: Mutex<Vec<Mapping>> = Mutex::new(vec![]);

impl Mapping {
    fn obtain(shape: Shape) -> Mapping {
        let mut idle = IDLE.lock().unwrap();
        let Some(k) = idle.iter().rposition(|m| m.shape == shape) else {
            drop(idle);
            return Mapping::create(shape);
        };
        let mapping = idle.swap_remove(k);
        drop(idle);
        unsafe { std::ptr::write_bytes(mapping.alias as *mut u8, 0, shape.size) };
        mapping
    }
    fn create(shape: Shape) -> Mapping {
        let size = shape.size as i64;
        unsafe {
            let file = system(MEMFD_CREATE, [c"dream-jit".as_ptr() as i64, 0, 0, 0, 0, 0]);
            assert!(file >= 0, "cannot create memory for code");
            assert_eq!(system(FTRUNCATE, [file, size, 0, 0, 0, 0]), 0, "cannot reserve {size} bytes of code");
            let base = system(MMAP, [0, size, READ_WRITE, SHARED_LOW, file, 0]);
            let alias = system(MMAP, [0, size, READ_WRITE, SHARED, file, 0]);
            assert!(base > 0 && alias > 0, "cannot map {size} bytes of code");
            system(CLOSE, [file, 0, 0, 0, 0, 0]);
            for (from, to, access) in [(0, shape.readonly, READ_EXECUTE), (shape.readonly, shape.data, READ_ONLY)] {
                if from != to {
                    let r = system(MPROTECT, [base + from as i64, (to - from) as i64, access, 0, 0, 0]);
                    assert_eq!(r, 0, "cannot protect code");
                }
            }
            Mapping { base: base as usize, alias: alias as usize, shape }
        }
    }
    fn release(self) {
        if self.shape.size <= LARGEST_KEPT {
            return IDLE.lock().unwrap().push(self);
        }
        for start in [self.base, self.alias] {
            unsafe { system(MUNMAP, [start as i64, self.shape.size as i64, 0, 0, 0, 0]) };
        }
    }
}

#[unsafe(naked)]
unsafe extern "C" fn discard_prefetched_code() {
    naked_asm!(
        "mov rax, rsp", "mov ecx, ss", "push rcx", "push rax", "pushfq", "mov ecx, cs", "push rcx", "lea rcx, [rip + 2f]", "push rcx", "iretq",
        "2:", "ret",
    )
}

pub struct Jit {
    mapping: Option<Mapping>,
    base: u64,
    size: usize,
    functions: Vec<u32>,
    names: Vec<String>,
    traps: Vec<(u32, TrapCode)>,
}
unsafe impl Send for Jit {}
unsafe impl Sync for Jit {}

#[repr(C, align(32))]
struct Frame {
    vecs: [Word; 8],
    ints: [u64; 8],
    ctx: u64,
    target: u64,
    stack: *const u8,
    stack_bytes: u64,
    saved_rsp: u64,
    failed: u64,
    damage: u64,
    signal: u64,
    fault: u64,
}

thread_local!(static ACTIVE: Cell<*mut Frame> = const { Cell::new(std::ptr::null_mut()) });

unsafe fn system(n: i64, a: [i64; 6]) -> i64 {
    let r;
    unsafe {
        asm!("syscall", inlateout("rax") n => r, in("rdi") a[0], in("rsi") a[1], in("rdx") a[2], in("r10") a[3], in("r8") a[4], in("r9") a[5],
            lateout("rcx") _, lateout("r11") _, options(nostack));
    }
    r
}

#[unsafe(naked)]
unsafe extern "C" fn enter(frame: *mut Frame) {
    naked_asm!(
        "push rbx", "push rbp", "push r12", "push r13", "push r14", "push r15", "sub rsp, 8",
        "mov r14, rdi",
        "mov [r14 + 352], rsp",
        "sub rsp, {undisturbed}",
        "mov rcx, [r14 + 344]",
        "mov rsi, [r14 + 336]",
        "sub rsp, rcx",
        "mov rdi, rsp",
        "rep movsb",
        "vmovups ymm0, [r14]", "vmovups ymm1, [r14 + 32]", "vmovups ymm2, [r14 + 64]", "vmovups ymm3, [r14 + 96]",
        "vmovups ymm4, [r14 + 128]", "vmovups ymm5, [r14 + 160]", "vmovups ymm6, [r14 + 192]", "vmovups ymm7, [r14 + 224]",
        "mov rdi, [r14 + 256]", "mov rsi, [r14 + 264]", "mov rdx, [r14 + 272]", "mov rcx, [r14 + 280]",
        "mov r8, [r14 + 288]", "mov r9, [r14 + 296]", "mov r10, [r14 + 304]", "mov r11, [r14 + 312]",
        "mov r15, [r14 + 320]",
        "mov ebx, 0x1111", "mov ebp, 0x2222", "mov r12d, 0x4444", "mov r13d, 0x8888",
        "call [r14 + 328]",
        "mov [r14 + 256], rax", "mov [r14 + 264], rdx", "mov [r14 + 272], rcx", "mov [r14 + 280], rsi",
        "mov [r14 + 288], rdi", "mov [r14 + 296], r8", "mov [r14 + 304], r9", "mov [r14 + 312], r10",
        "setc al", "movzx eax, al", "mov [r14 + 360], rax",
        "vmovups [r14], ymm0", "vmovups [r14 + 32], ymm1", "vmovups [r14 + 64], ymm2", "vmovups [r14 + 96], ymm3",
        "vmovups [r14 + 128], ymm4", "vmovups [r14 + 160], ymm5", "vmovups [r14 + 192], ymm6", "vmovups [r14 + 224], ymm7",
        "xor rbx, 0x1111", "xor rbp, 0x2222", "xor r12, 0x4444", "xor r13, 0x8888",
        "xor r15, [r14 + 320]",
        "or rbx, rbp", "or rbx, r12", "or rbx, r13", "or rbx, r15",
        "mov rax, [r14 + 352]", "sub rax, [r14 + 344]", "sub rax, {undisturbed}", "sub rax, rsp", "or rbx, rax",
        "mov [r14 + 368], rbx",
        "jmp {leave}",
        leave = sym leave,
        undisturbed = const STACK_LEFT_UNDISTURBED,
    )
}

#[unsafe(naked)]
unsafe extern "C" fn leave() {
    naked_asm!(
        "vzeroupper",
        "mov rsp, [r14 + 352]",
        "add rsp, 8", "pop r15", "pop r14", "pop r13", "pop r12", "pop rbp", "pop rbx",
        "ret",
    )
}

pub unsafe fn leave_with(status: i64) -> ! {
    let frame = ACTIVE.get();
    assert!(!frame.is_null(), "no generated code is running");
    unsafe {
        (*frame).signal = LEFT;
        (*frame).fault = status as u64;
        asm!("mov r14, {frame}", "jmp {leave}", frame = in(reg) frame, leave = sym leave, options(noreturn))
    }
}

#[unsafe(naked)]
unsafe extern "C" fn restore() {
    naked_asm!("mov eax, 15", "syscall")
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Action {
    handler: u64,
    flags: u64,
    restorer: u64,
    mask: u64,
}
static mut PREVIOUS: [Action; 32] = [Action { handler: 0, flags: 0, restorer: 0, mask: 0 }; 32];

unsafe extern "C" fn on_signal(signal: i32, info: *mut u8, context: *mut u8) {
    unsafe {
        let frame = ACTIVE.get();
        if !frame.is_null() {
            let rip = context.add(CONTEXT_RIP) as *mut u64;
            (*frame).signal = signal as u64;
            (*frame).fault = *rip;
            *rip = leave as *const () as u64;
            *(context.add(CONTEXT_R14) as *mut u64) = frame as u64;
            return;
        }
        if signal == SIGALRM && (*(info as *const i32).add(2)) == TIMER_SIGNAL {
            return;
        }
        let old = PREVIOUS[signal as usize];
        match old.handler {
            0 | 1 => {
                system(SIGACTION, [signal as i64, &raw const PREVIOUS[signal as usize] as i64, 0, 8, 0, 0]);
            }
            h if old.flags & SA_SIGINFO != 0 => std::mem::transmute::<u64, unsafe extern "C" fn(i32, *mut u8, *mut u8)>(h)(signal, info, context),
            h => std::mem::transmute::<u64, unsafe extern "C" fn(i32)>(h)(signal),
        }
    }
}
fn install_handlers() {
    static DONE: Once = Once::new();
    DONE.call_once(|| {
        for s in SIGNALS {
            let new = Action { handler: on_signal as *const () as u64, flags: SA_SIGINFO | SA_RESTORER | SA_ONSTACK, restorer: restore as *const () as u64, mask: 0 };
            let r = unsafe { system(SIGACTION, [s as i64, &raw const new as i64, &raw mut PREVIOUS[s as usize] as i64, 8, 0, 0]) };
            assert_eq!(r, 0, "cannot install a signal handler");
        }
    });
}

struct Timer(Option<i32>);
impl Timer {
    fn start(limit: Option<Duration>) -> Timer {
        let Some(limit) = limit else { return Timer(None) };
        let mut event = [0u32; 16];
        event[2] = SIGALRM as u32;
        event[3] = NOTIFY_THREAD;
        event[4] = unsafe { system(GETTID, [0; 6]) } as u32;
        let mut id = 0i32;
        let when = [0, 0, limit.as_secs(), limit.subsec_nanos().max(1) as u64];
        unsafe {
            let r = system(TIMER_CREATE, [THREAD_USER_TIME_CLOCK, event.as_ptr() as i64, &raw mut id as i64, 0, 0, 0]);
            assert_eq!(r, 0, "cannot create a timer");
            let r = system(TIMER_SETTIME, [id as i64, 0, when.as_ptr() as i64, 0, 0, 0]);
            assert_eq!(r, 0, "cannot start a timer");
        }
        Timer(Some(id))
    }
}
impl Drop for Timer {
    fn drop(&mut self) {
        if let Some(id) = self.0 {
            unsafe { system(TIMER_DELETE, [id as i64, 0, 0, 0, 0, 0]) };
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Edge {
    Start,
    End,
}

struct Fence {
    base: usize,
    room: usize,
}
impl Fence {
    fn new(room: usize) -> Fence {
        let base = unsafe { system(MMAP, [0, (room + 2 * PAGE) as i64, NO_ACCESS, PRIVATE_ANONYMOUS, -1, 0]) };
        assert!(base > 0, "cannot map {room} bytes between guard pages");
        let r = unsafe { system(MPROTECT, [base + PAGE as i64, room as i64, READ_WRITE, 0, 0, 0]) };
        assert_eq!(r, 0, "cannot open the memory between guard pages");
        Fence { base: base as usize, room }
    }
}
impl Drop for Fence {
    fn drop(&mut self) {
        unsafe { system(MUNMAP, [self.base as i64, (self.room + 2 * PAGE) as i64, 0, 0, 0, 0]) };
    }
}

pub fn between_guard_pages<R>(mem: &mut [u8], edge: Edge, f: impl FnOnce(*mut u8) -> R) -> R {
    thread_local!(static FENCE: Cell<Option<Fence>> = const { Cell::new(None) });
    let room = mem.len().next_multiple_of(PAGE).max(PAGE);
    let fence = FENCE.take().filter(|f| f.room == room).unwrap_or_else(|| Fence::new(room));
    let start = (fence.base + PAGE) as *mut u8;
    let at = match edge {
        Edge::Start => start,
        Edge::End => unsafe { start.add(room - mem.len()) },
    };
    unsafe { std::ptr::copy_nonoverlapping(mem.as_ptr(), at, mem.len()) };
    let r = f(at);
    unsafe { std::ptr::copy_nonoverlapping(at, mem.as_mut_ptr(), mem.len()) };
    FENCE.set(Some(fence));
    r
}

struct Layout {
    at: usize,
}
impl Layout {
    fn add(&mut self, size: usize, align: usize) -> usize {
        let at = self.at.next_multiple_of(align.max(1));
        self.at = at + size;
        at
    }
    fn page(&mut self) -> usize {
        self.add(0, PAGE)
    }
}

impl Jit {
    pub fn link(m: &Module, code: &[Option<Code>]) -> Jit {
        install_handlers();
        let mut l = Layout { at: 0 };
        let functions: Vec<usize> = code.iter().map(|c| c.as_ref().map_or(usize::MAX, |c| l.add(c.bytes.len(), 16usize.max(1 << c.align_log2)))).collect();
        let readonly = l.page();
        let rodata: Vec<usize> = code.iter().map(|c| c.as_ref().map_or(0, |c| l.add(c.rodata.len(), c.rodata_align as usize))).collect();
        let mut globals = vec![0; m.globals.len()];
        let mut data = 0;
        for writable in [false, true] {
            if writable {
                data = l.page();
            }
            for (i, g) in m.globals.iter().enumerate().filter(|g| g.1.writable == writable) {
                globals[i] = l.add(g.data.len() + g.zeroed as usize, 1 << g.align_log2);
            }
        }
        let size = l.page().max(PAGE);
        let mapping = Mapping::obtain(Shape { readonly, data, size });
        let image = unsafe { std::slice::from_raw_parts_mut(mapping.alias as *mut u8, size) };
        let base = mapping.base as u64;
        let address = |s: Sym| match s {
            Sym::Func(f) if functions[f.0 as usize] == usize::MAX => 0,
            Sym::Func(f) => base + functions[f.0 as usize] as u64,
            Sym::Global(g) => base + globals[g.0 as usize] as u64,
        };
        let mut traps = vec![];
        for (i, c) in code.iter().enumerate() {
            let Some(c) = c else { continue };
            let (at, ro) = (functions[i], rodata[i]);
            image[at..at + c.bytes.len()].copy_from_slice(&c.bytes);
            image[ro..ro + c.rodata.len()].copy_from_slice(&c.rodata);
            let mut fix = |start: usize, relocs: &[Reloc]| {
                for r in relocs {
                    let target = match r.target {
                        RelocTarget::Sym(s) => address(s),
                        RelocTarget::Rodata(o) => base + (ro + o as usize) as u64,
                        RelocTarget::Code(o) => base + (at + o as usize) as u64,
                    } as i64
                        + r.addend;
                    let p = start + r.offset as usize;
                    match r.kind {
                        RelocKind::Pc32 => image[p..p + 4].copy_from_slice(&i32::try_from(target - (base as i64 + p as i64)).unwrap().to_le_bytes()),
                        RelocKind::Abs32 => image[p..p + 4].copy_from_slice(&i32::try_from(target).unwrap().to_le_bytes()),
                        RelocKind::Abs64 => image[p..p + 8].copy_from_slice(&target.to_le_bytes()),
                    }
                }
            };
            fix(at, &c.relocs);
            fix(ro, &c.rodata_relocs);
            traps.extend(c.traps.iter().map(|t| (at as u32 + t.0, t.1)));
        }
        for (g, at) in m.globals.iter().zip(&globals) {
            image[*at..at + g.data.len()].copy_from_slice(&g.data);
            for &(o, s, add) in &g.relocs {
                let p = at + o as usize;
                image[p..p + 8].copy_from_slice(&(address(s) as i64 + add).to_le_bytes());
            }
        }
        traps.sort_unstable_by_key(|t| t.0);
        let functions = functions.iter().map(|f| *f as u32).collect();
        Jit { mapping: Some(mapping), base, size, functions, names: m.decls.iter().map(|d| d.name.clone()).collect(), traps }
    }

    pub fn address(&self, f: FuncId) -> u64 {
        self.base + self.functions[f.0 as usize] as u64
    }

    pub unsafe fn call(&self, m: &Module, f: FuncId, args: &[Word], limit: Option<Duration>) -> Exit {
        let sig = &m.decls[f].sig;
        let mut stack = vec![0u8; 0];
        let mut fr = Frame {
            vecs: [[0; 4]; 8],
            ints: [0; 8],
            ctx: 0x5a5a_5a5a,
            target: self.address(f),
            stack: std::ptr::null(),
            stack_bytes: 0,
            saved_rsp: 0,
            failed: 0,
            damage: 0,
            signal: 0,
            fault: 0,
        };
        let mut a = Assigner::default();
        for (p, w) in sig.params.iter().zip(args) {
            match a.arg(p) {
                Place::Reg(Reg::R15) => fr.ctx = w[0],
                Place::Reg(r) if r.is_vec() => fr.vecs[r.enc() as usize] = *w,
                Place::Reg(r) => fr.ints[dream_x64::abi::INT_ARGS.iter().position(|x| *x == r).unwrap()] = w[0],
                Place::Stack(o) => {
                    stack.resize(o as usize, 0);
                    let n = if p.ty.bytes() > 8 { 4 } else { 1 };
                    stack.extend(w[..n].iter().flat_map(|w| w.to_le_bytes()));
                }
            }
        }
        stack.resize(a.stack_bytes() as usize, 0);
        fr.stack = stack.as_ptr();
        fr.stack_bytes = stack.len() as u64;
        let timer = Timer::start(limit);
        let outer = ACTIVE.replace(&raw mut fr);
        unsafe {
            discard_prefetched_code();
            enter(&raw mut fr);
        }
        ACTIVE.set(outer);
        drop(timer);
        let fr = unsafe { std::ptr::read_volatile(&raw const fr) };
        if fr.signal == LEFT {
            return Exit::Left(fr.fault as i64);
        }
        if fr.signal != 0 {
            let at = fr.fault.wrapping_sub(self.base);
            if fr.signal == SIGALRM as u64 {
                return Exit::TimedOut;
            }
            if fr.signal == SIGILL
                && let Ok(k) = self.traps.binary_search_by_key(&at, |t| t.0 as u64)
            {
                return Exit::Trapped(self.traps[k].1);
            }
            return Exit::Crashed(format!("signal {} at {}", fr.signal, self.locate(at)));
        }
        if fr.damage != 0 {
            return Exit::Crashed("a callee-saved register or the stack pointer was not restored".into());
        }
        let results = |tys: &[Type]| {
            let mut a = Assigner::default();
            let one = |t: &Type| match a.ret(*t) {
                Place::Reg(r) if r.is_vec() => fr.vecs[r.enc() as usize],
                Place::Reg(r) => [fr.ints[dream_x64::abi::INT_RETS.iter().position(|x| *x == r).unwrap()], 0, 0, 0],
                Place::Stack(_) => unreachable!("results are in registers"),
            };
            tys.iter().map(one).collect()
        };
        match &sig.errs {
            Some(e) if fr.failed != 0 => Exit::Failed(results(e)),
            _ => Exit::Returned(results(&sig.rets)),
        }
    }

    fn locate(&self, at: u64) -> String {
        let f = self.functions.iter().enumerate().filter(|f| *f.1 != u32::MAX && *f.1 as u64 <= at).max_by_key(|f| f.1);
        match f {
            Some((i, start)) if at < self.size as u64 => format!("@{}+{:#x}", self.names[i], at - *start as u64),
            _ => format!("{:#x}", at.wrapping_add(self.base)),
        }
    }
}
impl Drop for Jit {
    fn drop(&mut self) {
        self.mapping.take().into_iter().for_each(Mapping::release);
    }
}
