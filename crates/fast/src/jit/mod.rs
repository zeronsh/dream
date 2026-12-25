#[cfg(all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos")))]
#[path = "a64.rs"]
mod native;
#[cfg(all(target_arch = "riscv64", target_os = "linux"))]
#[path = "rv64.rs"]
mod native;
#[cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]
#[path = "x64.rs"]
mod native;

use crate::machine::{Assign, Place};
use dream_ir::{Conv, FuncId, Module, Sym, TrapCode, Type};
use dream_obj::{Code, Reloc, RelocTarget};
use native::{Assigner, Frame, Mapping, PAGE};
use std::cell::Cell;
use std::sync::Mutex;
use std::time::Duration;

pub use native::leave_with;

const LARGEST_KEPT: usize = 64 * PAGE;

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
enum Stop {
    Done { failed: bool },
    Damaged,
    Signal { number: u64, at: u64 },
    TimedOut,
    Left(i64),
}

#[derive(Clone, Copy, PartialEq)]
struct Shape {
    readonly: usize,
    data: usize,
    size: usize,
}
static IDLE: Mutex<Vec<Mapping>> = Mutex::new(vec![]);

impl Mapping {
    fn obtain(shape: Shape) -> Mapping {
        let mut idle = IDLE.lock().unwrap();
        let found = idle.iter().rposition(|m| m.shape == shape).map(|k| idle.swap_remove(k));
        drop(idle);
        found.unwrap_or_else(|| Mapping::create(shape))
    }
    fn release(self) {
        if self.shape.size <= LARGEST_KEPT {
            return IDLE.lock().unwrap().push(self);
        }
        self.unmap();
    }
}

pub struct Jit {
    mapping: Option<Mapping>,
    base: u64,
    size: usize,
    functions: Vec<u32>,
    names: Vec<String>,
    traps: Vec<(u32, TrapCode)>,
    clobbers: Vec<u64>,
}
unsafe impl Send for Jit {}
unsafe impl Sync for Jit {}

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
        Fence { base: native::map_between_guards(room), room }
    }
}
impl Drop for Fence {
    fn drop(&mut self) {
        native::unmap(self.base, self.room + 2 * PAGE);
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

fn has_half_words(ty: Type) -> bool {
    <Assigner as Assign>::parts(ty) * 4 == ty.bytes() && ty.is_vector()
}
fn words_of(ty: Type) -> usize {
    if ty.bytes() > 8 { 4 / <Assigner as Assign>::parts(Type::I8.vec(32)) as usize } else { 1 }
}
fn part_of(ty: Type, k: u32, whole: &Word) -> Vec<u64> {
    let k = k as usize;
    if has_half_words(ty) {
        return vec![native::canonical(ty.scalar(), whole[k / 2] >> (k % 2 * 32))];
    }
    let n = words_of(ty);
    whole[k * n..][..n].iter().map(|w| native::canonical(ty, *w)).collect()
}

impl Jit {
    pub fn link(m: &Module, code: &[Option<Code>]) -> Jit {
        native::prepare();
        let mut l = Layout { at: 0 };
        let functions: Vec<usize> = code.iter().map(|c| c.as_ref().map_or(usize::MAX, |c| l.add(c.bytes.len(), 16usize.max(1 << c.align_log2)))).collect();
        let nowhere = l.add(native::MISSING, 16);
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
        let slots = l.add(16, 8);
        let size = l.page().max(PAGE);
        let mapping = Mapping::obtain(Shape { readonly, data, size });
        let address = |s: Sym| match s {
            Sym::Func(f) if functions[f.0 as usize] == usize::MAX => if native::MISSING == 0 { 0 } else { mapping.address(nowhere) },
            Sym::Func(f) => mapping.address(functions[f.0 as usize]),
            Sym::Global(g) => mapping.address(globals[g.0 as usize]),
        };
        let mut traps = vec![];
        mapping.fill(|image| {
            for (i, c) in code.iter().enumerate() {
                let Some(c) = c else { continue };
                let (at, ro) = (functions[i], rodata[i]);
                image[at..at + c.bytes.len()].copy_from_slice(&c.bytes);
                image[ro..ro + c.rodata.len()].copy_from_slice(&c.rodata);
                let mut fix = |start: usize, relocs: &[Reloc]| {
                    for r in relocs {
                        let target = match r.target {
                            RelocTarget::Sym(s) => address(s),
                            RelocTarget::Rodata(o) => mapping.address(ro + o as usize),
                            RelocTarget::Code(o) => mapping.address(at + o as usize),
                            RelocTarget::ThreadSlot => {
                                let conv = m.decls.raw[i].sig.conv;
                                let slot = slots + if conv == Conv::Apple { 8 } else { 0 };
                                image[slot..slot + 8].copy_from_slice(&native::thread_slot(conv).to_le_bytes());
                                mapping.address(slot)
                            }
                            RelocTarget::TrapOfLibrary => unreachable!("what runs here is no library"),
                        } as i64
                            + r.addend;
                        let p = start + r.offset as usize;
                        assert!(r.kind.apply(&mut image[p..], mapping.address(p), target), "a relocation does not reach its target");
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
        });
        traps.sort_unstable_by_key(|t| t.0);
        let functions = functions.iter().map(|f| *f as u32).collect();
        let base = mapping.address(0);
        Jit { mapping: Some(mapping), base, size, functions, names: m.decls.iter().map(|d| d.name.clone()).collect(), traps, clobbers: code.iter().map(|c| c.as_ref().map_or(0, |c| c.clobbers)).collect() }
    }

    pub fn address(&self, f: FuncId) -> u64 {
        self.base + self.functions[f.0 as usize] as u64
    }

    pub unsafe fn call(&self, m: &Module, f: FuncId, args: &[Word], limit: Option<Duration>) -> Exit {
        let sig = &m.decls[f].sig;
        let mut stack = vec![0u8; 0];
        let mut frame = Frame::new(self.address(f));
        let mut a = Assigner::of(sig.conv);
        for (p, w) in sig.params.iter().zip(args) {
            for k in 0..<Assigner as Assign>::parts(p.ty) {
                let part = part_of(p.ty, k, w);
                match Assign::arg(&mut a, p) {
                    Place::Reg(r) => part.iter().enumerate().for_each(|(i, w)| *frame.word(r, i) = *w),
                    Place::Stack(o) => {
                        stack.resize(o as usize, 0);
                        stack.extend(part.iter().flat_map(|w| w.to_le_bytes()));
                    }
                }
            }
        }
        stack.resize(Assign::stack_bytes(&a) as usize, 0);
        match unsafe { frame.run(&stack, limit) } {
            Stop::Left(status) => return Exit::Left(status),
            Stop::TimedOut => return Exit::TimedOut,
            Stop::Damaged => return Exit::Crashed("a callee-saved register or the stack pointer was not restored".into()),
            Stop::Signal { number, at } => {
                let at = at.wrapping_sub(self.base);
                if number == native::TRAP
                    && let Ok(k) = self.traps.binary_search_by_key(&at, |t| t.0 as u64)
                {
                    return Exit::Trapped(self.traps[k].1);
                }
                return Exit::Crashed(format!("signal {number} at {}", self.locate(at)));
            }
            Stop::Done { .. } if frame.changed() & !self.clobbers[f.0 as usize] != 0 => {
                return Exit::Crashed(format!("registers {:#x} were changed, and the code does not say so", frame.changed() & !self.clobbers[f.0 as usize]));
            }
            Stop::Done { failed } => {
                let mut results = |tys: &[Type]| {
                    let mut a = Assigner::of(sig.conv);
                    let mut one = |ty: &Type| {
                        let mut w = [0; 4];
                        for k in 0..<Assigner as Assign>::parts(*ty) {
                            let Place::Reg(r) = Assign::ret(&mut a, *ty) else { unreachable!("results are in registers") };
                            let k = k as usize;
                            if has_half_words(*ty) {
                                w[k / 2] |= (*frame.word(r, 0) & 0xffff_ffff) << (k % 2 * 32);
                            } else {
                                let n = words_of(*ty);
                                (0..n).for_each(|i| w[k * n + i] = *frame.word(r, i));
                            }
                        }
                        w
                    };
                    tys.iter().map(&mut one).collect()
                };
                match &sig.errs {
                    Some(e) if failed => Exit::Failed(results(e)),
                    _ => Exit::Returned(results(&sig.rets)),
                }
            }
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
