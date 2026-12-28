#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

mod common;
use dream_codegen::{Ctx, compile};
use dream_fast::jit::Jit;
use dream_ir::Module;
use dream_ir::parse::parse_module;
use dream_obj::Target;
use std::cell::UnsafeCell;

const INTS: usize = 11;
const FLOATS: usize = 12;
const VALUE: i64 = 77;
const BASE: usize = 1;
const LIMIT: usize = 2;
const BLOCKS: usize = 11;
const START: usize = 0x1478 / 8;
const LIMITS: [u64; 3] = [0xd0d0_d0d0, 0x1111_1000, 0xba5e_0000];

#[repr(C)]
struct Shared {
    save: u64,
    has_limits: u64,
    seen: [u64; 4],
    turns: u64,
}

#[repr(transparent)]
struct Cell(UnsafeCell<Shared>);
unsafe impl Sync for Cell {}
#[unsafe(no_mangle)]
static SHARED_OF_STACKS: Cell = Cell(UnsafeCell::new(Shared { save: 0, has_limits: 0, seen: [0; 4], turns: 0 }));

std::arch::global_asm!(
    ".globl other_stack_of_test",
    "other_stack_of_test:",
    "cmp rdi, 1000",
    "jne 9f",
    "lea rax, [rsp + 8]",
    "test al, 15",
    "jne 9f",
    "inc qword ptr [rip + SHARED_OF_STACKS + 48]",
    "cmp qword ptr [rip + SHARED_OF_STACKS + 8], 0",
    "je 2f",
    "mov rax, qword ptr gs:[0x1478]",
    "mov qword ptr [rip + SHARED_OF_STACKS + 16], rax",
    "mov rax, qword ptr gs:[0x10]",
    "mov qword ptr [rip + SHARED_OF_STACKS + 24], rax",
    "mov rax, qword ptr gs:[0x08]",
    "mov qword ptr [rip + SHARED_OF_STACKS + 32], rax",
    "mov rax, qword ptr gs:[0x58]",
    "mov rax, qword ptr [rax]",
    "mov qword ptr [rip + SHARED_OF_STACKS + 40], rax",
    "2:",
    "vzeroall",
    ".irp n, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15",
    "pcmpeqd xmm\\n, xmm\\n",
    ".endr",
    ".irp r, rbx, rcx, rsi, rbp, r8, r9, r10, r11, r12, r13, r14, r15",
    "mov \\r, 0x5bad5bad5bad5bad",
    ".endr",
    "mov rdx, qword ptr [rip + SHARED_OF_STACKS]",
    "mov rdx, qword ptr [rdx]",
    "mov edi, 77",
    "cmp qword ptr [rip + SHARED_OF_STACKS + 8], 0",
    "mov rsp, rdx",
    "pop rax",
    "je 3f",
    "pop qword ptr gs:[0x1478]",
    "pop qword ptr gs:[0x10]",
    "pop qword ptr gs:[0x08]",
    "3:",
    "jmp rax",
    "9: ud2",
    ".globl strict_caller_of_test",
    "strict_caller_of_test:",
    ".irp r, rbx, rbp, r12, r13, r14, r15",
    "push \\r",
    ".endr",
    "sub rsp, 0x68",
    "mov qword ptr [rsp + 0x20], rcx",
    "stmxcsr dword ptr [rcx]",
    "fnstcw word ptr [rcx + 4]",
    "mov rax, rdi",
    "mov r10, rcx",
    "mov rcx, rsi",
    ".set k, 1",
    ".irp r, rbx, rbp, rsi, rdi, r12, r13, r14, r15",
    "mov \\r, qword ptr [r10 + 8 * k]",
    ".set k, k + 1",
    ".endr",
    ".irp n, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15",
    "movups xmm\\n, [r10 + 16 * \\n - 16]",
    ".endr",
    "call rax",
    "mov r10, qword ptr [rsp + 0x20]",
    "stmxcsr dword ptr [r10 + 256]",
    "fnstcw word ptr [r10 + 260]",
    ".set k, 1",
    ".irp r, rbx, rbp, rsi, rdi, r12, r13, r14, r15",
    "mov qword ptr [r10 + 256 + 8 * k], \\r",
    ".set k, k + 1",
    ".endr",
    ".irp n, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15",
    "movups [r10 + 256 + 16 * \\n - 16], xmm\\n",
    ".endr",
    "vzeroupper",
    "add rsp, 0x68",
    ".irp r, r15, r14, r13, r12, rbp, rbx",
    "pop \\r",
    ".endr",
    "ret",
);

unsafe extern "C" {
    fn other_stack_of_test();
    fn strict_caller_of_test(code: usize, given: *mut u64, more: i64, registers: *mut [[u64; 32]; 2]) -> i64;
}

fn callback(switches: usize, moves: bool) -> String {
    let mut text = String::from("func @callback(v0: ptr, v1: i64) win64 -> i64 {\nb0:\n  v2 = iconst.i64 1000\n  v3 = load.ptr v0 + 8 align 8\n  v4 = load.ptr v0 + 16 align 8\n");
    for k in 0..INTS {
        text += &format!("  v{} = load.i64 v0 + {} align 8\n", 10 + k, 24 + 8 * k);
    }
    for k in 0..FLOATS {
        text += &format!("  v{} = load.f64x2 v0 + {} align 8\n", 30 + k, 24 + 8 * INTS + 16 * k);
    }
    let (how, block) = if moves { ("switchtask", ", v4") } else { ("switchstack", "") };
    for k in 0..switches {
        text += &format!("  v{} = {how} v0, v3, v2{block}\n", 50 + k);
    }
    let mut sum = 1;
    for (k, v) in (10..10 + INTS).chain(50..50 + switches).enumerate() {
        text += &format!("  v{} = add v{sum}, v{v}\n", 100 + k);
        sum = 100 + k;
    }
    text += "  v200 = fconst.f64 0x0\n  v201 = splat.f64x2 v200\n";
    for k in 0..FLOATS {
        text += &format!("  v{} = fadd v{}, v{}\n", 202 + k, 201 + k, 30 + k);
    }
    let last = 201 + FLOATS;
    text + &format!("  v300 = extract v{last}, 0\n  v301 = extract v{last}, 1\n  v302 = fadd v300, v301\n  v303 = fptosi.i64 v302\n  v304 = add v{sum}, v303\n  ret v304\n}}\n")
}

fn with_block_of_thread(block: *const u64, run: impl FnOnce()) {
    let set = |at: usize| unsafe { std::arch::asm!("syscall", inlateout("rax") 158usize => _, in("rdi") 0x1001usize, in("rsi") at, lateout("rcx") _, lateout("r11") _) };
    set(block as usize);
    run();
    set(0);
}

fn calls_back(m: &Module, jit: &Jit, windows: bool, moves: bool, switches: usize, what: &str) {
    const STACK: usize = 2048;
    let mut stack = vec![0u128; STACK];
    let top = unsafe { stack.as_mut_ptr().add(STACK - 2) } as u64;
    let image: Vec<u64> = std::iter::once(other_stack_of_test as *const () as u64).chain(LIMITS.into_iter().filter(|_| windows)).collect();
    let first = top - 8 - 8 * image.len() as u64;
    image.iter().enumerate().for_each(|(k, word)| unsafe { (first as *mut u64).add(k).write(*word) });
    let mut given = vec![0u64; 3 + INTS + 2 * FLOATS];
    let (own, other) = ([0u64; 2], [0u64; 2]);
    let mut blocks = [own.as_ptr() as u64];
    given[1] = first;
    given[2] = other.as_ptr() as u64;
    let mut sum = 5 + VALUE * switches as i64;
    for k in 0..INTS {
        given[3 + k] = 1 << (k + 8);
        sum += 1 << (k + 8);
    }
    for k in 0..2 * FLOATS {
        given[3 + INTS + k] = (3.0 * k as f64).to_bits();
        sum += 3 * k as i64;
    }
    let mut thread = vec![0u64; START + 1];
    let before = [0xaaa0, 0xbbb0, 0xccc0];
    [thread[START], thread[LIMIT], thread[BASE]] = before;
    thread[BLOCKS] = blocks.as_mut_ptr() as u64;
    let mut registers = [[0u64; 32]; 2];
    (1..32).for_each(|k| registers[0][k] = 0x0101_0101_0101_0101 * k as u64);
    let shared = SHARED_OF_STACKS.0.get();
    unsafe { *shared = Shared { save: given.as_ptr() as u64, has_limits: windows as u64, seen: [0; 4], turns: 0 } };
    let code = jit.address(m.find("callback").unwrap()) as usize;
    let mut answer = 0;
    let mut call = || answer = unsafe { strict_caller_of_test(code, given.as_mut_ptr(), 5, &mut registers) };
    if windows { with_block_of_thread(thread.as_ptr(), call) } else { call() }
    let shared = unsafe { &*shared };
    assert_eq!(shared.turns, switches as u64, "{what}");
    assert_eq!(answer, sum, "{what}: a value is lost");
    let vectors = 10..30;
    assert_eq!(registers[0][0], registers[1][0], "{what}: the control of floats");
    assert_eq!(registers[0][1..9], registers[1][1..9], "{what}: the integers of C");
    assert_eq!(registers[0][vectors.clone()], registers[1][vectors], "{what}: the vectors of C");
    if windows {
        assert_eq!(shared.seen[..3], LIMITS, "{what}: the limits there");
        assert_eq!(shared.seen[3], if moves { &other } else { &own }.as_ptr() as u64, "{what}: the block there");
        assert_eq!([thread[START], thread[LIMIT], thread[BASE]], before, "{what}: the limits here");
    }
}

#[test]
fn a_function_that_windows_calls_changes_stacks_and_keeps_all_registers() {
    if !std::is_x86_feature_detected!("avx2") {
        return;
    }
    static ONE_AT_A_TIME: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _one = ONE_AT_A_TIME.lock().unwrap();
    for switches in 1..5 {
        for (target, windows, moves) in [(Target::X64_LINUX, false, false), (Target::X64_WINDOWS, true, false), (Target::X64_WINDOWS, true, true)] {
            let text = callback(switches, moves);
            let m = parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
            dream_ir::verify::module(&m).unwrap();
            let (id, f) = m.bodies.iter_enumerated().next().unwrap();
            let f = f.as_ref().unwrap();
            let what = |by: &str| format!("{switches} switches, windows {windows}, moves {moves}, {by}");
            calls_back(&m, &Jit::link(&m, &[Some(dream_fast::compile_for(target, &m, id, f))]), windows, moves, switches, &what("debug"));
            for cpu in common::runnable() {
                for small in [false, true] {
                    let cx = Ctx { cpu, check: true, target, small, ..Ctx::default() };
                    calls_back(&m, &Jit::link(&m, &[Some(compile(&m, id, f, &cx))]), windows, moves, switches, &what(&cpu.name));
                }
            }
        }
    }
}
