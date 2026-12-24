use super::*;
use dream_a64::op::{self, LDR_W, LDR_X, LDRB, STP_X, STR_W, STR_X, STRB};
use dream_a64::{Asm, Encode, Cond, Mem, Reg, Width::*, abi};
use dream_ir::{Global, GlobalId};
use std::process::Stdio;

impl Case {
    fn asm(&mut self, name: &str, write: impl FnOnce(&mut Asm)) -> FuncId {
        let mut a = Asm::new();
        write(&mut a);
        self.code.push(Some(Code { frame_size: 16, unwind: abi::UNWIND_FRAMELESS, ..a.finish() }));
        let id = self.declare(name);
        self.module.entry.get_or_insert(id);
        id
    }
    fn declare(&mut self, name: &str) -> FuncId {
        let id = self.module.declare(name, Sig::default(), FuncAttrs::default());
        self.code.resize_with(id.0 as usize + 1, || None);
        id
    }
    fn exit(&mut self) -> Sym {
        Sym::Func(self.declare("extern._exit"))
    }
}

fn enter(a: &mut Asm) {
    a.pair(STP_X, Reg::FP, Reg::LR, Mem::Pre(Reg::SP, -16));
    a.mov_sp(Reg::FP, Reg::SP);
}

fn exits_with(status: u64) -> Case {
    let mut c = Case::default();
    let exit = Sym::Func(FuncId(1));
    c.asm("main", |a| {
        a.mov_imm(Reg::X0, status);
        a.bl_sym(exit);
    });
    assert_eq!(c.exit(), exit);
    c
}

fn written(image: &[u8], name: &str) -> std::path::PathBuf {
    let path = std::env::temp_dir().join(format!("dream-link-{}-{name}", std::process::id()));
    write_executable(&path, image).unwrap();
    path
}

const EVERY: [(bool, bool); 3] = [(true, false), (false, false), (true, true)];

#[test]
fn exits_with_status_and_a_valid_signature() {
    let c = exits_with(42);
    for ((symbols, debug_info), few_pages) in EVERY.into_iter().flat_map(|e| [(e, false), (e, true)]) {
        let options = Options { symbols, debug_info, few_pages, ..Options::default() };
        assert_eq!(c.run_with(options), (42, "".into(), "".into()));
        let path = written(&c.link(options).unwrap(), "signed");
        let check = Command::new("/usr/bin/codesign").args(["-v", "--strict"]).arg(&path).output().unwrap();
        assert!(check.status.success(), "{}", String::from_utf8_lossy(&check.stderr));
        std::fs::remove_file(path).unwrap();
    }
    assert!(c.link(Options { symbols: false, ..Options::default() }).unwrap().len() < 34_000);
}

#[test]
fn addresses_globals_and_calls_c_functions() {
    let mut c = Case::default();
    let (exit, write) = (Sym::Func(FuncId(1)), Sym::Func(FuncId(2)));
    let message = Sym::Global(GlobalId(0));
    c.asm("main", |a| {
        a.mov_imm(Reg::X0, 1);
        a.address(Reg::X1, message, 2);
        a.mov_imm(Reg::X2, 6);
        a.bl_sym(write);
        a.alu_imm12(op::SUB, X, Reg::X0, Reg::X0, 6);
        a.bl_sym(exit);
    });
    c.declare("extern._exit");
    c.declare("extern.write");
    c.module.globals.push(Global { name: "msg".into(), data: b"xxhello\n".into(), ..Default::default() });
    assert_eq!(c.run(), (0, "hello\n".into(), "".into()));
}

#[test]
fn reports_traps_with_positions() {
    let mut sources = SourceMap::default();
    sources.add("src/one.dream", "one", "abc\n  def\n\n");
    let base = sources.files[0].text.len() as u32 + 2;
    sources.add("two.dream", "two", "x\n".repeat(1000) + "    boom");
    let positions = [(1, "src/one.dream:1:1"), (7, "src/one.dream:2:3"), (base + 2004, "two.dream:1001:5"), (6, "src/one.dream:2:2"), (0, ""), (base + 300, "two.dream:151:1")];
    let reasons = ["index out of bounds", "integer overflow", "division by zero", "assertion failed", "entered unreachable code", "explicit panic"];
    let codes = [TrapCode::Bounds, TrapCode::Overflow, TrapCode::DivZero, TrapCode::Assert, TrapCode::Unreachable, TrapCode::Panic];
    for wanted in 0..positions.len() {
        for in_second_function in [false, true] {
            let mut c = Case { sources: sources.clone(), ..Default::default() };
            if in_second_function {
                c.asm("start", |a| {
                    a.bl_sym(Sym::Func(FuncId(1)));
                    a.trap(TrapCode::Shift, Span::new(3, 4));
                });
            }
            c.asm("main", |a| {
                let labels: Vec<_> = positions.iter().map(|_| a.label()).collect();
                a.b(labels[wanted]);
                for (i, (at, _)) in positions.iter().enumerate() {
                    (0..i * 20).for_each(|_| a.nop());
                    a.bind(labels[i]);
                    a.trap(codes[i], if *at == 0 { Span::NONE } else { Span::new(*at, *at + 1) });
                }
            });
            let at = if positions[wanted].0 == 0 { String::new() } else { format!(" at {}", positions[wanted].1) };
            assert_eq!(c.run(), (101, "".into(), format!("panic: {}{at}\n", reasons[wanted])));
        }
    }
}

#[test]
fn stack_overflow_is_reported() {
    let overflow = (101, "".into(), "panic: stack overflow\n".into());
    let mut c = Case::default();
    c.asm("main", |a| {
        enter(a);
        a.bl_sym(Sym::Func(FuncId(0)));
    });
    assert_eq!(c.run(), overflow);
    for size in [4096 * 5, 4096 * 40, 4096 * 5000] {
        let mut c = Case::default();
        c.asm("main", |a| {
            enter(a);
            a.mov_imm(Reg::X9, size);
            a.mov_sp(Reg::X10, Reg::SP);
            a.alu(op::SUB, X, Reg::X10, Reg::X10, Reg::X9);
            a.mov_sp(Reg::SP, Reg::X10);
            a.probe_stack(size as u32);
            a.bl_sym(Sym::Func(FuncId(0)));
        });
        assert_eq!(c.run(), overflow);
    }
}

#[test]
fn stray_faults_are_reported() {
    let mut c = Case::default();
    c.asm("main", |a| {
        a.mov_imm(Reg::X0, 0x1234);
        a.load(LDR_W, Reg::X0, Mem::base(Reg::X0));
    });
    let (status, _, err) = c.run();
    assert_eq!(status, 128 + 11);
    assert!(err.starts_with("fatal: signal 11 at pc 0x00000001") && err.ends_with("address 0x0000000000001234\n"), "{err}");
    let mut c = Case::default();
    c.asm("main", |a| a.word(0));
    assert_eq!(c.run().0, 128 + 4);
    let mut c = Case::default();
    c.asm("main", |a| a.brk(1));
    assert_eq!(c.run().0, 128 + 5);
    let mut c = Case::default();
    c.asm("main", |a| {
        a.mov_imm(Reg::X0, 1);
        a.mov_imm(Reg::X1, 8);
        a.bl_sym(Sym::Func(FuncId(1)));
    });
    c.declare("extern.strlen");
    c.code[0].as_mut().unwrap().traps.clear();
    let (status, _, err) = c.run();
    assert!(status == 128 + 11 && err.starts_with("fatal: signal 11"), "{status} {err}");
}

#[test]
fn panics_write_pending_output_first() {
    let mut c = Case::default();
    c.asm("main", |a| {
        a.mov_imm(Reg::X0, 0x0a6968);
        a.store(STR_X, Reg::X0, Mem::Pre(Reg::SP, -16));
        a.mov_sp(Reg::X1, Reg::SP);
        a.mov_imm(Reg::X2, 3);
        a.pair(STP_X, Reg::X1, Reg::X2, Mem::Pre(Reg::SP, -16));
        a.mov_sp(Reg::X3, Reg::SP);
        a.pair(STP_X, Reg::ZR, Reg::X3, Mem::Pre(Reg::SP, -16));
        a.mov_sp(Reg::X4, Reg::SP);
        a.pair(STP_X, Reg::X4, Reg::X3, Mem::Pre(Reg::SP, -16));
        a.mov_sp(Reg::X5, Reg::SP);
        a.store(STR_X, Reg::X5, Mem::Off(Reg::X27, 56));
        a.trap(TrapCode::Panic, Span::NONE);
    });
    assert_eq!(c.run(), (101, "hi\nhi\n".into(), "panic: explicit panic\n".into()));
}

#[test]
fn thread_block_scratch_stacks_and_entry_stack() {
    let mut c = Case::default();
    let exit = Sym::Func(FuncId(1));
    c.asm("main", |a| {
        let bad = a.label();
        a.load(LDR_X, Reg::X9, Mem::Off(Reg::X27, 0));
        a.alu(op::SUBS, X, Reg::ZR, Reg::X9, Reg::X27);
        a.b_if(Cond::Ne, bad);
        for word in [1, 6] {
            a.load(LDR_X, Reg::X10, Mem::Off(Reg::X27, word * 8));
            a.store(STR_W, Reg::X9, Mem::base(Reg::X10));
        }
        a.load(LDR_X, Reg::X10, Mem::Off(Reg::X27, 16));
        a.store(STRB, Reg::X9, Mem::Off(Reg::X10, -1));
        a.load(LDR_X, Reg::X10, Mem::Off(Reg::X27, 40));
        a.mov_sp(Reg::X11, Reg::SP);
        a.alu(op::SUBS, X, Reg::ZR, Reg::X11, Reg::X10);
        a.b_if(Cond::Ls, bad);
        a.load(LDR_X, Reg::X12, Mem::Off(Reg::X27, 80));
        a.alu(op::SUBS, X, Reg::ZR, Reg::X0, Reg::X12);
        a.b_if(Cond::Ne, bad);
        a.load(LDR_X, Reg::X13, Mem::base(Reg::X0));
        a.load(LDR_X, Reg::X14, Mem::Off(Reg::X0, 8));
        a.load(LDRB, Reg::X14, Mem::base(Reg::X14));
        a.load(LDR_X, Reg::X15, Mem::Off(Reg::X0, 16));
        a.alu(op::ADD, X, Reg::X0, Reg::X13, Reg::X14);
        a.alu(op::ADD, X, Reg::X0, Reg::X0, Reg::X15);
        a.bl_sym(exit);
        a.bind(bad);
        a.mov_imm(Reg::X0, 9);
        a.bl_sym(exit);
    });
    c.exit();
    assert_eq!(c.run().0, 1 + b'/' as i32);
    let mut c = Case::default();
    c.asm("main", |a| {
        a.load(LDR_X, Reg::X10, Mem::Off(Reg::X27, 16));
        a.store(STRB, Reg::X9, Mem::base(Reg::X10));
    });
    assert_eq!(c.run(), (101, "".into(), "panic: out of memory: a text is longer than the room for texts\n".into()));
}

#[test]
fn starts_threads() {
    let mut c = Case::default();
    let [child, exit, create, join] = [1, 2, 3, 4].map(|f| Sym::Func(FuncId(f)));
    c.asm("main", |a| {
        a.alu_imm12(op::SUB, X, Reg::SP, Reg::SP, 256);
        a.mov_sp(Reg::X19, Reg::SP);
        a.store(STR_X, Reg::X19, Mem::base(Reg::X19));
        a.alu_imm12(op::ADD, X, Reg::X20, Reg::X19, 128);
        a.address(Reg::X21, child, 0);
        a.pair(STP_X, Reg::X19, Reg::X21, Mem::base(Reg::X20));
        a.store(STR_X, Reg::X20, Mem::Off(Reg::X20, 16));
        a.alu_imm12(op::ADD, X, Reg::X0, Reg::X20, 32);
        a.mov_imm(Reg::X1, 0);
        a.load(LDR_X, Reg::X2, Mem::Off(Reg::X27, 104));
        a.mov(X, Reg::X3, Reg::X20);
        a.bl_sym(create);
        a.load(LDR_X, Reg::X0, Mem::Off(Reg::X20, 32));
        a.mov_imm(Reg::X1, 0);
        a.bl_sym(join);
        a.load(LDR_X, Reg::X0, Mem::Off(Reg::X20, 40));
        a.bl_sym(exit);
    });
    c.asm("child", |a| {
        a.alu(op::SUB, X, Reg::X9, Reg::X0, Reg::X27);
        a.alu(op::ADD, X, Reg::X9, Reg::X9, Reg::X28);
        a.store(STR_X, Reg::X9, Mem::Off(Reg::X0, 40));
        a.ret();
    });
    c.exit();
    c.declare("extern.pthread_create");
    c.declare("extern.pthread_join");
    assert_eq!(c.run().0, 128);
}

#[test]
fn pointers_in_globals_are_moved_with_the_program() {
    for (writable, few_pages) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut c = Case::default();
        let exit = Sym::Func(FuncId(2));
        let count = 9000u32;
        c.asm("main", |a| {
            a.address(Reg::X0, Sym::Global(GlobalId(0)), 0);
            a.mov_imm(Reg::X1, count as u64);
            a.mov_imm(Reg::X2, 0);
            let again = a.label();
            a.bind(again);
            a.load(LDR_X, Reg::X3, Mem::Post(Reg::X0, 24));
            a.load(LDRB, Reg::X3, Mem::base(Reg::X3));
            a.alu(op::ADD, X, Reg::X2, Reg::X2, Reg::X3);
            a.alu_imm12(op::SUB, X, Reg::X1, Reg::X1, 1);
            a.cbnz(X, Reg::X1, again);
            a.mov_imm(Reg::X3, count as u64 / 4 * 6);
            a.alu(op::SUB, X, Reg::X0, Reg::X2, Reg::X3);
            a.address(Reg::X4, Sym::Global(GlobalId(2)), 0);
            a.load(LDR_X, Reg::X4, Mem::Off(Reg::X4, 8));
            a.br(Reg::X4);
        });
        c.asm("last", |a| {
            a.alu_imm12(op::ADD, X, Reg::X0, Reg::X0, 7);
            a.b_sym(exit);
        });
        c.exit();
        let letters = Sym::Global(GlobalId(1));
        c.module.globals.push(Global { name: "table".into(), data: vec![0; count as usize * 24], relocs: (0..count).rev().map(|i| (i * 24, letters, i as i64 % 4)).collect(), writable, align_log2: 3, ..Default::default() });
        c.module.globals.push(Global { name: "letters".into(), data: vec![0, 1, 2, 3], ..Default::default() });
        c.module.globals.push(Global { name: "functions".into(), data: vec![0; 16], relocs: vec![(8, Sym::Func(FuncId(1)), 0)], ..Default::default() });
        assert_eq!(c.run_with(Options { few_pages, ..Options::default() }), (7, "".into(), "".into()));
    }
}

#[test]
fn drops_unreachable_and_rejects_missing() {
    let mut c = exits_with(0);
    let small = c.link(Options::default()).unwrap().len();
    let dead = c.asm("dead", |a| (0..20_000).for_each(|_| a.nop()));
    assert_eq!(c.link(Options::default()).unwrap().len(), small);
    c.module.decls[dead].attrs.export = true;
    assert!(c.link(Options::default()).unwrap().len() > small + 50_000);
    c.module.decls[dead].attrs.export = false;
    let user = c.asm("user", |a| a.bl_sym(Sym::Func(dead)));
    c.module.entry = Some(user);
    c.code[dead.0 as usize] = None;
    assert_eq!(c.link(Options::default()), Err(LinkError::MissingCode { function: "dead".into(), used_by: "user".into() }));
}

fn large_program(count: usize) -> Case {
    let mut c = Case::default();
    c.sources.add("big.dream", "big", "line\n".repeat(count));
    for i in 0..count as u32 {
        let span = Span::new(1 + i * 5, 2 + i * 5);
        let f = c.asm(&format!("module.f{i}"), |a| {
            enter(a);
            a.line(span);
            (0..i % 90).for_each(|_| a.nop());
            if (i as usize) < count - 1 {
                a.bl_sym(Sym::Func(FuncId(i + 1)));
            }
            a.trap(TrapCode::Bounds, span);
        });
        c.at(f).unwind = abi::UNWIND_FRAME;
    }
    c
}

#[test]
fn large_programs_link_identically_on_every_run() {
    let c = large_program(3000);
    let options = Options { debug_info: true, ..Options::default() };
    let image = c.link(options).unwrap();
    for _ in 0..5 {
        assert!(c.link(options).unwrap() == image);
    }
    assert_eq!(c.run_with(options), (101, "".into(), "panic: index out of bounds at big.dream:3000:1\n".into()));
    let path = written(&image, "names");
    let names = Command::new("/usr/bin/nm").arg(&path).output().unwrap();
    let names = String::from_utf8(names.stdout).unwrap();
    let address = names.lines().find_map(|l| l.strip_suffix(" t module.f2000")).unwrap();
    let place = Command::new("/usr/bin/atos").arg("-o").arg(&path).arg(address).output().unwrap();
    std::fs::remove_file(&path).unwrap();
    assert_eq!(String::from_utf8(place.stdout).unwrap().split(" (").next(), Some("module.f2000"));
}

#[test]
fn code_without_a_frame_is_told_to_unwinders() {
    let mut c = exits_with(0);
    let user = c.asm("user", |a| {
        a.nop();
        a.nop();
        enter(a);
        a.b_sym(Sym::Func(FuncId(0)));
        a.nop();
    });
    let size = c.at(user).bytes.len() as u32;
    c.at(user).unwind = abi::UNWIND_FRAME;
    c.at(user).unframed = vec![(0, 8), (size - 4, size)];
    c.module.entry = Some(user);
    let path = written(&c.link(Options::default()).unwrap(), "bare");
    let told = |args: &[&str]| String::from_utf8(Command::new("/usr/bin/xcrun").args(args).arg(&path).output().unwrap().stdout).unwrap();
    let (names, table) = (told(&["nm"]), told(&["objdump", "--macho", "--unwind-info"]));
    std::fs::remove_file(&path).unwrap();
    let start = u64::from_str_radix(names.lines().find_map(|l| l.strip_suffix(" t user")).unwrap(), 16).unwrap() & 0xffff_ffff;
    let at = |offset: u32, encoding: u32| format!("function offset=0x{:08x}, encoding=0x{encoding:08x}", start as u32 + offset);
    for wanted in [at(0, abi::UNWIND_FRAMELESS), at(8, abi::UNWIND_FRAME), at(size - 4, abi::UNWIND_FRAMELESS)] {
        assert!(table.contains(&wanted), "{wanted} is not in\n{table}");
    }
}

#[test]
fn large_address_spaces_end_with_an_error() {
    let mut c = exits_with(3);
    let user = c.asm("user", |a| {
        a.address(Reg::X1, Sym::Global(GlobalId(0)), (1 << 30) - 4);
        a.store(STR_W, Reg::X1, Mem::base(Reg::X1));
        a.b_sym(Sym::Func(FuncId(0)));
    });
    c.module.entry = Some(user);
    c.module.globals.push(Global { name: "g".into(), zeroed: 1 << 30, writable: true, ..Default::default() });
    assert_eq!(c.run().0, 3);
    c.module.globals.push(Global { name: "h".into(), zeroed: 1 << 30, writable: true, ..Default::default() });
    let both = c.asm("both", |a| {
        a.address(Reg::X1, Sym::Global(GlobalId(1)), 0);
        a.b_sym(Sym::Func(user));
    });
    c.module.entry = Some(both);
    assert_eq!(c.link(Options::default()), Err(LinkError::TooLarge));
}

#[test]
fn a_program_replaces_one_that_runs() {
    let path = written(&exits_with(1).link(Options::default()).unwrap(), "replaced");
    for status in 2..20 {
        assert_eq!(Command::new(&path).status().unwrap().code(), Some(status - 1));
        write_executable(&path, &exits_with(status as u64).link(Options::default()).unwrap()).unwrap();
    }
    std::fs::remove_file(path).unwrap();
}

#[test]
fn a_program_written_again_unchanged_starts_beside_the_one_that_runs() {
    let mut c = Case::default();
    let (read, exit) = (Sym::Func(FuncId(1)), Sym::Func(FuncId(2)));
    c.asm("main", |a| {
        a.bl_sym(read);
        a.mov_imm(Reg::X0, 7);
        a.bl_sym(exit);
    });
    assert_eq!(Sym::Func(c.declare("extern.getchar")), read);
    assert_eq!(c.exit(), exit);
    let image = c.link(Options::default()).unwrap();
    let path = written(&image, "again");
    let mut first = Command::new(&path).stdin(Stdio::piped()).spawn().unwrap();
    write_executable(&path, &image).unwrap();
    let second = Command::new(&path).stdin(Stdio::null()).status().unwrap();
    drop(first.stdin.take());
    assert_eq!((first.wait().unwrap().code(), second.code()), (Some(7), Some(7)));
    std::fs::remove_file(path).unwrap();
}

#[test]
fn c_functions_need_stack() {
    let mut c = exits_with(0);
    let main = FuncId(0);
    c.at(main).callees = vec![FuncId(1)];
    assert!(stack_needs(&c.program(Target::A64_MACOS))[0].unwrap() > 16 << 10);
}

#[test]
fn a_place_that_nobody_keeps_is_not_taken_from_a_global() {
    let mut c = Case::default();
    c.asm("main", |a| {
        a.set_target(Target::A64_MACOS.with(Form::Hosted));
        a.set_thread_ptr(Reg::X28, Reg::X4);
        a.ret();
    });
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| c.link(Options::default()))).is_err());
}
