use super::*;
use dream_base::IndexVec;
use dream_cpu::{Feature, Leaf};
use dream_ir::{Global, GlobalId};

const EXIT: [u8; 7] = [0xb8, 231, 0, 0, 0, 0x0f, 0x05];
const UD2: [u8; 2] = [0x0f, 0x0b];

fn mov_edi(v: u32) -> Vec<u8> {
    [&[0xbf][..], &v.to_le_bytes()].concat()
}

#[test]
fn exits_with_status() {
    let mut c = Case::default();
    c.function("main", &[&mov_edi(42), &EXIT]);
    assert_eq!(c.run(), (42, "".into(), "".into()));
    assert_eq!(c.run_with(Options { symbols: false, debug_info: false, ..Options::default() }).0, 42);
    assert_eq!(c.run_with(Options { symbols: true, debug_info: true, ..Options::default() }).0, 42);
    assert!(c.link(Options { symbols: false, debug_info: false, ..Options::default() }).unwrap().len() < 3300);
}

#[test]
fn what_is_only_zero_has_bytes_in_the_file_for_rosetta() {
    let mut c = Case::default();
    c.function("main", &[&mov_edi(42), &EXIT]);
    let image = c.link(Options::default()).unwrap();
    let number = |at: usize| u64::from_le_bytes(image[at..at + 8].try_into().unwrap());
    let writable: Vec<usize> = (0..image[56] as usize).map(|i| 64 + i * 56).filter(|at| image[*at] == 1 && image[at + 4] == 6).collect();
    assert_eq!(writable.len(), 1);
    let (offset, address, in_file, in_memory) = (number(writable[0] + 8), number(writable[0] + 16), number(writable[0] + 32), number(writable[0] + 40));
    assert_eq!((in_file, offset % 4096), (16, address % 4096));
    assert!(in_memory >= in_file && image[offset as usize..][..16] == [0; 16]);
}

#[test]
fn a_cpu_without_what_the_program_needs_is_named_at_the_start() {
    let mut c = Case::default();
    c.function("main", &[&mov_edi(42), &EXIT]);
    let have = Features::of_this_machine();
    let every = Feature::ALL.iter().copied().filter(|f| !matches!(f.place().0, Leaf::Extended1 | Leaf::Arm | Leaf::Riscv | Leaf::Wasm));
    let with = |f: Feature| Options { compiled_for: "a test", needs: Features::V3.union(Features::of(&[f])), ..Options::default() };
    let mut missing = vec![];
    for f in every {
        let result = c.run_with(with(f));
        if have.has(f) {
            assert_eq!(result, (42, "".into(), "".into()), "{}", f.name());
        } else {
            missing.push(f);
            assert_eq!((result.0, &*result.1), (132, ""));
            let start = format!("fatal: this program was compiled for a test and needs {}", f.name());
            assert!(result.2.starts_with(&start) && result.2.ends_with(", which this CPU does not have\n"), "{}", result.2);
        }
    }
    if let [first, second, ..] = missing[..] {
        let text = c.run_with(Options { needs: Features::of(&[first, second]), ..with(first) }).2;
        assert!(text.contains(&format!("needs {}, {}", first.name(), second.name())), "{text}");
    }
}

#[test]
fn a_cpu_that_lacks_what_every_program_needs_is_noticed() {
    let mut c = Case::default();
    c.function("main", &[&mov_edi(42), &EXIT]);
    let add_vectors = ([0xc5, 0xfd, 0xfe, 0xc0], [0x0f, 0x0b, 0x90, 0x90]);
    let count_zeros = ([0xf3, 0x0f, 0xbd, 0xc0], [0x90, 0x0f, 0xbd, 0xc0]);
    for (all_have, old) in [add_vectors, count_zeros] {
        for needs in [Features::V3, Features::V3.union(Features::of(&[Feature::Aes]))] {
            let result = c.run_changed(Options { needs, ..Options::default() }, |image| {
                let places: Vec<usize> = image.windows(4).enumerate().filter(|w| *w.1 == all_have).map(|w| w.0).collect();
                assert_eq!(places.len(), 1);
                image[places[0]..][..4].copy_from_slice(&old);
            });
            assert_eq!(result, (132, "".into(), "fatal: illegal instruction (this program needs a CPU with AVX2, BMI2 and FMA)\n".into()));
        }
    }
}

#[test]
fn a_program_that_makes_no_texts_has_no_room_for_them() {
    let first_room = [0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0, 0x31, 0xff, 0x48, 0x83, 0x78, 0x08, 0x00, 0x40, 0x0f, 0x95, 0xc7];
    for (makes_no_texts, has_room) in [(true, 0), (false, 1)] {
        let mut c = Case::default();
        let main = c.function("main", &[&first_room, &EXIT]);
        c.at(main).makes_no_texts = makes_no_texts;
        assert_eq!(c.run(), (has_room, "".into(), "".into()));
    }
}

fn hello(kind: RelocKind) -> Case {
    let mut c = Case::default();
    let lea: &[u8] = if kind == RelocKind::Pc32 { &[0x48, 0x8d, 0x35, 0, 0, 0, 0] } else { &[0xbe, 0, 0, 0, 0, 0x66, 0x90] };
    let f = c.function("main", &[lea, &mov_edi(1), &[0xba, 6, 0, 0, 0, 0xb8, 1, 0, 0, 0, 0x0f, 0x05, 0x31, 0xff], &EXIT]);
    let g = c.module.globals.push(Global { name: "msg".into(), data: b"hello\n".into(), ..Default::default() });
    let (at, addend) = if kind == RelocKind::Pc32 { (3, -4) } else { (1, 0) };
    c.reloc(f, at, kind, RelocTarget::Sym(Sym::Global(g)), addend);
    c
}

#[test]
fn addresses_globals() {
    assert_eq!(hello(RelocKind::Pc32).run(), (0, "hello\n".into(), "".into()));
    assert_eq!(hello(RelocKind::Abs32).run(), (0, "hello\n".into(), "".into()));
}

#[test]
fn reports_traps_with_positions() {
    let mut c = Case::default();
    let first: std::sync::Arc<str> = "abc\n  def\n\n".into();
    c.sources.add("src/one.dream", "one", first);
    let long = "x\n".repeat(1000) + "    boom";
    let base = c.sources.files[0].text.len() as u32 + 2;
    c.sources.add("two.dream", "two", long);
    let positions = [(1, "src/one.dream:1:1"), (7, "src/one.dream:2:3"), (base + 2004, "two.dream:1001:5"), (6, "src/one.dream:2:2"), (0, ""), (base + 300, "two.dream:151:1")];
    let reasons = ["index out of bounds", "integer overflow", "division by zero", "assertion failed", "entered unreachable code", "explicit panic"];
    let codes = [TrapCode::Bounds, TrapCode::Overflow, TrapCode::DivZero, TrapCode::Assert, TrapCode::Unreachable, TrapCode::Panic];
    for wanted in 0..positions.len() {
        for in_second_function in [false, true] {
            let mut c = Case { sources: c.sources.clone(), ..Default::default() };
            let mut code = vec![0xeb, 0];
            let mut traps = vec![];
            for (i, (pos, _)) in positions.iter().enumerate() {
                code.resize(code.len() + i * 90, 0x90);
                if i == wanted {
                    code.splice(0..2, [0xe9, 0, 0, 0, 0]);
                    let distance = code.len() as i32 - 5;
                    code[1..5].copy_from_slice(&distance.to_le_bytes());
                    traps.iter_mut().for_each(|t: &mut (u32, TrapCode, Span)| t.0 += 3);
                }
                traps.push((code.len() as u32, codes[i], if *pos == 0 { Span::NONE } else { Span::new(*pos, *pos + 1) }));
                code.extend(UD2);
            }
            let caller = in_second_function.then(|| c.function("start", &[&[0xe8, 0, 0, 0, 0]]));
            let f = c.function("main", &[&code]);
            c.at(f).traps = traps;
            if let Some(caller) = caller {
                c.reloc(caller, 1, RelocKind::Pc32, RelocTarget::Sym(Sym::Func(f)), -4);
                c.at(caller).traps = vec![(4, TrapCode::Shift, Span::new(3, 4))];
            }
            let at = if positions[wanted].0 == 0 { String::new() } else { format!(" at {}", positions[wanted].1) };
            assert_eq!(c.run(), (101, "".into(), format!("panic: {}{at}\n", reasons[wanted])));
        }
    }
}

#[test]
fn hardware_division_trap() {
    let mut c = Case::default();
    let f = c.function("main", &[&[0x31, 0xc9, 0x31, 0xd2, 0xf7, 0xf1], &EXIT]);
    c.at(f).traps = vec![(4, TrapCode::DivZero, Span::NONE)];
    assert_eq!(c.run(), (101, "".into(), "panic: division by zero\n".into()));
}

#[test]
fn stack_overflow_is_reported() {
    let mut c = Case::default();
    let f = c.function("main", &[&[0x50, 0xe8, 0, 0, 0, 0]]);
    c.reloc(f, 2, RelocKind::Pc32, RelocTarget::Sym(Sym::Func(f)), -4);
    assert_eq!(c.run(), (101, "".into(), "panic: stack overflow\n".into()));
}

#[test]
fn stray_faults_are_reported() {
    let mut c = Case::default();
    c.function("main", &[&[0x31, 0xc0, 0x8b, 0x80, 0x34, 0x12, 0, 0]]);
    let (status, _, err) = c.run();
    assert_eq!(status, 128 + 11);
    assert!(err.starts_with("fatal: signal 11 at pc 0x0000000000401") && err.ends_with("address 0x0000000000001234\n"), "{err}");
    let mut c = Case::default();
    c.function("main", &[&UD2]);
    assert_eq!(c.run().0, 128 + 4);
}

#[test]
fn panics_write_pending_output_first() {
    let mut c = Case::default();
    let text = [0x48, 0xc7, 0xc0, 0x68, 0x69, 0x0a, 0x00, 0x50, 0x48, 0x89, 0xe0];
    let outer = [0x6a, 0x03, 0x50, 0x48, 0x89, 0xe0, 0x50, 0x6a, 0x00];
    let inner = [0x48, 0x89, 0xe1, 0x50, 0x51, 0x64, 0x48, 0x89, 0x24, 0x25, 0x38, 0, 0, 0];
    let f = c.function("main", &[&text, &outer, &inner, &UD2]);
    c.at(f).traps = vec![(34, TrapCode::Panic, Span::NONE)];
    assert_eq!(c.run(), (101, "hi\nhi\n".into(), "panic: explicit panic\n".into()));
}

#[test]
fn second_scratch_stack_and_entry_stack() {
    let mut c = Case::default();
    let load_block = [0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0];
    let touch_second = [0x48, 0x8b, 0x48, 0x18, 0xc6, 0x01, 0x07];
    let argument_count = [0x48, 0x8b, 0x40, 0x50, 0x48, 0x8b, 0x38, 0xff, 0xcf];
    c.function("main", &[&load_block, &touch_second, &argument_count, &EXIT]);
    assert_eq!(c.run().0, 0);
}

#[test]
fn thread_block_and_scratch_stack() {
    let mut c = Case::default();
    let load_block = [0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0];
    let same_pointer = [0x48, 0x3b, 0x00, 0x75, 0x1b];
    let touch_both_ends = [0x48, 0x8b, 0x48, 0x08, 0x48, 0x8b, 0x50, 0x10, 0xc6, 0x01, 0x07, 0xc6, 0x42, 0xff, 0x09];
    let below_stack = [0x48, 0x3b, 0x60, 0x28, 0x76, 0x06];
    c.function("main", &[&load_block, &same_pointer, &touch_both_ends, &below_stack, &[0x31, 0xff, 0xeb, 0x02], &[0xb7, 0x01], &EXIT, &UD2]);
    assert_eq!(c.run().0, 0);
    for touch_guard in [&[0x48, 0x8b, 0x50, 0x10, 0xc6, 0x02, 0x07][..], &[0x48, 0x8b, 0x50, 0x20, 0xc6, 0x42, 0xff, 0x07]] {
        let mut c = Case::default();
        c.function("main", &[&load_block, touch_guard]);
        assert_eq!(c.run(), (101, "".into(), "panic: out of memory: a text is longer than the room for texts\n".into()));
    }
}

#[test]
fn the_thread_block_names_the_features_of_the_cpu() {
    let mut c = Case::default();
    let ask = [0x64, 0x48, 0x8b, 0x04, 0x25, 0xd0, 0x06, 0, 0, 0xff, 0xd0];
    let told = |f: Features| f.start_word().to_le_bytes();
    let (every, have) = (told(Features::TOLD_AT_THE_START), told(Features::of_this_machine()));
    let compare = [0x48, 0x21, 0xc8, 0x48, 0x39, 0xd0, 0x40, 0x0f, 0x95, 0xc7, 0x40, 0x0f, 0xb6, 0xff];
    c.function("main", &[&ask, &[0x48, 0xb9], &every, &[0x48, 0xba], &have, &compare, &EXIT]);
    assert_eq!(c.run().0, 0);
}

#[test]
fn starts_threads() {
    let mut c = Case::default();
    let setup = [0x48, 0x81, 0xec, 0x00, 0x20, 0x00, 0x00, 0x48, 0x8d, 0x9c, 0x24, 0x00, 0x10, 0x00, 0x00, 0xb8];
    let fill_request = [0x48, 0x89, 0x43, 0xc0, 0x48, 0x89, 0x5b, 0xc8, 0xc7, 0x03, 0x01, 0x00, 0x00, 0x00, 0xc7, 0x43, 0x08, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x43, 0xc0, 0x48, 0x89, 0x43, 0x10, 0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x43, 0x18, 0x48, 0x89, 0x5b, 0x20, 0x48, 0x8d, 0x7b, 0x10];
    let start = [0x64, 0xff, 0x14, 0x25, 0x68, 0x00, 0x00, 0x00];
    let wait_for_exit = [0xf3, 0x90, 0x83, 0x3b, 0x00, 0x75, 0xf9];
    let exit_with_result = [0x8b, 0x7b, 0x08];
    let store_result = [0xc7, 0x47, 0x08, 0x25, 0x00, 0x00, 0x00];
    let exit_thread = [0x31, 0xff, 0xb8, 0x3c, 0x00, 0x00, 0x00, 0x0f, 0x05];
    let main = c.function("main", &[&setup, &[0; 4], &fill_request, &start, &wait_for_exit, &exit_with_result, &EXIT]);
    let child = c.function("child", &[&store_result, &exit_thread]);
    c.reloc(main, 16, RelocKind::Abs32, RelocTarget::Sym(Sym::Func(child)), 0);
    assert_eq!(c.run().0, 37);
}

#[test]
fn jump_tables_and_writable_globals() {
    for (kind, width) in [(RelocKind::Abs32, 4), (RelocKind::Abs64, 8)] {
        let mut c = Case::default();
        let scale = if width == 4 { 0x85 } else { 0xc5 };
        let load: Vec<u8> = if width == 4 { vec![0x90, 0x8b, 0x04, scale] } else { vec![0x48, 0x8b, 0x04, scale] };
        let store_counter = [0xc7, 0x04, 0x25, 0, 0, 0, 0, 5, 0, 0, 0, 0x8b, 0x3c, 0x25, 0, 0, 0, 0];
        let f = c.function("main", &[&[0xb8, 1, 0, 0, 0], &load, &[0, 0, 0, 0, 0xff, 0xe0], &UD2, &store_counter, &EXIT]);
        let counter = c.module.globals.push(Global { name: "counter".into(), zeroed: 1 << 20, writable: true, align_log2: 3, ..Default::default() });
        c.reloc(f, 9, RelocKind::Abs32, RelocTarget::Rodata(0), 0);
        c.reloc(f, 17 + 3, RelocKind::Abs32, RelocTarget::Sym(Sym::Global(counter)), 0);
        c.reloc(f, 17 + 14, RelocKind::Abs32, RelocTarget::Sym(Sym::Global(counter)), 0);
        let code = c.at(f);
        code.rodata = vec![0; width * 2];
        code.rodata_align = width as u32;
        code.rodata_relocs = [15, 17].iter().enumerate().map(|(i, t)| Reloc { offset: (i * width) as u32, kind, target: RelocTarget::Code(*t), addend: 0 }).collect();
        assert_eq!(c.run(), (5, "".into(), "".into()));
    }
}

#[test]
fn drops_unreachable_and_rejects_missing() {
    let mut c = Case::default();
    let main = c.function("main", &[&mov_edi(0), &EXIT, &[0xe8, 0, 0, 0, 0]]);
    let small = c.link(Options::default()).unwrap().len();
    let dead = c.function("dead", &[&[0x90; 5000]]);
    assert_eq!(c.link(Options::default()).unwrap().len(), small);
    c.module.decls[dead].attrs.export = true;
    assert!(c.link(Options::default()).unwrap().len() > small + 5000);
    c.code[dead.0 as usize] = None;
    c.reloc(main, 13, RelocKind::Pc32, RelocTarget::Sym(Sym::Func(dead)), -4);
    assert_eq!(c.link(Options::default()), Err(LinkError::MissingCode { function: "dead".into(), used_by: "main".into() }));
    c.module.entry = None;
    assert_eq!(c.link(Options::default()), Err(LinkError::NoEntry));
}

#[test]
fn computes_stack_needs() {
    let mut c = Case::default();
    let graph: [(u32, &[u32], bool); 9] = [(8, &[1, 2], false), (24, &[3], false), (104, &[], false), (40, &[], false), (8, &[5], false), (8, &[4], false), (8, &[6], false), (8, &[], true), (16, &[7, 2], false)];
    for (i, (frame, callees, indirect)) in graph.iter().enumerate() {
        let f = c.function(&format!("f{i}"), &[&mov_edi(0), &EXIT]);
        let code = c.at(f);
        code.frame_size = *frame;
        code.callees = callees.iter().map(|c| FuncId(*c)).collect();
        code.has_indirect_calls = *indirect;
    }
    assert_eq!(stack_needs(&c.program(Target::host())), [Some(112), Some(64), Some(104), Some(40), None, None, None, None, None]);
    c.at(FuncId(1)).asks_system = true;
    assert_eq!(stack_needs(&c.program(Target::host()))[..4], [Some(1056), Some(1048), Some(104), Some(40)]);
    c.at(FuncId(1)).asks_system = false;

    let load_need = [0x8b, 0x3c, 0x25, 0, 0, 0, 0];
    c.at(FuncId(0)).bytes = [&load_need[..], &EXIT].concat();
    let need = c.module.globals.push(Global { name: format!("{STACK_NEED_PREFIX}f0"), data: vec![0; 8], writable: true, align_log2: 3, ..Default::default() });
    c.reloc(FuncId(0), 3, RelocKind::Abs32, RelocTarget::Sym(Sym::Global(need)), 0);
    assert_eq!(c.run().0, 112);
}

#[test]
fn what_gives_kept_values_back_needs_room_for_the_deepest_of_them() {
    let of = |names: &[(&str, u32, &[u32], bool)]| {
        let mut c = Case::default();
        for (name, frame, callees, indirect) in names {
            let f = c.function(name, &[&mov_edi(0), &EXIT]);
            let code = c.at(f);
            (code.frame_size, code.has_indirect_calls) = (*frame, *indirect);
            code.callees = callees.iter().map(|c| FuncId(*c)).collect();
        }
        stack_needs(&c.program(Target::host()))
    };
    let (gives, one, other) = ("std.until.give_back_kept", "std.until.keep_until_over<String>.callback0", "std.until.keep_until_over<Vec<String>>.callback0");
    assert_eq!(of(&[("f", 8, &[1], false), (gives, 16, &[], true), (one, 100, &[], false), (other, 40, &[4], false), ("g", 200, &[], false)]), [Some(264), Some(256), Some(100), Some(240), Some(200)]);
    assert_eq!(of(&[("f", 8, &[1], false), (gives, 16, &[], true), (one, 100, &[], false), (other, 40, &[3], false)]), [None, None, Some(100), None]);
    assert_eq!(of(&[("f", 8, &[1], false), (gives, 16, &[], true)]), [Some(24), Some(16)]);
    assert_eq!(of(&[("f", 8, &[1], false), ("mine.give_back_kept", 16, &[], true), (one, 100, &[], false)]), [None, None, Some(100)]);
}

#[test]
fn large_programs_link_identically_on_every_run() {
    let mut c = Case { module: Module { globals: IndexVec::default(), ..Default::default() }, ..Default::default() };
    c.sources.add("big.dream", "big", "line\n".repeat(4000));
    let count = 3000;
    for i in 0..count {
        let f = c.function(&format!("f{i}"), &[&[0xe8, 0, 0, 0, 0], &vec![0x90; i % 300], &UD2]);
        let end = c.at(f).bytes.len() as u32 - 2;
        c.at(f).traps = vec![(end, TrapCode::Bounds, Span::new(1 + i as u32 * 5, 2 + i as u32 * 5))];
        c.at(f).lines = vec![(0, Span::new(1 + i as u32 * 5, 2 + i as u32 * 5))];
        c.at(f).rodata = vec![i as u8; 16];
        c.at(f).rodata_align = 16;
    }
    for i in 0..count - 1 {
        c.reloc(FuncId(i as u32), 1, RelocKind::Pc32, RelocTarget::Sym(Sym::Func(FuncId(i as u32 + 1))), -4);
    }
    let last = FuncId(count as u32 - 1);
    c.at(last).bytes[0..5].fill(0x90);
    let g = c.module.globals.push(Global { name: "table".into(), data: vec![0; 24], relocs: vec![(8, Sym::Func(FuncId(7)), 0), (16, Sym::Global(GlobalId(0)), 4)], ..Default::default() });
    let after_trap = c.at(last).bytes.len() as u32;
    c.at(last).bytes.extend([0; 4]);
    c.reloc(last, after_trap, RelocKind::Abs32, RelocTarget::Sym(Sym::Global(g)), 0);
    let options = Options { symbols: true, debug_info: true, ..Options::default() };
    let image = c.link(options).unwrap();
    for _ in 0..5 {
        assert!(c.link(options).unwrap() == image);
    }
    assert_eq!(c.run(), (101, "".into(), format!("panic: index out of bounds at big.dream:{count}:1\n")));
}

#[test]
fn programs_use_all_of_the_address_space() {
    let program = |size: u64| {
        let mut c = Case::default();
        let f = c.function("main", &[&[0xc7, 0x04, 0x25, 0, 0, 0, 0, 5, 0, 0, 0, 0x8b, 0x3d, 0, 0, 0, 0], &EXIT]);
        let g = c.module.globals.push(Global { name: "g".into(), zeroed: size, writable: true, ..Default::default() });
        c.reloc(f, 3, RelocKind::Abs32, RelocTarget::Sym(Sym::Global(g)), size as i64 - 4);
        c.reloc(f, 13, RelocKind::Pc32, RelocTarget::Sym(Sym::Global(g)), size as i64 - 8);
        c
    };
    let (mut fits, mut too_large) = (1u64, 1 << 31);
    while too_large - fits > 1 {
        let middle = fits + (too_large - fits) / 2;
        match program(middle).link(Options::default()) {
            Ok(_) => fits = middle,
            Err(e) => {
                assert_eq!(e, LinkError::TooLarge);
                too_large = middle;
            }
        }
    }
    assert!(fits > (1 << 31) - (8 << 20));
    assert_eq!(program(fits).run(), (5, "".into(), "".into()));
}

#[test]
fn a_million_small_functions_fit() {
    let mut c = Case::default();
    let main = c.function("main", &[&[0xe8, 0, 0, 0, 0], &mov_edi(3), &EXIT]);
    let count = 1_000_000;
    let mut last = main;
    for i in 0..count {
        let f = c.function(&format!("f{i}"), &[&[0xe9, 0, 0, 0, 0]]);
        c.reloc(last, 1, RelocKind::Pc32, RelocTarget::Sym(Sym::Func(f)), -4);
        last = f;
    }
    c.at(last).bytes = vec![0xc3];
    assert_eq!(c.run(), (3, "".into(), "".into()));
}
