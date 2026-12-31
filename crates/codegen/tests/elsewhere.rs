use dream_codegen::{Ctx, compile};
use dream_cpu::Cpu;
use dream_interp::diff::{Campaign, Source};
use dream_interp::fuzz::{Config, generate};
use dream_ir::{Conv, Sig};
use dream_ir::parse::parse_module;
use dream_obj::{Arch, Target};
use std::panic::{AssertUnwindSafe, catch_unwind};

const PLACES: [(Target, &str); 6] = [(Target::X64_LINUX, "x86-64-v3"), (Target::X64_LINUX, "znver5"), (Target::A64_LINUX, "armv8-a"), (Target::A64_LINUX, "neoverse-v2"), (Target::RV64_LINUX, "rv64gc"), (Target::RV64_LINUX, "rva23")];

#[test]
fn random_programs_are_compiled_for_every_machine() {
    let first = std::env::var("FUZZ_FIRST").map_or(0, |s| s.parse::<u64>().unwrap());
    let mut wrong = vec![];
    let mut compiled = [0; PLACES.len()];
    for seed in first..first + 1800 {
        let (target, name) = PLACES[seed as usize % PLACES.len()];
        let cpu = Cpu::named(name).unwrap();
        let small = seed / 6 % 2 == 0;
        let anywhere = |c: Config| generate(seed, &Config { digests: false, newer: false, stacks: false, ..c });
        let mut m = match seed / 12 % 4 {
            0 => anywhere(Config::native(seed)),
            1 => Campaign::kernels(seed, 1).case(seed),
            2 => Campaign::of(Source::Lanes, seed, 1).case(seed),
            _ => anywhere(Config::tangled(seed)),
        }
        .module;
        let too_long = |s: &Sig| s.conv == Conv::Chain && !Conv::chains(&s.without_vectors().params);
        if target.arch == Arch::Rv64 && (m.decls.iter().any(|d| !d.sig.conv.is_own() || too_long(&d.sig)) || m.sigs.iter().any(too_long)) {
            continue;
        }
        compiled[seed as usize % PLACES.len()] += 1;
        if seed / 36 % 4 != 0 {
            dream_opt::optimize(&mut m, &dream_opt::Opts { cpu, small, ..dream_opt::Opts::default() });
        }
        for (id, f) in m.bodies.iter_enumerated().filter_map(|(id, f)| Some((id, f.as_ref()?))) {
            let cx = Ctx { cpu, check: true, target, small, withheld_registers: seed as u32 / 6 % 13, ..Ctx::default() };
            if catch_unwind(AssertUnwindSafe(|| compile(&m, id, f, &cx))).is_err() {
                wrong.push(format!("seed {seed} for {name}: @{}", m.decls[id].name));
            }
        }
    }
    assert!(compiled.iter().all(|n| *n > 60), "{compiled:?}");
    assert!(wrong.is_empty(), "{} functions are not compiled\n{}", wrong.len(), wrong.iter().take(20).cloned().collect::<Vec<_>>().join("\n"));
}

#[test]
fn a_function_starts_with_the_address_of_its_thread_on_every_machine() {
    let m = parse_module("func @main() -> i64 {\nb0:\n  v0 = threadptr\n  v1 = load.i64 v0 + 80 align 8\n  v2 = load.i64 v0 + 8 align 8\n  v3 = add v1, v2\n  store v3, v0 + 8 align 8\n  ret v3\n}\n").unwrap();
    let main = m.find("main").unwrap();
    for (target, name) in PLACES {
        let cx = Ctx { cpu: Cpu::named(name).unwrap(), check: true, target, ..Ctx::default() };
        assert!(!compile(&m, main, m.bodies[main].as_ref().unwrap(), &cx).bytes.is_empty(), "{name}");
    }
}

#[test]
fn a_block_that_only_calls_on_never_stands_in_the_usual_way() {
    let way = |calls_first: bool, on: &str| {
        let (calls, stays) = if calls_first { ("b1", "b2") } else { ("b2", "b1") };
        format!(
            "func @main(v0: i64, v1: i64) -> i64 {{\nb0:\n  v2 = iconst.i64 7\n  v3 = and v0, v2\n  v4 = iconst.i64 0\n  v5 = cmp.{on} v3, v4\n  br v5, b1, b2\n{calls}:\n  tailcall @other(v0, v1)\n{stays}:\n  v6 = add v0, v1\n  ret v6\n}}\nfunc @other(v0: i64, v1: i64) -> i64 noinline {{\nb0:\n  v2 = mul v0, v1\n  ret v2\n}}\n"
        )
    };
    for (target, name) in PLACES {
        for (calls_first, on, small) in (0..8).map(|k| (k & 1 != 0, if k & 2 != 0 { "eq" } else { "ne" }, k & 4 != 0)) {
            let m = parse_module(&way(calls_first, on)).unwrap_or_else(|e| panic!("{e:?}"));
            let main = m.find("main").unwrap();
            let c = compile(&m, main, m.bodies[main].as_ref().unwrap(), &Ctx { cpu: Cpu::named(name).unwrap(), check: true, target, small, ..Ctx::default() });
            let jump = c.relocs.last().expect("the call").offset as usize;
            let is_out_of_the_way = match target.arch {
                Arch::X64 => c.bytes[jump - 2] == 0x0f && c.bytes[jump - 1] & 0xf0 == 0x80 && c.bytes.last() == Some(&0xc3),
                Arch::A64 => jump + 4 == c.bytes.len(),
                _ => jump + 8 == c.bytes.len(),
            };
            assert!(is_out_of_the_way, "{name}, {calls_first} {on} {small}: {:02x?}", c.bytes);
        }
    }
}

#[test]
fn equal_ways_out_are_there_once_in_a_small_program() {
    let calls: String = (1..6).map(|k| format!("b{k}:\n  v{a} = call @other(v0, v1)\n  v{b} = iconst.i64 {k}\n  v{c} = cmp.eq v{a}, v{b}\n  br v{c}, b{0}, b{1}\nb{0}:\n  v{d} = iconst.i64 77\n  ret v{d}\n", k + 10, k + 1, a = k * 4, b = k * 4 + 1, c = k * 4 + 2, d = k * 4 + 3)).collect();
    let text = format!("func @main(v0: i64, v1: i64) -> i64 {{\nb0:\n  jump b1\n{calls}b6:\n  v99 = add v0, v1\n  ret v99\n}}\nfunc @other(v0: i64, v1: i64) -> i64 noinline {{\nb0:\n  v2 = mul v0, v1\n  ret v2\n}}\n");
    let m = parse_module(&text).unwrap_or_else(|e| panic!("{e:?}"));
    let main = m.find("main").unwrap();
    for (target, name) in PLACES {
        let c = compile(&m, main, m.bodies[main].as_ref().unwrap(), &Ctx { cpu: Cpu::named(name).unwrap(), check: true, target, small: true, ..Ctx::default() });
        let found = |bytes: &[u8]| c.bytes.windows(bytes.len()).filter(|w| *w == bytes).count();
        let constants = match target.arch {
            Arch::X64 => found(&[0xb8, 77, 0, 0, 0]) + found(&[0x6a, 77]),
            Arch::A64 => found(&(0xd280_0000u32 | 77 << 5).to_le_bytes()) + found(&(0x5280_0000u32 | 77 << 5).to_le_bytes()),
            _ => found(&(0x513u32 | 77 << 20).to_le_bytes()),
        };
        assert_eq!(constants, 1, "{name}: {:02x?}", c.bytes);
    }
}

#[test]
fn only_seldom_ways_out_are_offered_to_other_functions_in_a_small_program_too() {
    let text = "func @main(v0: i64, v1: i64) -> i64 {\nb0:\n  v2 = call @other(v0, v1)\n  v3 = cmp.eq v2, v0\n  br v3, b1, b2 unlikely\nb1:\n  v4 = call @other(v1, v0)\n  v5 = xor v4, v0\n  ret v5\nb2:\n  v6 = call @other(v2, v0)\n  v7 = add v6, v1\n  ret v7\n}\nfunc @again(v0: i64, v1: i64) -> i64 {\nb0:\n  v2 = call @other(v0, v1)\n  v3 = add v2, v1\n  ret v3\n}\nfunc @other(v0: i64, v1: i64) -> i64 noinline {\nb0:\n  v2 = mul v0, v1\n  ret v2\n}\n";
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e:?}"));
    let ends = |name: &str, target, cpu, small| {
        let id = m.find(name).unwrap();
        let c = compile(&m, id, m.bodies[id].as_ref().unwrap(), &Ctx { cpu: Cpu::named(cpu).unwrap(), check: true, target, small, ..Ctx::default() });
        c.endings.map_or(0, |e| e.ends.len())
    };
    for (target, cpu) in PLACES.into_iter().filter(|p| p.0.arch != Arch::Rv64) {
        for small in [false, true] {
            let is_joined_within = small && target.arch == Arch::A64;
            let offered = ["main", "again", "other"].map(|name| ends(name, target, cpu, small));
            assert_eq!(offered, [1 - is_joined_within as usize, 0, 0], "{cpu}, small {small}");
        }
    }
}

#[test]
fn a_change_of_stack_saves_registers_once_for_a_function() {
    let changes = |n: usize| {
        let all: String = (0..n).map(|k| format!("  v{} = load.ptr v1 + 0 align 8\n  v{} = switchstack v0, v{}, v{}\n", k * 2 + 3, k * 2 + 4, k * 2 + 3, k * 2 + 2)).collect();
        format!("func @main(v0: ptr, v1: ptr, v2: i64) -> i64 {{\nb0:\n{all}  ret v{}\n}}\n", n * 2 + 2)
    };
    for (target, name) in PLACES {
        let bytes = |n: usize| {
            let m = parse_module(&changes(n)).unwrap_or_else(|e| panic!("{e:?}"));
            let main = m.find("main").unwrap();
            compile(&m, main, m.bodies[main].as_ref().unwrap(), &Ctx { cpu: Cpu::named(name).unwrap(), check: true, target, ..Ctx::default() }).bytes.len()
        };
        let more = bytes(9) - bytes(8);
        assert!(more <= if target.arch == Arch::X64 { 40 } else { 56 }, "{name}: {more} bytes for one more");
    }
}
