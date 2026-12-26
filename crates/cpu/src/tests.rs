use crate::pipeline::{Body, cycles_per_iteration};
use crate::*;

#[test]
fn every_table_is_complete() {
    for (name, base) in [Arch::X64, Arch::A64, Arch::Rv64].into_iter().flat_map(|a| Cpu::names(a).map(move |n| (n, Cpu::all(a).next().unwrap()))) {
        let cpu = Cpu::named(name).unwrap();
        assert_eq!(cpu.name, name);
        assert!(name == X86_64_V2 || base.features.minus(cpu.features).is_empty(), "{name} runs what the baseline runs");
        for &k in Kind::ALL {
            for w in [Width::B16, Width::B32] {
                let Some(c) = cpu.costs[k as usize][w as usize] else { continue };
                assert!(c.slots > 0 && c.latency < 130, "{name} {k:?}");
            }
        }
        let positive = [cpu.dispatch, cpu.retire, cpu.window, cpu.scheduler[0], cpu.op_cache, cpu.fetch, cpu.decode, cpu.mispredict, cpu.load_gpr, cpu.rmw_slots, cpu.loop_ops, cpu.l1_kib, cpu.l2_kib];
        assert!(positive.iter().all(|n| *n > 0), "{name}");
        assert!(cpu.align_loop.is_power_of_two());
        assert!(!cpu.has_vectors() || cpu.load_vector.iter().all(|n| *n > 0) && cpu.vector_bytes() >= cpu.vector_width().bytes(), "{name}");
    }
}

#[test]
fn instructions_have_costs_exactly_where_the_cpu_has_them() {
    use Feature::*;
    for name in Cpu::names(Arch::X64).filter(|n| *n != X86_64_V2) {
        let cpu = Cpu::named(name).unwrap();
        for (k, f) in [(Kind::VMul64, Avx512dq), (Kind::VRotate, Avx512vl), (Kind::VTernary, Avx512vl), (Kind::VShiftVar16, Avx512bw), (Kind::VPopcnt, Vpopcntdq), (Kind::VPopcntB, Bitalg), (Kind::VPermB, Vbmi)] {
            assert_eq!(cpu.supports(k, Width::B32), cpu.features.has(f), "{name} {k:?}");
        }
        assert_eq!(cpu.supports(Kind::VAdd, Width::B64), cpu.features.has(Avx512f), "{name}");
        let wide = matches!(name, "znver4" | "znver5" | "icelake" | "sapphirerapids");
        assert_eq!(cpu.vector_bytes(), if wide { 64 } else { 32 }, "{name}");
        assert!(!wide || [Avx512f, Avx512bw, Avx512dq, Avx512vl].iter().all(|f| cpu.features.has(*f)), "{name}");
    }
}

#[test]
fn models_are_recognized() {
    let amd = |family: u32, model: u32| detect::named(b"AuthenticAMD", 15 << 8 | (family - 15) << 20 | (model & 15) << 4 | model >> 4 << 16);
    let intel = |model: u32, stepping: u32| detect::named(b"GenuineIntel", 6 << 8 | (model & 15) << 4 | model >> 4 << 16 | stepping);
    assert_eq!([amd(0x19, 0x21), amd(0x19, 0x61), amd(0x19, 0xa0), amd(0x1a, 0x44), amd(0x17, 0x71)], ["znver3", "znver4", "znver4", "znver5", "x86-64-v3"]);
    assert_eq!([intel(0x5e, 3), intel(0x55, 4), intel(0x55, 7), intel(0x97, 2), intel(0x8f, 8), intel(0x3c, 3), intel(0x6a, 6), intel(0x7e, 5)], ["skylake", "skylake", "cascadelake", "alderlake", "sapphirerapids", "x86-64-v3", "icelake", "icelake"]);
}

#[test]
fn models_of_arm_are_recognized_when_all_processors_are_the_same() {
    let system = |parts: &[(&str, &str)]| parts.iter().map(|(maker, part)| format!("processor\t: 0\nCPU implementer\t: {maker}\nCPU architecture: 8\nCPU part\t: {part}\n\n")).collect::<String>();
    let of = |parts: &[(&str, &str)]| detect::named_by_linux(&system(parts));
    assert_eq!([of(&[("0x41", "0xd08"); 4]), of(&[("0x41", "0xd0b"); 4]), of(&[("0x41", "0xd0c"); 64])], ["cortex-a72", "cortex-a76", "neoverse-n1"]);
    assert_eq!([of(&[("0x41", "0xd40")]), of(&[("0x41", "0xd4f")])], ["neoverse-v1", "neoverse-v2"]);
    assert_eq!([of(&[("0x41", "0xd05"), ("0x41", "0xd0b")]), of(&[("0x48", "0xd0c")]), of(&[])], [ARMV8; 3]);
}

#[test]
fn a_table_that_is_like_another_says_only_what_differs() {
    let [one, two] = ["neoverse-v1", "neoverse-v2"].map(|n| Cpu::named(n).unwrap());
    assert_eq!((one.dispatch, one.features, one.fuses), (two.dispatch, two.features, two.fuses));
    let ports = |cpu: &Cpu, k| cpu.cost(k, Width::B16).uses[0].ports.count_ones();
    assert_eq!([ports(one, Kind::Alu), ports(two, Kind::Alu), ports(one, Kind::Mul), ports(two, Kind::Mul)], [4, 6, 2, 2]);
    assert_eq!([CpuName::ARMV8, CpuName::APPLE_M1, CpuName::APPLE_A12, CpuName::RV64GC, CpuName::RVA23].map(CpuName::as_str), [ARMV8, APPLE_M1, APPLE_A12, RV64GC, RVA23]);
}

#[test]
fn vector_features_need_the_system_to_save_the_registers() {
    let all = Features::from_words([u32::MAX; features::LEAVES], u32::MAX);
    assert!(all.has(Feature::Avx512vl) && all.has(Feature::Avx2) && all.has(Feature::Bmi2));
    let no_zmm = Features::from_words([u32::MAX; features::LEAVES], 7);
    assert!(!no_zmm.has(Feature::Avx512vl) && no_zmm.has(Feature::Avx2));
    let none = Features::from_words([u32::MAX; features::LEAVES], 0);
    assert!(!none.has(Feature::Avx2) && !none.has(Feature::Fma) && none.has(Feature::Bmi2));
    #[cfg(target_arch = "x86_64")]
    assert!(Cpu::native().is_ok_and(|c| c.features.minus(Features::of_this_machine()).is_empty()));
}

#[test]
fn this_machine_has_a_description() {
    #[cfg(target_arch = "aarch64")]
    assert!(Cpu::native().is_ok_and(|c| c.arch == Arch::A64 && c.features.minus(Features::of_this_machine()).is_empty()));
}

fn chain(cpu: &Cpu, kinds: &[Kind], carried: bool) -> f64 {
    let mut b = Body::new(kinds.len() as u32 + 1);
    for (i, k) in kinds.iter().enumerate() {
        let c = cpu.cost(*k, Width::B32);
        let from = if carried { i as u32 } else { kinds.len() as u32 };
        b.push(Some(c), None, None, c.slots as u32, &[], &[from], &[i as u32 + carried as u32]);
    }
    if carried {
        b.carried = vec![(0, kinds.len() as u32)];
    }
    cycles_per_iteration(cpu, &b)
}

#[test]
fn chains_take_their_latency_and_independent_work_its_ports() {
    for name in Cpu::names(Arch::X64).filter(|n| *n != X86_64_V2) {
        let cpu = Cpu::named(name).unwrap();
        let near = |a: f64, b: f64| assert!((a - b).abs() < 0.15, "{name}: {a} instead of {b}");
        near(chain(cpu, &[Kind::Fma, Kind::FAdd], true), (cpu.latency(Kind::Fma, Width::B32) + cpu.latency(Kind::FAdd, Width::B32)) as f64);
        near(chain(cpu, &[Kind::Fma; 8], false), 4.0);
        let mut p = Pressure::default();
        [Kind::Fma, Kind::FMul, Kind::FAdd, Kind::VShufB].iter().for_each(|k| p.add(&cpu.cost(*k, Width::B32), 2.0));
        let kinds = [Kind::Fma, Kind::FMul, Kind::FAdd, Kind::VShufB].repeat(2);
        assert!(chain(cpu, &kinds, false) >= p.cycles(cpu) - 0.15, "{name}");
        assert!(chain(cpu, &kinds, false) <= p.cycles(cpu) * 1.3 + 0.15, "{name}");
    }
}

#[test]
fn pressure_is_the_best_distribution_over_ports() {
    let cpu = Cpu::named("skylake").unwrap();
    let mut p = Pressure::default();
    p.add(&cpu.cost(Kind::VShufB, Width::B32), 3.0);
    p.add(&cpu.cost(Kind::VAdd, Width::B32), 3.0);
    assert_eq!(p.busiest(), 3.0);
    p.add(&cpu.cost(Kind::FMul, Width::B32), 6.0);
    assert_eq!(p.busiest(), 4.0);
}

#[test]
fn divisions_keep_their_unit_busy() {
    for name in Cpu::names(Arch::X64).filter(|n| *n != X86_64_V2) {
        let cpu = Cpu::named(name).unwrap();
        for k in [Kind::FDiv64, Kind::FSqrt64, Kind::Div64] {
            let mut p = Pressure::default();
            p.add(&cpu.cost(k, Width::B32), 1.0);
            assert!((4.0..30.0).contains(&p.busiest()), "{name} {k:?} {}", p.busiest());
            assert!((chain(cpu, &[k; 4], false) / 4.0 - p.busiest()).abs() < 1.5, "{name} {k:?}");
        }
    }
}

#[test]
fn a_probe_of_the_kernel_names_what_a_processor_can_do() {
    let all = Features::from_probe(!0);
    assert_eq!(all, Cpu::named(RVA23).unwrap().features);
    assert_eq!(Features::from_probe(all.start_word()), all);
    assert_eq!(Features::from_probe(0x3f), Features::of(&[Feature::Rvv, Feature::Zba, Feature::Zbb, Feature::Zbs]));
    assert!(!Cpu::named(RV64GC).unwrap().has_vectors() && Cpu::named(RVA23).unwrap().has_vectors());
}

#[test]
fn the_second_level_has_no_register_of_avx() {
    let cpu = Cpu::named(X86_64_V2).unwrap();
    assert_eq!((cpu.vector_bytes(), cpu.vector_width()), (16, Width::B16));
    assert_eq!(cpu.features, Features::of(&[Feature::Sse3, Feature::Ssse3, Feature::Sse41, Feature::Sse42, Feature::Popcnt, Feature::Cmpxchg16b, Feature::Lahf]));
    assert!([Kind::VAdd, Kind::VLogic, Kind::VShufB, Kind::FAdd, Kind::VLoad].iter().all(|k| cpu.supports(*k, Width::B16) && !cpu.supports(*k, Width::B32)));
    assert_eq!(cpu.newer().name, X86_64_V2);
    assert!(Cpu::names(Arch::X64).all(|n| CpuName::of(Cpu::named(n).unwrap()).is_before_avx() == (n == X86_64_V2)));
}
