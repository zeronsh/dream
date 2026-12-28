use super::*;
use dream_cpu::{Feature, Leaf};

fn riscv() -> Vec<Feature> {
    Feature::ALL.iter().copied().filter(|f| f.place().0 == Leaf::Riscv).collect()
}

fn exit_with_42() -> Vec<u8> {
    [0x02a0_0513u32, 0x05d0_0893, 0x0000_0073].map(u32::to_le_bytes).concat()
}

fn starts_on(processor: &str, needs: &[Feature]) -> (i32, String) {
    let mut c = Case::default();
    c.function("main", &[&exit_with_42()]);
    let image = c.link(Options { compiled_for: "a test", needs: Features::of(needs), ..Options::default() }).unwrap();
    let path = std::env::temp_dir().join(format!("dream-start-{}-{:?}", std::process::id(), std::thread::current().id()));
    write_executable(&path, &image).unwrap();
    let out = Command::new(&path).env("QEMU_CPU", processor).output().unwrap();
    std::fs::remove_file(&path).unwrap();
    (out.status.code().unwrap(), String::from_utf8(out.stderr).unwrap())
}

#[test]
fn a_cpu_without_what_the_program_needs_is_named_at_the_start() {
    if !std::fs::read_to_string("/proc/cpuinfo").unwrap().contains("qemu") {
        skipped::skipped("processors that lack something", "they are those of the emulator, and this is none");
        return;
    }
    let every = riscv();
    let processor = |has: &[Feature]| {
        let state = |f: &Feature| format!(",{}={}", f.name().to_lowercase(), has.contains(f));
        let states: String = every.iter().map(state).collect();
        let states = if has.contains(&Feature::Rvv) { states } else { states.replace("zvbb=true", "zvbb=false") };
        format!("rv64,vext_spec=v1.0{states}")
    };
    assert_eq!(starts_on(&processor(&every), &every), (42, "".into()));
    assert_eq!(starts_on(&processor(&[]), &[]), (42, "".into()));
    for f in &every {
        let goes = |o: Feature| o == *f || *f == Feature::Rvv && o == Feature::Zvbb;
        let others: Vec<Feature> = every.iter().copied().filter(|o| !goes(*o)).collect();
        let gone: Vec<&str> = every.iter().filter(|o| goes(**o)).map(|o| o.name()).collect();
        assert_eq!(starts_on(&processor(&others), &others), (42, "".into()));
        let text = format!("fatal: this program was compiled for a test and needs {}, which this CPU does not have\n", gone.join(", "));
        assert_eq!(starts_on(&processor(&others), &every), (132, text));
    }
    let names: Vec<&str> = every.iter().map(|f| f.name()).collect();
    let text = format!("fatal: this program was compiled for a test and needs {}, which this CPU does not have\n", names.join(", "));
    assert_eq!(starts_on(&processor(&[]), &every), (132, text));
}

#[test]
fn programs_ask_this_cpu() {
    let mut c = Case::default();
    c.function("main", &[&exit_with_42()]);
    assert_eq!(c.run(), (42, "".into(), "".into()));
    let needs = Features::of_this_machine();
    assert_eq!(c.run_with(Options { compiled_for: "a test", needs, ..Options::default() }), (42, "".into(), "".into()));
}
