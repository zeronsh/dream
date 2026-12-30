use std::fmt::Write;
use std::path::Path;

#[allow(dead_code)]
#[path = "src/features.rs"]
mod features;
#[allow(dead_code)]
#[path = "src/machine.rs"]
mod machine;
#[path = "src/table.rs"]
mod table;
use features::Features;
use machine::{Arch, Cost, Cpu, Kind, MAX_USES, Use};

const ALL: [&str; 23] = [
    "x86-64-v3",
    "wasm",
    "znver3",
    "znver4",
    "znver5",
    "skylake",
    "cascadelake",
    "alderlake",
    "sapphirerapids",
    "armv8-a",
    "apple-m1",
    "cortex-a72",
    "cortex-a76",
    "neoverse-n1",
    "neoverse-v1",
    "neoverse-v2",
    "wasm-relaxed",
    "wasm-wide",
    "icelake",
    "apple-a12",
    "rv64gc",
    "rva23",
    "x86-64-v2",
];

fn main() {
    println!("cargo::rerun-if-changed=src");
    println!("cargo::rerun-if-changed=tables");
    let text_of = |name: &str| std::fs::read_to_string(format!("tables/{name}.cost")).unwrap_or_else(|e| panic!("tables/{name}.cost: {e}")).replace('\r', "");
    let (mut every, mut machines): (Vec<Cost>, String) = (vec![], String::new());
    for name in ALL {
        let text = table::whole(name, text_of);
        assert!(text.lines().next() == Some(&format!("name {name}")), "tables/{name}.cost has another name");
        let (cpu, costs) = table::parse(&text).unwrap_or_else(|e| panic!("tables/{name}.cost: {e}"));
        let mut number_of = |cost: Cost| {
            let known = every.iter().position(|c| *c == cost);
            known.unwrap_or_else(|| {
                every.push(cost);
                every.len() - 1
            }) as u16
        };
        let costs: Vec<[Option<u16>; 3]> = costs.iter().map(|row| row.map(|c| c.map(&mut number_of))).collect();
        writeln!(machines, "    {},", written(&cpu, name, &costs)).unwrap();
    }
    assert!(every.len() < u16::MAX as usize);
    let out = format!("const NAMES: [&str; {0}] = {ALL:?};\nstatic COSTS: [Cost; {1}] = {every:?};\nstatic MACHINES: [Cpu; {0}] = [\n{machines}];\n", ALL.len(), every.len());
    std::fs::write(Path::new(&std::env::var("OUT_DIR").unwrap()).join("machines.rs"), out).unwrap();
}

fn written(cpu: &Cpu, name: &str, costs: &[[Option<u16>; 3]]) -> String {
    let Cpu { name: _, arch, features: Features(features), costs: _, dispatch, retire, window, scheduler, op_cache, fetch, decode, mispredict, load_gpr, load_vector, store_forward, l1_kib, l2_kib, vector, rmw_slots, align_loop, loop_ops, unlaminates_indexed, spreads_forwards, reads_result, fuses } = cpu;
    format!("Cpu {{ name: {name:?}, arch: Arch::{arch:?}, features: Features({features}), dispatch: {dispatch:?}, retire: {retire:?}, window: {window:?}, scheduler: {scheduler:?}, op_cache: {op_cache:?}, fetch: {fetch:?}, decode: {decode:?}, mispredict: {mispredict:?}, load_gpr: {load_gpr:?}, load_vector: {load_vector:?}, store_forward: {store_forward:?}, l1_kib: {l1_kib:?}, l2_kib: {l2_kib:?}, vector: {vector:?}, rmw_slots: {rmw_slots:?}, align_loop: {align_loop:?}, loop_ops: {loop_ops:?}, unlaminates_indexed: {unlaminates_indexed:?}, spreads_forwards: {spreads_forwards:?}, reads_result: {reads_result:?}, fuses: {fuses:?}, costs: &{costs:?} }}")
}
