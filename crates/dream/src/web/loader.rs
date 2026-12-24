use super::glue::Glue;
use dream_cpu::{CpuName, Feature};
use std::collections::BTreeSet;

const CORE: &str = include_str!("loader/core.js");
const END: &str = include_str!("loader/end.js");
const PIECES: [(&str, &str); 7] = [("screen", include_str!("loader/screen.js")), ("canvas", include_str!("loader/canvas.js")), ("gpu", include_str!("loader/gpu.js")), ("sound", include_str!("loader/sound.js")), ("store", include_str!("loader/store.js")), ("net", include_str!("loader/net.js")), ("peer", include_str!("loader/peer.js"))];

const LEVELS: [(Feature, &str); 2] = [
    (Feature::RelaxedSimd, "1, 5, 1, 96, 1, 123, 0, 3, 2, 1, 0, 10, 14, 1, 12, 0, 32, 0, 32, 0, 32, 0, 253, 135, 2, 26, 11"),
    (Feature::WideArithmetic, "1, 5, 1, 96, 1, 126, 0, 3, 2, 1, 0, 10, 12, 1, 10, 0, 32, 0, 32, 0, 252, 22, 26, 26, 11"),
];

fn check_of_the_engine(name: &str, cpu: CpuName) -> String {
    let needs = LEVELS.iter().filter(|l| cpu.features().has(l.0));
    needs.map(|(f, probe)| format!("if (!WebAssembly.validate(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, {probe}]))) {{\n  throw new Error(\"{name}.wasm is compiled for --cpu={} and this engine does not know {}\")\n}}\n", cpu.as_str(), f.name())).collect()
}

pub fn write(name: &str, asked: &BTreeSet<&str>, glue: &Glue, cpu: CpuName) -> String {
    let used = PIECES.iter().filter(|(piece, _)| asked.iter().any(|import| import.strip_prefix(piece).is_some_and(|rest| rest.starts_with('_'))));
    let (mut names, mut out) = (vec!["core(d)".to_owned()], glue.import_lines() + CORE);
    for (piece, text) in used {
        names.push(format!("{piece}(d)"));
        out.push('\n');
        out.push_str(text);
    }
    out.push('\n');
    out.push_str(&glue.functions());
    out.push('\n');
    out.push_str(&check_of_the_engine(name, cpu));
    out.push_str(&END.replace("PIECES", &names.join(", ")).replace("./NAME.wasm", &format!("./{name}.wasm")));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_loader_holds_only_the_pieces_the_module_asks_for() {
        let of = |asked: &[&str]| write("shapes", &asked.iter().copied().collect(), &Glue::default(), CpuName::WASM);
        let small = of(&["write", "screens"]);
        assert!(small.contains("./shapes.wasm") && small.contains("{}, core(d))"), "{small}");
        assert!(!small.contains("addEventListener") && !small.contains("NAME"));
        assert!(!small.contains("validate"));
        let relaxed = write("shapes", &BTreeSet::new(), &Glue::default(), CpuName::of(dream_cpu::Cpu::named("wasm-relaxed").unwrap()));
        assert!(relaxed.contains("shapes.wasm is compiled for --cpu=wasm-relaxed and this engine does not know relaxed SIMD"), "{relaxed}");
        let drawn = of(&["canvas_rect", "screen_open"]);
        assert!(drawn.contains("core(d), screen(d), canvas(d)") && !drawn.contains("requestAdapter"));
    }
}
