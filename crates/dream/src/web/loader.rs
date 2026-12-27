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

struct Part<'a> {
    text: String,
    name: Option<&'a str>,
    is_kept: bool,
}

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '$')).filter(|w| !w.is_empty())
}

fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

fn begins_with_name(line: &str) -> (&str, &str) {
    let line = line.trim_start();
    let line = line.strip_prefix("async ").unwrap_or(line);
    line.split_at(line.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(line.len()))
}

fn declares_more(line: &str) -> bool {
    line.split(", ").skip(1).any(|part| {
        let (name, rest) = begins_with_name(part);
        !name.is_empty() && rest.starts_with(" = ")
    })
}

fn parts_of<'a>(piece: &'a str, asked: &BTreeSet<&str>) -> Vec<Part<'a>> {
    let lines: Vec<&str> = piece.lines().filter(|l| l.split_once("ASKED.").is_none_or(|(_, rest)| asked.contains(begins_with_name(rest).0))).collect();
    let (mut parts, mut k): (Vec<Part>, usize) = (vec![], 0);
    let mut holders = [""; 3];
    while k < lines.len() {
        let (line, deep) = (lines[k], indent(lines[k]));
        let closes = |l: &str| l.trim_start().starts_with(['}', ']', ')']);
        let mut end = k + 1;
        let holds = |l: &str| l.starts_with("class ") || l.ends_with("= d => {") || l.ends_with("= d => ({") || l == "  return {";
        let around = if deep >= 2 && deep <= 4 { holders[deep / 2 - 1] } else { "" };
        let is_item = deep == 0 || holds(around);
        if deep <= 2 && deep % 2 == 0 && !closes(line) {
            holders[deep / 2] = line;
        }
        let (mut name, mut is_kept) = (None, true);
        if is_item && !line.is_empty() && !closes(line) && !holds(line) {
            while end < lines.len() && (lines[end].is_empty() || indent(lines[end]) > deep || indent(lines[end]) == deep && closes(lines[end])) {
                end += 1;
            }
            let (first, rest) = begins_with_name(line);
            let is_import = around == "  return {" || around.ends_with("({");
            let is_member = around.starts_with("class ") && first != "constructor";
            if is_import {
                (name, is_kept) = (None, asked.contains(first));
            } else if is_member && (rest.starts_with('(') || rest.starts_with(" = ")) {
                (name, is_kept) = (Some(first), false);
            } else if first == "const" && !rest.starts_with(" {") && !declares_more(line) {
                (name, is_kept) = (Some(begins_with_name(&rest[1..]).0), false);
            }
            if is_import && !is_kept {
                k = end;
                continue;
            }
        }
        let text = lines[k..end].iter().map(|l| match l.find("if (ASKED.") {
            Some(at) => format!("{}{}\n", &l[..at], &l[at + l[at..].find(") ").unwrap() + 2..]),
            None => format!("{l}\n"),
        });
        parts.push(Part { text: text.collect(), name, is_kept });
        k = end;
    }
    parts
}

fn shaken(pieces: &[&str], others: &[&str], asked: &BTreeSet<&str>) -> String {
    let mut parts: Vec<Part> = pieces.iter().flat_map(|p| parts_of(p, asked)).collect();
    let mut wanted: BTreeSet<String> = others.iter().flat_map(|t| words(t)).map(str::to_owned).collect();
    let mut all: Vec<usize> = (0..parts.len()).filter(|k| parts[*k].is_kept).collect();
    while !all.is_empty() {
        for k in std::mem::take(&mut all) {
            wanted.extend(words(&parts[k].text).map(str::to_owned));
        }
        for (k, part) in parts.iter_mut().enumerate() {
            if !part.is_kept && part.name.is_some_and(|name| wanted.contains(name)) {
                part.is_kept = true;
                all.push(k);
            }
        }
    }
    parts.iter().filter(|p| p.is_kept).map(|p| &p.text[..]).collect()
}

pub fn write(name: &str, asked: &BTreeSet<&str>, glue: &Glue, cpu: CpuName, is_dense: bool) -> String {
    let used = PIECES.iter().filter(|(piece, _)| asked.iter().any(|import| import.strip_prefix(piece).is_some_and(|rest| rest.starts_with('_'))));
    let (mut names, mut pieces) = (vec!["core(d)".to_owned()], vec![CORE]);
    for (piece, text) in used {
        names.push(format!("{piece}(d)"));
        pieces.push(text);
    }
    let end = END.replace("PIECES", &names.join(", ")).replace("./NAME.wasm", &format!("./{name}.wasm"));
    let functions = glue.functions();
    let dense = |text: String| if is_dense { text.lines().map(str::trim_start).filter(|l| !l.is_empty()).map(|l| format!("{l}\n")).collect() } else { text };
    let own = dense(shaken(&pieces, &[&functions, &end], asked));
    [&glue.import_lines()[..], &own, "\n", &functions, "\n", &check_of_the_engine(name, cpu), &dense(end)].concat()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_loader_holds_only_the_pieces_the_module_asks_for() {
        let of = |asked: &[&str]| write("shapes", &asked.iter().copied().collect(), &Glue::default(), CpuName::WASM, false);
        let small = of(&["write", "screens"]);
        assert!(small.contains("./shapes.wasm") && small.contains("{}, core(d))"), "{small}");
        assert!(!small.contains("addEventListener") && !small.contains("NAME"));
        assert!(!small.contains("validate"));
        let relaxed = write("shapes", &BTreeSet::new(), &Glue::default(), CpuName::of(dream_cpu::Cpu::named("wasm-relaxed").unwrap()), false);
        assert!(relaxed.contains("shapes.wasm is compiled for --cpu=wasm-relaxed and this engine does not know relaxed SIMD"), "{relaxed}");
        let drawn = of(&["canvas_rect", "screen_open"]);
        assert!(drawn.contains("core(d), screen(d), canvas(d)") && !drawn.contains("requestAdapter"));
        assert!(!drawn.contains("canvas_text") && !drawn.contains("screen_events") && !drawn.contains("const listen") && !drawn.contains("ASKED"), "{drawn}");
        let heard = of(&["screen_events", "screen_open"]);
        assert!(heard.contains("\n      listen(canvas)\n") && heard.contains("const KEY_NUMBERS") && heard.contains("const listen"), "{heard}");
    }

    #[test]
    fn what_no_import_of_the_module_reaches_is_left_out() {
        let of = |asked: &[&str], is_dense| write("shapes", &asked.iter().copied().collect(), &Glue::default(), CpuName::WASM, is_dense);
        let (small, dense) = (of(&["gpu_open", "gpu_wait"], false), of(&["gpu_open", "gpu_wait"], true));
        for gone in ["gpu_read(", "gpu_drawing", "const checked", "const step_of_pipeline", "lent_out"] {
            assert!(!small.contains(gone) && !dense.contains(gone), "{gone}");
        }
        assert!(small.contains("async gpu_open") && small.contains("const play = "));
        let drawing = of(&["gpu_open", "gpu_drawing", "gpu_write"], false);
        assert!(["const checked", "const step_of_pipeline", "const write_part", "          step_of_pipeline("].iter().all(|kept| drawing.contains(kept)));
        assert!(dense.len() + 1000 < small.len() && dense.contains("\nconst play = "));
    }
}
