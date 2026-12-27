use super::dense;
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

#[derive(Clone, Copy, PartialEq)]
enum Seen {
    Everywhere,
    InPiece(usize),
    ThroughItsObject,
}

struct Part<'a> {
    text: String,
    name: Option<&'a str>,
    seen: Seen,
    is_kept: bool,
}

fn words(text: &str) -> impl Iterator<Item = (&str, bool)> {
    let of_name = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '$';
    let place = move |w: &str| w.as_ptr() as usize - text.as_ptr() as usize;
    text.split(move |c: char| !of_name(c)).filter(|w| !w.is_empty()).map(move |w| {
        let before = &text[..place(w)];
        (w, before.ends_with('.') && !before.ends_with("..."))
    })
}

struct Uses {
    alone: BTreeSet<(usize, String)>,
    of_objects: BTreeSet<String>,
}

impl Uses {
    fn add(&mut self, piece: usize, text: &str) {
        for line in text.lines() {
            let takes_apart = line.contains("} = ");
            for (word, is_of_object) in words(line) {
                let names_a_field = line[word.as_ptr() as usize - line.as_ptr() as usize + word.len()..].starts_with(':');
                if !is_of_object && !names_a_field {
                    self.alone.insert((piece, word.to_owned()));
                }
                if is_of_object || takes_apart {
                    self.of_objects.insert(word.to_owned());
                }
            }
        }
    }
    fn has(&self, name: &str, seen: Seen, pieces: usize) -> bool {
        match seen {
            Seen::Everywhere => (0..=pieces).any(|p| self.alone.contains(&(p, name.to_owned()))),
            Seen::InPiece(piece) => self.alone.contains(&(piece, name.to_owned())),
            Seen::ThroughItsObject => self.of_objects.contains(name),
        }
    }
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

fn parts_of<'a>(piece: &'a str, at: usize, asked: &BTreeSet<&str>) -> Vec<Part<'a>> {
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
        let mut seen = if deep == 0 { Seen::Everywhere } else { Seen::InPiece(at) };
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
                (name, is_kept, seen) = (Some(first), false, Seen::ThroughItsObject);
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
        parts.push(Part { text: text.collect(), name, seen, is_kept });
        k = end;
    }
    parts
}

fn shaken(pieces: &[&str], others: &[&str], asked: &BTreeSet<&str>) -> Vec<String> {
    let mut parts: Vec<(usize, Part)> = pieces.iter().enumerate().flat_map(|(at, p)| parts_of(p, at, asked).into_iter().map(move |part| (at, part))).collect();
    let mut uses = Uses { alone: BTreeSet::new(), of_objects: BTreeSet::new() };
    others.iter().for_each(|text| uses.add(pieces.len(), text));
    let mut fresh: Vec<usize> = (0..parts.len()).filter(|k| parts[*k].1.is_kept).collect();
    while !fresh.is_empty() {
        for k in std::mem::take(&mut fresh) {
            uses.add(parts[k].0, &parts[k].1.text);
        }
        for (k, (_, part)) in parts.iter_mut().enumerate() {
            if !part.is_kept && part.name.is_some_and(|name| uses.has(name, part.seen, pieces.len())) {
                part.is_kept = true;
                fresh.push(k);
            }
        }
    }
    (0..pieces.len()).map(|at| parts.iter().filter(|(of, p)| *of == at && p.is_kept).map(|(_, p)| &p.text[..]).collect()).collect()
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
    let own = shaken(&pieces, &[&functions, &end], asked).concat().replace("MOST_QUIET", if is_dense { "64" } else { "16" });
    let whole = [&glue.import_lines()[..], &own, "\n", &functions, "\n", &check_of_the_engine(name, cpu), &end].concat();
    if is_dense { dense::write(&whole) } else { whole }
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
        assert!(!of(&["gpu_open", "gpu_play", "screen_open"]).contains("make_room"));
        let heard = of(&["screen_events", "screen_open"]);
        assert!(heard.contains("\n      listen(canvas)\n") && heard.contains("const KEY_NUMBERS") && heard.contains("const listen"), "{heard}");
    }

    #[test]
    fn what_is_left_of_a_piece_finds_every_name_it_uses() {
        let pieces: Vec<&str> = std::iter::once(CORE).chain(PIECES.iter().map(|p| p.1)).collect();
        let names = |at: usize, open: &str| -> Vec<&str> {
            let inside = pieces[at].lines().skip_while(|l| *l != open).skip(1).take_while(|l| l.is_empty() || indent(l) > indent(open));
            inside.filter(|l| indent(l) == indent(open) + 2).map(|l| begins_with_name(l).0).filter(|n| !n.is_empty()).collect()
        };
        let mut imports: Vec<&str> = (1..pieces.len()).flat_map(|at| names(at, "  return {")).chain(names(0, "const core = d => ({")).collect();
        imports.push("screen_events");
        assert!(imports.len() > 75, "{}", imports.len());
        let of_programs: BTreeSet<&str> = names(0, "class Program {").into_iter().filter(|n| *n != "constructor").collect();
        assert!(of_programs.len() > 40, "{of_programs:?}");
        let of_core: Vec<&str> = CORE.lines().filter_map(|l| l.strip_prefix("export ").unwrap_or(l).strip_prefix("const ").or(l.strip_prefix("export ").unwrap_or(l).strip_prefix("class "))).map(|l| begins_with_name(l).0).collect();
        let checks = |asked: &BTreeSet<&str>| {
            let left = shaken(&pieces, &[END], asked);
            let is_there = |name: &str| left[0].lines().any(|l| ["const ", "class ", "export class "].iter().any(|k| l.strip_prefix(k).is_some_and(|rest| begins_with_name(rest).0 == name)));
            let given: Vec<&str> = of_core.iter().copied().filter(|n| is_there(n)).collect();
            for text in &left {
                let free = dense::free_names(text, &[&given[..], &["MOST_QUIET"]].concat());
                assert!(free.is_empty(), "{asked:?} leaves {free:?} without a meaning");
            }
            let of_program: BTreeSet<&str> = left[0].lines().skip_while(|l| *l != "class Program {").take_while(|l| *l != "}").filter(|l| indent(l) == 2).map(|l| begins_with_name(l).0).collect();
            for line in left.iter().flat_map(|t| t.lines()).chain(END.lines()) {
                let apart = line.split_once("} = ").map_or("", |(names, _)| names);
                for name in words(line).filter(|w| w.1).chain(words(apart)).map(|w| w.0) {
                    assert!(!of_programs.contains(name) || of_program.contains(name), "{asked:?} leaves no {name}");
                }
            }
        };
        imports.iter().for_each(|import| checks(&BTreeSet::from([*import])));
        checks(&BTreeSet::new());
        checks(&imports.iter().copied().collect());
    }

    #[test]
    fn what_no_import_of_the_module_reaches_is_left_out() {
        let of = |asked: &[&str], is_dense| write("shapes", &asked.iter().copied().collect(), &Glue::default(), CpuName::WASM, is_dense);
        let (small, dense) = (of(&["gpu_open", "gpu_wait"], false), of(&["gpu_open", "gpu_wait"], true));
        for gone in ["gpu_read(", "gpu_drawing", "const checked", "const step_of_pipeline", "lent_out", "const module"] {
            assert!(!small.contains(gone) && !dense.contains(gone), "{gone}");
        }
        assert!(small.contains("async gpu_open") && small.contains("const play = "));
        assert!(small.contains("QUIET = 16,") && dense.contains("*2,64)") && !dense.contains("MOST_QUIET"), "{dense}");
        let drawing = of(&["gpu_open", "gpu_drawing", "gpu_write"], false);
        assert!(["const checked", "const step_of_pipeline", "const write_part", "          step_of_pipeline("].iter().all(|kept| drawing.contains(kept)));
        assert!(dense.len() * 4 < small.len() * 3 && dense.contains("async gpu_open("), "{} {}", dense.len(), small.len());
    }
}
