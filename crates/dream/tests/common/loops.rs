use crate::groups::Dice;

const KERNELS: &str = include_str!("../data/loops_of_runs/kernels.dream");
const PLACES: usize = 6;
const VALUES: [&str; 8] = ["i as u32", "by", "3", "kept[i % kept.len]", "sum", "i as u32 *% by +% 1", "if i < 5 { 3 } else { i as u32 }", "if i % 4 == 3 { 2000 } else { 1 }"];
const NOW_AND_THEN: [&str; 5] = ["i % 7 == 6", "i < 3", "i == 4", "i > 5", "i % 5 == 4"];
const TURNS: [usize; 13] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 21, 40];

enum Line {
    Run(String),
    RunAtTimes(String),
    Else(&'static str),
    Change(String),
}

struct Loop {
    before: String,
    lines: Vec<Line>,
    by_while: bool,
}

fn some_of(d: &mut Dice, n: usize) -> Vec<usize> {
    let mut all: Vec<usize> = (0..PLACES).collect();
    for i in 0..n {
        all.swap(i, i + d.below(PLACES - i));
    }
    all.truncate(n);
    all
}

fn a_run(d: &mut Dice, pool: &[usize]) -> String {
    let v = *d.of(&VALUES);
    let x = *d.of(pool);
    let others: Vec<usize> = pool.iter().copied().filter(|p| *p != x).collect();
    let y = *d.of(&others);
    let rest: Vec<usize> = some_of(d, PLACES).into_iter().filter(|p| *p != x && *p != y).collect();
    let (a, b, c) = (rest[0], rest[1], rest[2]);
    match d.below(31) {
        0..3 => format!("added.with(mut b{x}, {v})"),
        3..9 => format!("mixed.with(b{x}, mut b{y}, {v})"),
        9..13 => format!("copied.with(b{x}, mut b{y})"),
        13..17 => format!("both.with(b{x}, b{a}, mut b{y})"),
        17..20 => format!("crossed.with(mut b{x}, mut b{y}, {v})"),
        20 => format!("asked.with(b{x}, mut b{y}, {v})"),
        21 => format!("tinted.with(skin, mut b{x})"),
        22 => format!("joined.with(b{a}, b{b}, b{x}, mut b{y}, mut b{c})"),
        23 | 24 => format!("mixed.times(COUNT - i % 40, b{x}, mut b{y}, {v})"),
        25 | 26 => format!("careful.with(b{x}, mut b{y}, {v})"),
        27 | 28 => format!("wide.with(b{a}, b{x}, b{b}, mut b{y}, {v})"),
        29 => format!("tallied.with(mut b{x})"),
        _ => a_run_at_times(d, x, y),
    }
}

fn a_run_at_times(d: &mut Dice, x: usize, y: usize) -> String {
    let none = *d.of(&NOW_AND_THEN);
    match d.below(2) {
        0 => format!("added.times(if {none} {{ 0 }} else {{ 50 }}, mut b{x}, by)"),
        _ => format!("mixed.times(if {none} {{ 0 }} else {{ 50 }}, b{x}, mut b{y}, by)"),
    }
}

fn a_loop_that_chooses(d: &mut Dice) -> Loop {
    let p = some_of(d, 4);
    let (x, a, y, z) = (p[0], p[1], p[2], p[3]);
    let step = format!("i / {} % {}", *d.of(&[3, 4, 5, 6, 9]), *d.of(&[2, 2, 3]));
    let (mut before, mut lines) = (String::new(), vec![]);
    let (list, seen) = (format!("    var held: [view Buffer<u32>; 2] = [b{x}, b{a}]\n"), format!("    var seen = Seen {{ at: b{x} }}\n"));
    let change = |d: &mut Dice, place: &str| match d.below(2) {
        0 => format!("{place} = if {step} == 0 {{ b{x} }} else {{ b{a} }}"),
        _ => format!("if {step} == 1 {{ {place} = b{a} }}"),
    };
    let (mut changes, from) = match d.below(11) {
        0 => (None, format!("if {step} == 0 {{ b{x} }} else {{ b{a} }}")),
        1 => (None, format!("chosen(b{x}, b{a}, {step} == 0)")),
        2 => (None, format!("match {step} {{ 0 => b{x}, _ => b{a} }}")),
        3 => (Some(format!("let from = chosen(b{a}, b{x}, {step} == 0)")), "from".into()),
        4 => {
            before = format!("    var now: view Buffer<u32> = b{x}\n");
            (Some(change(d, "now")), "now".into())
        }
        5 => {
            before = list;
            (Some(change(d, "held[1]")), "held[1]".into())
        }
        6 => {
            before = list;
            (Some(change(d, "held[i % 2]")), "held[0]".into())
        }
        7 => {
            before = list.replace("var", "let");
            (None, format!("held[{step} % 2]"))
        }
        8 => {
            before = seen;
            (Some(change(d, "seen.at")), "seen.at".into())
        }
        9 => {
            before = list.replace("var", "let");
            (None, "held[1]".into())
        }
        _ => {
            before = seen.replace("var", "let");
            (None, "seen.at".into())
        }
    };
    let steady = [format!("added.with(mut b{z}, {})", d.of(&VALUES)), format!("mixed.with(b{x}, mut b{z}, {})", d.of(&VALUES)), format!("copied.with(b{a}, mut b{y})"), format!("both.with(b{x}, b{a}, mut b{y})")];
    for _ in 0..d.below(3) {
        lines.push(Line::Run(d.of(&steady).clone()));
    }
    if d.one_in(2) {
        lines.extend(changes.take().map(Line::Change));
    }
    let at = lines.len();
    lines.push(Line::Run(match d.below(3) {
        0 => format!("copied.with({from}, mut b{y})"),
        1 => format!("both.with({from}, b{x}, mut b{y})"),
        _ => format!("mixed.with({from}, mut b{y}, {})", d.of(&VALUES)),
    }));
    for _ in 0..d.below(3) {
        lines.push(Line::Run(d.of(&steady).clone()));
    }
    if let Some(change) = changes {
        let at = if change.starts_with("let") { at } else { lines.len() };
        lines.insert(at, Line::Change(change));
    }
    Loop { before, lines, by_while: d.one_in(4) }
}

fn a_loop(d: &mut Dice) -> Loop {
    if d.one_in(5) {
        return a_loop_that_chooses(d);
    }
    let mut lines = vec![];
    match d.below(10) {
        0..3 => lines.push(Line::Else("sum = sum *% 31 +% i as u32")),
        3 => lines.push(Line::Else("if i % 3 == 1 { by +%= 2 }")),
        4 | 5 => lines.push(Line::Else("for j in 0..3u32 { if j != 1 { sum +%= j } }")),
        _ => {}
    }
    if d.one_in(12) {
        let p = some_of(d, 3);
        lines.push(Line::Run(format!("mixed.with(b{}, mut b{}, if i < 5 {{ 3 }} else {{ i as u32 }})", p[0], p[1])));
    } else if d.one_in(10) {
        let p = some_of(d, 4);
        for by in ["i as u32", "by +% 7"] {
            lines.push(Line::Run(format!("wide.with(b{}, b{}, b{}, mut b{}, {by})", p[0], p[1], p[2], p[3])));
        }
        lines.insert(lines.len() - 1, Line::Run(a_run_at_times(d, p[2], p[0])));
        lines.push(Line::Run(format!("tallied.with(mut b{})", p[2])));
    } else if d.one_in(5) {
        let count = *d.of(&[5, 5, 3]);
        let (ring, back) = (some_of(d, count), 1 + d.below(2));
        for i in 0..count {
            lines.push(Line::Run(format!("mixed.with(b{}, mut b{}, {})", ring[(i + count - back) % count], ring[i], d.of(&VALUES))));
        }
    } else {
        let count = *d.of(&[2, 3, 4, 6]);
        let pool = some_of(d, count);
        for _ in 0..*d.of(&[1, 1, 2, 2, 2, 3, 3, 4, 5, 8, 9]) {
            lines.push(Line::Run(a_run(d, &pool)));
            if d.one_in(7) {
                lines.push(Line::Else(d.of(&["by = by ^ i as u32", "sum +%= by", "let more = by *% 3\n        by = more +% 1"])));
            }
        }
    }
    if d.one_in(3) {
        let (x, at) = (some_of(d, 2), d.below(lines.len() + 1));
        lines.insert(at, Line::Run(a_run_at_times(d, x[0], x[1])));
    }
    if d.one_in(25) {
        let at = d.below(lines.len() + 1);
        lines.insert(at, Line::RunAtTimes("added.with(mut b1, by)".into()));
    }
    Loop { before: String::new(), lines, by_while: d.one_in(4) }
}

fn written(name: &str, l: &Loop, is_long: bool) -> String {
    let places: String = (0..PLACES).map(|i| format!("    mut b{i}: Buffer<u32>,\n")).collect();
    let (turns, close) = if l.by_while { ("var i = 0usize\n    while i < turns", "        i += 1\n    }") } else { ("for i in 0..turns", "    }") };
    let mut text = format!("fn {name}(\n    mut work: Work,\n{places}    skin: Texture,\n    kept: [u32],\n    turns: usize,\n    yes: bool\n)\n    needs Foreign\n{{\n    var (sum, by) = (1u32, 2u32)\n{}    {turns} {{\n", l.before);
    for line in &l.lines {
        text += &match line {
            Line::Run(run) if is_long => format!("        if yes {{ work.run({run}) }}\n"),
            Line::Run(run) => format!("        work.run({run})\n"),
            Line::RunAtTimes(run) => format!("        if i % 2 == 0 {{ work.run({run}) }}\n"),
            Line::Else(what) => format!("        {what}\n"),
            Line::Change(what) => format!("        {what}\n"),
        };
    }
    text += close;
    if let Some(Line::Run(last)) = l.lines.iter().rfind(|line| matches!(line, Line::Run(_)))
        && let Some(v) = VALUES.iter().find(|v| last.ends_with(&format!(", {v})")))
        && !last.contains("COUNT")
        && !last.contains("(from")
        && !last.contains("i / ")
        && last.len() % 3 != 0
    {
        let mut again = format!("{}{})", &last[..last.len() - v.len() - 1], 1 + last.len() % 4);
        for now in NOW_AND_THEN {
            again = again.replace(now, "by == 1");
        }
        text += &format!("\n    work.run({again})");
    }
    text + "\n    work.run(added.with(mut b0, sum +% by))\n}\n\n"
}

pub fn program(seed: u64, loops: usize) -> String {
    let mut d = Dice(seed);
    let (mut text, mut main) = (KERNELS.to_string(), String::new());
    for k in 0..loops {
        let l = a_loop(&mut d);
        text += "\n";
        text += &written(&format!("alike_{k}"), &l, false);
        text += written(&format!("long_{k}"), &l, true).trim_end_matches('\n');
        text += "\n";
        let (turns, beside, before, behind, again) = (*d.of(&TURNS), d.one_in(4), d.one_in(2), d.one_in(2), d.one_in(5));
        let q = some_of(&mut d, 3);
        for (s, way) in [("a", "alike"), ("b", "long")] {
            let places = (0..PLACES).map(|i| format!("mut {s}{i}, ")).collect::<String>();
            let mut part = String::from("    {\n");
            if beside {
                part += "        var other = gpu.begin().compute()\n        other.run(mixed.with(m0, mut m1, 5))\n";
            }
            part += "        var work = gpu.begin().compute()\n";
            if before {
                part += &format!("        work.run(copied.with({s}{}, mut {s}{}))\n", q[2], q[0]);
            }
            part += &format!("        {way}_{k}(mut work, {places}skin, kept, {turns}, yes)\n");
            if behind {
                part += &format!("        work.run(both.with({s}{}, {s}{}, mut {s}{}))\n", q[0], q[1], q[2]);
            }
            if again && k > 0 {
                part += &format!("        {way}_{}(mut work, {places}skin, kept, {turns}, yes)\n", k - 1);
            }
            if beside {
                part += "        other.end().send()\n";
            }
            main += &(part + "        work.end().send()\n    }\n");
        }
        if k % 4 == 3 || k + 1 == loops {
            main += &(0..PLACES).map(|i| format!("    seen_alike(gpu, a{i}, b{i}, {k})\n")).collect::<String>();
        }
    }
    let each = |f: &dyn Fn(String, usize) -> String| ["a", "b"].iter().flat_map(|s| (0..PLACES).map(move |i| (format!("{s}{i}"), i))).chain([("m0".into(), 7), ("m1".into(), 8)]).map(|(name, i)| f(name, i)).collect::<String>();
    let opened = each(&|name, i| format!("    var {name} = gpu.buffer([{}u32; COUNT])\n    defer {name}.close()\n", i * 5 + 3));
    text + "\nfn main(args: [str])\n    needs Foreign, Out, Alloc\n{\n    let yes = args.len < 100\n    let gpu = Gpu.open() else { return Out.println(\"skipped: this machine has no GPU\") }\n    defer gpu.close()\n    let skin = gpu.texture(4, 4, Number)\n    defer skin.close()\n    skin.write(0, 0, 4, 4, [3u8; 64])\n    let kept = [7u32, 11, 13, 17, 19]\n" + &opened + &main + "    Out.println(\"alike\")\n}\n"
}
