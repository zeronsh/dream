use super::groups::Dice;
use super::kernels::{GIVEN, Maker, helpers_of};
use std::fmt::Write;

const PLACES: usize = 48;
const LISTED: usize = 96;
const MARKS: usize = 32;
const EACH_KIND: usize = 2;
const TILES: [(usize, usize); 4] = [(7, 5), (3, 9), (8, 8), (13, 2)];

struct Sheet {
    wide: usize,
    high: usize,
    formats: Vec<&'static str>,
    has_far: bool,
}

struct Function {
    name: String,
    params: Vec<&'static str>,
    sheet: usize,
}

struct Draw {
    vertex: usize,
    fragment: usize,
    turns: usize,
    numbers: [u64; 2],
    deep: usize,
    vertices: usize,
    copies: usize,
    shape: &'static str,
    blend: &'static str,
    depth: &'static str,
    culls: bool,
    buffers: [usize; 5],
    changing: usize,
    pictures: [Seen; 2],
    numbered: Seen,
    deeps: Option<usize>,
}

#[derive(Clone, Copy, PartialEq)]
enum Seen {
    Tile(usize),
    Of(usize, usize),
}

enum Step {
    Pass { sheet: usize, is_far: bool, clears: Option<[&'static str; 4]>, area: Option<[usize; 4]>, draws: Vec<Draw> },
    Stir { which: usize, by: u64 },
    Shift { which: usize, by: usize },
}

fn is_whole(format: &str) -> bool {
    matches!(format, "Number" | "Numbers")
}

fn params(dice: &mut Dice, all: &[&'static str]) -> Vec<&'static str> {
    let mut all = all.to_vec();
    for i in (1..all.len()).rev() {
        all.swap(i, dice.below(i + 1));
    }
    all
}

fn used_and_some_unread(dice: &mut Dice, params: Vec<&'static str>, text: &str) -> Vec<&'static str> {
    let is_in = |p: &str| text.match_indices(p).any(|(i, _)| !text[..i].ends_with(|c: char| c.is_alphanumeric() || c == '_' || c == '.') && !text[i + p.len()..].starts_with(|c: char| c.is_alphanumeric() || c == '_'));
    let has_unread = dice.one_in(3);
    params.into_iter().filter(|p| is_in(p) || has_unread && ["small", "tall", "numbers"].contains(p) && dice.one_in(2)).collect()
}

fn typed(params: &[&str]) -> String {
    let given: Vec<&str> = GIVEN.split(", ").collect();
    let kind = |p: &str| match p {
        "n" => "n: u32".into(),
        "extent" => "extent: [f32; 2]".into(),
        "deep" => "deep: f32".into(),
        "tint" => "tint: [f32; 4]".into(),
        "thin" => "thin: [f32; 3]".into(),
        "places" => "places: [[f32; 4]]".into(),
        "listed" => "listed: [u32]".into(),
        "marks" => "marks: [Mark]".into(),
        "at" => "at: Pixel".into(),
        "deeps" => "deeps: SHADOW".into(),
        _ => given.iter().find(|g| g.starts_with(&format!("{p}:"))).unwrap().to_string(),
    };
    params.iter().map(|p| kind(p)).collect::<Vec<String>>().join(", ")
}

const FIELDS: [(&str, &str); 5] = [("f32", "eighths(H)"), ("[f32; 2]", "[eighths(H), eighths(H >> 9)]"), ("[f32; 3]", "[eighths(H), eighths(H >> 7), eighths(H >> 11)]"), ("Flat", "Flat.of(eighths(H))"), ("u32", "H")];

fn seen_by(dice: &mut Dice, seed: u64, is_plain: bool, text: &mut String) -> Vec<String> {
    let mut fields: Vec<usize> = (0..dice.below(4)).map(|_| if is_plain { 3 + dice.below(2) } else { dice.below(5) }).collect();
    fields.insert(dice.below(fields.len() + 1), 5);
    let kind = |f: usize| FIELDS.get(f).map_or("u32", |f| f.0);
    let mut own = Dice(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let level: Vec<bool> = fields.iter().map(|_| own.one_in(2)).collect();
    let of = |f: usize, i: usize| {
        let from = if level[i] { "g" } else { "h" };
        if f == 5 { format!("k: {from} % 256") } else { format!("f{i}: {}", FIELDS[f].1.replace('H', &format!("random({from} +% {i})"))) }
    };
    let name = |f: usize, i: usize| if f == 5 { "k".into() } else { format!("f{i}") };
    let all = |each: &dyn Fn(usize, usize) -> String| fields.iter().enumerate().map(|(i, f)| each(*f, i)).collect::<Vec<_>>().join(", ");
    _ = writeln!(text, "struct Seen{seed} {{ {} }}\n", all(&|f, i| format!("{}: {}", name(f, i), kind(f))));
    _ = writeln!(text, "fn put{seed}(h: u32, g: u32, place: [f32; 4], size: [f32; 2]) -> Placed<Seen{seed}> {{\n    Placed {{ at: seen_at(place, size), seen: Seen{seed} {{ {} }} }}\n}}\n", all(&|f, i| of(f, i)));
    _ = writeln!(text, "fn between{seed}(a: Seen{seed}, b: Seen{seed}, c: Seen{seed}, p: [f64; 3]) -> (Seen{seed}, bool) {{\n    var is_unsure = false");
    let mut mixed = vec!["k: a.k".to_string()];
    let mut names = vec!["seen.k".to_string()];
    for (i, f) in fields.iter().enumerate().filter(|(_, f)| **f != 5) {
        let parts = match f {
            0 => vec![format!("f{i}")],
            1 | 2 => (0..f + 1).map(|k| format!("f{i}[{k}]")).collect(),
            3 => {
                names.push(format!("steps(seen.f{i}.value())"));
                mixed.push(format!("f{i}: Flat.of(a.f{i}.value())"));
                vec![]
            }
            4 => {
                names.push(format!("seen.f{i}"));
                mixed.push(format!("f{i}: a.f{i}"));
                vec![]
            }
            _ => vec![],
        };
        match parts.len() {
            0 => {}
            1 => mixed.push(format!("f{i}: x{i}_0 as f32")),
            n => mixed.push(format!("f{i}: [{}]", (0..n).map(|k| format!("x{i}_{k} as f32")).collect::<Vec<_>>().join(", "))),
        }
        for (k, part) in parts.iter().enumerate() {
            names.push(format!("steps(seen.{part})"));
            _ = writeln!(text, "    let x{i}_{k} = a.{part} as f64 * p[0] + b.{part} as f64 * p[1] + c.{part} as f64 * p[2]\n    is_unsure |= is_near_a_step(x{i}_{k})");
        }
    }
    _ = writeln!(text, "    (Seen{seed} {{ {} }}, is_unsure)\n}}\n", mixed.join(", "));
    names
}

fn lead(m: &mut Maker, k: &str, x: &str) -> String {
    let (times, most, less, taps) = (1 + m.dice.below(3), m.dice.below(60), m.dice.below(6), 2 + m.dice.below(6));
    match m.dice.below(6) {
        0 | 1 => {
            m.line(&format!("let i: u32 = ({k}) % 24"));
            m.line(&format!("let (i0, i1, i2) = (listed[i * {times}], listed[i * {times} + 1], listed[i * {times} + 2])"));
            m.line(&format!("let led: u32 = marks[i0 % {MARKS}].tone ^ marks[i1 % {MARKS}].next *% 31 ^ marks[i2 % {MARKS}].tone >> 3"));
            "led".into()
        }
        2 | 3 => {
            let of = *m.dice.of(&["values[at]", "values[at] ^ listed[at.min(95)]", "textAT(small, at % 9, 1)", "wholeAT(numbers, at.min(5), 2, 1)"]);
            m.line("var led: u32 = 0");
            m.line(&format!("for tap in 0u32..{taps} {{"));
            m.line(&format!("    let at: u32 = min(max(({x}) +% tap, {less}) - {less}, {most})"));
            m.line(&format!("    led = led *% 31 +% {of}"));
            m.line("}");
            "led".into()
        }
        _ => "0".into(),
    }
}

fn level(dice: &mut Dice, m: &mut Maker) -> String {
    let (by, taps) = (1 + dice.below(9), 1 + dice.below(6));
    match dice.below(8) {
        0 => format!("random(n +% {by})"),
        1 => format!("random(c.instance *% {by} ^ n)"),
        2 => format!("values[(c.instance *% {by} ^ n) % 256]"),
        3 => format!("marks[marks[c.instance % {MARKS}].next].tone ^ n"),
        4 | 5 => {
            m.line("var led: u32 = n");
            m.line(&format!("for tap in 0u32..{taps} + c.instance % 3 {{"));
            m.line(&format!("    led = led *% 31 +% values[(c.instance *% {by} +% tap) % 256]"));
            m.line(&format!("    if led % 8 < {} {{ led ^= listed[tap] }} else {{ led +%= marks[led % {MARKS}].tone }}", 1 + by));
            m.line("}");
            "led".into()
        }
        6 => format!("if c.vertex < {by} {{ n }} else {{ random(n) }}"),
        _ => format!("random(c.vertex / 3 +% {by})"),
    }
}

fn vertex(dice: &mut Dice, seed: u64, i: usize, helpers: usize, is_plain: bool, text: &mut String) -> Function {
    let name = format!("vert{seed}_{i}");
    let params = params(dice, &["n", "extent", "deep", "values", "small", "tall", "numbers", "places", "listed", "marks"]);
    let kept = ["c.vertex", "c.instance", "n"].map(String::from);
    let spread = if dice.one_in(4) { "VALUE" } else { "random((VALUE) +% c.vertex)" };
    let deep = if is_plain { format!("[..random_place({spread}, extent).xy, deep, 1.0]") } else { format!("random_place({spread}, extent)") };
    let leaves = vec![format!("return put{seed}(VALUE, g, {deep}, extent)")];
    let is_lean = dice.one_in(2);
    let many = if is_lean { 0 } else { 1 + dice.below(8) };
    let mut m = Maker::for_a_picture(dice, seed, helpers, &["here"], &kept, leaves);
    let level = level(&mut Dice((seed * 8 + i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)), &mut m);
    m.line(&format!("let g: u32 = {level}"));
    m.line("var here: u32 = c.vertex *% 2654435769 ^ n +% c.instance *% 40503");
    m.statements(many);
    let first = lead(&mut m, "c.vertex / 3", "c.vertex");
    let h = if is_lean { "random(here)".into() } else { m.value(2) };
    m.line(&format!("let h: u32 = {h} ^ {first}"));
    let place = match m.dice.below(12) {
        0 | 1 => "places[c.vertex]".into(),
        2 | 3 => "places[listed[c.instance * 24 + c.vertex]]".into(),
        4 => "places[h % places.len as u32]".into(),
        5 => "places[h.min(places.len as u32 - 1)]".into(),
        6 => "if h % 64 < places.len as u32 { places[h % 64] } else { random_place(h, extent) }".into(),
        7 => "random_place(h, extent)".into(),
        8 => format!("[..marks[c.vertex % {MARKS}].place, marks[c.vertex % {MARKS}].deep, marks[c.vertex % {MARKS}].wide]"),
        9 => format!("[..marks[marks[c.vertex % {MARKS}].next].place, marks[c.vertex % {MARKS}].deep, 1.0]"),
        _ => "[(c.vertex & 1) as f32 * extent.x, (c.vertex >> 1 & 1) as f32 * extent.y, deep, 1.0]".into(),
    };
    m.line(&format!("var place: [f32; 4] = {place}"));
    if is_plain {
        m.line("place.w = 1.0");
    }
    if is_plain || m.dice.one_in(2) {
        m.line("place.z = deep");
    }
    if m.dice.one_in(2) {
        m.line("place.x += (c.instance * 3) as f32");
    }
    m.line(&format!("put{seed}(h, g, place, extent)"));
    let made = m.text;
    let params = used_and_some_unread(dice, params, &made);
    _ = writeln!(text, "VERTEX\nfn {name}AT(c: Corner, {}) -> Placed<Seen{seed}> {{\n{}}}\n", typed(&params), made);
    Function { name, params, sheet: 0 }
}

fn fragment(dice: &mut Dice, seed: u64, i: usize, helpers: usize, names: &[String], sheets: &[Sheet], text: &mut String) -> Function {
    let name = format!("frag{seed}_{i}");
    let sheet = i % sheets.len();
    let s = &sheets[sheet];
    let sets_far = s.has_far && dice.one_in(4);
    let is_some = dice.one_in(2);
    let mut kinds = vec![];
    for f in &s.formats {
        kinds.push(match *f {
            "Number" => ("u32", "H"),
            "Numbers" => ("[u32; 4]", "words(H)"),
            _ if dice.one_in(3) => ("[f32; 3]", "hues(H)"),
            _ => ("[f32; 4]", "tone(H)"),
        });
    }
    let is_one = kinds.len() == 1 && !sets_far;
    let of = |k: usize| kinds[k].1.replace('H', &if k == 0 { "h".into() } else { format!("random(h +% {k})") });
    let (kind, made) = if is_one {
        let k = if kinds[0].0 == "u32" { ("[u32; 4]", "words(h)".into()) } else { (kinds[0].0, of(0)) };
        kinds[0].0 = k.0;
        (k.0.to_string(), k.1)
    } else {
        let far = |t: &str| if sets_far { format!(", far: {t}") } else { String::new() };
        let all: Vec<String> = kinds.iter().enumerate().map(|(k, t)| format!("c{k}: {}", t.0)).collect();
        _ = writeln!(text, "struct Out{seed}_{i} {{ {}{} }}\n", all.join(", "), far("shader.Depth"));
        let all: Vec<String> = (0..kinds.len()).map(|k| format!("c{k}: {}", of(k))).collect();
        (format!("Out{seed}_{i}"), format!("Out{seed}_{i} {{ {}{} }}", all.join(", "), far("shader.Depth { value: (h >> 5 & 63) as f32 / 64.0 }")))
    };
    _ = writeln!(text, "fn out{seed}_{i}(h: u32) -> {kind} {{ {made} }}\n");
    _ = writeln!(text, "fn told{seed}_{i}(o: {kind}) -> Shade {{\n    var s = Shade {{ colors: [[0.0; 4]; 4], words: [[0; 4]; 4], far: None }}");
    for (k, t) in kinds.iter().enumerate() {
        let from = if is_one { "o".into() } else { format!("o.c{k}") };
        _ = match t.0 {
            "u32" => writeln!(text, "    s.words[{k}] = [{from}, 0, 0, 0]"),
            "[u32; 4]" => writeln!(text, "    s.words[{k}] = {from}"),
            "[f32; 3]" => writeln!(text, "    s.colors[{k}] = [..{from}, 1.0]"),
            _ => writeln!(text, "    s.colors[{k}] = {from}"),
        };
    }
    _ = writeln!(text, "{}    s\n}}\n", if sets_far { "    s.far = Some(o.far.value)\n" } else { "" });
    let given = params(dice, &["n", "at", "tint", "thin", "values", "small", "tall", "numbers", "listed", "marks", "deeps"]);
    let all = |t: String| if is_some { format!("Some({t})") } else { t };
    let mut leaves = vec![format!("return {}", all(format!("out{seed}_{i}(VALUE)")))];
    if is_some {
        leaves.push("return None".into());
    }
    let mut kept: Vec<String> = ["x", "y", "n", "front", "((tint.y * 4.0) as u32)", "((thin.z * 8.0) as u32)"].map(String::from).to_vec();
    kept.extend((0..names.len()).map(|k| format!("s{k}")));
    let is_lean = dice.one_in(2);
    let many = if is_lean { 0 } else { 1 + dice.below(10) };
    let mut m = Maker::for_a_picture(dice, seed, helpers, &["here"], &kept, leaves);
    m.line("let (x, y) = (at.x as u32, at.y as u32)");
    m.line("let front: u32 = if at.is_front { 1 } else { 0 }");
    for (k, name) in names.iter().enumerate() {
        m.line(&format!("let s{k}: u32 = {name}"));
    }
    let led = lead(&mut m, "seen.k", "x");
    let first = match m.dice.below(11) {
        8 => "deepAT(deeps, x, y)".into(),
        9 => "deepAT(deeps, x / 2, y + 1)".into(),
        10 => "nearerAT(deeps, x, y, n & 63)".into(),
        0 => "values[seen.k]".into(),
        1 => format!("marks[seen.k % {MARKS}].tone"),
        2 => format!("marks[marks[seen.k % {MARKS}].next].next"),
        3 => "textAT(small, x, y)".into(),
        4 => "wholeAT(numbers, x, y, seen.k & 3)".into(),
        5 => "listed[(x + y * 32).min(listed.len as u32 - 1)]".into(),
        6 => "if seen.k < listed.len as u32 { listed[seen.k] } else { 7 }".into(),
        _ => "x *% 40503 ^ y".to_string(),
    };
    m.line(&format!("var here: u32 = random({first} ^ {led} ^ seen.k +% n)"));
    m.statements(many);
    let h = if is_lean { "s0".into() } else { m.value(2) };
    m.line(&all(format!("out{seed}_{i}(here ^ {h})")));
    let made = m.text;
    let given = used_and_some_unread(dice, given, &made);
    _ = writeln!(text, "FRAGMENT\nfn {name}AT(seen: Seen{seed}, {}) -> {} {{\n{}}}\n", typed(&given), if is_some { format!("{kind}?") } else { kind }, made);
    if is_some {
        _ = writeln!(text, "fn shaded{seed}_{i}(o: {}?) -> Shade? {{ if o is Some(o) {{ Some(told{seed}_{i}(o)) }} else {{ None }} }}\n", text_kind(is_one, kinds[0].0, seed, i));
    } else {
        _ = writeln!(text, "fn shaded{seed}_{i}(o: {}) -> Shade? {{ Some(told{seed}_{i}(o)) }}\n", text_kind(is_one, kinds[0].0, seed, i));
    }
    Function { name, params: given, sheet }
}

fn text_kind(is_one: bool, kind: &str, seed: u64, i: usize) -> String {
    if is_one { kind.into() } else { format!("Out{seed}_{i}") }
}

fn sheet(dice: &mut Dice) -> Sheet {
    let count = if dice.one_in(2) { 1 } else { 1 + dice.below(4) };
    let formats = (0..count).map(|_| *dice.of(&["Color", "Color", "Color", "Coverage", "Wide", "Exact", "Number", "Numbers"])).collect();
    Sheet { wide: *dice.of(&[8, 16, 13, 24, 1]), high: *dice.of(&[8, 16, 9, 20, 5]), formats, has_far: !dice.one_in(3) }
}

fn draw(dice: &mut Dice, sheets: &[Sheet], sheet: usize, vertices: usize, fragments: &[Function], drawn: &[usize], is_plain: bool) -> Draw {
    let s = &sheets[sheet];
    let is_mixed = !is_plain && s.formats.iter().any(|f| ["Color", "Coverage", "Wide"].contains(f));
    let own: Vec<usize> = (0..fragments.len()).filter(|f| fragments[*f].sheet == sheet).collect();
    let mut pictures = vec![];
    let mut numbered = vec![Seen::Tile(0), Seen::Tile(1)];
    for from in drawn.iter().filter(|d| **d != sheet) {
        for (l, f) in sheets[*from].formats.iter().enumerate() {
            if is_whole(f) { &mut numbered } else { &mut pictures }.push(Seen::Of(*from, l));
        }
    }
    let mut picture = |dice: &mut Dice| if pictures.is_empty() || dice.one_in(2) { Seen::Tile(dice.below(TILES.len())) } else { *dice.of(&pictures) };
    let seen = [picture(dice), picture(dice)];
    let deeps: Vec<usize> = drawn.iter().copied().filter(|d| *d != sheet && sheets[*d].has_far).collect();
    let (vertex, fragment) = (dice.below(vertices), *dice.of(&own));
    let turns = if dice.one_in(2) { 1 } else { 2 + dice.below(4) };
    let numbers = [dice.next() >> 32, dice.next() >> 32];
    let (deep, corners, copies) = (dice.below(65), 3 + dice.below(10), 1 + dice.below(4));
    let shape = *dice.of(&["Triangles", "Strip"]);
    let lavapipe_takes_them_for_a_rectangle = shape == "Triangles" && corners / 3 == 3;
    let vertices = if lavapipe_takes_them_for_a_rectangle { 12 } else { corners };
    Draw {
        vertex,
        fragment,
        turns,
        numbers,
        deep,
        vertices,
        copies,
        shape,
        blend: if is_mixed { dice.of(&["Replace", "Over", "Add", "Premultiplied"]) } else { "Replace" },
        depth: dice.of(&["Writes", "Writes", "Compares", "Ignores"]),
        culls: dice.one_in(4),
        buffers: [(); 5].map(|_| dice.below(EACH_KIND)),
        changing: dice.below(13),
        pictures: seen,
        numbered: *dice.of(&numbered),
        deeps: if deeps.is_empty() { None } else { Some(*dice.of(&deeps)) },
    }
}

fn steps(dice: &mut Dice, sheets: &[Sheet], vertices: usize, fragments: &[Function], is_plain: bool) -> Vec<Step> {
    const LEVELS: [&str; 4] = ["0.0", "1.0", "0.2", "0.6"];
    let mut all = vec![];
    let mut drawn: Vec<usize> = vec![];
    for k in 0..sheets.len() + dice.below(3) {
        if k > 0 && dice.one_in(3) {
            all.push(match dice.below(2) {
                0 => Step::Stir { which: dice.below(EACH_KIND), by: dice.next() >> 32 },
                _ => Step::Shift { which: dice.below(EACH_KIND), by: dice.below(5) },
            });
        }
        let sheet = if k < sheets.len() { k } else { dice.below(sheets.len()) };
        let has_whole = sheets[sheet].formats.iter().any(|f| is_whole(f));
        let clears = (!drawn.contains(&sheet) || dice.one_in(3)).then(|| [(); 4].map(|_| LEVELS[dice.below(if has_whole { 2 } else { 4 })]));
        let area = dice.one_in(4).then(|| {
            let (x, y) = (dice.below(sheets[sheet].wide), dice.below(sheets[sheet].high));
            [x, y, 1 + dice.below(sheets[sheet].wide - x), 1 + dice.below(sheets[sheet].high - y)]
        });
        let mut draws: Vec<Draw> = vec![];
        for _ in 0..1 + dice.below(5) {
            draws.push(draw(dice, sheets, sheet, vertices, fragments, &drawn, is_plain));
        }
        let is_far = sheets[sheet].has_far && drawn.contains(&sheet) && dice.one_in(3);
        all.push(Step::Pass { sheet, is_far, clears, area, draws });
        if !drawn.contains(&sheet) {
            drawn.push(sheet);
        }
    }
    all
}

fn given(d: &Draw, f: &Function, is_vertex: bool, on_card: bool, s: &Sheet) -> String {
    const KINDS: [&str; 5] = ["values", "places", "listed", "marks", "none"];
    let mut all = vec![];
    for p in &f.params {
        all.push(match *p {
            "n" => format!("{}u32 +% t", d.numbers[usize::from(!is_vertex)]),
            "extent" => format!("[{}.0, {}.0]", s.wide, s.high),
            "deep" => format!("{:?}", d.deep as f32 / 64.0),
            "tint" => format!("[0.5, t as f32 * 0.5, {:?}, 1.0]", d.deep as f32 / 8.0),
            "thin" => format!("[t as f32, 0.25, {:?}]", d.deep as f32 / 8.0),
            "deeps" => match (d.deeps, on_card) {
                (Some(s), true) => format!("far{s}"),
                (Some(s), false) => format!("Deeps {{ wide: own{s}.wide as u32, high: own{s}.high as u32, all: own{s}.far }}"),
                (None, true) => "level".into(),
                (None, false) => "Deeps { wide: 3, high: 2, all: [0.5; 6] }".into(),
            },
            "at" if on_card => continue,
            "at" => "at".into(),
            "small" | "tall" => {
                let i = usize::from(*p == "tall");
                match (d.pictures[i], on_card) {
                    (Seen::Tile(k), true) if d.changing == 10 + i => format!("skins[(t as usize + {k}) % {}]", TILES.len()),
                    (Seen::Tile(k), false) if d.changing == 10 + i => {
                        let of = |f: fn(&(usize, usize)) -> usize| TILES.iter().map(|t| f(t).to_string()).collect::<Vec<_>>().join(", ");
                        format!("Listed {{ wide: [{}][(t as usize + {k}) % {n}], high: [{}][(t as usize + {k}) % {n}], all: tiles[(t as usize + {k}) % {n}] }}", of(|t| t.0), of(|t| t.1), n = TILES.len())
                    }
                    (Seen::Tile(k), true) => format!("skins[{k}]"),
                    (Seen::Tile(k), false) => format!("Listed {{ wide: {}, high: {}, all: tiles[{k}] }}", TILES[k].0, TILES[k].1),
                    (Seen::Of(s, l), true) => format!("sheet{s}[{l}]"),
                    (Seen::Of(s, l), false) => format!("Listed {{ wide: own{s}.wide as u32, high: own{s}.high as u32, all: as_listed(own{s}.layers[{l}]) }}"),
                }
            }
            "numbers" => match (d.numbered, on_card) {
                (Seen::Tile(k), true) if d.changing == 12 => format!("counted[(t as usize + {k}) % 2]"),
                (Seen::Tile(k), false) if d.changing == 12 => format!("Counted {{ wide: 6, high: 4, all: counts[(t as usize + {k}) % 2] }}"),
                (Seen::Tile(k), true) => format!("counted[{k}]"),
                (Seen::Tile(k), false) => format!("Counted {{ wide: 6, high: 4, all: counts[{k}] }}"),
                (Seen::Of(s, l), true) => format!("sheet{s}[{l}]"),
                (Seen::Of(s, l), false) => format!("Counted {{ wide: own{s}.wide as u32, high: own{s}.high as u32, all: as_counted(own{s}.layers[{l}]) }}"),
            },
            name => {
                let k = KINDS.iter().position(|k| *k == name).unwrap();
                let at = if d.changing == k { format!("(t as usize + {}) % {EACH_KIND}", d.buffers[k]) } else { d.buffers[k].to_string() };
                format!("{}{name}[{at}]", if on_card { "" } else { "own_" })
            }
        });
    }
    all.join(", ")
}

pub fn program(first: u64, count: u64, package: &str) -> String {
    let mut text = format!(
        "use gpu.Mesh\nuse {package} as card\nuse {package}.{{Buffer, Format, Gpu, Pass, Reading, Texture}}\nuse std.c.Foreign\nuse std.shader\nuse std.shader.{{At, Blend, Corner, Flat, Numbers, Picture, Pixel, Placed, Shadow, Shape}}\n\n{}\n",
        include_str!("../data/scenes.dream")
    );
    let mut runs = String::new();
    for seed in first..first + count {
        let mut dice = Dice(seed.wrapping_mul(0x2545_f491_4f6c_dd1d));
        let mut made = String::new();
        scene(&mut dice, seed, &mut made);
        text += &made;
        _ = writeln!(runs, "    scene{seed}(gpu)");
    }
    let asked = if package == "gpu.vulkan" { "    if !gpu.name().contains(\"llvmpipe\") {\n        Out.println(\"skipped: random scenes are drawn by lavapipe alone, this is {gpu.name()}\")\n        return\n    }\n" } else { "" };
    text + &format!("fn main()\n    needs Foreign, Out, Alloc\n{{\n    let gpu = Gpu.open() else {{\n        Out.println(\"skipped: this machine has no GPU\")\n        return\n    }}\n    defer gpu.close()\n{asked}{runs}}}\n")
}

fn both(text: &str) -> String {
    let there = text.replace("AT(", "(").replace("VERTEX", "@shader.vertex").replace("FRAGMENT", "@shader.fragment").replace("PICTURE", "Picture").replace("NUMBERS", "Numbers").replace("SHADOW", "Shadow");
    let here = text.replace("VERTEX\n", "").replace("FRAGMENT\n", "").replace("AT(", "_here(").replace("PICTURE", "Listed").replace("NUMBERS", "Counted").replace("SHADOW", "Deeps");
    there + &here
}

fn scene(dice: &mut Dice, seed: u64, text: &mut String) {
    let is_plain = dice.one_in(3);
    let mut twice = String::new();
    let helpers = helpers_of(dice, seed, &mut twice);
    let names = seen_by(dice, seed, is_plain, text);
    let sheets: Vec<Sheet> = (0..1 + dice.below(2)).map(|_| sheet(dice)).collect();
    let vertices: Vec<Function> = (0..1 + dice.below(2)).map(|i| vertex(dice, seed, i, helpers, is_plain, &mut twice)).collect();
    let mut fragments = vec![];
    for i in 0..sheets.len() * (1 + dice.below(2)) {
        let mut own = String::new();
        fragments.push(fragment(dice, seed, i, helpers, &names, &sheets, &mut own));
        let (once, function) = own.split_once("FRAGMENT\n").unwrap();
        let (function, after) = function.split_once("\n}\n").unwrap();
        *text += once;
        *text += after;
        twice += &format!("FRAGMENT\n{function}\n}}\n\n");
    }
    *text += &both(&twice);
    let steps = steps(dice, &sheets, vertices.len(), &fragments, is_plain);
    _ = writeln!(text, "fn scene{seed}(gpu: Gpu)\n    needs Foreign, Out, Alloc\n{{");
    *text += &made_before(seed, &sheets);
    let last: Vec<usize> = (0..sheets.len()).map(|s| steps.iter().rposition(|t| matches!(t, Step::Pass { sheet, .. } if *sheet == s)).unwrap()).collect();
    let mut on_card = String::from("    let list = gpu.begin()\n");
    let mut here = String::new();
    let mut later = String::new();
    let mut only_depths_before = false;
    for (i, step) in steps.iter().enumerate() {
        match step {
            Step::Stir { which, by } => {
                _ = writeln!(on_card, "    var work = list.compute()\n    work.run(stirred.with(mut values[{which}], {by}))\n    let list = work.end()");
                _ = writeln!(here, "    for mut x in mut own_values[{which}] {{ x = random(x +% {by}) }}");
            }
            Step::Shift { which, by } => {
                _ = writeln!(on_card, "    var work = list.compute()\n    work.run(shifted.with(mut places[{which}], {by}.0))\n    let list = work.end()");
                _ = writeln!(here, "    for mut p in mut own_places[{which}] {{ p.x += {by}.0 }}");
            }
            Step::Pass { sheet, is_far, clears, area, draws } => {
                let s = &sheets[*sheet];
                let blended = s.formats.iter().filter(|f| ["Color", "Coverage", "Wide"].contains(*f)).count();
                let lavapipe_blends_as_the_first = only_depths_before && !is_far && blended > 0 && blended < s.formats.len() && draws.iter().any(|d| d.blend != "Replace");
                if lavapipe_blends_as_the_first {
                    on_card += "    list.send()\n    let list = gpu.begin()\n";
                }
                only_depths_before = *is_far || only_depths_before && !lavapipe_blends_as_the_first;
                let clear = clears.map_or("None".into(), |c| format!("Some([{}])", c.join(", ")));
                let far = if clears.is_some() { "Some(1.0)" } else { "None" };
                let pass = match (s.formats.len(), s.has_far) {
                    _ if *is_far => format!("draw_depth(far{sheet}, clear: {far})"),
                    (1, false) => format!("draw(sheet{sheet}[0], clear: {clear})"),
                    (1, true) => format!("draw_with(sheet{sheet}[0], far{sheet}, clear: {clear}, clear_depth: {far})"),
                    (n, has_far) => {
                        let all: Vec<String> = (0..n).map(|l| format!("sheet{sheet}[{l}]")).collect();
                        format!("draw_all([{}], depth: {}, clear: {clear}, clear_depth: {far})", all.join(", "), if has_far { format!("Some(far{sheet})") } else { "None".into() })
                    }
                };
                _ = writeln!(on_card, "    var pass = list.{pass}");
                _ = writeln!(here, "    begin(mut own{sheet}, {}, {})\n    own{sheet}.is_far = {is_far}", if *is_far { "None" } else { &clear }, if s.has_far { far } else { "None" });
                if let Some([x, y, w, h]) = area {
                    _ = writeln!(on_card, "    pass.only_in({x}, {y}, {w}, {h})");
                    _ = writeln!(here, "    own{sheet}.area = [{x}, {y}, {w}, {h}]");
                }
                let seen = draws.iter().flat_map(|d| d.pictures.iter().chain([&d.numbered]).filter_map(|p| if let Seen::Of(s, _) = p { Some(*s) } else { None }).chain(d.deeps));
                for from in seen.filter(|from| is_plain && last[*from] > i).collect::<std::collections::BTreeSet<_>>() {
                    _ = writeln!(here, "    if unknown_in(own{from}) > 0 {{ own{sheet}.is_lost = true }}");
                }
                for d in draws.iter().filter(|_| *is_far) {
                    let v = &vertices[d.vertex];
                    let how = format!("shape: {}, culls: {}", d.shape, d.culls);
                    _ = writeln!(on_card, "    for t in 0u32..{} {{\n        pass.paint_depth({}.with({}), {}, copies: {}, {how})\n    }}", d.turns, v.name, given(d, v, true, true, s), d.vertices, d.copies);
                    _ = writeln!(
                        here,
                        "    for t in 0u32..{} {{\n        draw_here(mut own{sheet}, How {{ vertices: {}, copies: {}, blend: Replace, depth: Writes, {how} }}, |c| {}_here(c, {}), between{seed}, |_seen, _at| Some(NO_SHADE))\n    }}",
                        d.turns,
                        d.vertices,
                        d.copies,
                        v.name,
                        given(d, v, true, false, s)
                    );
                }
                for d in draws.iter().filter(|_| !*is_far) {
                    let (v, f) = (&vertices[d.vertex], &fragments[d.fragment]);
                    let number = f.name.split_once('_').unwrap().1;
                    let how = format!("shape: {}, blend: {}, depth: {}, culls: {}", d.shape, d.blend, d.depth, d.culls);
                    _ = writeln!(on_card, "    for t in 0u32..{} {{\n        pass.paint({}.with({}), {}.with({}), {}, copies: {}, {how})\n    }}", d.turns, v.name, given(d, v, true, true, s), f.name, given(d, f, false, true, s), d.vertices, d.copies);
                    _ = writeln!(
                        here,
                        "    for t in 0u32..{} {{\n        draw_here(mut own{sheet}, How {{ vertices: {}, copies: {}, {how} }}, |c| {}_here(c, {}), between{seed}, |seen, at| shaded{seed}_{number}({}_here(seen, {})))\n    }}",
                        d.turns,
                        d.vertices,
                        d.copies,
                        v.name,
                        given(d, v, true, false, s),
                        f.name,
                        given(d, f, false, false, s)
                    );
                }
                _ = writeln!(on_card, "    let list = pass.end()");
                if !is_plain || last[*sheet] == i {
                    let mut reads = String::from("    var work = list.compute()\n");
                    let mut asks = String::new();
                    for (l, f) in s.formats.iter().enumerate() {
                        let bytes = s.wide * s.high * bytes_of(f);
                        _ = writeln!(reads, "    let read{i}_{l} = work.read_texture(sheet{sheet}[{l}])");
                        _ = writeln!(asks, "    var bytes{i}_{l} = [0u8; {bytes}]\n    read{i}_{l}.take(mut bytes{i}_{l})\n    wrong += compare_layer(mut own{sheet}, {l}, bytes{i}_{l}, \"seed {seed}, step {i}, picture {sheet}.{l} ({f})\")");
                    }
                    if s.has_far {
                        _ = writeln!(reads, "    let read{i}_far = work.read_texture(far{sheet})");
                        _ = writeln!(asks, "    var bytes{i}_far = [0u8; {}]\n    read{i}_far.take(mut bytes{i}_far)\n    wrong += compare_far(mut own{sheet}, bytes{i}_far, \"seed {seed}, step {i}, depths {sheet}\")", s.wide * s.high * 4);
                    }
                    reads += "    let list = work.end()\n";
                    asks += &format!("    unknown += unknown_in(own{sheet})\n    all += {}\n    settle(mut own{sheet})\n", s.wide * s.high);
                    if is_plain { &mut later } else { &mut on_card }.push_str(&reads);
                    here += &asks;
                }
            }
        }
    }
    *text += &on_card;
    *text += &later;
    *text += "    list.send()\n    var (wrong, unknown, all) = (0usize, 0usize, 0usize)\n";
    *text += &here;
    let shaded: Vec<String> = (0..sheets.len()).map(|s| format!("own{s}.shaded")).collect();
    _ = writeln!(text, "    Out.println(\"seed {seed}: {{wrong}} wrong, {{unknown}} unknown of {{all}}, {{{}}} shaded\")\n}}\n", shaded.join(" + "));
}

fn bytes_of(format: &str) -> usize {
    match format {
        "Coverage" => 1,
        "Wide" => 8,
        "Exact" | "Numbers" => 16,
        _ => 4,
    }
}

fn made_before(seed: u64, sheets: &[Sheet]) -> String {
    let mut t = String::new();
    let size = format!("[{}.0, {}.0]", sheets[0].wide, sheets[0].high);
    let own = [
        ("values", "u32", format!("numbers_of({seed} * 2 + k as u32, 256)")),
        ("places", "[f32; 4]", format!("if ({seed} + k) % 3 == 0 {{ grid_of({seed} + k as u32, {PLACES}, {size}) }} else {{ places_of({seed} * 2 + k as u32, {PLACES}, {size}) }}")),
        ("listed", "u32", format!("numbers_of({seed} * 2 + 77 + k as u32, {LISTED}).iter().map(|x| x % {PLACES}).collect()")),
        ("marks", "Mark", format!("marks_of({seed} * 2 + k as u32, {MARKS})")),
    ];
    for (name, kind, made) in &own {
        _ = writeln!(t, "    var own_{name}: Vec<Vec<{kind}>> = []\n    var {name}: Vec<Buffer<{kind}>> = []\n    defer {{ for b in move {name} {{ b.close() }} }}\n    for k in 0..{EACH_KIND}usize {{\n        let all: Vec<{kind}> = {made}\n        {name}.push(gpu.buffer(all))\n        own_{name}.push(move all)\n    }}");
    }
    _ = writeln!(t, "    var tiles: Vec<Vec<u32>> = []\n    var skins: Vec<Texture> = []\n    defer {{ for s in move skins {{ s.close() }} }}");
    for (k, (w, h)) in TILES.iter().enumerate() {
        _ = writeln!(t, "    tiles.push(numbers_of({seed} * 4 + {k}, {}))\n    skins.push(gpu.texture({w}, {h}))\n    skins[{k}].write(0, 0, {w}, {h}, bytes_of(tiles[{k}]))", w * h);
    }
    _ = writeln!(t, "    var counts: Vec<Vec<[u32; 4]>> = []\n    var counted: Vec<Texture> = []\n    defer {{ for s in move counted {{ s.close() }} }}\n    for k in 0..2usize {{\n        counts.push(numbers_of({seed} * 2 + 5 + k as u32, 24).iter().map(|h| words(h)).collect())\n        counted.push(gpu.texture(6, 4, Numbers))\n        counted[k].write(0, 0, 6, 4, bytes_of_words(counts[k]))\n    }}");
    t += "    let level = gpu.texture(3, 2, Deep)\n    defer level.close()\n    gpu.begin().draw_depth(level, clear: Some(0.5)).end().send()\n";
    for (i, s) in sheets.iter().enumerate() {
        let all = s.formats.join(", ");
        _ = writeln!(t, "    var own{i} = sheet_of({}, {}, [{all}], {})\n    var sheet{i}: Vec<Texture> = []\n    defer {{ for s in move sheet{i} {{ s.close() }} }}", s.wide, s.high, s.has_far);
        for f in &s.formats {
            _ = writeln!(t, "    sheet{i}.push(gpu.texture({}, {}, {f}))", s.wide, s.high);
        }
        if s.has_far {
            _ = writeln!(t, "    let far{i} = gpu.texture({}, {}, Deep)\n    defer far{i}.close()", s.wide, s.high);
        }
    }
    t
}
