use dream_ast::Ast;
use dream_base::SourceMap;
use std::time::Instant;

const TYPICAL: &str = r#"struct Point { x: f64
    y: f64 }

enum Shape {
    Circle { at: Point, r: f64 }
    Rect { low: Point, high: Point }
    Empty
}

impl Shape {
    fn area(self) -> f64 {
        match self {
            Circle { r, .. } => 3.14159 * r * r
            Rect { low, high } => {
                let w = high.x - low.x
                let h = high.y - low.y
                w * h
            }
            Empty => 0
        }
    }
    fn contains(self, p: Point) -> bool {
        match self {
            Circle { at, r } => {
                let dx = p.x - at.x
                let dy = p.y - at.y
                dx * dx + dy * dy <= r * r
            }
            Rect { low, high } => low.x <= p.x && p.x <= high.x && low.y <= p.y && p.y <= high.y
            Empty => false
        }
    }
}

enum ParseError {
    BadNumber { at: usize }
    End
}

struct Cursor { text: str
    at: usize }

fn skip_spaces(mut c: Cursor) {
    while c.at < c.text.len && c.text[c.at] == b' ' { c.at += 1 }
}

fn number(mut c: Cursor) -> i64
    fails ParseError
{
    skip_spaces(mut c)
    if c.at >= c.text.len { fail End }
    let start = c.at
    var value = 0i64
    while c.at < c.text.len {
        let b = c.text[c.at]
        if b < b'0' || b > b'9' { break }
        value = value * 10 + (b - b'0') as i64
        c.at += 1
    }
    if c.at == start { fail BadNumber { at: start } }
    value
}

fn sum_all(text: str) -> i64
    fails ParseError
{
    var c = Cursor { text, at: 0 }
    var total = 0i64
    loop {
        skip_spaces(mut c)
        if c.at >= text.len { break }
        total += number(mut c)?
    }
    total
}

fn histogram(data: [u8]) -> [u32; 16] {
    var counts = [0u32; 16]
    for b in data { counts[(b >> 4) as usize] += 1 }
    counts
}

fn collect_long(words: [str], limit: usize) -> Vec<str>
    needs Alloc
{
    var out: Vec<str> = []
    for w in words {
        if w.len > limit { out.push(w) }
    }
    out.sort()
    out
}

fn describe(shapes: [Shape])
    needs Out
{
    for s in shapes {
        let name = match s { Circle { .. } => "circle", Rect { .. } => "rect", Empty => "empty" }
        Out.println("{name}: {s.area():.2}")
    }
    let total = shapes.iter().map(|s| s.area()).sum()
    Out.println("total {total}")
}

fn binary_search(xs: [i64], key: i64) -> Option<usize> {
    var lo = 0
    var hi = xs.len
    while lo < hi {
        let mid = lo + (hi - lo) / 2
        if xs[mid] == key { return Some(mid) }
        if xs[mid] < key { lo = mid + 1 } else { hi = mid }
    }
    None
}
"#;

fn main() {
    let modules: usize = std::env::args().nth(1).map_or(800, |a| a.parse().unwrap());
    let rounds: usize = std::env::args().nth(2).map_or(5, |a| a.parse().unwrap());
    if let Some(n) = std::env::args().nth(3) {
        dream_base::par::set_threads(n.parse().unwrap());
    }
    let mut sm = SourceMap::default();
    let mut asts: Vec<Ast> = vec![];
    let mut add = |name: String, text: String| {
        let id = sm.add(format!("{name}.dream"), name, text);
        let (ast, diags) = dream_parse::parse_file(id, sm.file(id));
        assert!(diags.is_empty(), "{}", diags[0].render(&sm, false));
        asts.push(ast);
    };
    add("main".into(), "fn main() {}\n".into());
    for i in 0..modules {
        add(format!("m{i}"), TYPICAL.into());
    }
    let lines = modules * TYPICAL.lines().count();
    for f in std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std")).unwrap() {
        let path = f.unwrap().path();
        add(format!("std.{}", path.file_stem().unwrap().to_str().unwrap()), std::fs::read_to_string(&path).unwrap());
    }
    let failed = dream_expand::expand(&mut asts, &sm);
    assert!(failed.is_empty());
    let mut best = f64::MAX;
    for _ in 0..rounds {
        let start = Instant::now();
        let (program, diags) = dream_sema::check(&asts, &sm, Default::default());
        best = best.min(start.elapsed().as_secs_f64());
        assert!(diags.is_empty(), "{}", diags[0].render(&sm, false));
        std::mem::forget(program);
    }
    println!("{lines} lines in {:.1} ms, {:.2} M lines/s on {} threads", best * 1e3, lines as f64 / best / 1e6, dream_base::par::threads());
}
