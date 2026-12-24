use dream_ast::Sheet;
use dream_base::SourceMap;
use std::time::Instant;

const TYPICAL: &str = include_str!("../../sema/testdata/typical.dream");

fn main() {
    let modules: usize = std::env::args().nth(1).map_or(800, |a| a.parse().unwrap());
    let rounds: usize = std::env::args().nth(2).map_or(5, |a| a.parse().unwrap());
    if let Some(n) = std::env::args().nth(3) {
        dream_base::par::set_threads(n.parse().unwrap());
    }
    let mut sm = SourceMap::default();
    let mut asts: Vec<Sheet> = vec![];
    let mut add = |name: String, text: String| {
        let id = sm.add(format!("{name}.dream"), name, text);
        let (ast, diags) = dream_parse::parse_file(id, sm.file(id));
        assert!(diags.is_empty(), "{}", diags[0].render(&sm, false));
        asts.push(ast.into());
    };
    add("main".into(), "fn main() {}\n".into());
    for i in 0..modules {
        add(format!("m{i}"), TYPICAL.into());
    }
    let lines = modules * TYPICAL.lines().count();
    for f in std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../std")).unwrap() {
        let path = f.unwrap().path();
        if path.extension().is_none_or(|e| e != "dream") {
            continue;
        }
        add(format!("std.{}", path.file_stem().unwrap().to_str().unwrap()), std::fs::read_to_string(&path).unwrap());
    }
    let failed = dream_expand::expand(&mut asts, &mut sm);
    assert!(failed.is_empty());
    let (program, diags) = dream_sema::check(&asts, &sm, Default::default());
    assert!(diags.is_empty(), "{}", diags[0].render(&sm, false));
    let mut best = f64::MAX;
    for _ in 0..rounds {
        let start = Instant::now();
        let diags = dream_borrow::check(&program);
        best = best.min(start.elapsed().as_secs_f64());
        assert!(diags.is_empty(), "{}", diags[0].render(&sm, false));
    }
    println!("{lines} lines in {:.1} ms, {:.2} M lines/s on {} threads", best * 1e3, lines as f64 / best / 1e6, dream_base::par::threads());
}
