use crate::verify::verify;
use crate::{Options, check, print};
use dream_ast::Ast;
use dream_base::{Diag, SourceMap};
use dream_thir::Program;
use std::sync::LazyLock;

struct Checked {
    sm: SourceMap,
    program: Program,
    diags: Vec<Diag>,
}

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

static STD: LazyLock<Vec<(String, String)>> = LazyLock::new(|| {
    programs("std").into_iter().map(|(path, text)| (format!("std.{}", std::path::Path::new(&path).file_stem().unwrap().to_str().unwrap()), text)).collect()
});

fn programs(dir: &str) -> Vec<(String, String)> {
    let mut files: Vec<_> = std::fs::read_dir(format!("{ROOT}/{dir}")).unwrap().map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    files.sort();
    files.iter().map(|p| (p.display().to_string(), std::fs::read_to_string(p).unwrap())).collect()
}

fn run(modules: &[(&str, &str)], options: Options) -> Checked {
    let mut sm = SourceMap::default();
    let mut asts: Vec<Ast> = vec![];
    let mut diags = vec![];
    for (name, text) in modules.iter().copied().chain(STD.iter().map(|(n, t)| (&n[..], &t[..]))) {
        let id = sm.add(format!("{name}.dream"), name, text);
        let (ast, d) = dream_parse::parse_file(id, sm.file(id));
        asts.push(ast);
        diags.extend(d);
    }
    diags.extend(dream_expand::expand(&mut asts, &sm));
    assert!(diags.is_empty(), "{}", render(&diags, &sm));
    let (program, diags) = check(&asts, &sm, options);
    Checked { sm, program, diags }
}

fn render(diags: &[Diag], sm: &SourceMap) -> String {
    diags.iter().map(|d| d.render(sm, false)).collect()
}

impl Checked {
    fn ok(self) -> Checked {
        assert!(self.diags.is_empty(), "{}", render(&self.diags, &self.sm));
        let wrong: Vec<Diag> = verify(&self.program).into_iter().map(|(span, msg)| Diag::error("THIR", span, msg)).collect();
        assert!(wrong.is_empty(), "{} problems\n{}", wrong.len(), render(&wrong[..wrong.len().min(60)], &self.sm));
        self
    }
    fn thir(&self) -> String {
        print::user_program(&self.program, &self.sm)
    }
}

#[test]
fn all_of_std() {
    run(&[("main", "fn main() {}")], Options { check_all: true, hashes: true }).ok();
}

#[test]
fn programs_and_examples() {
    for dir in ["tests/run", "examples"] {
        for (path, text) in programs(dir) {
            if path.ends_with("log_stats.dream") {
                continue;
            }
            println!("{path}");
            run(&[("main", &text)], Options::default()).ok();
        }
    }
}
