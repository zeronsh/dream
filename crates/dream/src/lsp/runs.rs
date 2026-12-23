use super::text::{Lines, Units};
use dream_ast::{ItemKind, TokenKind};
use dream_base::json::Json;
use dream_base::{SourceMap, Span};
use std::path::Path;
use std::sync::Arc;

pub const COMMAND: &str = "dream.test";
const SEEDS: &str = "--seeds=1000";
const LONGEST_SAID: usize = 2000;
const HOWS: [(&str, &[&str]); 5] = [("run", &[]), ("fuzz", &["--fuzz"]), ("orders", &["--orders"]), ("seeds", &[SEEDS]), ("coverage", &["--coverage"])];
const ERROR: u32 = 1;
const HINT: u32 = 4;
const UNNECESSARY: u32 = 1;

pub fn arguments_for(how: &str) -> Option<&'static [&'static str]> {
    HOWS.iter().find(|h| h.0 == how).map(|h| h.1)
}

pub fn lenses(path: &Path, text: Arc<str>, units: Units) -> Json {
    let mut sources = SourceMap::default();
    let id = sources.add(path, "", text);
    let file = sources.file(id);
    let (ast, _) = dream_parse::parse_file(id, file);
    let lines = Lines::new(&file.text, units);
    let of = |s: Span| (s.lo - file.base) as usize..((s.hi - file.base) as usize).min(file.text.len());
    let shown = path.to_string_lossy();
    let mut out: Vec<Json> = vec![];
    let mut lens = |span: Span, title: &str, name: &str, how: &str| {
        let command = Json::object([("title", title.into()), ("command", COMMAND.into()), ("arguments", vec![Json::from(&*shown), name.into(), how.into()].into())]);
        out.push(Json::object([("range", lines.range(of(span))), ("command", command)]));
    };
    let mut is_first = true;
    for item in &ast.root {
        let it = &ast.items[*item];
        let ItemKind::Test { params, .. } = it.kind else { continue };
        let Some(tokens) = ast.tokens.get(it.tokens.range()).filter(|t| !t.is_empty()) else { continue };
        let Some(title) = tokens.iter().find(|t| t.kind == TokenKind::Str).map(|t| t.span()) else { continue };
        let name = file.text[of(title)].trim_matches('"').replace("\\\"", "\"");
        let body = &file.text[of(Span::new(tokens[0].lo, tokens[tokens.len() - 1].hi))];
        if is_first {
            lens(title, "run all", "", "run");
            lens(title, "coverage", "", "coverage");
            is_first = false;
        }
        lens(title, "run", &name, "run");
        if params.len > 0 {
            lens(title, "fuzz", &name, "fuzz");
        }
        if body.contains("every_order(") {
            lens(title, "all orders", &name, "orders");
        }
        if body.contains("each_seed(") {
            lens(title, "1000 seeds", &name, "seeds");
        }
    }
    out.into()
}

pub struct Results {
    pub said: String,
    pub worked: bool,
    pub found: Vec<Json>,
    pub all: Vec<Json>,
}

fn mark(path: &str, line: u32, end: u32, severity: u32, code: &str, message: &str, tag: bool) -> Json {
    let at = |line: u32, column: u32| Json::object([("line", line.into()), ("character", column.into())]);
    let range = Json::object([("start", at(line.saturating_sub(1), 0)), ("end", at(end, 0))]);
    let mut fields = vec![("path", path.into()), ("range", range), ("severity", severity.into()), ("code", code.into()), ("message", Json::from(message))];
    if tag {
        fields.push(("tags", vec![Json::from(UNNECESSARY)].into()));
    }
    Json::Object(fields.into_iter().map(|(n, x)| (n.to_owned(), x)).collect())
}

fn place_in(output: &str) -> Option<(String, u32)> {
    let words = output.split_whitespace().filter(|w| w.contains(".dream:"));
    words.filter_map(|w| {
        let (path, rest) = w.split_once(".dream:")?;
        let line = rest.split(':').next()?.trim_end_matches(|c: char| !c.is_ascii_digit()).parse().ok()?;
        Some((format!("{path}.dream"), line))
    }).next()
}

pub fn results(path: &Path, lines: &[String], problems: &str) -> Results {
    let own = path.to_string_lossy();
    let all: Vec<Json> = lines.iter().filter_map(|l| Json::parse(l).ok()).collect();
    let (mut passed, mut failed, mut found, mut notes) = (0, 0, vec![], vec![]);
    for x in &all {
        let name = x.get("test").text();
        let text = |field: &str| x.get(field).index().unwrap_or(0);
        if let (Some(name), Json::Bool(right)) = (name, x.get("passed")) {
            if *right {
                passed += 1;
                continue;
            }
            failed += 1;
            let output: String = x.get("output").text().unwrap_or("").chars().take(LONGEST_SAID).collect();
            let (path, line) = place_in(&output).unwrap_or((own.to_string(), 1));
            found.push(mark(&path, line, line, ERROR, "test", &format!("the test \"{name}\" fails\n{}", output.trim_end()), false));
        } else if let (Some(name), true) = (name, x.get("orders").index().is_some()) {
            let whole = if x.get("all") == &Json::Bool(true) { "all" } else { "the first" };
            notes.push(format!("{name}: {whole} {} orders are right", text("orders")));
        } else if let Some(file) = x.get("file").text() {
            for o in x.get("open").list() {
                let (line, end) = (o.get("line").index().unwrap_or(1), o.get("end_line").index().unwrap_or(1));
                let kind = o.get("kind").text().unwrap_or("");
                found.push(mark(file, line, end, HINT, "coverage", o.get("message").text().unwrap_or(""), matches!(kind, "lines" | "function")));
            }
        } else if !x.get("total").is_null() {
            let share = |of: &str| format!("{} of {}", x.at(&format!("total.{of}.done")).index().unwrap_or(0), x.at(&format!("total.{of}.all")).index().unwrap_or(0));
            let count = |of: &str| x.at(&format!("total.conditions.{of}")).index().unwrap_or(0);
            notes.push(format!("{} lines, {} branches; conditions: {} proven, {} tested, {} untested, {} assumed", share("lines"), share("branches"), count("proven"), count("tested"), count("untested"), count("assumed")));
        }
    }
    let worked = failed == 0 && passed > 0;
    let mut said = if passed + failed > 0 { format!("{passed} passed, {failed} failed") } else { format!("the tests did not run\n{}", problems.chars().take(LONGEST_SAID).collect::<String>()) };
    notes.iter().for_each(|n| said += &format!("\n{n}"));
    Results { said, worked, found, all }
}
