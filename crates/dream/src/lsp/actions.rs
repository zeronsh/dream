use super::text::{Position, range_of};
use super::Document;
use dream_base::json::Json;
use std::path::Path;

const LONGEST_SHOWN: usize = 40;

type Uri<'a> = &'a dyn Fn(&Path) -> Option<String>;

fn quoted(text: &str) -> String {
    let line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    let cut: String = line.chars().take(LONGEST_SHOWN).collect();
    if cut.len() < line.len() { format!("`{cut}…`") } else { format!("`{line}`") }
}

fn title(fix: &[Json]) -> String {
    let part = |e: &Json, name: &str| e.get(name).text().unwrap_or("").to_owned();
    match fix {
        [one] => match (&*part(one, "old"), &*part(one, "newText")) {
            ("", new) => format!("insert {}", quoted(new)),
            (old, "") => format!("remove {}", quoted(old)),
            (old, new) => format!("replace {} with {}", quoted(old), quoted(new)),
        },
        all => {
            let texts: Vec<String> = all.iter().map(|e| part(e, "newText")).filter(|t| !t.trim().is_empty()).map(|t| quoted(&t)).collect();
            if texts.is_empty() { "remove what is not needed".into() } else { format!("change to {}", texts.join(", ")) }
        }
    }
}

fn workspace_edit(edits: &[&Json], uri: Uri) -> Option<Json> {
    let mut files: Vec<(String, Json)> = vec![];
    for e in edits {
        let target = uri(Path::new(e.get("path").text()?))?;
        let edit = Json::object([("range", e.get("range").clone()), ("newText", e.get("newText").clone())]);
        match files.iter_mut().find(|f| f.0 == target) {
            Some((_, Json::List(list))) => list.push(edit),
            _ => files.push((target, Json::List(vec![edit]))),
        }
    }
    Some(Json::object([("changes", Json::Object(files))]))
}

fn span(e: &Json) -> Option<(Position, Position)> {
    range_of(e.get("range"))
}

fn together<'a>(fixes: impl Iterator<Item = &'a [Json]>) -> (usize, Vec<&'a Json>) {
    let mut chosen: Vec<&Json> = vec![];
    let mut count = 0;
    for fix in fixes {
        let clashes = |e: &Json| {
            chosen.iter().any(|c| {
                let (Some(a), Some(b)) = (span(c), span(e)) else { return true };
                c.get("path") == e.get("path") && (a.0 < b.1 && b.0 < a.1 || a.0 == b.0)
            })
        };
        if !fix.iter().any(clashes) {
            count += 1;
            chosen.extend(fix);
        }
    }
    (count, chosen)
}

pub fn for_range(found: &[Json], document: &Document, params: &Json, uri: Uri) -> Vec<Json> {
    let only = params.at("context.only");
    let wanted = |kind: &str| only.is_null() || only.list().iter().filter_map(Json::text).any(|o| kind == o || kind.strip_prefix(o).is_some_and(|rest| o.is_empty() || rest.starts_with('.')));
    let here = |d: &&Json| d.get("path").text().is_some_and(|p| Path::new(p) == document.path) && !d.get("fix").list().is_empty();
    let mut out = vec![];
    if let Some((from, to)) = range_of(params.get("range")).filter(|_| wanted("quickfix")) {
        for d in found.iter().filter(here).filter(|d| span(d).is_some_and(|(a, b)| a <= to && from <= b)) {
            let fix = d.get("fix").list();
            let Some(edit) = workspace_edit(&fix.iter().collect::<Vec<_>>(), uri) else { continue };
            let about = Json::object([("range", d.get("range").clone()), ("severity", d.get("severity").clone()), ("code", d.get("code").clone()), ("source", "dream".into()), ("message", d.get("message").clone())]);
            out.push(Json::object([("title", title(fix).into()), ("kind", "quickfix".into()), ("diagnostics", vec![about].into()), ("isPreferred", true.into()), ("edit", edit)]));
        }
    }
    let (count, edits) = together(found.iter().filter(here).map(|d| d.get("fix").list()));
    let asked = !only.is_null() && wanted("source.fixAll");
    if (asked && count > 0 || only.is_null() && count > 1)
        && let Some(edit) = workspace_edit(&edits, uri)
    {
        out.push(Json::object([("title", format!("apply all {count} suggested fixes").into()), ("kind", "source.fixAll".into()), ("edit", edit)]));
    }
    out
}
