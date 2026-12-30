use dream_base::located::Located;
use crate::cli::{Options, Style};
use crate::frontend::Checked;
use crate::fallback::in_a_line;
use crate::{diagnostics, packages, process, space};
use dream_base::crash;
use dream_base::{Span, render::json_string};
use dream_index::{Cause, Index, Step, Thing};
use dream_thir::{DefId, DefKind};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const MOST_SHOWN: usize = 20;
const BROKEN: &str = "DREAM_QUERY_BROKEN";

struct Answer {
    title: String,
    place: Option<Span>,
    lists: Vec<(&'static str, Vec<Entry>)>,
}
struct Entry {
    span: Option<Span>,
    text: String,
}

pub fn place(ix: &Index, span: Span) -> String {
    ix.sources.loc(span.lo).map_or(String::new(), |at| format!("{}:{}:{}", near(&at.file.path).display(), at.line, at.col))
}
fn near(path: &Path) -> &Path {
    std::env::current_dir().ok().and_then(|here| path.strip_prefix(here).ok()).unwrap_or(path)
}
fn line_of(ix: &Index, span: Span) -> String {
    ix.sources.loc(span.lo).and_then(|at| at.file.text.lines().nth(at.line as usize - 1)).unwrap_or("").trim().to_owned()
}
fn name(ix: &Index, d: DefId) -> String {
    let p = ix.program;
    let parent = p.defs[d].parent;
    if parent.is_none() {
        return p.defs[d].name.to_string();
    }
    match p.impls.get(&parent) {
        Some(i) => format!("{}.{}", ix.head(i.ty), p.defs[d].name),
        None if p.defs[parent].kind == DefKind::Module => p.defs[d].name.to_string(),
        None => format!("{}.{}", p.defs[parent].name, p.defs[d].name),
    }
}

fn chain(ix: &Index, what: &str, steps: &[Step]) -> Vec<Entry> {
    let text = |s: &Step| {
        let by = name(ix, s.by);
        match &s.cause {
            Cause::Calls(d) => format!("{by} calls {}", name(ix, *d)),
            Cause::Allocates(thing) => format!("{by} makes {thing}"),
            Cause::Fails => format!("{by} fails with {what}"),
        }
    };
    steps.iter().map(|s| Entry { span: Some(s.span), text: text(s) }).collect()
}

fn describe(ix: &Index, d: DefId) -> Answer {
    let p = ix.program;
    let def = &p.defs[d];
    let mut lists = vec![];
    let kind = def.kind;
    if matches!(kind, DefKind::Struct | DefKind::Enum | DefKind::Trait | DefKind::Service) {
        let members = ix.members_of(d).into_iter().map(|m| Entry { span: Some(p.defs[m].span), text: ix.header(m) }).collect();
        lists.push(("members", members));
        lists.push(("implements", ix.traits_of(d).into_iter().map(|t| Entry { span: None, text: t }).collect()));
    }
    let used = |uses: Vec<dream_index::Use>| {
        let mut out: Vec<Entry> = uses.into_iter().filter(|u| !ix.is_user(d) || u.by.is_none_or(|by| ix.is_user(by))).map(|u| Entry { span: Some(u.span), text: match (u.by, line_of(ix, u.span)) {
            (Some(by), line) if ix.program.defs[by].kind != DefKind::Impl => format!("in {}: {line}", name(ix, by)),
            (_, line) => line,
        } }).collect();
        out.dedup_by(|a, b| a.span == b.span);
        out
    };
    if kind == DefKind::Fn {
        lists.push(("callers", used(ix.callers(d))));
        let mut calls: Vec<DefId> = ix.calls(d).into_iter().filter(|u| ix.sources.text(u.span) == p.defs[u.def].name.as_str()).map(|u| u.def).collect();
        let mut seen = dream_base::FxHashSet::default();
        calls.retain(|c| seen.insert(*c));
        lists.push(("calls", calls.into_iter().map(|c| Entry { span: ix.is_user(c).then_some(p.defs[c].span), text: format!("{}: {}", name(ix, c), ix.header(c)) }).collect()));
        if let Some(sig) = p.fns.get(&d) {
            let explained = |what: &str, steps: Option<Vec<Step>>| chain(ix, what, &steps.unwrap_or_default()).into_iter().map(|e| Entry { text: format!("{what}: {}", e.text), ..e }).collect();
            for service in &sig.needs {
                let shown = p.ty_str(*service);
                lists.push(("why needs", explained(&shown, ix.why_needed(d, &shown))));
            }
            for error in &sig.fails {
                let shown = p.ty_str(*error);
                lists.push(("why fails", explained(&shown, ix.why_failing(d, &shown))));
            }
        }
    } else {
        lists.push(("uses", used(ix.uses_of(d))));
    }
    let title = match kind {
        DefKind::Module => format!("module {}", ix.path_and_program(d)),
        DefKind::Struct | DefKind::Enum => ix.declaration(d),
        _ => match name(ix, d) {
            n if n.contains('.') => format!("{}  [{}]", ix.header(d), n.rsplit_once('.').unwrap().0),
            _ => ix.header(d),
        },
    };
    Answer { title, place: ix.item(d).map(|_| def.span), lists }
}

fn describe_thing(ix: &Index, thing: Thing, span: Span) -> Answer {
    let p = ix.program;
    match thing {
        Thing::Def(d) => describe(ix, d),
        Thing::Local { owner, local } => {
            let l = &p.body(owner).unwrap().locals[local];
            let uses = ix.uses_of_local(owner, local).into_iter().map(|s| Entry { span: Some(s), text: line_of(ix, s) }).collect();
            Answer { title: format!("local {}: {}", l.name, p.ty_str(l.ty)), place: Some(l.span), lists: vec![("uses", uses)] }
        }
        Thing::Field { of, ty, .. } => Answer { title: format!("field {} of {}: {}", ix.sources.text(span), p.defs[of].name, p.ty_str(ty)), place: Some(p.defs[of].span), lists: vec![] },
        Thing::Value { ty } => {
            let text = ix.sources.text(span);
            let first = text.lines().next().unwrap_or("");
            let mark = if text.lines().count() > 1 { " .." } else { "" };
            Answer { title: format!("`{first}{mark}`: {}", p.ty_str(ty)), place: Some(span), lists: vec![] }
        }
    }
}

impl Answer {
    fn text(&self, ix: &Index, most: usize) -> String {
        let mut out = self.title.clone() + "\n";
        if let Some(s) = self.place {
            out += &format!("  defined at {}\n", place(ix, s));
        }
        let mut last = "";
        for (what, entries) in self.lists.iter().filter(|l| !l.1.is_empty()) {
            if *what != last {
                out += &format!("  {what}:\n");
            }
            last = what;
            for e in entries.iter().take(most) {
                match e.span {
                    Some(s) => out += &format!("    {} {}\n", place(ix, s), e.text),
                    None => out += &format!("    {}\n", e.text),
                }
            }
            if entries.len() > most {
                out += &format!("    ... and {} more (`--all` shows them)\n", entries.len() - most);
            }
        }
        out
    }
    fn json(&self, ix: &Index) -> String {
        let at = |s: Span| {
            ix.sources.loc(s.lo).map_or(String::new(), |l| format!("\"file\":{},\"line\":{},\"column\":{}", json_string(&l.file.path.to_string_lossy()), l.line, l.col))
        };
        let mut out = format!("{{\"what\":{}", json_string(&self.title));
        if let Some(s) = self.place {
            out += &format!(",\"defined\":{{{}}}", at(s));
        }
        let mut names: Vec<&str> = self.lists.iter().map(|l| l.0).collect();
        names.dedup();
        for n in names {
            let entries: Vec<String> = self.lists.iter().filter(|l| l.0 == n).flat_map(|l| &l.1).map(|e| format!("{{{}\"text\":{}}}", e.span.map_or(String::new(), |s| at(s) + ","), json_string(&e.text))).collect();
            out += &format!(",{}:[{}]", json_string(&n.replace(' ', "_")), entries.join(","));
        }
        out + "}"
    }
}

fn split_position(wanted: &str) -> Option<(String, usize, Option<usize>)> {
    let (before, last) = wanted.rsplit_once(':')?;
    let last = last.parse().ok()?;
    match before.rsplit_once(':').and_then(|(file, line)| Some((file, line.parse().ok()?))) {
        Some((file, line)) => Some((file.to_owned(), line, Some(last))),
        None => Some((before.to_owned(), last, None)),
    }
}

fn root_around(file: &Path) -> Option<PathBuf> {
    let file = dream_base::system::whole(&file).ok()?;
    let main = file.ancestors().skip(1).take(6).flat_map(|d| [d.join("src/main.dream"), d.join("main.dream")]).find(|p| p.located().is_file());
    main.or(Some(file))
}

fn position(ix: &Index, wanted: &str) -> Option<Result<Vec<(Thing, Span)>, String>> {
    let (file, line, column) = split_position(wanted)?;
    let full = dream_base::system::whole(Path::new(&file)).ok();
    let short = file.trim_start_matches("./");
    let known = (0..ix.asts.len()).map(|i| ix.asts[i].file()).find(|f| {
        let path = &ix.sources.file(*f).path;
        path.ends_with(short) || full.is_some() && dream_base::system::whole(&path).ok() == full
    });
    let Some(f) = known else { return Some(Err(format!("`{file}` is not part of this program"))) };
    let f = ix.sources.file(f);
    let Some(text) = f.text.split('\n').nth(line.wrapping_sub(1)) else { return Some(Err(format!("{file} has {} lines", f.text.lines().count()))) };
    let start = f.base + (text.as_ptr() as usize - f.text.as_ptr() as usize) as u32;
    if let Some(column) = column {
        let at = start + (column.max(1) - 1).min(text.len()) as u32;
        let found = ix.at(at).map(|x| (x.thing, x.span));
        return Some(found.map(|x| vec![x]).ok_or_else(|| format!("nothing is known at {wanted}")));
    }
    let mut found: Vec<(Thing, Span)> = vec![];
    let mut at = start;
    while at < start + text.len() as u32 {
        match ix.at(at).filter(|x| !matches!(x.thing, Thing::Value { .. })) {
            Some(x) => {
                if !found.iter().any(|(t, _)| *t == x.thing) {
                    found.push((x.thing, x.span));
                }
                at = x.span.hi.max(at + 1);
            }
            None => at += 1,
        }
    }
    Some(if found.is_empty() { Err(format!("nothing is known on line {line} of {file}")) } else { Ok(found) })
}

pub fn run(o: &Options) -> Result<ExitCode, String> {
    let asked = o.words.iter().find_map(|w| split_position(w));
    let checked = match asked.filter(|(file, ..)| o.inputs.is_empty() && Path::new(file).is_file()) {
        Some((file, ..)) => {
            let within = |root: PathBuf| Checked::program(&space::with_target_of_place(Options { inputs: vec![root], ..o.clone() })?);
            let full = dream_base::system::whole(Path::new(&file)).ok();
            let holds_it = |c: &Checked| c.index().sources.files.iter().any(|f| dream_base::system::whole(&f.path).ok() == full);
            let space = dream_package::workspace::root_around(Path::new(&file).parent().unwrap_or(Path::new("")))?;
            let of_space = space.map(|s| within(packages::root_of(&s.0).to_owned())).transpose()?;
            match of_space.filter(holds_it) {
                Some(checked) => checked,
                None => {
                    let checked = within(root_around(Path::new(&file)).unwrap_or_else(|| PathBuf::from(&file)))?;
                    if holds_it(&checked) { checked } else { within(PathBuf::from(&file))? }
                }
            }
        }
        None => Checked::program_or_std(o)?,
    };
    let ix = checked.index();
    if o.words.is_empty() {
        return Err("`dream query` needs a name or FILE:LINE[:COLUMN], as in `dream query main.dream:3:9` or `dream query parse_line`".to_owned());
    }
    let is_json = o.diagnostics == Some(Style::Json);
    let most = if o.check_all { usize::MAX } else { MOST_SHOWN };
    let shown = |answers: Vec<Answer>| -> String {
        if is_json { answers.iter().map(|a| a.json(&ix)).collect::<Vec<_>>().join(",") } else { answers.iter().map(|a| a.text(&ix, most)).collect() }
    };
    let is_alone = o.words.len() == 1;
    let broken = std::env::var(BROKEN).unwrap_or_default();
    let is_broken = |k: usize| broken.lines().filter_map(|l| l.split_once(' ')).find(|(of, _)| of.parse() == Ok(k)).map(|(_, why)| format!("internal compiler error: {why}\n\n{}", diagnostics::whose_mistake()));
    let (mut told, mut failed, mut code) = (vec![], vec![], crate::EXIT_FAILURE);
    if !is_alone {
        ix.uses();
    }
    for (k, wanted) in o.words.iter().enumerate() {
        let answer = match is_broken(k) {
            Some(why) => {
                code = crate::EXIT_INTERNAL;
                Err(why)
            }
            None => {
                if !is_alone {
                    let before = broken.clone();
                    crash::on_crash(move |why| go_on_without(k, before, why));
                }
                let _within = crash::within(wanted, "query");
                answers(&ix, wanted).map(&shown)
            }
        };
        match answer {
            Ok(text) => told.push(text),
            Err(why) if is_alone => return Err(why),
            Err(why) if is_json => {
                told.push(format!("{{\"asked\":{},\"error\":{}}}", json_string(wanted), json_string(&why)));
                failed.push(why);
            }
            Err(why) => failed.push(format!("{wanted}: {why}")),
        }
    }
    drop(crash::last_resort());
    if is_json {
        println!("[{}]", told.join(","));
    } else {
        print!("{}", told.concat());
        failed.iter().for_each(|why| diagnostics::failure(why));
    }
    Ok(if failed.is_empty() { ExitCode::SUCCESS } else { ExitCode::from(code) })
}

fn go_on_without(k: usize, before: String, why: &str) {
    let mut command = Command::new(std::env::current_exe().unwrap_or_default());
    command.args(std::env::args_os().skip(1)).env(BROKEN, format!("{before}{k} {}\n", in_a_line(why)));
    process::go_on_as(&mut command);
    diagnostics::crashed(why);
    dream_base::system::leave(crate::EXIT_INTERNAL.into());
}

fn answers(ix: &Index, wanted: &str) -> Result<Vec<Answer>, String> {
    if let Some(found) = position(ix, wanted) {
        let found = found?;
        if let [(thing, span)] = found[..] {
            return Ok(vec![describe_thing(ix, thing, span)]);
        }
        return Ok(found.into_iter().map(|(thing, span)| Answer { lists: vec![], ..describe_thing(ix, thing, span) }).collect());
    }
    let mut found = ix.named(wanted);
    found.retain(|d| ix.program.defs[*d].kind != DefKind::Import);
    if found.iter().any(|d| ix.is_user(*d)) {
        found.retain(|d| ix.is_user(*d));
    } else {
        found.retain(|d| ix.is_public(*d) || ix.program.defs[*d].kind == DefKind::Module);
    }
    if found.is_empty() {
        let variable = locals(ix, wanted);
        if variable.is_empty() {
            return Err(format!("the program has no `{wanted}`; `dream api --search {wanted}` searches std too"));
        }
        return Ok(variable);
    }
    Ok(found.into_iter().take(MOST_SHOWN).map(|d| describe(ix, d)).collect())
}

fn locals(ix: &Index, wanted: &str) -> Vec<Answer> {
    let mut out = vec![];
    for d in ix.program.defs.ids().filter(|d| ix.is_user(*d)) {
        let Some(b) = ix.program.body(d) else { continue };
        for (local, l) in b.locals.iter_enumerated().filter(|(_, l)| l.name.as_str() == wanted) {
            out.push(describe_thing(ix, Thing::Local { owner: d, local }, l.span));
        }
    }
    out
}
