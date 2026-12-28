use crate::cli::Options;
use crate::process::{after_its_end, kill_group, memory_is_short, on_its_own, status_of};
use dream_ast::{ExprKind, StmtKind};
use dream_base::par::par_map;
use dream_base::{SourceMap, Span};
use std::collections::HashSet;
use std::ffi::OsString;
use std::fs::File;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Duration, Instant};

const AT_ONCE: usize = 4;
const LONGEST: Duration = Duration::from_secs(120);
const LEAST_WAIT: Duration = Duration::from_secs(2);
const MOST_COPIED: u64 = 32 << 20;
const BETWEEN_LOOKS: u32 = 64;
const DEFAULTS: [&str; 6] = ["{}", "0", "\"\"", "[]", "false", "None"];
const LEFT_OUT: [&str; 4] = [".dream", ".git", "target", "node_modules"];

type Edit = Vec<(Range<usize>, String)>;

struct Ran {
    status: Option<i32>,
    text: String,
}

enum Wanted {
    Says(String),
    Like(String),
    Status(i32),
}

struct Trial {
    places: Vec<PathBuf>,
    name: PathBuf,
    command: Vec<OsString>,
    wanted: Wanted,
    patience: Duration,
}

fn unless_forbidden<T>(done: std::io::Result<T>) -> std::io::Result<Option<T>> {
    match done {
        Err(e) if e.kind() == std::io::ErrorKind::PermissionDenied => Ok(None),
        done => done.map(Some),
    }
}

fn copy(from: &Path, to: &Path, scratch: &Path, room: &mut u64) -> std::io::Result<()> {
    std::fs::create_dir_all(to)?;
    let Some(entries) = unless_forbidden(std::fs::read_dir(from))? else { return Ok(()) };
    for entry in entries {
        let entry = entry?;
        let (kind, name) = (entry.file_type()?, entry.file_name());
        if kind.is_dir() && !LEFT_OUT.iter().any(|b| name == *b) && !dream_base::system::whole(&entry.path()).is_ok_and(|p| p == scratch) {
            copy(&entry.path(), &to.join(&name), scratch, room)?;
        } else if kind.is_file() {
            let size = entry.metadata()?.len();
            *room = room.checked_sub(size).ok_or_else(|| std::io::Error::other("the directory of the program is too large to copy: put the program into a directory of its own"))?;
            unless_forbidden(std::fs::copy(entry.path(), to.join(&name)))?;
        }
    }
    Ok(())
}

fn run_in(place: &Path, command: &[OsString], patience: Duration) -> Result<Ran, String> {
    let said = place.join(".said");
    let failed = |e: std::io::Error| format!("cannot run {}: {e}", command[0].display());
    let out = File::create(&said).map_err(failed)?;
    let mut c = Command::new(&command[0]);
    c.args(&command[1..]).current_dir(place).stdin(std::process::Stdio::null()).stdout(out.try_clone().map_err(failed)?).stderr(out);
    let mut child = dream_base::par::with_the_room_of_helpers(|| on_its_own(&mut c).spawn()).map_err(failed)?;
    let began = Instant::now();
    let mut looks = 0u32;
    let status = loop {
        if let Some(status) = child.try_wait().map_err(failed)? {
            break Some(status_of(status));
        }
        looks += 1;
        if began.elapsed() > patience || looks % BETWEEN_LOOKS == 0 && memory_is_short() {
            kill_group(&mut child);
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_micros(500));
    };
    let bytes = std::fs::read(&said).unwrap_or_default();
    Ok(Ran { status, text: String::from_utf8_lossy(&bytes).into_owned() })
}

fn essence(text: &str) -> Option<String> {
    text.lines().find_map(|l| {
        let l = l.trim();
        if let Some(i) = l.find("panic: ").or_else(|| l.find("undefined behaviour: ")).or_else(|| l.find("internal compiler error")) {
            let told = &l[i..];
            return Some(without_digits(told.rsplit_once(" at ").map_or(told, |t| t.0)));
        }
        let i = l.find("error E").or_else(|| l.find("error[E"))?;
        Some(without_digits(&l[i + "error ".len()..]).trim_start_matches(['E', ']', ':', ' ']).to_string())
    })
}

fn without_digits(text: &str) -> String {
    text.chars().filter(|c| !c.is_ascii_digit()).collect()
}

impl Wanted {
    fn holds(&self, r: &Ran) -> bool {
        match self {
            Wanted::Says(t) => r.text.contains(t.as_str()),
            Wanted::Like(t) => essence(&r.text).as_ref() == Some(t),
            Wanted::Status(s) => r.status == Some(*s) && essence(&r.text).is_none(),
        }
    }
}

impl Trial {
    fn fails(&self, k: usize, text: &str) -> bool {
        let place = &self.places[k];
        std::fs::write(place.join(&self.name), text).is_ok() && run_in(place, &self.command, self.patience).is_ok_and(|r| self.wanted.holds(&r))
    }

    fn first_that_fails(&self, texts: &[String]) -> Option<usize> {
        par_map(texts.len(), 1, |i| self.fails(i, &texts[i])).iter().position(|f| *f)
    }
}

fn with_comma(text: &str, r: Range<usize>) -> Range<usize> {
    let rest = &text[r.end..];
    let after = rest.trim_start();
    if let Some(more) = after.strip_prefix(',') {
        let more = more.strip_prefix(' ').unwrap_or(more);
        return r.start..text.len() - more.len();
    }
    let before = text[..r.start].trim_end();
    if before.ends_with(',') { before.len() - 1..r.end } else { r }
}

fn chunks(list: &[Range<usize>], out: &mut Vec<Edit>) {
    let mut n = list.len();
    while n > 0 {
        out.extend(list.chunks(n).map(|c| vec![(c[0].start..c[c.len() - 1].end, String::new())]));
        n /= 2;
    }
}

fn edits(text: &str) -> Option<Vec<Edit>> {
    let mut sources = SourceMap::default();
    let id = sources.add("reduced.dream", "reduced", text);
    let file = sources.file(id);
    let (ast, diags) = dream_parse::parse_file(id, file);
    if !diags.is_empty() {
        return None;
    }
    let at = |s: Span| (s.lo - file.base) as usize..(s.hi - file.base) as usize;
    let mut out: Vec<Edit> = vec![];
    let items: Vec<_> = ast.root.iter().map(|i| at(ast.items[*i].span)).collect();
    chunks(&items, &mut out);
    out.extend(ast.items.iter().map(|i| vec![(at(i.span), String::new())]));
    let written: Vec<Range<usize>> = ast.exprs.iter().map(|e| at(e.span)).filter(|r| r.end > r.start && r.end <= text.len()).collect();
    for e in ast.exprs.iter() {
        if let ExprKind::Block { stmts, .. } = e.kind {
            let all: Vec<_> = ast.stmts[stmts].iter().map(|s| at(s.span)).collect();
            chunks(&all, &mut out);
            for s in &ast.stmts[stmts] {
                if let StmtKind::Expr(x) = s.kind {
                    out.push(vec![(at(s.span), text[at(ast.exprs[x].span)].trim_start_matches('{').trim_end_matches('}').to_string())]);
                }
            }
        }
    }
    for t in ast.tys.iter() {
        let r = at(t.span);
        let before = &text[..r.start];
        let clause = ["needs ", "fails ", "-> "].iter().find(|k| before.ends_with(*k)).map_or(0, |k| k.len());
        out.push(vec![(with_comma(text, r.clone()), String::new())]);
        out.push(vec![(r.start - clause..r.end, String::new())]);
    }
    for arm in &ast.arms.raw {
        out.push(vec![(with_comma(text, at(ast.pats[arm.pat].span).start..at(ast.exprs[arm.body].span).end), String::new())]);
    }
    for r in &written {
        let whole = &text[r.clone()];
        let mut inner: Vec<&Range<usize>> = written.iter().filter(|x| x.start >= r.start && x.end <= r.end && x.len() < r.len()).collect();
        inner.sort_by_key(|x| (std::cmp::Reverse(x.len()), x.start));
        inner.dedup();
        out.extend(inner.iter().take(4).map(|x| vec![(r.clone(), text[(*x).clone()].to_string())]));
        out.extend(DEFAULTS.iter().filter(|d| d.len() < whole.len()).map(|d| vec![(r.clone(), d.to_string())]));
        out.push(vec![(with_comma(text, r.clone()), String::new())]);
        if whole.starts_with('{') && whole.len() > 2 {
            out.push(vec![(r.start..r.start + 1, String::new()), (r.end - 1..r.end, String::new())]);
        }
    }
    let mut from = 0;
    for l in text.split_inclusive('\n') {
        out.push(vec![(from..from + l.len(), String::new())]);
        from += l.len();
    }
    let gain = |e: &Edit| e.iter().map(|(r, w)| r.len() as i64 - w.len() as i64).sum::<i64>();
    out.retain(|e| gain(e) > 0);
    out.sort_by_key(|e| -gain(e));
    Some(out)
}

fn applied(text: &str, e: &Edit) -> String {
    let mut out = text.to_string();
    for (r, w) in e.iter().rev() {
        out.replace_range(r.clone(), w);
    }
    out.lines().filter(|l| !l.trim().is_empty()).map(|l| format!("{}\n", l.trim_end())).collect()
}

fn is_whole(text: &str) -> bool {
    let mut sources = SourceMap::default();
    let id = sources.add("reduced.dream", "reduced", text);
    dream_parse::parse_file(id, sources.file(id)).1.is_empty()
}

fn shrink(t: &Trial, start: String, tried_runs: &mut usize) -> String {
    let began = Instant::now();
    let mut best = start;
    let mut tried: HashSet<String> = HashSet::new();
    let parses = is_whole(&best);
    'again: loop {
        let all = edits(&best).unwrap_or_else(|| {
            let lines = best.split_inclusive('\n').scan(0, |at, l| {
                *at += l.len();
                Some(*at - l.len()..*at)
            });
            let mut out = vec![];
            chunks(&lines.collect::<Vec<_>>(), &mut out);
            out
        });
        let mut batch: Vec<String> = vec![];
        let mut left = all.iter();
        loop {
            let next = left.next();
            if let Some(e) = next {
                let text = applied(&best, e);
                if text.len() < best.len() && !tried.contains(&text) && (!parses || is_whole(&text)) {
                    tried.insert(text.clone());
                    batch.push(text);
                }
            }
            if batch.len() == t.places.len() || next.is_none() && !batch.is_empty() {
                *tried_runs += batch.len();
                if let Some(i) = t.first_that_fails(&batch) {
                    best = batch.swap_remove(i);
                    if began.elapsed() < LONGEST {
                        continue 'again;
                    }
                }
                batch.clear();
            }
            if next.is_none() || began.elapsed() > LONGEST {
                return best;
            }
        }
    }
}

fn formatted(text: &str) -> Option<String> {
    let mut sources = SourceMap::default();
    let id = sources.add("reduced.dream", "reduced", text);
    dream_fmt::format(id, sources.file(id)).ok().map(|f| f.text)
}

pub fn run(o: &Options) -> Result<ExitCode, String> {
    let input = &o.inputs[0];
    let text = std::fs::read_to_string(input).map_err(|e| format!("cannot read {}: {e}", input.display()))?;
    if let Some(output) = o.output.as_deref().filter(|output| crate::driver::is_same_file(input, output)) {
        return Err(format!("{} is the program to reduce, and it stays as it is: name another file with `-o`", output.display()));
    }
    let name = PathBuf::from(input.file_name().ok_or("this is not a file")?);
    let home = input.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let compiler = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut command: Vec<OsString> = if o.program_args.is_empty() { ["dream", "run"].map(OsString::from).into_iter().chain([input.clone().into_os_string()]).collect() } else { o.program_args.clone() };
    command.iter_mut().filter(|a| **a == *input.as_os_str()).for_each(|a| *a = name.clone().into_os_string());
    if command[0] == "dream" {
        command[0] = compiler.into_os_string();
    }
    let scratch = std::env::temp_dir().join(format!("dream-reduce-{}", std::process::id()));
    let result = reduce(o, &text, &name, home, command, &scratch);
    let _ = after_its_end(|| std::fs::remove_dir_all(&scratch));
    let (best, told) = result?;
    match &o.output {
        Some(path) => std::fs::write(path, &best).map_err(|e| format!("cannot write {}: {e}", path.display()))?,
        None => print!("{best}"),
    }
    eprintln!("{told}");
    Ok(ExitCode::SUCCESS)
}

fn reduce(o: &Options, text: &str, name: &Path, home: &Path, command: Vec<OsString>, scratch: &Path) -> Result<(String, String), String> {
    let began = Instant::now();
    let places: Vec<PathBuf> = (0..AT_ONCE).map(|i| scratch.join(i.to_string())).collect();
    std::fs::create_dir_all(scratch).map_err(|e| format!("cannot create {}: {e}", scratch.display()))?;
    let whole = dream_base::system::whole(scratch).map_err(|e| format!("cannot find {}: {e}", scratch.display()))?;
    for p in &places {
        copy(home, p, &whole, &mut MOST_COPIED.clone()).map_err(|e| format!("cannot copy {}: {e}", home.display()))?;
    }
    let first = run_in(&places[0], &command, LONGEST)?;
    let patience = LEAST_WAIT.max(began.elapsed() * 10);
    let wanted = match (&o.says, essence(&first.text), first.status) {
        (Some(t), ..) => Wanted::Says(t.clone()),
        (None, Some(t), _) => Wanted::Like(t),
        (None, None, Some(s)) if s != 0 => Wanted::Status(s),
        (_, _, None) => return Err(format!("the command does not end within {} s", LONGEST.as_secs())),
        _ => return Err("the command succeeds, so there is no failure to keep; `--says TEXT` keeps an output instead".into()),
    };
    if !wanted.holds(&first) {
        return Err("the output of the command does not contain the text given with `--says`".into());
    }
    let trial = Trial { places, name: name.into(), command, wanted, patience };
    let mut runs = 1;
    let mut best = shrink(&trial, text.to_string(), &mut runs);
    if let Some(nice) = formatted(&best).filter(|n| trial.fails(0, n)) {
        best = nice;
    }
    let kept = match &trial.wanted {
        Wanted::Says(t) => format!("the output still contains `{t}`"),
        Wanted::Like(t) => format!("it still fails with `{t}`"),
        Wanted::Status(s) => format!("it still fails with exit status {s}"),
    };
    Ok((best.clone(), format!("{} lines became {} in {runs} runs, {:.1} s; {kept}", text.lines().count(), best.lines().count(), began.elapsed().as_secs_f64())))
}
