use dream_ast::TokenKind;
use dream_base::par::par_map;
use dream_base::{FileId, SourceMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn front() -> &'static Path {
    static BUILT: OnceLock<PathBuf> = OnceLock::new();
    BUILT.get_or_init(|| {
        let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join("dreamfront");
        let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "examples/dreamfront/main.dream", "-o"]).arg(&out).current_dir(repository()).output().unwrap();
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        out
    })
}

fn dream_files() -> Vec<String> {
    let root = repository();
    let mut found = vec![];
    let mut pending: Vec<PathBuf> = ["std", "examples", "tests", "bench", "crates"].iter().map(|d| root.join(d)).collect();
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == "dream") {
                found.push(path.strip_prefix(&root).unwrap().to_str().unwrap().to_owned());
            }
        }
    }
    found.sort();
    found
}

fn answers(command: &str, files: &[String], wanted: impl Fn(FileId, &SourceMap) -> Option<String> + Sync) {
    let program = front();
    let wrong = par_map(files.len(), 1, |i| {
        let file = &files[i];
        let mut sources = SourceMap::default();
        let id = sources.add(file, "module", std::fs::read_to_string(repository().join(file)).unwrap());
        let wanted = wanted(id, &sources)?;
        let o = Command::new(program).args([command, file]).current_dir(repository()).output().unwrap();
        let got = String::from_utf8(o.stdout).unwrap();
        if o.status.success() && got == wanted {
            return None;
        }
        let line = got.lines().zip(wanted.lines()).position(|(a, b)| a != b).unwrap_or(got.lines().count().min(wanted.lines().count()));
        let show = |s: &str| s.lines().nth(line).unwrap_or("nothing").to_owned();
        Some(format!("{file}, line {}: `{}` instead of `{}` {}", line + 1, show(&got), show(&wanted), String::from_utf8_lossy(&o.stderr)))
    });
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "`dreamfront {command}` is wrong for {} of {} files\n{}", wrong.len(), files.len(), wrong[..wrong.len().min(12)].join("\n"));
}

fn is_accepted(id: FileId, sources: &SourceMap) -> bool {
    dream_parse::parse_file(id, sources.file(id)).1.is_empty()
}

fn verdict(id: FileId, sources: &SourceMap) -> Option<String> {
    Some(if is_accepted(id, sources) { "accepted\n" } else { "rejected\n" }.to_owned())
}

fn tokens(id: FileId, sources: &SourceMap) -> Option<String> {
    let file = sources.file(id);
    is_accepted(id, sources).then(|| dream_parse::dump::tokens(&dream_parse::parse_file(id, file).0, file.base))
}

fn tree(id: FileId, sources: &SourceMap) -> Option<String> {
    let file = sources.file(id);
    is_accepted(id, sources).then(|| dream_parse::dump::tree(&dream_parse::parse_file(id, file).0, file.base))
}

fn formatted(id: FileId, sources: &SourceMap) -> Option<String> {
    is_accepted(id, sources).then(|| dream_fmt::format(id, sources.file(id)).unwrap())
}

#[test]
fn every_file_of_the_repository_reads_alike() {
    let files = dream_files();
    assert!(files.len() > 200);
    answers("verdict", &files, verdict);
    answers("tokens", &files, tokens);
    answers("tree", &files, tree);
    answers("fmt", &files, formatted);
}

struct Random(u64);
impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }
}

fn damaged(text: &str, r: &mut Random) -> String {
    const PIECES: [&str; 27] = ["(", ")", "[", "]", "{", "}", ",", ";", ":", ".", "..", "=>", "|", "<", ">", "=", "-", "?", "+|=", "decreases", "true", "if", "fn", "match", "\"", "x", "\n"];
    let mut text = text.to_owned();
    for _ in 0..1 + r.below(3) {
        let mut sources = SourceMap::default();
        let id = sources.add("a", "a", &text[..]);
        let toks: Vec<(usize, usize)> = dream_parse::parse_file(id, sources.file(id)).0.tokens.iter().filter(|t| t.kind != TokenKind::Eof).map(|t| ((t.lo - 1) as usize, (t.hi - 1) as usize)).collect();
        if toks.len() < 2 {
            return text;
        }
        let i = r.below(toks.len() - 1);
        let ((lo, hi), next) = (toks[i], toks[i + 1]);
        match r.below(6) {
            0 | 1 => text.replace_range(lo..hi, ""),
            2 => text.insert_str(lo, &format!("{} ", PIECES[r.below(PIECES.len())])),
            3 => text.replace_range(lo..hi, PIECES[r.below(PIECES.len())]),
            4 if next.0 >= hi => {
                let swapped = format!("{}{}{}", &text[next.0..next.1], &text[hi..next.0], &text[lo..hi]);
                text.replace_range(lo..next.1, &swapped);
            }
            4 => {}
            _ if r.below(4) == 0 => text.truncate(hi),
            _ => text.replace_range(hi..next.0.max(hi), " "),
        }
    }
    text
}

#[test]
fn damaged_files_get_the_same_verdict_and_trees() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("damaged");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let rounds: usize = std::env::var("DREAM_ROUNDS").ok().and_then(|r| r.parse().ok()).unwrap_or(2);
    let files = dream_files();
    let made = par_map(files.len(), 1, |i| {
        let mut r = Random(0x9e37_79b9_7f4a_7c15 ^ (i as u64 + 1) << 20);
        let text = std::fs::read_to_string(repository().join(&files[i])).unwrap();
        (0..rounds).map(|k| (format!("{}.{k}.dream", files[i].replace('/', "_")), damaged(&text, &mut r))).collect::<Vec<_>>()
    });
    let mut names = vec![];
    for (name, text) in made.into_iter().flatten() {
        let path = dir.join(name);
        std::fs::write(&path, text).unwrap();
        names.push(path.to_str().unwrap().to_owned());
    }
    answers("verdict", &names, verdict);
    answers("tree", &names, tree);
    answers("fmt", &names, formatted);
}
