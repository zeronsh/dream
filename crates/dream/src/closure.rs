use crate::modules::{imports, imports_within, text_of};
use crate::reach;
use dream_base::content::Kept;
use dream_base::package::{FileState, Modules, Stamp};
use dream_base::packages::{Member, Packages, Place, Reach};
use dream_base::par::Queue;
use dream_base::system::Facts;
use dream_base::{FileId, FxHashMap, SourceFile, Text};
use dream_parse::glance::{self, Glance, Word, word};
use std::fs::File;
use std::io::Read;
use std::ops::Bound;
use std::path::PathBuf;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};

const KEPT_AT_ONCE: usize = 4 << 20;
const NOT_ASKED: u32 = u32::MAX;
const EXTENSION: &str = ".dream";

pub struct Scanned {
    pub module: String,
    pub path: PathBuf,
    pub glance: Glance,
    pub firsts: Vec<(Word, Word)>,
    pub derived: Vec<Word>,
    state: Option<FileState>,
    text: OnceLock<Text>,
    is_changed: AtomicBool,
}

impl Scanned {
    pub fn text(&self) -> &Text {
        self.text.get_or_init(|| {
            let again = std::fs::read(&self.path).ok().filter(|b| b.len() == self.glance.len as usize && FileState::of(&self.path) == self.state);
            again.and_then(|b| String::from_utf8(b).ok()).unwrap_or_else(|| {
                self.is_changed.store(true, Ordering::Relaxed);
                " ".repeat(self.glance.len as usize)
            }).into()
        })
    }
    pub fn home(&self) -> &str {
        self.module.strip_suffix(dream_sema::PROOF).unwrap_or(&self.module)
    }
}

pub fn has_changed(files: &[Scanned]) -> bool {
    files.iter().any(|f| f.is_changed.load(Ordering::Relaxed))
}

struct Entry<'a> {
    word: Word,
    name: String,
    module: String,
    has_file: bool,
    has_proof: bool,
    number: AtomicU32,
    below: Option<Folder<'a>>,
}

#[derive(Clone)]
enum At<'a> {
    Loose(PathBuf),
    Kept(&'a Member, &'a Kept, String),
}

struct Folder<'a> {
    at: At<'a>,
    module: String,
    only: Option<&'a Member>,
    listing: OnceLock<Option<Listing<'a>>>,
}

struct Listing<'a> {
    entries: Vec<Entry<'a>>,
    state: Option<FileState>,
}

impl<'a> Folder<'a> {
    fn new(at: At<'a>, module: String, only: Option<&'a Member>) -> Folder<'a> {
        Folder { at, module, only, listing: OnceLock::new() }
    }
    fn of_member(m: &'a Member) -> Folder<'a> {
        let at = match (m.place_of(&m.global), m.kept()) {
            (Place::Loose(path), _) => At::Loose(path.parent().map(Into::into).unwrap_or_default()),
            (Place::Kept(path), Some(kept)) => At::Kept(m, kept, path[..path.rfind('/').map_or(0, |i| i + 1)].to_owned()),
            (Place::Kept(_), None) => At::Loose(PathBuf::new()),
        };
        Folder::new(at, String::new(), Some(m))
    }
    fn list(&self) -> Option<Listing<'a>> {
        let (names, state) = match &self.at {
            At::Loose(path) => {
                let found = Modules::of(path)?;
                let state = Some(found.state());
                (found.names, state)
            }
            At::Kept(_, kept, prefix) => {
                let mut names: Vec<String> = vec![];
                for (path, _) in kept.listing.0.range::<str, _>((Bound::Included(&prefix[..]), Bound::Unbounded)).take_while(|p| p.0.starts_with(&prefix[..])) {
                    let rest = &path[prefix.len()..];
                    let name = &rest[..rest.find('/').map_or(rest.len(), |i| i + 1)];
                    if names.last().is_none_or(|n| n != name) {
                        names.push(name.to_owned());
                    }
                }
                (names, None)
            }
        };
        let mut entries: Vec<Entry<'a>> = vec![];
        let mut places: FxHashMap<&str, usize> = FxHashMap::default();
        for n in &names {
            let (name, is_folder, is_proof) = match n.strip_suffix('/') {
                Some(name) => (name, true, false),
                None => match n.strip_suffix(dream_sema::PROOF_FILE) {
                    Some(name) => (name, false, true),
                    None => (n.strip_suffix(EXTENSION).unwrap_or(n), false, false),
                },
            };
            if self.only.is_some_and(|m| m.name != name) || name.contains('.') {
                continue;
            }
            let i = *places.entry(name).or_insert_with(|| {
                let own = self.only.map_or(name, |m| &m.global);
                let module = if self.module.is_empty() { own.to_owned() } else { format!("{}.{own}", self.module) };
                entries.push(Entry { word: word(own), name: name.to_owned(), module, has_file: false, has_proof: false, number: AtomicU32::new(NOT_ASKED), below: None });
                entries.len() - 1
            });
            let e = &mut entries[i];
            if is_folder {
                let at = match &self.at {
                    At::Loose(path) => At::Loose(path.join(name)),
                    At::Kept(m, kept, prefix) => At::Kept(m, kept, format!("{prefix}{name}/")),
                };
                e.below = Some(Folder::new(at, e.module.clone(), None));
            } else if is_proof {
                e.has_proof = true;
            } else {
                e.has_file = true;
            }
        }
        entries.sort_unstable_by_key(|e| e.word);
        Some(Listing { entries, state })
    }
    fn entry(&self, name: Word) -> Option<&Entry<'a>> {
        let listing = self.listing.get_or_init(|| self.list()).as_ref()?;
        listing.entries.binary_search_by_key(&name, |e| e.word).ok().map(|i| &listing.entries[i])
    }
    fn source(&self, name: &str, extension: &str) -> Result<Source, String> {
        match &self.at {
            At::Loose(path) => Ok(Source::Loose(path.join(format!("{name}{extension}")))),
            At::Kept(m, kept, prefix) => {
                let within = format!("{prefix}{name}{extension}");
                Ok(Source::Given(m.shown(&within).into(), text_of(kept, &within)?))
            }
        }
    }
    fn stamps(&self, to: &mut Vec<Stamp>) {
        let Some(listing) = self.listing.get() else { return };
        if let At::Loose(path) = &self.at {
            let path = if path.as_os_str().is_empty() { PathBuf::from(".") } else { path.clone() };
            to.push(Stamp { path, state: listing.as_ref().and_then(|l| l.state) });
        }
        listing.iter().flat_map(|l| &l.entries).filter_map(|e| e.below.as_ref()).for_each(|f| f.stamps(to));
    }
}

enum Source {
    Loose(PathBuf),
    Given(PathBuf, Text),
}

enum Ask<'c, 'a> {
    Listed(&'c Folder<'a>, &'c Entry<'a>, bool),
    Given(String, Source, bool),
}

struct Done {
    number: u32,
    is_proof: bool,
    scanned: Scanned,
    wants: Vec<u32>,
}

pub struct Closure<'a> {
    packages: &'a Packages,
    own: Folder<'a>,
    members: Vec<Folder<'a>>,
    given: Vec<String>,
    asked: AtomicU32,
    kept: AtomicUsize,
}

type Queued<'c, 'a> = Queue<(u32, Ask<'c, 'a>)>;

impl<'a> Closure<'a> {
    pub fn new(packages: &'a Packages, root: PathBuf) -> Closure<'a> {
        let members = packages.members.iter().map(Folder::of_member).collect();
        Closure { packages, own: Folder::new(At::Loose(root), String::new(), None), members, given: vec![], asked: AtomicU32::new(0), kept: AtomicUsize::new(0) }
    }

    pub fn follow(mut self, given: Vec<(String, PathBuf, Text)>) -> Result<(Vec<Scanned>, Vec<Stamp>), String> {
        self.given = given.iter().map(|g| g.0.clone()).collect();
        let first = given.len();
        self.asked = AtomicU32::new(first as u32);
        let mut stamps = vec![];
        let queue: Queued = Queue::default();
        for (i, (module, path, text)) in given.into_iter().enumerate() {
            let name = path.file_name().and_then(|n| n.to_str()).and_then(|n| n.strip_suffix(EXTENSION)).filter(|n| !n.contains(".proof"));
            if let Some(name) = name {
                let proof = path.with_file_name(format!("{name}{}", dream_sema::PROOF_FILE));
                let stamp = Stamp::of(&proof);
                if stamp.is_file() {
                    queue.push((i as u32, Ask::Given(module.clone(), Source::Loose(proof), true)));
                } else {
                    stamps.push(stamp);
                }
            }
            queue.push((i as u32, Ask::Given(module, Source::Given(path, text), false)));
        }
        let of_threads = queue.run(Vec::new, |done: &mut Vec<Result<Done, String>>, (number, ask)| done.push(self.scan(&queue, number, ask)));
        let asked = self.asked.load(Ordering::Relaxed) as usize;
        let mut files: Vec<[Option<Done>; 2]> = std::iter::repeat_with(|| [None, None]).take(asked).collect();
        let mut failed: Option<String> = None;
        for done in of_threads.into_iter().flatten() {
            match done {
                Ok(d) => {
                    let at = &mut files[d.number as usize][d.is_proof as usize];
                    *at = Some(d);
                }
                Err(e) => failed = Some(failed.map_or(e.clone(), |f| f.min(e))),
            }
        }
        if let Some(e) = failed {
            return Err(e);
        }
        let mut out = vec![];
        let mut wave: Vec<u32> = (0..first as u32).collect();
        let mut is_listed = vec![false; asked];
        is_listed[..first].fill(true);
        while !wave.is_empty() {
            let mut next = vec![];
            for is_proof in [0, 1] {
                for done in wave.iter().filter_map(|n| files[*n as usize][is_proof].take()) {
                    next.extend(done.wants.iter().filter(|n| !std::mem::replace(&mut is_listed[**n as usize], true)));
                    stamps.extend(done.scanned.state.map(|state| Stamp { path: done.scanned.path.clone(), state: Some(state) }));
                    out.push(done.scanned);
                }
            }
            wave = next;
        }
        self.own.stamps(&mut stamps);
        self.members.iter().for_each(|m| m.stamps(&mut stamps));
        Ok((out, stamps))
    }

    fn find<'c>(&'c self, first: &str, rest: impl Iterator<Item = Word>) -> Option<(&'c Folder<'a>, &'c Entry<'a>)> {
        let mut folder = self.packages.members.iter().position(|m| m.global == first).map_or(&self.own, |i| &self.members[i]);
        let mut entry = folder.entry(word(first))?;
        let mut best = entry.has_file.then_some((folder, entry));
        for name in rest {
            let Some(below) = &entry.below else { break };
            let Some(next) = below.entry(name) else { break };
            (folder, entry) = (below, next);
            if entry.has_file {
                best = Some((folder, entry));
            }
        }
        best
    }

    fn ask<'c>(&'c self, queue: &Queued<'c, 'a>, (folder, entry): (&'c Folder<'a>, &'c Entry<'a>)) -> u32 {
        let before = entry.number.load(Ordering::Relaxed);
        if before != NOT_ASKED {
            return before;
        }
        if let Some(i) = self.given.iter().position(|g| *g == entry.module) {
            entry.number.store(i as u32, Ordering::Relaxed);
            return i as u32;
        }
        let number = self.asked.fetch_add(1, Ordering::Relaxed);
        if let Err(before) = entry.number.compare_exchange(NOT_ASKED, number, Ordering::Relaxed, Ordering::Relaxed) {
            return before;
        }
        if entry.has_proof {
            queue.push((number, Ask::Listed(folder, entry, true)));
        }
        queue.push((number, Ask::Listed(folder, entry, false)));
        number
    }

    fn scan<'c>(&'c self, queue: &Queued<'c, 'a>, number: u32, ask: Ask<'c, 'a>) -> Result<Done, String> {
        let (mut module, source, is_proof) = match ask {
            Ask::Listed(folder, entry, true) => (entry.module.clone(), folder.source(&entry.name, dream_sema::PROOF_FILE)?, true),
            Ask::Listed(folder, entry, false) => (entry.module.clone(), folder.source(&entry.name, EXTENSION)?, false),
            Ask::Given(module, source, is_proof) => (module, source, is_proof),
        };
        let mut firsts: Vec<(Word, Word)> = vec![];
        let mut names: Vec<Option<&str>> = vec![];
        let mut wants: Vec<u32> = vec![];
        let mut derived = vec![];
        let mut want = |first: &str, first_word: Word, rest: &mut dyn Iterator<Item = Word>| {
            let i = firsts.iter().position(|f| f.0 == first_word).unwrap_or_else(|| {
                let global = match self.packages.reach(&module, first) {
                    Reach::Module(global) => Some(global),
                    _ => None,
                };
                firsts.push((first_word, global.as_deref().map_or(0, word)));
                names.push(global.filter(|g| *g != "std").map(|g| self.packages.members.iter().find(|m| m.global == g).map_or("", |m| &m.global)));
                firsts.len() - 1
            });
            let Some(name) = names[i] else { return };
            if let Some(found) = self.find(if name.is_empty() { first } else { name }, rest) {
                let n = self.ask(queue, found);
                if !wants.contains(&n) {
                    wants.push(n);
                }
            }
        };
        let mut look = |text: &str, glance: Option<Glance>, path: &std::path::Path| {
            if glance.as_ref().is_none_or(|g| g.may_import_within) {
                let source = SourceFile { path: path.into(), module: String::new(), text: text.into(), base: 0 };
                let (ast, _) = dream_parse::parse_file(FileId::NONE, &source);
                let paths = if glance.is_none() { imports(&ast, &ast.root) } else { imports_within(&ast, &ast.root) };
                paths.iter().for_each(|p| want(p[0], word(p[0]), &mut p[1..].iter().map(|p| word(p))));
            }
            let Some(glance) = glance else { return Glance::broken(text) };
            for leaf in &glance.leaves {
                let path = glance.path(leaf);
                let said = |p: &glance::Part| &text[p.lo as usize..p.hi as usize];
                let last = path.last().map_or("", said);
                derived.push(if last.starts_with(|c: char| c.is_uppercase()) { reach::derives(last) } else { 0 });
                want(said(&path[0]), path[0].word, &mut path[1..].iter().map(|p| p.word));
            }
            glance
        };
        let (path, state, glance, text) = match source {
            Source::Given(path, text) => {
                let glance = look(&text, glance::glance(&text), &path);
                (path, None, glance, Some(text))
            }
            Source::Loose(path) => {
                let cannot = |e: &dyn std::fmt::Display| format!("cannot read {}: {e}", path.display());
                let mut state = None;
                let mut read = |to: &mut Vec<u8>| {
                    let mut file = File::open(&path)?;
                    let facts = Facts::of_file(&file)?;
                    state = FileState::from(&facts);
                    to.reserve(facts.size as usize + 64);
                    file.read_to_end(to).map(|_| ())
                };
                let done = glance::read(&mut read, |text, glance| {
                    let text = text.map_err(|_| cannot(&"it is not UTF-8"))?;
                    let is_kept = self.kept.fetch_add(text.len(), Ordering::Relaxed) + text.len() <= KEPT_AT_ONCE;
                    Ok::<_, String>((look(text, glance, &path), is_kept.then(|| Text::from(text))))
                });
                let (glance, text) = done.map_err(|e: std::io::Error| cannot(&e))??;
                (path, state, glance, text)
            }
        };
        if is_proof {
            module += dream_sema::PROOF;
        }
        let text = text.map_or_else(OnceLock::new, OnceLock::from);
        Ok(Done { number, is_proof, scanned: Scanned { module, path, glance, firsts, derived, state, text, is_changed: AtomicBool::new(false) }, wants })
    }
}
