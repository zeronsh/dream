use dream_base::located::Located;
use crate::cli::{Options, Style};
use crate::driver::{Built, Project};
use dream_base::package::Package;
use dream_base::{Hash128, SourceMap, StableHasher};
use dream_prove::trails::Trails;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

const FILE: &str = "dream.proofs";
const OF_STD: &str = include_str!("../../../std/dream.proofs");
const MARKS_OF_A_PROJECT: [&str; 3] = ["dream.toml", "dream.assume", FILE];

const NAMED_AT_MOST: usize = 8;
const WORTH_KEEPING_FOR_USERS: u64 = 5_000;
const WORTH_A_CHANGE_FOR_USERS: u64 = 1 << 18;

#[derive(Default)]
pub struct Trailed {
    pub trails: Trails,
    pub files: Vec<PathBuf>,
    path: Option<PathBuf>,
    before: Arc<OnceLock<Arc<str>>>,
    is_std: bool,
}

pub fn of_std(place: Option<&Path>) -> Trails {
    let mut trails = Trails::default();
    add_std(&mut trails, place);
    trails
}

fn read(path: &Path) -> Arc<str> {
    std::fs::read_to_string(path.located()).unwrap_or_default().into()
}

fn add_std(trails: &mut Trails, place: Option<&Path>) {
    match place.map(|p| p.join(FILE)) {
        Some(path) => trails.add("std", "std", move || read(&path)),
        None => trails.add("std", "std", || OF_STD.into()),
    }
}

pub fn as_they_are(files: &[PathBuf]) -> Hash128 {
    let mut h = StableHasher::default();
    files.iter().for_each(|f| _ = h.str(&read(f)));
    h.finish()
}

fn place_in(files: &Package) -> Option<PathBuf> {
    match files.kept() {
        Some(kept) => kept.listing.0.contains_key(FILE).then(|| kept.path(FILE)),
        None => Some(files.root()?.join(FILE)),
    }
}

impl Trailed {
    pub fn new(o: &Options, project: &Project, sources: &SourceMap) -> Trailed {
        if o.check_proofs && std::env::var_os("DREAM_SEARCH_PROOFS").is_some() {
            return Trailed::default();
        }
        let mut out = Trailed { is_std: project.std.as_ref() == Some(&project.modules_root), ..Trailed::default() };
        if !sources.packages.name.is_empty() {
            (out.trails.worth, out.trails.worth_a_change) = (WORTH_KEEPING_FOR_USERS, WORTH_A_CHANGE_FOR_USERS);
        }
        if o.check_proofs {
            (out.trails.checks, out.trails.worth_a_change) = (true, 0);
        }
        let path = crate::modules::package_of(&project.modules_root).join(FILE);
        let (before, from) = (out.before.clone(), path.clone());
        if project.merged().is_none() {
            let tells_of_an_empty_one = o.check_proofs;
            out.trails.add("", "", move || {
                let text = before.get_or_init(|| read(&from)).clone();
                if text.is_empty() && tells_of_an_empty_one && from.located().is_file() { "\n".into() } else { text }
            });
        }
        for m in &sources.packages.members {
            out.files.extend(m.files.root().filter(|_| m.files.kept().is_none()).map(|r| r.join(FILE)));
            if let Some(path) = place_in(&m.files) {
                out.trails.add(&m.global, &m.name, move || read(&path));
            }
        }
        if !out.is_std {
            out.files.extend(project.std.as_ref().map(|p| p.join(FILE)));
            add_std(&mut out.trails, project.std.as_deref());
        }
        out.trails.sees_all = !sources.unread.is_a_part;
        out.path = Some(path).filter(|_| project.merged().is_none());
        out.files.extend(out.path.clone());
        out
    }

    fn tell_what_was_searched(&self) {
        let all = self.trails.searched();
        let (unfit, missing) = all.iter().fold((0, 0), |n, s| (n.0 + s.unfit, n.1 + s.missing));
        if unfit + missing > 0 {
            let named: Vec<String> = all.iter().take(NAMED_AT_MOST).map(|s| format!("`{}`", s.path)).collect();
            let more = if all.len() > NAMED_AT_MOST { format!(" and {} more", all.len() - NAMED_AT_MOST) } else { String::new() };
            crate::progress::tell(&format!("note: {unfit} records of `{FILE}` did not fit and {missing} proofs had none, so they were searched for: {}{more}\n", named.join(", ")));
        }
    }

    pub fn keep(self, o: &Options, built: &Result<Built, String>) -> Result<(), String> {
        if o.check_proofs && !matches!(o.diagnostics, Some(Style::Json)) {
            self.tell_what_was_searched();
        }
        let Some(path) = self.place_to_keep(o, built).cloned() else { return Ok(()) };
        let before = self.before.get_or_init(|| read(&path)).clone();
        let Some(text) = self.rendered(&before) else { return Ok(()) };
        crate::format::write_whole(&path, &text)?;
        if before.is_empty() && !text.is_empty() && !matches!(o.diagnostics, Some(Style::Json)) {
            crate::progress::tell(&format!("note: `{FILE}` is new: it says how the proofs were found that took long, so that nobody has to look for them again; it belongs into version control\n"));
        }
        Ok(())
    }

    pub fn as_kept(self, o: &Options, built: &Result<Built, String>) -> Hash128 {
        let missing = self.place_to_keep(o, built).filter(|p| read(p).is_empty()).cloned();
        let files = self.files.clone();
        let wanted = missing.map(|path| {
            let before = self.before.get_or_init(|| read(&path)).clone();
            (path, self.rendered(&before).map_or(before, Arc::from))
        });
        let mut h = StableHasher::default();
        files.iter().for_each(|f| _ = h.str(&wanted.as_ref().filter(|w| w.0 == *f).map_or_else(|| read(f), |w| w.1.clone())));
        h.finish()
    }

    fn rendered(self, before: &str) -> Option<String> {
        self.trails.render(before, |at| self.is_std || !at.starts_with("std."))
    }

    fn place_to_keep(&self, o: &Options, built: &Result<Built, String>) -> Option<&PathBuf> {
        let is_built = matches!(built, Ok(Built::Program(_) | Built::Library(_) | Built::Printed));
        let path = self.path.as_ref().filter(|_| !o.locked && !o.of_packages && (is_built || o.check_proofs))?;
        MARKS_OF_A_PROJECT.iter().any(|f| path.with_file_name(f).located().is_file()).then_some(path)
    }
}
