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
    std::fs::read_to_string(path).unwrap_or_default().into()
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

fn read_in(files: &Package) -> Option<Box<dyn FnOnce() -> Arc<str> + Send>> {
    match files.kept() {
        Some(kept) => kept.listing.0.contains_key(FILE).then(|| -> Arc<str> { crate::modules::text_of(kept, FILE).map_or("".into(), |t| (&*t).into()) }).map(|text| Box::new(move || text) as _),
        None => {
            let path = files.root()?.join(FILE);
            Some(Box::new(move || read(&path)))
        }
    }
}

impl Trailed {
    pub fn new(o: &Options, project: &Project, sources: &SourceMap) -> Trailed {
        if o.check_proofs {
            return Trailed::default();
        }
        let mut out = Trailed { is_std: project.std.as_ref() == Some(&project.modules_root), ..Trailed::default() };
        let path = crate::modules::package_of(&project.modules_root).join(FILE);
        let (before, from) = (out.before.clone(), path.clone());
        if project.merged().is_none() {
            out.trails.add("", "", move || before.get_or_init(|| read(&from)).clone());
        }
        for m in &sources.packages.members {
            out.files.extend(m.files.root().filter(|_| m.files.kept().is_none()).map(|r| r.join(FILE)));
            if let Some(text) = read_in(&m.files) {
                out.trails.add(&m.global, &m.name, text);
            }
        }
        out.trails.around = if project.std.is_none() { crate::modules::DIGEST_OF_STD } else { 0 };
        if !out.is_std {
            out.files.extend(project.std.as_ref().map(|p| p.join(FILE)));
            add_std(&mut out.trails, project.std.as_deref());
        }
        out.trails.sees_all = !sources.unread.is_a_part;
        out.path = Some(path).filter(|_| project.merged().is_none());
        out.files.extend(out.path.clone());
        out
    }

    pub fn keep(self, o: &Options, built: &Result<Built, String>) -> Result<(), String> {
        let Some(path) = self.path.filter(|_| !o.locked && !o.of_packages && matches!(built, Ok(Built::Program(_) | Built::Library(_) | Built::Printed))) else { return Ok(()) };
        if !MARKS_OF_A_PROJECT.iter().any(|f| path.with_file_name(f).is_file()) {
            return Ok(());
        }
        let before = self.before.get_or_init(|| read(&path)).clone();
        match self.trails.render(&before, |at| self.is_std || !at.starts_with("std.")) {
            Some(text) => {
                crate::format::write_whole(&path, &text)?;
                if before.is_empty() && !text.is_empty() && !matches!(o.diagnostics, Some(Style::Json)) {
                    eprintln!("note: `{FILE}` is new: it says how the proofs were found that took long, so that nobody has to look for them again; it belongs into version control");
                }
                Ok(())
            }
            None => Ok(()),
        }
    }
}
