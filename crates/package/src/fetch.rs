use crate::git::{Address, Commit, Repository};
use crate::official::Official;
use crate::version::Line;
use crate::{Content, DESCRIPTION, Source, Store, Version, name};
use dream_base::content::hex;
use dream_base::progress;
use dream_base::sha256::Digest;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

pub struct Fetcher {
    pub place: PathBuf,
    pub may_ask: bool,
    pub official: &'static [Official],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Newest {
    pub commit: Commit,
    pub tag: Option<String>,
}

pub fn version_in(tag: &str, name: &str) -> Option<Version> {
    let rest = tag.strip_prefix(name).and_then(|r| r.strip_prefix(['-', '/', '@'])).unwrap_or(tag);
    Version::parse(rest.strip_prefix('v').unwrap_or(rest))
}

const NO_LONGER: &[(&str, &str)] = &[("signals", "0.1.1")];

impl Newest {
    pub fn within(self, now: &Commit) -> Commit {
        if self.tag.is_none() && self.commit == *now { now.clone() } else { self.commit }
    }
}

impl Fetcher {
    pub fn store(&self) -> Store {
        Store::at(self.place.join("packages"))
    }
    pub fn repository(&self, address: &Address) -> Result<Repository, String> {
        Repository::open(&self.place.join("repositories"), address)
    }
    pub fn official(&self, wanted: &str) -> Result<&'static Official, String> {
        self.official.iter().find(|o| o.name == wanted).ok_or_else(|| {
            if let Some((_, last)) = NO_LONGER.iter().find(|n| n.0 == wanted) {
                return format!("the package `{wanted}` came with dream {last} and no longer does; to go on using it, copy `packages/{wanted}` of https://github.com/zeronsh/dream at the tag v{last} to a folder of yours, write `{wanted} = {{ path = \"FOLDER\" }}` below `[dependencies]` in `{DESCRIPTION}`, and run `dream fix` and `dream trust --accept {wanted}`");
            }
            let guess = name::near(wanted, self.official.iter().map(|o| o.name)).map_or(String::new(), |n| format!("; did you mean `{n}`?"));
            let all: Vec<String> = self.official.iter().map(|o| format!("`{}`", o.name)).collect();
            format!("no package `{wanted}` comes with the compiler{guess}; there are {}; others need `path` or `git`", if all.is_empty() { "none".into() } else { all.join(", ") })
        })
    }

    pub fn content(&self, name: &str, source: &Source, root: &Path, held: Option<Digest>, (number, of): (usize, usize)) -> Result<Content, String> {
        if let Source::Path(p) = source {
            return Ok(Content::Folder(below(root, Path::new(p))));
        }
        if let Some(digest) = held
            && let Some(kept) = self.store().open(digest)?
        {
            return Ok(Content::Kept(Arc::new(kept)));
        }
        let files = match source {
            Source::Path(_) => unreachable!("a folder is used where it is"),
            Source::Official(version) => {
                let o = self.official(name)?;
                let has = o.version();
                if held.is_some() || has.line() != version.line() || has < *version {
                    let older = if has > *version { " (an older version stays usable by its `git` address)" } else { "" };
                    if has != *version {
                        return Err(format!("this compiler comes with {name} {has}, the program asks for {version}: `dream update {name}` takes {has}{older}"));
                    }
                }
                if held.is_none()
                    && o.stand_in().is_none()
                    && let Some(kept) = self.store().open(o.digest)?
                {
                    return Ok(Content::Kept(Arc::new(kept)));
                }
                o.content()
            }
            Source::Git { address, commit, folder } => {
                let repository = self.repository(address)?;
                if !repository.has(commit) {
                    if !self.may_ask {
                        return Err(format!("`{name}` is not on this machine yet: `dream check` fetches it from {address}"));
                    }
                    if !progress::is_told() {
                        eprintln!("fetching {name} from {address}");
                    }
                    let what = if of > 1 { format!("{name} ({number}/{of})") } else { name.to_owned() };
                    progress::meanwhile("Fetching", &what, || repository.bring(commit))?;
                }
                repository.files(commit, folder)?
            }
        };
        let kept = self.store().keep(&files)?;
        if let Some(digest) = held.filter(|d| *d != kept.digest) {
            let hint = if matches!(source, Source::Official(_)) { format!("`dream update {name}` takes the one of this compiler") } else { "nobody can change what a commit holds, so one of the two was tampered with".into() };
            return Err(format!("the content of `{name}` is not the one that dream.lock holds ({} instead of {}): {hint}", &hex(&kept.digest)[..16], &hex(&digest)[..16]));
        }
        Ok(Content::Kept(Arc::new(kept)))
    }

    pub fn newest(&self, name: &str, address: &Address, within: Option<Line>) -> Result<Newest, String> {
        let all = Repository::open(&self.place.join("repositories"), address)?.references()?;
        let mut best: Option<(Version, &str)> = None;
        for tag in all.iter().filter_map(|(n, _)| n.strip_prefix("refs/tags/")).map(|t| t.trim_end_matches("^{}")) {
            let Some(v) = version_in(tag, name).filter(|v| within.is_none_or(|l| v.line() == l)) else { continue };
            if best.is_none_or(|b| b.0 < v) {
                best = Some((v, tag));
            }
        }
        if let Some((_, tag)) = best {
            return Ok(Newest { commit: self.commit_of(&all, tag).expect("the tag was listed"), tag: Some(tag.to_owned()) });
        }
        let head = all.iter().find(|(n, _)| n == "HEAD").ok_or_else(|| format!("{address} is empty"))?;
        Ok(Newest { commit: head.1.clone(), tag: None })
    }
    fn commit_of(&self, all: &[(String, Commit)], name: &str) -> Option<Commit> {
        let find = |n: String| all.iter().find(|(m, _)| *m == n).map(|(_, c)| c.clone());
        find(format!("refs/tags/{name}^{{}}")).or_else(|| find(format!("refs/tags/{name}"))).or_else(|| find(format!("refs/heads/{name}")))
    }
    pub fn named(&self, address: &Address, name: &str) -> Result<Commit, String> {
        if let Some(c) = Commit::parse(name) {
            return Ok(c);
        }
        if name.is_empty() || name.starts_with('-') || !name.bytes().all(|b| b.is_ascii_graphic()) {
            return Err(format!("`{}` is no name of a commit, a tag or a branch", name.escape_debug()));
        }
        let all = Repository::open(&self.place.join("repositories"), address)?.references()?;
        self.commit_of(&all, name).ok_or_else(|| format!("{address} has no tag and no branch `{name}`; a commit is written with all of its 40 digits"))
    }
}

fn below(root: &Path, folder: &Path) -> PathBuf {
    if root == Path::new(".") {
        return folder.into();
    }
    let there = root.join(folder);
    let mut short = PathBuf::new();
    for c in there.components() {
        match c {
            Component::ParentDir if matches!(short.components().next_back(), Some(Component::Normal(_))) => _ = short.pop(),
            c => short.push(c),
        }
    }
    let leads = |p: &Path| dream_base::system::whole(p).ok();
    if leads(&short) == leads(&there) { short } else { there }
}
