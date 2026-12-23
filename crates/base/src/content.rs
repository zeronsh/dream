use crate::package::Stamp;
use crate::sha256::{Digest, sha256};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::{Path, PathBuf};

pub const LISTING: &str = "files";

pub fn hex(d: &Digest) -> String {
    d.iter().fold(String::with_capacity(64), |mut out, b| {
        let _ = write!(out, "{b:02x}");
        out
    })
}
pub fn digest_of(text: &str) -> Option<Digest> {
    let mut out = Digest::default();
    let is_right = text.len() == 64 && text.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
    let mut pairs = text.as_bytes().chunks(2).map(|p| u8::from_str_radix(std::str::from_utf8(p).ok()?, 16).ok());
    (is_right && out.iter_mut().all(|o| pairs.next().flatten().map(|b| *o = b).is_some())).then_some(out)
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Listing(pub BTreeMap<String, (Digest, u64)>);

impl Listing {
    pub fn add(&mut self, path: &str, bytes: &[u8]) {
        self.0.insert(path.to_owned(), (sha256(bytes), bytes.len() as u64));
    }
    pub fn render(&self) -> String {
        self.0.iter().fold(String::new(), |mut out, (path, (digest, size))| {
            let _ = writeln!(out, "{} {size} {path}", hex(digest));
            out
        })
    }
    pub fn parse(text: &str) -> Option<Listing> {
        let line = |l: &str| {
            let (digest, rest) = l.split_once(' ')?;
            let (size, path) = rest.split_once(' ')?;
            Some((path.to_owned(), (digest_of(digest)?, size.parse().ok()?)))
        };
        text.lines().map(line).collect::<Option<_>>().map(Listing)
    }
    pub fn digest(&self) -> Digest {
        sha256(self.render().as_bytes())
    }
    pub fn below(&self, folder: &str) -> Option<Vec<String>> {
        let prefix = if folder.is_empty() { String::new() } else { format!("{folder}/") };
        let mut names: Vec<String> = self.0.keys().filter_map(|p| p.strip_prefix(&prefix[..])).filter(|p| !p.starts_with('.')).map(|p| p.split_once('/').map_or(p.to_owned(), |(first, _)| format!("{first}/"))).collect();
        names.sort_unstable();
        names.dedup();
        (!names.is_empty() || folder.is_empty()).then_some(names)
    }
}

#[derive(Debug)]
pub struct Kept {
    pub folder: PathBuf,
    pub digest: Digest,
    pub listing: Listing,
}

impl Kept {
    pub fn open(place: &Path, digest: Digest) -> Result<Kept, Option<String>> {
        let folder = place.join(hex(&digest));
        let listing = folder.join(LISTING);
        let text = match std::fs::read_to_string(&listing) {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Err(None),
            Err(e) => return Err(Some(format!("cannot read {}: {e}", listing.display()))),
        };
        let parsed = Listing::parse(&text).filter(|_| sha256(text.as_bytes()) == digest);
        parsed.map(|listing| Kept { folder: folder.clone(), digest, listing }).ok_or_else(|| Some(changed(&listing, &folder)))
    }
    pub fn path(&self, path: &str) -> PathBuf {
        self.folder.join("content").join(path)
    }
    pub fn read(&self, path: &str) -> Result<Option<Vec<u8>>, String> {
        let Some((digest, size)) = self.listing.0.get(path) else { return Ok(None) };
        let at = self.path(path);
        let bytes = std::fs::read(&at).map_err(|e| format!("cannot read {}: {e}; {}", at.display(), again(&self.folder)))?;
        if bytes.len() as u64 != *size || sha256(&bytes) != *digest {
            return Err(changed(&at, &self.folder));
        }
        Ok(Some(bytes))
    }
    pub fn stamp(&self) -> Stamp {
        Stamp::of(&self.folder.join(LISTING))
    }
}

fn again(folder: &Path) -> String {
    format!("delete {} and it is fetched again", folder.display())
}
fn changed(file: &Path, folder: &Path) -> String {
    format!("{} was changed after it was fetched, its content is no longer the one that `dream.lock` holds; {}", file.display(), again(folder))
}
