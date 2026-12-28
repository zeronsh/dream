use dream_base::located::Located;
use crate::Version;
use dream_base::sha256::Digest;
use dream_base::squeezed::loosen;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub struct Official {
    pub name: &'static str,
    pub version: &'static str,
    pub moved: &'static [(&'static str, &'static str)],
    pub brings: &'static [(&'static str, &'static str)],
    pub uses: &'static [&'static str],
    pub digest: Digest,
    pub files: &'static [(&'static str, usize)],
    pub squeezed: &'static [u8],
}

impl Official {
    pub fn version(&self) -> Version {
        Version::parse(self.version).expect("the packages of the compiler have versions")
    }
    pub fn stand_in(&self) -> Option<PathBuf> {
        std::env::var_os("DREAM_PACKAGES").map(|d| Path::new(&d).join(self.name)).filter(|d| d.located().is_dir())
    }
    pub fn used(&self) -> BTreeSet<String> {
        match self.stand_in() {
            Some(_) => crate::workspace::used_in(&self.content()),
            None => self.uses.iter().map(|u| u.to_string()).collect(),
        }
    }
    pub fn content(&self) -> BTreeMap<String, Vec<u8>> {
        if let Some(folder) = self.stand_in() {
            return all_below(&folder);
        }
        let texts = loosen(self.squeezed, self.files.iter().map(|f| f.1).sum());
        let mut rest = &texts[..];
        let mut text = |len| rest.split_off(..len).expect("the texts of all files lie behind each other").to_vec();
        self.files.iter().map(|(path, len)| (path.to_string(), text(*len))).collect()
    }
}

pub fn all_below(folder: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut found = BTreeMap::new();
    read_below(&folder.located(), "", &mut found);
    found
}

fn read_below(folder: &Path, before: &str, found: &mut BTreeMap<String, Vec<u8>>) {
    for entry in std::fs::read_dir(folder).into_iter().flatten().flatten() {
        let (path, name) = (entry.path(), format!("{before}{}", entry.file_name().to_string_lossy()));
        if path.is_dir() {
            read_below(&path, &format!("{name}/"), found);
        } else if let Ok(bytes) = std::fs::read(&path) {
            found.insert(name, bytes);
        }
    }
}
