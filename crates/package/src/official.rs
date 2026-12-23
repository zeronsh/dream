use crate::Version;
use std::collections::BTreeMap;

pub struct Official {
    pub name: &'static str,
    pub version: &'static str,
    pub moved: &'static [(&'static str, &'static str)],
    pub brings: &'static [(&'static str, &'static str)],
    pub files: &'static [(&'static str, &'static [u8])],
}

impl Official {
    pub fn version(&self) -> Version {
        Version::parse(self.version).expect("the packages of the compiler have versions")
    }
    pub fn content(&self) -> BTreeMap<String, Vec<u8>> {
        self.files.iter().map(|(path, text)| (path.to_string(), text.to_vec())).collect()
    }
}
