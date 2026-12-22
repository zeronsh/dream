use std::path::Path;

const LARGEST: u64 = 24 << 10;
const FOLDERS: [&str; 4] = ["tests", "examples", "std", "bench"];

pub struct Corpus(pub Vec<String>);

impl Corpus {
    pub fn read() -> Corpus {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut files = vec![];
        FOLDERS.iter().for_each(|f| collect(&root.join(f), &mut files));
        files.sort();
        Corpus(files.into_iter().map(|f| f.1).collect())
    }
}

fn collect(folder: &Path, files: &mut Vec<(String, String)>) {
    for entry in std::fs::read_dir(folder).into_iter().flatten().flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect(&path, files);
        } else if path.extension().is_some_and(|e| e == "dream") && entry.metadata().is_ok_and(|m| m.len() <= LARGEST) {
            files.extend(std::fs::read_to_string(&path).ok().map(|text| (path.to_string_lossy().into_owned(), text)));
        }
    }
}
