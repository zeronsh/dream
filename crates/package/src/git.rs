use dream_base::par::with_the_room_of_helpers;
use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::fmt;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const SCHEMES: &[&str] = &["https://", "ssh://", "file://"];
const LARGEST_DESCRIPTION: usize = 1 << 20;
const MOST_FILES: usize = 20_000;
const ASKED_AT_ONCE: usize = 60;
const MOST_BYTES: usize = 256 << 20;
const FROM_OUTSIDE: &[&str] = &["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_COMMON_DIR", "GIT_NAMESPACE", "GIT_CEILING_DIRECTORIES", "GIT_EXTERNAL_DIFF", "GIT_PREFIX", "GIT_TEMPLATE_DIR"];

#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Address(String);

#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Commit(String);

impl Commit {
    pub fn parse(text: &str) -> Option<Commit> {
        let is_right = matches!(text.len(), 40 | 64) && text.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
        is_right.then(|| Commit(text.to_owned()))
    }
    pub fn short(&self) -> &str {
        &self.0[..10]
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
}
impl fmt::Display for Commit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl Address {
    pub fn of_folder(whole: &str) -> Result<Address, String> {
        let mut text = String::from(if whole.starts_with('/') { "file://" } else { "file:///" });
        for b in whole.bytes() {
            if b.is_ascii_alphanumeric() || b"/:.-_~".contains(&b) { text.push(b as char) } else { text += &format!("%{b:02X}") }
        }
        Address::parse(&text)
    }
    pub fn parse(text: &str) -> Result<Address, String> {
        let shown = text.escape_debug();
        let no = |why: &str| Err(format!("`{shown}` is no address of a repository: {why}"));
        if text.is_empty() || !text.bytes().all(|b| b.is_ascii_graphic()) || text.contains(['"', '\'', '`', '\\', '<', '>', '|', '^', '{', '}']) {
            return no("it holds characters that no address has");
        }
        if text.starts_with('-') || text.contains("::") {
            return no("write `https://..`, `ssh://..`, `git@host:path` or `file:///folder`");
        }
        let (user_and_host, path) = match SCHEMES.iter().find_map(|s| Some((*s, text.strip_prefix(s)?))) {
            Some(("file://", path)) => {
                let is_whole = path.starts_with('/') && !path.starts_with("//");
                return if is_whole { Ok(Address(trimmed(text))) } else { no("a folder on this machine is written from its root: `file:///home/me/json`; for a folder without versions use `path`") };
            }
            Some((_, rest)) => rest.split_once('/').unwrap_or((rest, "")),
            None if text.contains("://") => return no("only `https`, `ssh` and `file` are used, since the others can be changed on the way or run programs"),
            None => match text.split_once(':') {
                Some((host, path)) if !host.contains('/') => (host, path),
                _ => return no("write `https://..`, `ssh://..`, `git@host:path` or `file:///folder`; for a folder without versions use `path`"),
            },
        };
        let (user, host) = user_and_host.rsplit_once('@').map_or((None, user_and_host), |(u, h)| (Some(u), h));
        if user.is_some_and(|u| u.contains(':')) || text.starts_with("https://") && user.is_some() {
            return no("it holds a user or a password, which do not belong into a file that others read; git asks its own store for them");
        }
        let is_word = |s: &str| !s.is_empty() && !s.starts_with('-') && s.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'));
        let (host, port) = if text.contains("://") { host.split_once(':').map_or((host, None), |(h, p)| (h, Some(p))) } else { (host, None) };
        if !is_word(host) || user.is_some_and(|u| !is_word(u)) || port.is_some_and(|p| p.is_empty() || !p.bytes().all(|b| b.is_ascii_digit())) {
            return no("its host is not one");
        }
        if path.is_empty() || path.starts_with('-') || path.contains(['?', '#']) {
            return no("it names no repository on that host");
        }
        Ok(Address(trimmed(text)))
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
    pub fn last_name(&self) -> &str {
        let last = self.0.rsplit(['/', ':']).next().unwrap_or("");
        last.strip_suffix(".git").unwrap_or(last)
    }
}
fn trimmed(text: &str) -> String {
    text.trim_end_matches('/').to_owned()
}
impl fmt::Display for Address {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

pub struct Repository {
    folder: PathBuf,
    address: Address,
}

fn command() -> Command {
    let mut c = Command::new("git");
    for name in FROM_OUTSIDE {
        c.env_remove(name);
    }
    c.env("GIT_TERMINAL_PROMPT", "0").env("GIT_ALLOW_PROTOCOL", "https:ssh:file").env("GIT_NO_REPLACE_OBJECTS", "1").env("GIT_LFS_SKIP_SMUDGE", "1").env("LC_ALL", "C");
    for option in ["core.hooksPath=/dev/null", "core.fsmonitor=false", "protocol.version=2", "submodule.recurse=false", "maintenance.auto=false", "gc.auto=0", "advice.detachedHead=false"] {
        c.args(["-c", option]);
    }
    c.stdin(Stdio::null());
    c
}

fn told(e: std::io::Error) -> String {
    match e.kind() {
        std::io::ErrorKind::NotFound => "packages from a `git` address are fetched with git, which is not installed on this machine or not in PATH; install it, or use a folder with `path = \"..\"`".into(),
        _ => format!("git could not be started: {e}"),
    }
}

fn run(c: &mut Command) -> Result<Vec<u8>, String> {
    let out = with_the_room_of_helpers(|| c.output()).map_err(told)?;
    if out.status.success() {
        return Ok(out.stdout);
    }
    let text = String::from_utf8_lossy(&out.stderr);
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty() && !l.starts_with("hint:")).collect();
    let why = lines.iter().find(|l| l.starts_with("fatal:") || l.starts_with("error:")).or(lines.last()).map_or("git gave no reason", |l| l.trim_start_matches("fatal: ").trim_start_matches("error: "));
    Err(why.to_owned())
}

impl Repository {
    pub fn open(place: &Path, address: &Address) -> Result<Repository, String> {
        let folder = place.join(dream_base::content::hex(&dream_base::sha256::sha256(address.as_str().as_bytes())));
        if !folder.join("HEAD").is_file() {
            std::fs::create_dir_all(place).map_err(|e| format!("cannot make {}: {e}", place.display()))?;
            let new = crate::store::unfinished(&folder);
            let _ = std::fs::remove_dir_all(&new);
            run(command().args(["init", "--quiet", "--bare", "--template="]).arg(&new))?;
            if std::fs::rename(&new, &folder).is_err() {
                let _ = std::fs::remove_dir_all(&new);
            }
        }
        Ok(Repository { folder, address: address.clone() })
    }
    fn git<S: AsRef<OsStr>>(&self, args: impl IntoIterator<Item = S>) -> Command {
        let mut c = command();
        c.arg("--git-dir").arg(&self.folder).args(args);
        c
    }
    fn fetch(&self, what: &[&str], shallow: bool) -> Result<(), String> {
        let lock = std::fs::File::create(self.folder.join("dream-fetches")).and_then(|f| f.lock().map(|()| f));
        let mut c = self.git(["fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--no-recurse-submodules", "--force"]);
        if shallow {
            c.arg("--depth=1");
        }
        c.arg("--end-of-options").arg(self.address.as_str()).args(what);
        let done = run(&mut c).map(|_| ());
        drop(lock);
        done
    }
    pub fn has(&self, commit: &Commit) -> bool {
        let found = run(&mut self.git(["rev-parse", "--quiet", "--verify", "--end-of-options", &format!("{commit}^{{commit}}")]));
        found.is_ok_and(|out| String::from_utf8_lossy(&out).trim() == commit.as_str())
    }
    pub fn bring(&self, commit: &Commit) -> Result<(), String> {
        if self.has(commit) {
            return Ok(());
        }
        let first = self.fetch(&[commit.as_str()], true);
        if !self.has(commit) {
            self.fetch(&["+refs/heads/*:refs/dream/heads/*", "+refs/tags/*:refs/dream/tags/*"], false).map_err(|e| format!("{} cannot be fetched: {e}", self.address))?;
        }
        if self.has(commit) {
            return Ok(());
        }
        Err(format!("{} has no commit {commit}{}", self.address, first.err().map_or(String::new(), |e| format!(": {e}"))))
    }
    pub fn references(&self) -> Result<Vec<(String, Commit)>, String> {
        let out = run(self.git(["ls-remote", "--quiet", "--end-of-options"]).arg(self.address.as_str())).map_err(|e| format!("{} cannot be asked: {e}", self.address))?;
        let text = String::from_utf8_lossy(&out);
        Ok(text.lines().filter_map(|l| l.split_once('\t')).filter_map(|(c, name)| Some((name.to_owned(), Commit::parse(c)?))).collect())
    }

    pub fn descriptions(&self, commit: &Commit) -> Result<BTreeMap<String, Vec<u8>>, String> {
        let listed = run(&mut self.git(["ls-tree", "-r", "-z", "-l", "--full-tree", "--end-of-options", commit.as_str()]))?;
        let mut wanted = vec![];
        for entry in listed.split(|b| *b == 0).filter_map(|e| std::str::from_utf8(e).ok()) {
            let Some((head, path)) = entry.split_once('\t') else { continue };
            let head: Vec<&str> = head.split_whitespace().collect();
            let [mode, _, id, size] = head[..] else { continue };
            if !matches!(mode, "100644" | "100755" | "100664") || path.rsplit('/').next() != Some(crate::DESCRIPTION) || check_path(path).is_err() {
                continue;
            }
            if let Some(size) = size.parse().ok().filter(|s| *s <= LARGEST_DESCRIPTION) {
                wanted.push((path.to_owned(), id.to_owned(), size));
            }
        }
        wanted.truncate(MOST_FILES);
        self.contents(wanted)
    }

    pub fn files(&self, commit: &Commit, folder: &str) -> Result<BTreeMap<String, Vec<u8>>, String> {
        let place = if folder.is_empty() { format!("{} at {}", self.address, commit.short()) } else { format!("the folder {folder} of {} at {}", self.address, commit.short()) };
        let tree = format!("{commit}:{folder}");
        let listed = run(&mut self.git(["ls-tree", "-r", "-z", "-l", "--full-tree", "--end-of-options", &tree])).map_err(|_| format!("there is no folder `{folder}` in {} at {}", self.address, commit.short()))?;
        let mut wanted: Vec<(String, String, usize)> = vec![];
        let mut total = 0;
        for entry in listed.split(|b| *b == 0).filter(|e| !e.is_empty()) {
            let entry = std::str::from_utf8(entry).map_err(|_| format!("{place} has a file whose name is not UTF-8"))?;
            let (head, path) = entry.split_once('\t').ok_or("git listed the files in an unknown form")?;
            let head: Vec<&str> = head.split_whitespace().collect();
            let [mode, _, id, size] = head[..] else { return Err("git listed the files in an unknown form".into()) };
            match mode {
                "100644" | "100755" | "100664" => {}
                "120000" => return Err(format!("{place} holds the link `{path}`: a package consists of ordinary files only")),
                "160000" => return Err(format!("{place} holds the repository `{path}` as a submodule: a package names what it needs in dream.toml")),
                _ => return Err(format!("{place} holds `{path}`, which is no ordinary file")),
            }
            check_path(path).map_err(|why| format!("{place} holds `{}`: {why}", path.escape_debug()))?;
            let size: usize = size.parse().map_err(|_| "git listed the files in an unknown form")?;
            total += size;
            wanted.push((path.to_owned(), id.to_owned(), size));
        }
        if wanted.len() > MOST_FILES || total > MOST_BYTES {
            return Err(format!("{place} holds {} files with {} MiB: a package has at most {MOST_FILES} files and {} MiB", wanted.len(), total >> 20, MOST_BYTES >> 20));
        }
        let mut seen = BTreeMap::new();
        for (path, ..) in &wanted {
            if let Some(other) = seen.insert(path.to_lowercase(), path) {
                return Err(format!("{place} holds `{other}` and `{path}`, which are one file on some systems"));
            }
        }
        self.contents(wanted)
    }

    fn contents(&self, wanted: Vec<(String, String, usize)>) -> Result<BTreeMap<String, Vec<u8>>, String> {
        let mut child = with_the_room_of_helpers(|| self.git(["cat-file", "--batch"]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn()).map_err(told)?;
        let mut input = child.stdin.take().unwrap();
        let mut output = std::io::BufReader::new(child.stdout.take().unwrap());
        let mut files = BTreeMap::new();
        let mut read = || -> std::io::Result<()> {
            for (i, (path, id, size)) in wanted.iter().enumerate() {
                if i % ASKED_AT_ONCE == 0 {
                    let ids: String = wanted[i..].iter().take(ASKED_AT_ONCE).map(|w| format!("{}\n", w.1)).collect();
                    input.write_all(ids.as_bytes())?;
                }
                let mut head = vec![];
                let mut byte = [0];
                while head.len() < 200 {
                    output.read_exact(&mut byte)?;
                    if byte[0] == b'\n' {
                        break;
                    }
                    head.push(byte[0]);
                }
                if head != format!("{id} blob {size}").as_bytes() {
                    return Err(std::io::Error::other("an unknown answer"));
                }
                let mut data = vec![0; *size + 1];
                output.read_exact(&mut data)?;
                data.pop();
                files.insert(path.clone(), data);
            }
            Ok(())
        };
        let done = read();
        drop(input);
        drop(output);
        let _ = child.wait();
        done.map_err(|e| format!("git did not give the files of {}: {e}", self.address))?;
        Ok(files)
    }
}

pub fn check_path(path: &str) -> Result<(), &'static str> {
    if path.is_empty() || path.starts_with('/') || path.len() > 400 {
        return Err("this is no path inside of a package");
    }
    for part in path.split('/') {
        if part.is_empty() || part == "." || part == ".." {
            return Err("the path leads somewhere else");
        }
        let base = part.split('.').next().unwrap_or("");
        let is_device = matches!(&base.to_ascii_lowercase()[..], "con" | "prn" | "aux" | "nul") || base.len() == 4 && matches!(&base.to_ascii_lowercase()[..3], "com" | "lpt") && base.as_bytes()[3].is_ascii_digit();
        if part.chars().any(|c| c.is_control() || matches!(c, '\\' | ':' | '*' | '?' | '"' | '<' | '>' | '|')) || part.ends_with(['.', ' ']) || is_device {
            return Err("not every system can hold a file of this name");
        }
        if part.eq_ignore_ascii_case(".git") || part.eq_ignore_ascii_case("git~1") {
            return Err("this name belongs to git");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addresses_are_addresses_and_not_options_or_programs() {
        for right in ["https://example.com/a/json", "https://example.com:8443/json.git", "ssh://git@example.com/json", "ssh://git@example.com:22/json", "git@example.com:me/json.git", "file:///tmp/json"] {
            assert_eq!(Address::parse(right).unwrap().as_str(), right);
        }
        assert_eq!(Address::parse("https://a.b/c/").unwrap().as_str(), "https://a.b/c");
        assert_eq!(Address::parse("git@example.com:me/json.git").unwrap().last_name(), "json");
        for (folder, address) in [("/tmp/json", "file:///tmp/json"), ("C:/Users/A B/ü%", "file:///C:/Users/A%20B/%C3%BC%25")] {
            assert_eq!(Address::of_folder(folder).unwrap().as_str(), address);
        }
        for wrong in [
            "", "--upload-pack=touch /tmp/x", "--upload-pack=x", "-uhttps://a.b/c", "ext::sh -c touch% /tmp/x", "ext::sh", "fd::17/foo", "http://a.b/c", "git://a.b/c", "ftp://a.b/c", "ssh://-oProxyCommand=x/y", "ssh://git@-oProxyCommand=x/y", "-oProxyCommand=x:y", "git@-oProxyCommand=x:y",
            "ssh://-x@host/y", "git@host:-x", "https://user:secret@a.b/c", "https://token@a.b/c", "ssh://u:p@h/x", "https://a.b", "https:///c", "https://a b/c", "https://a.b/c\nd", "https://a.b/c\"", "file://relative", "file://host/x", "../json", "/tmp/json", "json", "C:\\x", "https://a.b/c?x", "https://a.b:x/c", "transport::https://a.b/c",
        ] {
            assert!(Address::parse(wrong).is_err(), "{wrong}");
        }
        assert!(Commit::parse("HEAD").is_none() && Commit::parse(&"A".repeat(40)).is_none() && Commit::parse(&"a".repeat(40)).is_some());
    }

    #[test]
    fn paths_stay_inside() {
        for right in ["a", "src/json.dream", "src/json/lexer.dream", ".gitignore", "a-b/c d"] {
            assert_eq!(check_path(right), Ok(()), "{right}");
        }
        for wrong in ["", "/a", "../a", "a/../b", "a//b", "a/", "./a", "a\\b", "C:a", "a/.git/config", ".GIT/x", "GIT~1/x", "nul", "aux.dream", "com1", "a.", "a ", "a\nb", "a:b"] {
            assert!(check_path(wrong).is_err(), "{wrong}");
        }
    }
}
