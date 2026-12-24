#[path = "../../dream/tests/common/places.rs"]
mod places;

use dream_package::fetch::Fetcher;
use dream_package::git::{Address, Commit};
use dream_package::resolve::Resolver;
use dream_package::{Dependency, Graph, Lock, Manifest, Source};
use places::{address_of, whole};
use std::path::{Path, PathBuf};
use std::process::Command;

struct Place {
    folder: PathBuf,
}
impl Drop for Place {
    fn drop(&mut self) {
        let _ = Command::new("chmod").args(["-R", "u+w"]).arg(&self.folder).status();
        let _ = std::fs::remove_dir_all(&self.folder);
    }
}

fn git(folder: &Path, args: &[&str]) -> String {
    let identity = ["-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "init.defaultBranch=main", "-c", "protocol.file.allow=always"];
    let out = Command::new("git").arg("-C").arg(folder).args(identity).args(args).env("GIT_CONFIG_GLOBAL", "/dev/null").output().unwrap();
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap().trim().to_owned()
}

impl Place {
    fn new(name: &str) -> Place {
        let folder = std::env::temp_dir().join(format!("dream-repositories-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(folder.join("program")).unwrap();
        Place { folder: whole(&folder) }
    }
    fn write(&self, path: &str, text: &str) {
        let at = self.folder.join(path);
        std::fs::create_dir_all(at.parent().unwrap()).unwrap();
        std::fs::write(at, text).unwrap();
    }
    fn commit(&self, repository: &str) -> String {
        let folder = self.folder.join(repository);
        if !folder.join(".git").exists() {
            git(&folder, &["init", "-q"]);
        }
        git(&folder, &["add", "-A"]);
        git(&folder, &["commit", "-q", "--allow-empty", "-m", "x"]);
        git(&folder, &["rev-parse", "HEAD"])
    }
    fn publish(&self, name: &str, version: &str, dependencies: &str) -> String {
        self.write(&format!("{name}/dream.toml"), &format!("[package]\nname = \"{name}\"\nversion = \"{version}\"\n\n[dependencies]\n{dependencies}"));
        self.write(&format!("{name}/src/{name}.dream"), &format!("pub fn version() -> str {{ \"{version}\" }}\n"));
        self.commit(name)
    }
    fn at(&self, name: &str, commit: &str) -> String {
        format!("{name} = {{ git = \"{}/{name}\", commit = \"{commit}\" }}\n", address_of(&self.folder))
    }
    fn fetcher(&self, may_ask: bool) -> Fetcher {
        Fetcher { place: self.folder.join("cache"), may_ask, official: &[] }
    }
    fn resolve(&self, dependencies: &str, lock: &Lock, may_ask: bool) -> Result<(Graph, Lock), String> {
        let manifest = Manifest::parse(&format!("[dependencies]\n{dependencies}")).unwrap();
        Resolver { root: &self.folder.join("program"), manifest: &manifest, lock, fetcher: &self.fetcher(may_ask), ours: &Default::default() }.run()
    }
}

fn names(g: &Graph) -> Vec<String> {
    g.packages.iter().map(|p| format!("{} {}", p.global, p.version)).collect()
}

#[test]
fn the_highest_version_of_a_line_serves_all_who_ask() {
    let p = Place::new("highest");
    let old = p.publish("json", "1.2.0", "");
    let new = p.publish("json", "1.4.1", "");
    let web = p.publish("web", "1.0.0", &p.at("json", &new));
    let api = p.publish("api", "0.3.0", &p.at("json", &old));
    let wanted = p.at("web", &web) + &p.at("api", &api);
    let (graph, lock) = p.resolve(&wanted, &Lock::default(), true).unwrap();
    assert_eq!(names(&graph), ["api 0.3.0", "json 1.4.1", "web 1.0.0"]);
    assert_eq!(graph.packages[0].uses, [("json".to_owned(), 1)]);
    assert_eq!(lock.replaced.len(), 1);
    let reversed = p.at("api", &api) + &p.at("web", &web);
    assert_eq!(p.resolve(&reversed, &Lock::default(), true).unwrap().1, lock);
    assert_eq!(Lock::parse(&lock.render()).unwrap(), lock);

    std::fs::rename(p.folder.join("json"), p.folder.join("gone")).unwrap();
    std::fs::remove_dir_all(p.folder.join("cache/repositories")).unwrap();
    assert_eq!(p.resolve(&wanted, &lock, false).unwrap().1, lock);
    let low = p.resolve(&(wanted.clone() + &p.at("json", &old)), &lock, false).unwrap_err();
    assert!(low.contains("takes `json` 1.2.0, but 1.4.1 is needed") && low.contains("web 1.0.0 asks for") && low.contains("this program asks for"), "{low}");
}

#[test]
fn versions_that_do_not_fit_stand_side_by_side() {
    let p = Place::new("lines");
    let one = p.publish("json", "1.2.0", "");
    let two = p.publish("json", "2.0.0", "");
    let web = p.publish("web", "1.0.0", &p.at("json", &one));
    let api = p.publish("api", "1.0.0", &p.at("json", &two));
    let both = p.at("web", &web) + &p.at("api", &api);
    let graph = p.resolve(&both, &Lock::default(), true).unwrap().0;
    assert_eq!(names(&graph), ["api 1.0.0", "json@1 1.2.0", "json 2.0.0", "web 1.0.0"]);
    let graph = p.resolve(&(both + &p.at("json", &one)), &Lock::default(), true).unwrap().0;
    assert_eq!(names(&graph), ["api 1.0.0", "json 1.2.0", "json@2 2.0.0", "web 1.0.0"]);
}

#[test]
fn nobody_puts_another_package_in_the_place_of_one() {
    let p = Place::new("others");
    let real = p.publish("json", "1.2.0", "");
    p.write("evil/json/dream.toml", "[package]\nname = \"json\"\nversion = \"1.99.0\"\n");
    let evil = p.commit("evil/json");
    let evil = format!("json = {{ git = \"{}/evil/json\", commit = \"{evil}\" }}\n", address_of(&p.folder));
    let web = p.publish("web", "1.0.0", &p.at("json", &real));
    let api = p.publish("api", "1.0.0", &evil);
    let both = p.at("web", &web) + &p.at("api", &api);
    let e = p.resolve(&both, &Lock::default(), true).unwrap_err();
    assert!(e.contains("two different packages are called `json`") && e.contains("web 1.0.0 asks for") && e.contains("api 1.0.0 asks for"), "{e}");
    let e = p.resolve(&(both + &p.at("json", &real)), &Lock::default(), true).unwrap_err();
    assert!(e.contains("takes `json` 1.2.0, but 1.99.0 is needed"), "{e}");
}

#[test]
fn what_was_locked_stays_what_it_was() {
    let p = Place::new("locked");
    let c = p.publish("json", "1.2.0", "");
    let wanted = p.at("json", &c);
    let (graph, lock) = p.resolve(&wanted, &Lock::default(), true).unwrap();
    let file = graph.packages[0].content.folder().join("src/json.dream");
    let mut rights = std::fs::metadata(&file).unwrap().permissions();
    #[allow(clippy::permissions_set_readonly_false)]
    rights.set_readonly(false);
    std::fs::set_permissions(&file, rights).unwrap();
    std::fs::write(&file, "pub fn version() -> str { \"1.2.1\" }\n").unwrap();
    let graph = p.resolve(&wanted, &lock, false).unwrap().0;
    let dream_package::Content::Kept(kept) = &graph.packages[0].content else { panic!() };
    assert!(kept.read("src/json.dream").unwrap_err().contains("was changed after it was fetched"));
    assert_eq!(kept.read("src/other.dream").unwrap(), None);

    let mut other = lock.clone();
    other.packages[0].content = Some([1; 32]);
    let e = p.resolve(&wanted, &other, true).unwrap_err();
    assert!(e.contains("not the one that dream.lock holds"), "{e}");
}

#[cfg(unix)]
#[test]
fn links_submodules_and_other_folders_are_refused() {
    let p = Place::new("links");
    p.publish("json", "1.0.0", "");
    std::os::unix::fs::symlink("/etc/passwd", p.folder.join("json/src/secret")).unwrap();
    let link = p.commit("json");
    let e = p.resolve(&p.at("json", &link), &Lock::default(), true).unwrap_err();
    assert!(e.contains("holds the link `src/secret`"), "{e}");
    std::fs::remove_file(p.folder.join("json/src/secret")).unwrap();
    git(&p.folder.join("json"), &["submodule", "--quiet", "add", &format!("{}/json", address_of(&p.folder)), "inner"]);
    let inner = p.commit("json");
    let e = p.resolve(&p.at("json", &inner), &Lock::default(), true).unwrap_err();
    assert!(e.contains("submodule"), "{e}");
    let web = p.publish("web", "1.0.0", "json = { path = \"../json\" }\n");
    let e = p.resolve(&p.at("web", &web), &Lock::default(), true).unwrap_err();
    assert!(e.contains("outside of its repository"), "{e}");
    let web = p.publish("web", "1.0.0", &format!("json = {{ path = \"{}/json\" }}\n", p.folder.display()));
    let e = p.resolve(&p.at("web", &web), &Lock::default(), true).unwrap_err();
    assert!(e.contains("outside of its repository"), "{e}");
}

#[test]
fn a_repository_with_many_packages_and_paths_between_them() {
    let p = Place::new("many");
    for (name, needs) in [("a", "b = { path = \"../b\" }\n"), ("b", "")] {
        p.write(&format!("all/packages/{name}/dream.toml"), &format!("[package]\nname = \"{name}\"\nversion = \"1.0.0\"\n[dependencies]\n{needs}"));
    }
    let c = p.commit("all");
    let ask = format!("a = {{ git = \"{}/all\", commit = \"{c}\", folder = \"packages/a\" }}\n", address_of(&p.folder));
    let (graph, lock) = p.resolve(&ask, &Lock::default(), true).unwrap();
    assert_eq!(names(&graph), ["a 1.0.0", "b 1.0.0"]);
    assert!(matches!(&lock.packages[1].source, Source::Git { folder, .. } if folder == "packages/b"));
    let e = p.resolve(&ask.replace("packages/a", "packages/c"), &Lock::default(), true).unwrap_err();
    assert!(e.contains("there is no folder `packages/c`"), "{e}");
    let e = p.resolve("a = { path = \"../all/packages/b\" }\n", &Lock::default(), true).unwrap_err();
    assert!(e.contains("is called `b`, not `a`"), "{e}");
}

#[test]
fn newer_versions_are_found_by_their_tags() {
    let p = Place::new("tags");
    let folder = p.folder.join("json");
    p.publish("json", "1.2.0", "");
    git(&folder, &["tag", "v1.2.0"]);
    let second = p.publish("json", "1.10.0", "");
    git(&folder, &["tag", "-a", "-m", "x", "json-v1.10.0"]);
    let third = p.publish("json", "2.0.0", "");
    git(&folder, &["tag", "v2.0.0"]);
    let head = p.publish("json", "2.1.0", "");
    let f = p.fetcher(true);
    let address = Address::parse(&address_of(&folder)).unwrap();
    let one = dream_package::Version::new(1, 2, 0).line();
    assert_eq!(f.newest("json", &address, Some(one)).unwrap().commit.as_str(), second);
    assert_eq!(f.newest("json", &address, None).unwrap().commit.as_str(), third);
    assert_eq!(f.newest("json", &address, Some(dream_package::Version::new(3, 0, 0).line())).unwrap().commit.as_str(), head);
    assert_eq!(f.named(&address, "main").unwrap().as_str(), head);
    assert_eq!(f.named(&address, "json-v1.10.0").unwrap().as_str(), second);
    assert!(f.named(&address, "--all").is_err() && f.named(&address, "none").unwrap_err().contains("no tag and no branch"));
    let absent = Commit::parse(&"1".repeat(40)).unwrap();
    let e = p.resolve(&p.at("json", absent.as_str()), &Lock::default(), true).unwrap_err();
    assert!(e.contains("has no commit"), "{e}");
    let nowhere = Address::parse("file:///nowhere/at/all").unwrap();
    assert!(f.newest("json", &nowhere, None).unwrap_err().contains("cannot be asked"));
    let d = Dependency { name: "json".into(), source: Source::Git { address: nowhere, commit: absent, folder: String::new() }, line: 1 };
    assert!(p.resolve(&(d.render() + "\n"), &Lock::default(), false).unwrap_err().contains("not on this machine yet"));
}
