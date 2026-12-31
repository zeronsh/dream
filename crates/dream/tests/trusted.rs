use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn wrong_modules() -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/trusted");
    let mut all: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    all.sort();
    all
}
fn dream(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(dir).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").output().unwrap()
}
fn errors(said: &str) -> Vec<(String, u32)> {
    let mut out = vec![];
    let mut code = None;
    for l in said.lines() {
        if let Some(rest) = l.strip_prefix("error[") {
            code = rest.split_once(']').map(|x| x.0.to_owned());
        } else if let Some((_, at)) = l.split_once("--> main.dream:")
            && let Some(code) = code.take()
        {
            out.push((code, at.split(':').next().unwrap().parse().unwrap()));
        }
    }
    out
}
fn folder(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("trusted").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn a_wrong_module_is_refused_and_stops_when_its_conditions_are_accepted() {
    let all = wrong_modules();
    assert!(all.len() >= 33);
    let wrong = par_map(all.len(), 1, |i| {
        let name = all[i].file_stem().unwrap().to_str().unwrap();
        let dir = folder(name);
        std::fs::copy(&all[i], dir.join("main.dream")).unwrap();
        let expected = std::fs::read_to_string(all[i].with_extension("expect")).unwrap();
        let mut wrong = vec![];
        let checked = dream(&dir, &["check", "main.dream"]);
        let found = errors(&String::from_utf8_lossy(&checked.stderr));
        let mut wanted = vec![];
        for line in expected.lines() {
            let (what, value) = line.strip_prefix("== ").unwrap().split_once(' ').unwrap();
            if what == "check" {
                let (code, at) = value.split_once(' ').unwrap();
                wanted.push((code.to_owned(), at.parse().unwrap()));
                continue;
            }
            let accepted = dream(&dir, &["check", "--accept-assume", "main.dream"]);
            let ran = dream(&dir, &["run", &format!("--{what}"), "main.dream"]);
            let said = String::from_utf8_lossy(&ran.stderr).into_owned();
            if !accepted.status.success() || ran.status.success() || !said.contains(value) {
                wrong.push(format!("{name} {what}: {said}"));
            }
        }
        if found != wanted {
            wrong.push(format!("{name}: found {found:?} instead of {wanted:?}"));
        }
        wrong
    });
    let wrong = wrong.concat();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn an_allocator_that_keeps_its_promises_is_left_alone() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/trusted/allocators");
    let all: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    assert!(all.len() >= 6);
    let wrong = par_map(all.len(), 1, |i| {
        let dir = folder(all[i].file_stem().unwrap().to_str().unwrap());
        std::fs::copy(&all[i], dir.join("main.dream")).unwrap();
        let accepted = dream(&dir, &["check", "--accept-assume", "main.dream"]);
        assert!(accepted.status.success(), "{}", String::from_utf8_lossy(&accepted.stderr));
        let mut wrong = vec![];
        for engine in ["--debug", "--interp", "-O"] {
            let ran = dream(&dir, &["run", engine, "main.dream"]);
            if !ran.status.success() || ran.stdout != b"1737\n1777\n1817\n" {
                wrong.push(format!("{} {engine}: {}{}", all[i].display(), String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr)));
            }
        }
        wrong
    });
    let wrong = wrong.concat();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_build_can_refuse_what_was_only_assumed() {
    let dir = folder("refused");
    std::fs::create_dir_all(dir.join("lib")).unwrap();
    std::fs::write(dir.join("lib/raw.dream"), "@trusted\n\nuse std.intrinsics.slice_ptr\n\npub fn first(xs: [u32]) -> u32 { slice_ptr(xs).load() }\n").unwrap();
    std::fs::write(dir.join("main.dream"), "use lib.raw.first\n\nfn main()\n    needs Out\n{\n    Out.println(\"{first([4, 5])}\")\n}\n").unwrap();
    let said = |args: &[&str]| {
        let o = dream(&dir, args);
        (o.status.success(), format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)))
    };
    let (ok, text) = said(&["run", "main.dream"]);
    assert!(!ok && text.contains("error[E0714]"), "{text}");
    let (ok, text) = said(&["run", "--accept-assume", "main.dream"]);
    assert!(ok && text == "4\n", "{text}");
    assert_eq!(std::fs::read_to_string(dir.join("dream.assume")).unwrap(), "lib.raw.first: ready(slice_ptr(xs), 1)\n");
    for (modules, fine) in [("", false), ("=lib", false), ("=lib.raw", false), ("=other,lib.raw", false), ("=main", true), ("=li", true)] {
        let (ok, text) = said(&["run", &format!("--no-assume{modules}"), "main.dream"]);
        assert!(ok == fine && fine != text.contains("error[E0715]"), "{modules}: {text}");
    }
    std::fs::remove_file(dir.join("dream.assume")).unwrap();
    for (modules, code) in [("=main", "error[E0714]"), ("=lib", "error[E0715]"), ("", "error[E0715]")] {
        let (ok, text) = said(&["run", &format!("--no-assume{modules}"), "main.dream"]);
        assert!(!ok && text.contains(code) && text.matches("error[").count() == 1, "{modules}: {text}");
    }
    assert!(said(&["run", "--accept-assume", "main.dream"]).0);
    let text = std::fs::read_to_string(dir.join("lib/raw.dream")).unwrap();
    std::fs::write(dir.join("lib/raw.dream"), text.replace(".load()", ".add(1).load()")).unwrap();
    let (ok, text) = said(&["run", "main.dream"]);
    assert!(!ok && text.contains("error[E0714]") && text.contains("is recorded"), "{text}");
}

#[test]
fn a_build_for_another_system_keeps_what_was_assumed_for_this_one() {
    let dir = folder("systems");
    std::fs::write(dir.join("main.dream"), "@trusted\n\nuse std.memory.aligned\n\nfn first(at: usize)\n    requires aligned<usize>(at)\n{ }\n\nfn by_four(at: usize) { first(at & ~3) }\n\nfn main() { by_four(64) }\n").unwrap();
    let recorded = || std::fs::read_to_string(dir.join("dream.assume")).unwrap_or_default();
    let ran = |args: &[&str]| assert!(dream(&dir, args).status.success(), "{args:?}");
    ran(&["build", "--accept-assume", "main.dream"]);
    let here = recorded();
    assert!(here.starts_with("main.by_four: aligned("), "{here}");
    ran(&["build", "--target=wasm32-wasi", "main.dream", "-o", "main.wasm"]);
    assert_eq!(recorded(), here);
    ran(&["build", "main.dream"]);
}

#[test]
fn programs_of_one_folder_keep_the_assumptions_of_each_other() {
    let dir = folder("neighbours");
    let raw = "@trusted\n\nuse std.intrinsics.slice_ptr\n\nfn first(xs: [u32]) -> u32 { slice_ptr(xs).load() }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{first([4, 5])}\")\n}\n";
    for name in ["one", "two"] {
        std::fs::write(dir.join(format!("{name}.dream")), raw).unwrap();
    }
    std::fs::write(dir.join("safe.dream"), "fn main() {}\n").unwrap();
    let ran = |args: &[&str]| assert!(dream(&dir, args).status.success(), "{args:?}");
    let recorded = || std::fs::read_to_string(dir.join("dream.assume")).unwrap_or_default();
    ran(&["run", "--accept-assume", "one.dream"]);
    ran(&["run", "safe.dream"]);
    ran(&["run", "--accept-assume", "two.dream"]);
    ran(&["run", "one.dream"]);
    assert_eq!(recorded(), "one.first: ready(slice_ptr(xs), 1)\ntwo.first: ready(slice_ptr(xs), 1)\n");
    std::fs::remove_file(dir.join("one.dream")).unwrap();
    ran(&["run", "safe.dream"]);
    assert_eq!(recorded(), "two.first: ready(slice_ptr(xs), 1)\n");
    std::fs::create_dir_all(dir.join("two")).unwrap();
    std::fs::write(dir.join("two/plain.dream"), "pub fn four() -> u32 { 4 }\n").unwrap();
    std::fs::write(dir.join("three.dream"), "use two.plain.four\n\nfn main() { assert four() == 4 }\n").unwrap();
    ran(&["run", "three.dream"]);
    assert_eq!(recorded(), "two.first: ready(slice_ptr(xs), 1)\n");
    std::fs::write(dir.join("two.dream"), "fn main() {}\n").unwrap();
    ran(&["run", "two.dream"]);
    assert_eq!(recorded(), "");
}

#[test]
fn a_type_that_changes_only_through_mut_needs_no_line_where_its_modules_show_it() {
    let dir = folder("exclusive");
    let cell = "@trusted\n\n@exclusive\npub struct Cell { pub at: ptr<i64> }\n\npub fn cell(value: i64) -> Cell\n    needs Alloc\n{\n    let at = Alloc.alloc(8, 8).cast<i64>()\n    at.store(value)\n    Cell { at }\n}\n\nimpl Cell {\n    pub fn get(self) -> i64 { self.at.load() }\n    pub fn put(self, value: i64) { self.at.store(value) }\n}\n".to_string();
    let main = "use cell.cell\nuse std.alloc.Heap\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    var c = cell(1)\n    c.put(2)\n    Out.println(\"{c.get()}\")\n}\n";
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    let recorded = || std::fs::read_to_string(dir.join("dream.assume")).unwrap_or_default();
    let said = |args: &[&str]| {
        let done = dream(&dir, args);
        (done.status.success(), String::from_utf8_lossy(&[done.stdout, done.stderr].concat()).into_owned())
    };
    const LINE: &str = "cell.Cell: it changes only through mut\n";
    write("cell.dream", &cell);
    write("main.dream", main);
    let (ok, text) = said(&["check", "main.dream"]);
    assert!(!ok && text.contains("`put` changes what the `ptr` leads to without `mut`"), "{text}");
    let (ok, text) = said(&["run", "--accept-assume", "main.dream"]);
    assert!(ok && text.contains("warning[W0530]") && recorded().starts_with(LINE), "{text}{}", recorded());
    let right = cell.replace("fn put(self", "fn put(mut self");
    write("cell.dream", &right);
    let (ok, text) = said(&["check", "main.dream"]);
    assert!(ok && !text.contains("W0530"), "{text}");
    let (ok, text) = said(&["run", "main.dream"]);
    assert!(ok && text == "2\n" && recorded().starts_with(LINE), "{text}{}", recorded());
    let without = recorded().replace(LINE, "");
    write("dream.assume", &without);
    let (ok, text) = said(&["run", "main.dream"]);
    assert!(ok && text == "2\n" && recorded() == without, "{text}{}", recorded());
    write("far.dream", "@trusted\n\nuse cell.Cell\n\npub fn over(c: Cell, value: i64) { c.at.store(value) }\n");
    write("other.dream", &main.replace("use std", "use far.over\nuse std").replace("c.put(2)", "over(c, 2)"));
    let (ok, text) = said(&["check", "other.dream"]);
    assert!(!ok && text.contains("`over` changes what the `ptr` leads to without `mut`") && text.contains("cell.Cell` needs `it changes only through mut`"), "{text}");
    let (ok, text) = said(&["run", "--accept-assume", "other.dream"]);
    assert!(ok && recorded().starts_with(LINE), "{text}{}", recorded());
    let (ok, text) = said(&["run", "main.dream"]);
    assert!(ok && text == "2\n" && recorded().starts_with(LINE), "{text}{}", recorded());
    assert!(said(&["run", "other.dream"]).0);
}

#[test]
fn a_function_for_every_type_breaks_a_promise_only_where_it_is_given_the_type() {
    let dir = folder("exclusive_for_all");
    std::fs::write(dir.join("kept.dream"), "@trusted\n\nuse std.intrinsics.{addr_of, int_to_ptr}\n\n@exclusive\npub struct Kept { at: ptr<i64> }\n\npub fn kept() -> Kept\n    needs Alloc\n{\n    let at = Alloc.alloc(8, 8).cast<i64>()\n    at.store(1)\n    Kept { at }\n}\n\nimpl Kept {\n    pub fn get(self) -> i64 { self.at.load() }\n}\n\npub fn poke<T>(t: T) { int_to_ptr<i64>(addr_of(t).cast<usize>().load()).store(5) }\n\npub trait Has { type Inner }\n\npub fn poke_inside<M: Has>(m: M, x: M.Inner) { int_to_ptr<i64>(addr_of(x).cast<usize>().load()).store(5) }\n\npub fn number_of<T>(x: T) -> usize { addr_of(x).address() }\n\npub struct Wrap<T> { of: ptr<T>?, n: i64 }\n\npub fn grow<T>(x: T, n: i64) {\n    if n == 0 { _ = addr_of(x).cast<u8>().load() }\n    if n > 0 { grow(Wrap<T> { of: None, n }, n - 1) }\n}\n\npub fn double<T: Copy>(x: T, n: i64) {\n    if n == 0 { _ = addr_of(x).cast<u8>().load() }\n    if n > 0 { double((x, x), n - 1) }\n}\n").unwrap();
    let main = "use kept.{Has, Kept, double, grow, kept, number_of, poke, poke_inside}\nuse std.alloc.Heap\n\nstruct Mark {}\nimpl Has for Mark { type Inner = Kept }\nstruct Plain {}\nimpl Has for Plain { type Inner = usize }\n\nfn again<T>(t: T) { poke(t) }\nfn again_inside<M: Has>(m: M, x: M.Inner) { poke(x) }\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    let k = kept()\n    if k.get() == 7 { again(9usize) }\n    Out.println(\"{k.get()}\")\n}\n";
    for (given, breaks) in [("again(9usize)", false), ("again(k)", true), ("again((1, k.get()))", false), ("poke_inside(Mark {}, k)", true), ("poke_inside(Plain {}, 9usize)", false), ("again_inside(Mark {}, k)", true), ("again_inside(Plain {}, 9usize)", false), ("_ = number_of(k)", true), ("_ = number_of(9usize)", false), ("grow(9usize, 0)", true), ("double(9usize, 0)", true)] {
        std::fs::write(dir.join("main.dream"), main.replace("again(9usize)", given)).unwrap();
        let done = dream(&dir, &["check", "main.dream"]);
        let text = String::from_utf8_lossy(&[done.stdout, done.stderr].concat()).into_owned();
        assert_eq!(text.contains("it changes only through mut"), breaks, "{given}: {text}");
    }
}

struct Random(u64);
impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }
    fn one_of(&mut self, all: &[String]) -> String {
        all[self.below(all.len())].clone()
    }
}

struct Writer {
    r: Random,
    out: String,
    names: usize,
    places: Vec<String>,
    numbers: Vec<String>,
    boxes: Vec<String>,
    keeps: bool,
}

impl Writer {
    fn line(&mut self, depth: usize, text: &str) {
        self.out += &format!("{}{text}\n", "    ".repeat(depth));
    }
    fn fresh(&mut self, kind: &str) -> String {
        self.names += 1;
        format!("{kind}{}", self.names)
    }
    fn number(&mut self) -> String {
        match self.r.below(5) {
            0 => self.r.one_of(&self.numbers.clone()),
            1 => format!("{} + {}", self.r.one_of(&self.numbers.clone()), self.r.below(3)),
            _ => self.r.below(5).to_string(),
        }
    }
    fn place(&mut self) -> String {
        let p = self.r.one_of(&self.places.clone());
        if self.r.below(2) == 0 { p } else { format!("{p}.add({})", self.number()) }
    }
    fn state(&mut self, p: &str, n: &str) -> String {
        match self.r.below(6) {
            0 => format!("inside({p}, {n})"),
            1 => format!("ready({p}, {n})"),
            2 => format!("within({p}, {n})"),
            _ => format!("inside({p}, {n}) && ready({p}, {n})"),
        }
    }
    fn block(&mut self, depth: usize, count: usize) {
        let known = (self.places.len(), self.numbers.len(), self.boxes.len());
        for _ in 0..count {
            self.statement(depth);
        }
        self.places.truncate(known.0);
        self.numbers.truncate(known.1);
        self.boxes.truncate(known.2);
    }
    fn statement(&mut self, depth: usize) {
        match self.r.below(if depth > 3 { 10 } else { 16 }) {
            0 | 1 => {
                let (p, n) = (self.place(), self.number());
                self.line(depth, &format!("{p}.store({n})"));
            }
            2 | 3 => {
                let p = self.place();
                self.line(depth, &format!("sum = sum * 3 + {p}.load()"));
            }
            4 => {
                let (name, p) = (self.fresh("p"), self.place());
                self.line(depth, &format!("let {name} = {p}"));
                self.places.push(name);
            }
            5 => {
                let (p, n) = (self.r.one_of(&self.places.clone()), 1 + self.r.below(4));
                self.line(depth, &format!("for i in 0..{n} {{ {p}.add(i).store(i) }}"));
            }
            6 => {
                let (name, n) = (self.fresh("p"), 1 + self.r.below(5));
                self.line(depth, &format!("let {name} = Alloc.alloc({}, 8).cast<usize>()", n * 8));
                if self.r.below(4) > 0 {
                    self.line(depth, &format!("for i in 0..{n} invariant ready({name}, i) {{ {name}.add(i).store(i * 2) }}"));
                }
                self.places.push(name);
            }
            7 => {
                let (p, q, n) = (self.place(), self.place(), self.number());
                let how = if self.r.below(2) == 0 { "copy_from" } else { "move_from" };
                self.line(depth, &format!("{p}.{how}({q}, {n})"));
            }
            8 => {
                let (p, n) = (self.r.one_of(&self.places.clone()), 1 + self.r.below(5));
                self.line(depth, &format!("Alloc.free({p}.cast<u8>(), {}, 8)", n * 8));
            }
            9 if self.keeps => {
                let (name, p, n) = (self.fresh("b"), self.place(), self.number());
                self.line(depth, &format!("let {name} = Row {{ at: {p}, len: {n} }}"));
                self.boxes.push(name);
            }
            10 | 11 => {
                let (a, b) = (self.number(), self.number());
                self.line(depth, &format!("if {a} < {b} {{"));
                let count = 1 + self.r.below(3);
                self.block(depth + 1, count);
                self.line(depth, "}");
            }
            12 => {
                let (name, n) = (self.fresh("i"), self.number());
                self.line(depth, &format!("for {name} in 0..{n}"));
                for _ in 0..self.r.below(3) {
                    let (p, n) = (self.r.one_of(&self.places.clone()), if self.r.below(2) == 0 { name.clone() } else { self.number() });
                    let state = self.state(&p, &n);
                    self.line(depth + 1, &format!("invariant {state}"));
                }
                self.line(depth, "{");
                self.numbers.push(name);
                let count = 1 + self.r.below(3);
                self.block(depth + 1, count);
                self.numbers.pop();
                self.line(depth, "}");
            }
            13 if self.places.iter().any(|p| p == "a") => {
                let (p, q, n) = (self.place(), self.place(), self.number());
                self.line(depth, &format!("sum = sum * 3 + helper({p}, {q}, {n})"));
            }
            _ if !self.boxes.is_empty() => {
                let b = self.r.one_of(&self.boxes.clone());
                let (n, m) = (self.number(), self.number());
                match self.r.below(3) {
                    0 => self.line(depth, &format!("sum = sum * 3 + {b}.total()")),
                    1 => self.line(depth, &format!("if {n} < {b}.len {{ {b}.at.add({n}).store({m}) }}")),
                    _ => self.line(depth, &format!("{b}.put({n}, {m})")),
                }
            }
            _ => {
                let (name, n) = (self.fresh("n"), self.number());
                self.line(depth, &format!("let {name} = {n}"));
                self.numbers.push(name);
            }
        }
    }
}

fn written(seed: u64) -> String {
    let mut w = Writer { r: Random(seed), out: String::new(), names: 0, places: vec!["p".into(), "q".into()], numbers: vec!["n".into()], boxes: vec![], keeps: false };
    w.line(0, "@trusted\n\nuse std.memory.{inside, ready, within}\n");
    let promise = w.state("at", "len");
    w.line(0, &format!("struct Row {{\n    at: ptr<usize>\n    len: usize\n    invariant {promise}\n}}\n"));
    w.line(0, "impl Row {\n    fn total(self) -> usize {\n        var sum = 0usize\n        for i in 0..self.len { sum = sum * 5 % 1000 + self.at.add(i).load() % 10 }\n        sum\n    }");
    let bound = if w.r.below(3) == 0 { "<=" } else { "<" };
    w.line(0, &format!("    fn put(self, i: usize, x: usize) {{ if i {bound} self.len {{ self.at.add(i).store(x) }} }}\n}}\n"));
    w.line(0, "fn helper(p: ptr<usize>, q: ptr<usize>, n: usize) -> usize\n    needs Alloc");
    for p in ["p", "q"] {
        for _ in 0..w.r.below(3) {
            let n = w.number();
            let state = w.state(p, &n);
            w.line(1, &format!("requires {state}"));
        }
    }
    w.line(0, "{\n    var sum = 0usize");
    let count = 2 + w.r.below(4);
    w.block(1, count);
    w.line(0, "    sum % 1000\n}\n\nfn main(args: [str])\n    needs Alloc, Out\n{\n    var sum = 0usize\n    let one = args.len");
    (w.places, w.numbers, w.keeps) = (vec![], vec!["one".into()], true);
    for name in ["a", "b"] {
        let n = 2 + w.r.below(4);
        w.line(1, &format!("let {name} = Alloc.alloc({}, 8).cast<usize>()", n * 8));
        w.line(1, &format!("for i in 0..{n} invariant ready({name}, i) {{ {name}.add(i).store(i + 1) }}"));
        w.places.push(name.into());
    }
    let count = 3 + w.r.below(6);
    w.block(1, count);
    w.line(0, "    Out.println(\"{sum}\")\n}");
    w.out.replace("sum = sum * 3 + ", "sum = sum * 3 % 1000 + ")
}

fn without_what_is_open(dir: &Path, mut text: String) -> Option<String> {
    for _ in 0..12 {
        std::fs::write(dir.join("main.dream"), &text).unwrap();
        let checked = dream(dir, &["check", "main.dream"]);
        if checked.status.success() {
            return Some(text);
        }
        let open: Vec<usize> = errors(&String::from_utf8_lossy(&checked.stderr)).into_iter().map(|e| e.1 as usize - 1).collect();
        let is_whole = |l: &str| l.matches('{').count() == l.matches('}').count() && !l.trim_start().starts_with("for ") || l.trim_end().ends_with('}') && l.contains(" { ");
        let kept: Vec<&str> = text.lines().enumerate().filter(|(i, l)| !(open.contains(i) && is_whole(l))).map(|x| x.1).collect();
        if open.is_empty() || kept.len() == text.lines().count() {
            return None;
        }
        text = kept.join("\n") + "\n";
    }
    None
}

#[test]
fn a_value_of_many_parts_is_known_to_be_whole() {
    let dir = folder("many_parts");
    let fields = |n: &str| (0..40).map(|i| format!("    {n}{i}: Vec<u8> = []\n")).collect::<String>();
    let text = format!(
        "@trusted\n\nuse std.memory.lasting\n\nstruct A {{\n{}}}\n\nstruct B {{\n{}}}\n\nenum Link {{\n    X(A)\n    Y(B)\n}}\n\nfn keep(p: ptr<Link>, move l: Link)\n    requires lasting(p, 1)\n{{\n    p.store(move l)\n}}\n\nfn asked<R>(p: ptr<Link>, act: once fn(view Link) -> R) -> R\n    requires lasting(p, 1)\n{{\n    act(p.peek())\n}}\n\nfn main() {{}}\n",
        fields("a"),
        fields("b")
    );
    let check = |text: &str| {
        std::fs::write(dir.join("main.dream"), text).unwrap();
        errors(&String::from_utf8_lossy(&dream(&dir, &["check", "main.dream"]).stderr))
    };
    assert_eq!(check(&text), []);
    let shown = text.replace("requires lasting(p, 1)\n{\n    act", "requires p.address() != 0\n{\n    act");
    assert!(shown != text && check(&shown).iter().any(|e| e.0 == "E0714"));
}

#[test]
fn a_module_whose_conditions_are_all_proven_never_stops() {
    let asked = |name: &str, usual: u64| std::env::var(name).ok().and_then(|r| r.parse().ok()).unwrap_or(usual);
    let (rounds, first) = (asked("DREAM_ROUNDS", 64) as usize, asked("DREAM_SEED", 1));
    let run = |dir: &Path| ["--interp", "--debug", "--release"].map(|how| dream(dir, &["run", how, "--accept-assume", "main.dream"]));
    let said = |o: &Output| String::from_utf8_lossy(&o.stderr).into_owned();
    let found = par_map(rounds, 1, |i| {
        let dir = folder(&format!("random{i}"));
        let text = written((first + i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        std::fs::write(dir.join("main.dream"), &text).unwrap();
        let open = errors(&said(&dream(&dir, &["check", "main.dream"])));
        if let Some(other) = open.iter().find(|e| e.0 != "E0714") {
            return (Some(format!("round {i}: {other:?}\n{text}")), 0, 0);
        }
        let [stepped, watched, _] = run(&dir);
        let stops = !stepped.status.success();
        let clear = |o: &Output| o.status.success() || said(o).contains("panic: ");
        let same = stops || watched.status.success() && stepped.stdout == watched.stdout;
        let mut wrong = (stops && open.is_empty() || !same || !clear(&stepped) || !clear(&watched)).then(|| format!("round {i}, {} open\n{text}\n{}\n{}\n", open.len(), said(&stepped), said(&watched)));
        let _ = std::fs::remove_file(dir.join("dream.assume"));
        let proven = without_what_is_open(&dir, text);
        if let Some(text) = &proven {
            let all = run(&dir);
            if all.iter().any(|o| !o.status.success() || o.stdout != all[0].stdout) {
                wrong = Some(format!("round {i}, everything is proven\n{text}\n{}", all.iter().map(|o| format!("{}{}\n", String::from_utf8_lossy(&o.stdout), said(o))).collect::<String>()));
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
        (wrong, proven.map_or(0, |t| t.matches(".store(").count() + t.matches(".load()").count()), stops as usize)
    });
    let wrong: Vec<&str> = found.iter().filter_map(|x| x.0.as_deref()).collect();
    assert!(wrong.is_empty(), "{} of {rounds}\n{}", wrong.len(), wrong[..wrong.len().min(3)].join("\n"));
    let (proven, uses, stopped) = (found.iter().filter(|x| x.1 > 0).count(), found.iter().map(|x| x.1).sum::<usize>(), found.iter().map(|x| x.2).sum::<usize>());
    println!("{proven} proven with {uses} uses of memory, {stopped} stopped");
    assert!(proven * 2 >= rounds && stopped * 4 >= rounds, "{proven} proven, {stopped} stopped of {rounds}");
}

#[test]
fn every_word_of_the_block_of_a_thread_has_one_name() {
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let mut names = std::collections::BTreeMap::<usize, std::collections::BTreeSet<String>>::new();
    for file in std::fs::read_dir(std).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")) {
        for l in std::fs::read_to_string(file).unwrap().lines() {
            let l = l.strip_prefix("pub ").unwrap_or(l);
            if let Some((name, at)) = l.strip_prefix("const ").and_then(|l| l.split_once(": usize = "))
                && name.ends_with("_WORD")
                && let Ok(at) = at.parse()
            {
                names.entry(at).or_default().insert(name.to_owned());
            }
        }
    }
    assert!(names.len() > 30);
    names.retain(|_, n| n.len() > 1);
    assert!(names.is_empty(), "{names:?}");
}

#[test]
fn a_copy_of_a_place_that_changes_is_told_and_can_name_the_place() {
    let dir = folder("copied");
    let cell = "@trusted\n\nuse std.intrinsics.{addr_of_mut, int_to_ptr}\n\npub fn held_at<T>(at: u64) -> mut T { int_to_ptr<T>(at as usize).place() }\n\npub fn address<T>(mut x: T) -> u64 { addr_of_mut(mut x).address() as u64 }\n";
    let main = "use cell.{address, held_at}\n\nstruct Big { words: [u64; 8] = [7; 8] }\n\nfn main()\n    needs Out\n{\n    var big = Big {}\n    let at = address(mut big)\n    let seen = held_at<Big>(at)\n    held_at<Big>(at).words[0] = 100\n    Out.println(\"{seen.words[0]}\")\n}\n";
    std::fs::write(dir.join("cell.dream"), cell).unwrap();
    let ran = || {
        let o = dream(&dir, &["run", "--accept-assume", "main.dream"]);
        (String::from_utf8_lossy(&o.stdout).into_owned(), String::from_utf8_lossy(&o.stderr).into_owned())
    };
    std::fs::write(dir.join("main.dream"), main.replace("let seen", "let seen: Big")).unwrap();
    let (shown, told) = ran();
    assert!(shown == "7\n" && !told.contains("W0528"), "{shown}{told}");
    std::fs::write(dir.join("main.dream"), main).unwrap();
    let (shown, told) = ran();
    let wanted = "\
warning[W0528]: this gives a place, of which `seen` is a copy
  --> main.dream:10:16
   |
10 |     let seen = held_at<Big>(at)
   |                ^^^^^^^^^^^^^^^^
11 |     held_at<Big>(at).words[0] = 100
   |     ------------------------------- the place may change here
12 |     Out.println(\"{seen.words[0]}\")
   |                   ---- and `seen` still has what was there before
   = `let seen: Big = ..` says that a copy is meant; `let seen = mut ..` names the place itself
   = try: let seen: Big = held_at<Big>(at)
";
    assert!(shown == "7\n" && told.contains(wanted), "{shown}{told}");
    assert!(dream(&dir, &["fix", "main.dream"]).status.success());
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), main.replace("let seen", "let seen: Big"));
    let (shown, told) = ran();
    assert!(shown == "7\n" && !told.contains("W0528"), "{shown}{told}");
    std::fs::write(dir.join("main.dream"), main.replace("= held_at", "= mut held_at")).unwrap();
    let (shown, told) = ran();
    assert!(shown == "100\n" && !told.contains("W0528"), "{shown}{told}");
}

#[test]
fn a_copy_of_a_place_is_told_in_programs_of_any_size() {
    let dir = folder("copied_large");
    let head = "@trusted\n\nuse std.intrinsics.int_to_ptr\n\nfn held_at<T>(at: u64) -> mut T { int_to_ptr<T>(at as usize).place() }\n\nstruct Last { n: u64 }\n\nfn change(at: u64) { held_at<Last>(at).n = 100 }\n\n";
    let all = |n: usize, one: fn(usize) -> String| (0..n).map(one).collect::<String>();
    let parts = |n| {
        let (types, fields) = (all(n, |i| format!("struct P{i} {{ n: u8 }}\n")), all(n, |i| format!("p{i}: P{i}, ")));
        format!("{types}struct Whole {{ {fields}last: Last }}\n\nfn seen(at: u64) -> u64 {{\n    let a = held_at<Whole>(at)\n    change(at)\n    a.last.n\n}}\n")
    };
    let calls = |n| {
        let (functions, sums) = (all(n, |i| format!("fn f{i}(n: u64) -> u64 {{ n +% {i} }}\n")), all(n, |i| format!("    sum = sum +% f{i}(at)\n")));
        format!("{functions}fn all(at: u64) -> u64 {{\n    change(at)\n    var sum = 0u64\n{sums}    sum\n}}\n\nfn seen(at: u64) -> u64 {{\n    let a = held_at<Last>(at)\n    _ = all(at)\n    a.n\n}}\n")
    };
    for text in [parts(3), parts(70), parts(1000), calls(3), calls(401), calls(2000)] {
        std::fs::write(dir.join("main.dream"), format!("{head}{text}\nfn main() needs Out {{ Out.println(\"{{seen(8)}}\") }}\n")).unwrap();
        let told = String::from_utf8_lossy(&dream(&dir, &["check", "--accept-assume", "main.dream"]).stderr).into_owned();
        assert_eq!(told.matches("W0528").count(), 1, "{told}");
    }
}

const CELLS: &str = "@trusted\n\nuse std.intrinsics.{addr_of_mut, int_to_ptr}\n\npub fn held_at<T>(at: u64) -> mut T { int_to_ptr<T>(at as usize).place() }\n\npub fn address<T>(mut x: T) -> u64 { addr_of_mut(mut x).address() as u64 }\n\npub struct Cells { of: [u64; 4] = [7; 4] }\n\nimpl Cells {\n    pub fn at(mut self, i: usize) -> mut u64 { self.of[i] }\n}\n";

fn of_a_copy(dir: &Path, head: &str, lines: &[&str]) -> (String, String) {
    let body: String = lines.iter().map(|l| format!("    {l}\n")).collect();
    std::fs::write(dir.join("cell.dream"), CELLS).unwrap();
    std::fs::write(dir.join("main.dream"), format!("{head}use cell.{{address, held_at, Cells}}\n\nfn main()\n    needs Out\n{{\n{body}}}\n")).unwrap();
    again_of_a_copy(dir)
}

fn again_of_a_copy(dir: &Path) -> (String, String) {
    let o = dream(dir, &["run", "--accept-assume", "main.dream"]);
    (String::from_utf8_lossy(&o.stdout).into_owned(), String::from_utf8_lossy(&o.stderr).into_owned())
}

#[test]
fn a_copy_of_a_place_is_told_for_each_type_that_is_copied_and_where_an_argument_lends_the_place() {
    let dir = folder("copied_numbers");
    let number = ["var n = 7u64", "let at = address(mut n)", "let seen = held_at<u64>(at)", "held_at<u64>(at) = 100", "Out.println(\"{seen}\")"];
    let lent = ["var m = Cells {}", "let seen = m.at(0)", "m.at(0) = 100", "Out.println(\"{seen} {m.of[0]}\")"];
    let looped = ["var m = Cells {}", "var sum = 0u64", "for i in 0..2u64 {", "    let seen = m.at(0)", "    m.at(0) = 100 + i", "    sum += seen", "}", "Out.println(\"{sum}\")"];
    for (lines, says) in [(&number[..], "7\n"), (&lent[..], "7 100\n"), (&looped[..], "107\n")] {
        let (shown, told) = of_a_copy(&dir, "", lines);
        assert!(shown == says && told.contains("warning[W0528]: this gives a place, of which `seen` is a copy") && told.contains("the place may change here"), "{shown}{told}");
        assert!(told.contains("`let seen: u64 = ..` says that a copy is meant; `let seen = mut ..` names the place itself"), "{told}");
        let before = std::fs::read_to_string(dir.join("main.dream")).unwrap();
        assert!(dream(&dir, &["fix", "main.dream"]).status.success());
        assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), before.replace("let seen", "let seen: u64"));
        let (shown, told) = again_of_a_copy(&dir);
        assert!(shown == says && !told.contains("W0528"), "{shown}{told}");
    }
}

#[test]
fn the_address_of_a_copy_of_a_place_is_told() {
    let dir = folder("copied_addresses");
    let head = "@trusted\n\nuse std.intrinsics.addr_of\n";
    let lines = ["var m = Cells {}", "let seen = m.at(0)", "let at = addr_of(seen)", "Out.println(\"{at.load()}\")"];
    let (shown, told) = of_a_copy(&dir, head, &lines);
    assert!(shown == "7\n" && told.contains("warning[W0528]") && told.contains("this is the address of the copy, not of the place"), "{shown}{told}");
    let (shown, told) = of_a_copy(&dir, head, &lines.map(|l| if l.starts_with("let seen") { "let seen: u64 = m.at(0)" } else { l }));
    assert!(shown == "7\n" && !told.contains("W0528"), "{shown}{told}");
}

#[test]
fn a_copy_of_a_place_that_cannot_have_changed_is_not_told() {
    let dir = folder("copied_quietly");
    let unchanged = ["var m = Cells {}", "m.at(0) = 5", "let seen = m.at(0)", "Out.println(\"{seen} {m.of[0]}\")"];
    let read_before = ["var m = Cells {}", "let seen = m.at(0)", "Out.println(\"{seen}\")", "m.at(0) = 100", "Out.println(\"{m.of[0]}\")"];
    let another = ["var m = Cells {}", "var other = Cells {}", "let seen = m.at(0)", "other.at(0) = 100", "Out.println(\"{seen} {other.of[0]}\")"];
    let each_time = ["var m = Cells {}", "for i in 0..3u64 {", "    let seen = m.at(0)", "    m.at(0) = seen + i", "}", "Out.println(\"{m.of[0]}\")"];
    for (lines, says) in [(&unchanged[..], "5 5\n"), (&read_before[..], "7\n100\n"), (&another[..], "7 100\n"), (&each_time[..], "10\n")] {
        let (shown, told) = of_a_copy(&dir, "", lines);
        assert!(shown == says && !told.contains("W0528"), "{shown}{told}");
    }
}

#[test]
fn the_type_of_a_copy_is_brought_into_scope_or_only_told() {
    let dir = folder("copied_types");
    let shapes = "pub struct Spot { x: u32 = 1 }\n\npub struct Many<T> { v: [T; 4] }\n\nimpl<T> Many<T> {\n    pub fn at(mut self, i: usize) -> mut T { self.v[i] }\n}\n\npub fn many() -> Many<Spot> { Many { v: [Spot {}; 4] } }\n";
    let main = "use shapes.many\n\nfn main()\n    needs Out\n{\n    var m = many()\n    let s = m.at(0)\n    m.at(0).x = 9\n    Out.println(\"{s.x} {m.v[0].x}\")\n}\n";
    std::fs::write(dir.join("shapes.dream"), shapes).unwrap();
    std::fs::write(dir.join("main.dream"), main).unwrap();
    assert!(dream(&dir, &["fix", "main.dream"]).status.success());
    let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert_eq!(fixed, format!("use shapes.Spot\n{}", main.replace("let s ", "let s: Spot ")));
    let (shown, told) = again_of_a_copy(&dir);
    assert!(shown == "1 9\n" && !told.contains("W0528"), "{shown}{told}");
    let other = main.replace("fn main()", "struct Spot { y: u8 }\n\nfn main()");
    std::fs::write(dir.join("main.dream"), &other).unwrap();
    let (shown, told) = again_of_a_copy(&dir);
    assert!(shown == "1 9\n" && told.contains("W0528") && !told.contains("= try:"), "{shown}{told}");
    let o = dream(&dir, &["check", "main.dream"]);
    let told = String::from_utf8_lossy(&o.stderr);
    assert!(told.contains("W0528") && !told.contains("= try:"), "{told}");
    dream(&dir, &["fix", "main.dream"]);
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), other);
    std::fs::write(dir.join("main.dream"), main).unwrap();
    assert!(dream(&dir, &["fix", "main.dream"]).status.success());
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), fixed);
}
