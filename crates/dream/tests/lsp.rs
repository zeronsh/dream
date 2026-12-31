#[path = "common/skipped.rs"]
mod told;
#[path = "common/patient.rs"]
mod patient;

use dream_base::json::Json;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::OnceLock;
use std::sync::mpsc::{Receiver, channel};
use std::time::Duration;

const PATIENCE: Duration = Duration::from_secs(300);

struct Client {
    child: Child,
    to: Option<ChildStdin>,
    from: Receiver<Json>,
    pending: Vec<Json>,
    count: u32,
    root: PathBuf,
}

fn frame(body: &str) -> String {
    format!("Content-Length: {}\r\n\r\n{body}", body.len())
}
fn object(fields: &[(&str, Json)]) -> Json {
    Json::Object(fields.iter().map(|(n, x)| (n.to_string(), x.clone())).collect())
}
fn json(text: &str) -> Json {
    Json::parse(text).unwrap()
}
fn range(from: (u32, u32), to: (u32, u32)) -> Json {
    json(&format!("{{\"start\":{{\"line\":{},\"character\":{}}},\"end\":{{\"line\":{},\"character\":{}}}}}", from.0, from.1, to.0, to.1))
}

impl Client {
    fn started(name: &str) -> Client {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lsp").join(name);
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let mut child = Command::new(env!("CARGO_BIN_EXE_dream")).arg("lsp").current_dir(&root).env("XDG_CACHE_HOME", root.join("cache")).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        let mut out = BufReader::new(child.stdout.take().unwrap());
        let (send, from) = channel();
        std::thread::spawn(move || {
            loop {
                let mut length = 0;
                loop {
                    let mut line = String::new();
                    if out.read_line(&mut line).unwrap_or(0) == 0 {
                        return;
                    }
                    if line == "\r\n" {
                        break;
                    }
                    length = line.trim_end().strip_prefix("Content-Length: ").unwrap().parse().unwrap();
                }
                let mut body = vec![0; length];
                out.read_exact(&mut body).unwrap();
                if send.send(Json::parse(std::str::from_utf8(&body).unwrap()).unwrap()).is_err() {
                    return;
                }
            }
        });
        Client { to: child.stdin.take(), child, from, pending: vec![], count: 0, root }
    }
    fn ready(name: &str, capabilities: &str) -> Client {
        let mut c = Client::started(name);
        let answer = c.request("initialize", object(&[("capabilities", json(capabilities))]));
        assert_eq!(answer.at("result.serverInfo.name").text(), Some("dream"));
        c.notify("initialized", object(&[]));
        c
    }
    fn write(&mut self, bytes: &str) {
        let to = self.to.as_mut().unwrap();
        to.write_all(bytes.as_bytes()).unwrap();
        to.flush().unwrap();
    }
    fn notify(&mut self, method: &str, params: Json) {
        self.write(&frame(&object(&[("jsonrpc", "2.0".into()), ("method", method.into()), ("params", params)]).to_string()));
    }
    fn ask(&mut self, method: &str, params: Json) -> u32 {
        self.count += 1;
        self.write(&frame(&object(&[("jsonrpc", "2.0".into()), ("id", self.count.into()), ("method", method.into()), ("params", params)]).to_string()));
        self.count
    }
    fn wait(&mut self, wanted: impl Fn(&Json) -> bool) -> Json {
        if let Some(i) = self.pending.iter().position(&wanted) {
            return self.pending.remove(i);
        }
        loop {
            let message = self.from.recv_timeout(PATIENCE).unwrap_or_else(|e| panic!("no answer: {e}; pending {:?}", self.pending));
            if wanted(&message) {
                return message;
            }
            self.pending.push(message);
        }
    }
    fn answer(&mut self, id: u32) -> Json {
        self.wait(|m| m.get("id").index() == Some(id) && m.get("method").is_null())
    }
    fn request(&mut self, method: &str, params: Json) -> Json {
        let id = self.ask(method, params);
        self.answer(id)
    }
    fn uri(&self, name: &str) -> String {
        let path = self.root.join(name).display().to_string();
        if cfg!(windows) { format!("file:///{}", path.replace('\\', "/").replacen(':', "%3A", 1)) } else { format!("file://{path}") }
    }
    fn document(&self, name: &str) -> Json {
        object(&[("uri", self.uri(name).into())])
    }
    fn save(&self, name: &str, text: &str) {
        let path = self.root.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    fn open(&mut self, name: &str, text: &str) {
        let d = object(&[("uri", self.uri(name).into()), ("languageId", "dream".into()), ("version", 1u32.into()), ("text", text.into())]);
        self.notify("textDocument/didOpen", object(&[("textDocument", d)]));
    }
    fn change(&mut self, name: &str, version: u32, changes: &[(Option<Json>, &str)]) {
        let changes: Vec<Json> = changes.iter().map(|(r, text)| r.iter().map(|r| ("range", r.clone())).chain([("text", (*text).into())]).collect::<Vec<_>>()).map(|f| object(&f)).collect();
        let d = object(&[("uri", self.uri(name).into()), ("version", version.into())]);
        self.notify("textDocument/didChange", object(&[("textDocument", d), ("contentChanges", changes.into())]));
    }
    fn found(&mut self, name: &str, version: u32) -> Vec<Json> {
        let uri = self.uri(name);
        let m = self.wait(|m| m.get("method").text() == Some("textDocument/publishDiagnostics") && m.at("params.uri").text() == Some(&uri) && m.at("params.version").index().is_none_or(|v| v == version));
        m.at("params.diagnostics").list().to_vec()
    }
    fn codes(&mut self, name: &str, version: u32) -> Vec<String> {
        self.found(name, version).iter().map(|d| format!("{} {}", d.get("code").text().unwrap(), d.at("range.start.line").index().unwrap())).collect()
    }
    fn format(&mut self, name: &str, text: &str) -> String {
        let options = json("{\"tabSize\":4,\"insertSpaces\":true}");
        let answer = self.request("textDocument/formatting", object(&[("textDocument", self.document(name)), ("options", options)]));
        applied(text, answer.get("result").list())
    }
    fn colors(&mut self, name: &str, text: &str) -> Vec<(String, String, u32)> {
        let answer = self.request("textDocument/semanticTokens/full", object(&[("textDocument", self.document(name))]));
        decoded(text, answer.at("result.data").list())
    }
    fn at(&self, name: &str, text: &str, place: usize) -> Json {
        let line = text[..place].matches('\n').count() as u32;
        let column = text[..place].rsplit('\n').next().unwrap().encode_utf16().count() as u32;
        let context = object(&[("includeDeclaration", true.into())]);
        object(&[("textDocument", self.document(name)), ("position", range((line, column), (0, 0)).get("start").clone()), ("context", context)])
    }
    fn hover(&mut self, name: &str, text: &str, place: usize) -> String {
        let answer = self.request("textDocument/hover", self.at(name, text, place));
        answer.at("result.contents.value").text().unwrap_or("").to_owned()
    }
    fn places(&mut self, method: &str, name: &str, text: &str, place: usize) -> Vec<String> {
        let answer = self.request(method, self.at(name, text, place));
        let shown = |l: &Json| {
            let uri = l.get("uri").text().unwrap_or("").rsplit('/').next().unwrap();
            format!("{uri} {}:{}", l.at("range.start.line").index().unwrap(), l.at("range.start.character").index().unwrap())
        };
        answer.get("result").list().iter().map(shown).collect()
    }
    fn choices(&mut self, name: &str, text: &str, place: usize) -> Vec<Json> {
        let answer = self.request("textDocument/completion", self.at(name, text, place));
        answer.get("result").list().to_vec()
    }
    fn finish(mut self) {
        let answer = self.request("shutdown", Json::Null);
        assert!(answer.get("error").is_null());
        let late = self.request("textDocument/formatting", object(&[]));
        assert_eq!(late.at("error.code").number(), Some(-32600.0));
        self.notify("exit", Json::Null);
        assert_eq!(patient::status(&mut self.child).code(), Some(0));
    }
}

const EVERYTHING: &str = "{\"textDocument\":{\"publishDiagnostics\":{\"versionSupport\":true,\"relatedInformation\":true}},\"workspace\":{\"semanticTokens\":{\"refreshSupport\":true},\"didChangeWatchedFiles\":{\"dynamicRegistration\":true}}}";

fn offset(text: &str, at: &Json) -> usize {
    let start: usize = text.split_inclusive('\n').take(at.get("line").index().unwrap() as usize).map(str::len).sum();
    let mut units = at.get("character").index().unwrap() as usize;
    for (i, c) in text[start..].char_indices() {
        if units == 0 {
            return start + i;
        }
        units -= c.len_utf16();
    }
    text.len()
}
fn applied(text: &str, edits: &[Json]) -> String {
    let mut edits: Vec<(usize, usize, &str)> = edits.iter().map(|e| (offset(text, e.at("range.start")), offset(text, e.at("range.end")), e.get("newText").text().unwrap())).collect();
    edits.sort();
    let mut out = text.to_owned();
    for (from, to, new) in edits.into_iter().rev() {
        out.replace_range(from..to, new);
    }
    out
}

fn legend() -> &'static (Vec<String>, Vec<String>) {
    static LEGEND: OnceLock<(Vec<String>, Vec<String>)> = OnceLock::new();
    LEGEND.get_or_init(|| {
        let mut c = Client::started("legend");
        let answer = c.request("initialize", object(&[("capabilities", object(&[]))]));
        let list = |name: &str| answer.at("result.capabilities.semanticTokensProvider.legend").get(name).list().iter().map(|t| t.text().unwrap().to_owned()).collect();
        let found = (list("tokenTypes"), list("tokenModifiers"));
        c.finish();
        found
    })
}
fn decoded(text: &str, data: &[Json]) -> Vec<(String, String, u32)> {
    let (types, _) = legend();
    let numbers: Vec<u32> = data.iter().map(|n| n.index().unwrap()).collect();
    let (mut line, mut column) = (0, 0);
    let mut out = vec![];
    for t in numbers.chunks(5) {
        (line, column) = (line + t[0], if t[0] == 0 { column + t[1] } else { t[1] });
        let source: Vec<u16> = text.lines().nth(line as usize).unwrap().encode_utf16().collect();
        let word = String::from_utf16(&source[column as usize..(column + t[2]) as usize]).unwrap();
        out.push((word, types[t[3] as usize].clone(), t[4]));
    }
    out
}
fn class_of<'a>(colors: &'a [(String, String, u32)], word: &str) -> &'a str {
    &colors.iter().find(|c| c.0 == word).unwrap_or_else(|| panic!("no `{word}` in {colors:?}")).1
}

#[test]
fn errors_follow_what_is_typed() {
    let mut c = Client::ready("typing", EVERYTHING);
    let registration = c.wait(|m| m.get("method").text() == Some("client/registerCapability"));
    c.write(&frame(&object(&[("jsonrpc", "2.0".into()), ("id", registration.get("id").clone()), ("result", Json::Null)]).to_string()));

    c.open("a.dream", "fn main() needs Out {\n    Out.println(\"é😀{x}\")\n}\n");
    let found = c.found("a.dream", 1);
    assert_eq!(found.len(), 1);
    assert_eq!((found[0].get("code").text(), found[0].get("severity").index(), found[0].get("source").text()), (Some("E0111"), Some(1), Some("dream")));
    assert_eq!(found[0].get("range"), &range((1, 21), (1, 22)));

    c.change("a.dream", 2, &[(Some(range((1, 21), (1, 22))), "1 + 1")]);
    assert!(c.codes("a.dream", 2).is_empty());
    c.change("a.dream", 3, &[(Some(range((1, 0), (1, 0))), "    let y = u\n")]);
    assert!(!c.codes("a.dream", 3).is_empty());
    c.change("a.dream", 4, &[(Some(range((1, 12), (1, 13))), "2"), (Some(range((2, 21), (2, 26))), "y")]);
    assert!(c.codes("a.dream", 4).is_empty());
    c.change("a.dream", 5, &[(None, "fn main() {\n    let a: u8 = 300\n}\n")]);
    assert_eq!(c.codes("a.dream", 5).len(), 1);
    for version in 6..40 {
        c.change("a.dream", version, &[(None, "fn main() {\n    let a: u8 = \"\"\n}\n")]);
    }
    assert_eq!(c.codes("a.dream", 39), ["E0200 1"]);
    c.notify("textDocument/didClose", object(&[("textDocument", c.document("a.dream"))]));
    assert!(c.found("a.dream", 0).is_empty());
    c.finish();
}

#[test]
fn assembly_of_another_processor_is_an_error_where_others_reach_it() {
    let (other, asks) = if cfg!(target_arch = "aarch64") { ("asm x64 fn other() -> u64\n    pure\n{\n    mov result, 1\n}\n", "!on_arm()") } else { ("asm arm64 fn other() -> u64\n    pure\n{\n    mov result, 1\n}\n", "on_arm()") };
    let text = |helper: &str, shown: &str| format!("@trusted\n\nuse std.intrinsics.on_arm\n\n{other}\nfn helper() -> u64 {{ {helper} }}\n\npub fn shown() -> u64 {{ {shown} }}\n");
    let guarded = |call: &str| format!("if {asks} {{ {call} }} else {{ 2 }}");
    let steps = [
        (text(&guarded("other()"), "helper()"), ""),
        (text("other()", "helper()"), "E0908 10"),
        (text("other()", &guarded("helper()")), ""),
        (text("other()", "helper()"), "E0908 10"),
        (text("1", "helper()"), ""),
        (text("1", "helper() + other()"), "E0908 12"),
        (text("other()", "3"), ""),
        (text("other() + 1", "3"), ""),
        (text("other() + 1", "helper()"), "E0908 10"),
    ];
    let mut c = Client::ready("assembly", "{}");
    c.open("a.dream", &steps[0].0);
    for (version, (text, wanted)) in (1..).zip(&steps) {
        if version > 1 {
            c.change("a.dream", version, &[(None, text)]);
        }
        let errors: Vec<String> = c.codes("a.dream", version).into_iter().filter(|c| c.starts_with('E')).collect();
        assert_eq!(errors.join(" "), *wanted, "step {version}");
    }
    c.finish();
}

#[test]
fn what_the_editor_saw_first_can_be_run() {
    let text = "fn main() needs Out {\n    Out.println(\"seen\")\n}\n";
    let mut c = Client::ready("seen_first", EVERYTHING);
    c.save("a.dream", text);
    c.open("a.dream", text);
    assert!(c.hover("a.dream", text, text.find("println").unwrap()).contains("fn println"));
    c.change("a.dream", 2, &[(None, &text.replace("seen", "changed"))]);
    assert!(c.codes("a.dream", 2).is_empty());
    let (root, began) = (c.root.clone(), std::time::Instant::now());
    let is_kept = || std::fs::read_dir(root.join("cache/dream/states")).is_ok_and(|mut d| d.any(|f| f.unwrap().path().join("editor").exists()));
    while !is_kept() && began.elapsed() < PATIENCE {
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    assert!(is_kept());
    c.finish();
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["run", "a.dream"]).current_dir(&root).env("XDG_CACHE_HOME", root.join("cache")).output().unwrap();
    assert_eq!((String::from_utf8_lossy(&o.stdout).as_ref(), String::from_utf8_lossy(&o.stderr).as_ref()), ("seen\n", ""));
}

#[test]
fn proofs_and_warnings_are_reported_too() {
    let mut c = Client::ready("proofs", EVERYTHING);
    c.open("a.dream", "fn half(n: u32) -> u32\n    requires n > 0\n{\n    n / 2\n}\n\nfn main() {\n    let x = half(0)\n}\n");
    assert!(c.codes("a.dream", 1).contains(&"E0700 7".to_owned()));
    c.finish();
}

#[test]
fn fixes_can_be_applied() {
    let text = "fn f(s: str) -> String {\n    s.to_string()\n}\n\nfn main() needs Alloc {\n    let a = f(\"\")\n}\n";
    let mut c = Client::ready("fixes", EVERYTHING);
    c.open("a.dream", text);
    let found = c.found("a.dream", 1);
    let at = found.iter().find(|d| d.get("code").text() == Some("E0300")).unwrap().get("range").clone();
    let context = |only: &str| json(&format!("{{\"diagnostics\":[]{only}}}"));
    let ask = |c: &mut Client, range: Json, only: &str| {
        let params = object(&[("textDocument", c.document("a.dream")), ("range", range), ("context", context(only))]);
        c.request("textDocument/codeAction", params).get("result").list().to_vec()
    };
    let actions = ask(&mut c, at.clone(), "");
    let action = actions.iter().find(|a| a.get("kind").text() == Some("quickfix")).unwrap();
    assert!(!action.get("diagnostics").list().is_empty() && action.get("title").text().unwrap().contains("needs Alloc"), "{action}");
    let uri = c.uri("a.dream");
    let fixed = applied(text, action.at("edit.changes").get(&uri).list());
    assert_ne!(fixed, text);
    assert!(ask(&mut c, range((6, 0), (6, 1)), "").iter().all(|a| a.get("kind").text() != Some("quickfix")));
    assert!(ask(&mut c, at.clone(), ",\"only\":[\"refactor\"]").is_empty());
    let all = ask(&mut c, at.clone(), ",\"only\":[\"source.fixAll\"]");
    assert_eq!(all.len(), 1);
    c.change("a.dream", 2, &[(None, &fixed)]);
    assert!(ask(&mut c, at.clone(), "").is_empty());
    assert!(c.codes("a.dream", 2).is_empty(), "{fixed}");
    c.finish();
}

#[test]
fn files_and_selections_are_formatted() {
    let text = "fn  a( ){ }\r\nfn  b( x:i32 ){\n let s = \"😀\";   g( x,1 ) }\nfn  g( x:i32,y:i32 ) { }\nfn main() {}\n";
    let mut c = Client::ready("format", "{}");
    c.open("a.dream", text);
    let formatted = c.format("a.dream", text);
    assert_eq!(formatted, "fn a() {}\n\nfn b(x: i32) {\n    let s = \"😀\";\n    g(x, 1)\n}\n\nfn g(x: i32, y: i32) {}\nfn main() {}\n");
    let params = object(&[("textDocument", c.document("a.dream")), ("range", range((3, 0), (3, 5))), ("options", object(&[]))]);
    let some = c.request("textDocument/rangeFormatting", params);
    assert_eq!(applied(text, some.get("result").list()), text.replace("fn  g( x:i32,y:i32 ) { }", "\nfn g(x: i32, y: i32) {}"));

    let broken = "fn  a( ){ }\nfn  b( {{ \nlet";
    c.change("a.dream", 2, &[(None, broken)]);
    assert_eq!(c.format("a.dream", broken), "fn a() {}\nfn  b( {{ \nlet");
    c.finish();
}

#[test]
fn an_associated_type_has_the_color_of_a_type_beside_an_effect_of_its_name() {
    let text = "trait Gives { type Out  fn give(move self) -> Self.Out }\nstruct Hold<T> { x: T }\nimpl<T> Gives for Hold<T> { type Out = T  fn give(move self) -> Self.Out { move self.x } }\nfn equal<T, G: Gives<Out = T>>(move g: G) -> T { g.give() }\nfn other<G: Gives>(move g: G) -> G.Out { g.give() }\nfn main() needs Out { Out.println(\"{equal(Hold { x: 3u32 })} {other(Hold { x: 4u32 })}\") }\n";
    let mut c = Client::ready("associated", EVERYTHING);
    c.open("main.dream", text);
    assert_eq!(c.found("main.dream", 1).len(), 0);
    let colors = c.colors("main.dream", text);
    let classes: Vec<&str> = colors.iter().filter(|c| c.0 == "Out").map(|c| c.1.as_str()).collect();
    assert_eq!(classes, ["type", "type", "type", "type", "type", "type", "effect", "effect"]);
    c.finish();
}

#[test]
fn names_are_colored_by_meaning() {
    let text = "use shapes.{Shape, area}\n\nfn main() needs Out {\n    var s = Shape { w: 2, h: 3 }\n    s.w = 4\n    Out.println(\"é {area(s)}\")\n}\n";
    let mut c = Client::ready("colors", EVERYTHING);
    c.save("shapes.dream", "pub struct Shape { w: u32, h: u32 }\npub fn area(s: Shape) -> u32 { s.w + s.h }\n");
    c.open("main.dream", text);
    let colors = c.colors("main.dream", text);
    for (word, class) in [("use", "keyword"), ("shapes", "namespace"), ("Shape", "type"), ("area", "function"), ("Out", "effect"), ("println", "method"), ("s", "variable"), ("w", "property"), ("2", "number"), ("\"é ", "string")] {
        assert_eq!(class_of(&colors, word), class, "{word}");
    }
    let mutable = 1 << legend().1.iter().position(|m| m == "mutable").unwrap();
    assert!(colors.iter().filter(|t| t.0 == "s").all(|t| t.2 & mutable != 0));

    let part = object(&[("textDocument", c.document("main.dream")), ("range", range((4, 0), (5, 0)))]);
    let part = c.request("textDocument/semanticTokens/range", part);
    let words: Vec<String> = decoded(text, part.at("result.data").list()).into_iter().map(|t| t.0).collect();
    assert_eq!(words, ["s", "w", "=", "4"]);

    let broken = "fn main() needs Out {\n    Out.println(\"{\n    match x {\n";
    c.change("main.dream", 2, &[(None, broken)]);
    let colors = c.colors("main.dream", broken);
    assert_eq!((class_of(&colors, "main"), class_of(&colors, "Out")), ("function", "effect"));
    c.finish();
}

#[test]
fn unsaved_files_are_seen_by_others() {
    let mut c = Client::ready("project", EVERYTHING);
    let main = "use shapes.area\n\nfn main() {\n    let a = area(2)\n}\n";
    c.save("src/main.dream", main);
    c.save("src/shapes.dream", "pub fn area(s: u32) -> u32 { s }\n");
    c.open("src/shapes.dream", "pub fn area(s: u32) -> u32 { s }\n");
    assert!(c.codes("src/shapes.dream", 1).is_empty());
    c.change("src/shapes.dream", 2, &[(None, "pub fn area(s: u32, t: u32) -> u32 { s + t }\n")]);
    assert_eq!(c.codes("src/main.dream", 0).len(), 1);
    c.open("src/main.dream", main);
    assert_eq!(c.codes("src/main.dream", 1).len(), 1);
    c.change("src/shapes.dream", 3, &[(None, "pub fn area(s: u32) -> u32 { s }\n")]);
    assert!(c.codes("src/main.dream", 1).is_empty());

    c.save("src/shapes.dream", "pub fn area() -> u32 { 1 }\n");
    c.notify("textDocument/didClose", object(&[("textDocument", c.document("src/shapes.dream"))]));
    c.notify("workspace/didChangeWatchedFiles", object(&[("changes", Json::List(vec![]))]));
    assert_eq!(c.codes("src/main.dream", 1).len(), 1);
    c.finish();
}

#[test]
fn files_read_while_compiling_are_watched() {
    let mut c = Client::ready("read", EVERYTHING);
    let main = "fn main() {\n    let a = file_text! { \"data/page.html\" }\n}\n";
    c.save("src/main.dream", main);
    c.save("data/other.html", "");
    c.open("src/main.dream", main);
    assert_eq!(c.codes("src/main.dream", 1), ["E0318 1"]);
    c.save("data/page.html", "page");
    let changed = |c: &Client, name: &str| object(&[("changes", Json::List(vec![object(&[("uri", c.document(name).get("uri").clone()), ("type", 1u32.into())])]))]);
    c.notify("workspace/didChangeWatchedFiles", changed(&c, "data/page.html"));
    assert!(c.codes("src/main.dream", 1).is_empty());
    c.finish();
}

#[test]
fn a_mistake_in_a_text_that_a_macro_reads_is_shown_there() {
    let mut c = Client::ready("texts", EVERYTHING);
    let main = "use std.macros.{Code, MacroError, Parser, Tokens}\nuse std.package.Package\n\nmacro page(input: Tokens) -> Code\n    fails MacroError\n{\n    var p = Parser.new(Package.tokens(\"data/page.txt\"))\n    p.expr()?\n}\n\nfn main()\n    needs Out\n{\n    let n = 1\n    Out.println(\"{page! {}}\")\n}\n";
    c.save("src/main.dream", main);
    c.save("data/page.txt", "n +\n    m");
    c.open("src/main.dream", main);
    assert_eq!(c.codes("data/page.txt", 1), ["E0111 1"]);
    c.save("data/page.txt", "n +\n\n    k");
    let changed = object(&[("uri", c.uri("data/page.txt").into()), ("type", 2u32.into())]);
    let told = |c: &mut Client| c.notify("workspace/didChangeWatchedFiles", object(&[("changes", Json::List(vec![changed.clone()]))]));
    told(&mut c);
    assert_eq!(c.codes("data/page.txt", 1), ["E0111 2"]);
    let later = main.replace("let n", "\n    let n");
    c.change("src/main.dream", 2, &[(None, &later)]);
    assert!(c.codes("src/main.dream", 2).is_empty());
    c.save("data/page.txt", "n +\n\n    n");
    told(&mut c);
    assert!(c.codes("data/page.txt", 1).is_empty());
    c.finish();
}

#[test]
fn a_target_that_a_folder_above_names_is_watched() {
    let mut c = Client::ready("target", EVERYTHING);
    let main = "fn main() {}\n";
    c.save("dream.toml", "[program]\ntarget = \"x86_64-linux\"\n");
    c.save("part/main.dream", main);
    c.open("part/main.dream", main);
    assert!(c.found("part/main.dream", 1).is_empty());
    c.save("dream.toml", "[program]\ntarget = \"nowhere\"\n");
    let changed = object(&[("uri", c.uri("dream.toml").into()), ("type", 2u32.into())]);
    c.notify("workspace/didChangeWatchedFiles", object(&[("changes", Json::List(vec![changed]))]));
    let found = c.found("part/main.dream", 1);
    assert!(found[0].get("message").text().unwrap().contains("unknown target `nowhere`"), "{found:?}");
    c.finish();
}

#[test]
fn a_dream_toml_that_kept_a_workspace_from_being_read_is_watched() {
    let mut c = Client::ready("mended", EVERYTHING);
    let main = "use part.f\n\nfn main() { let a = f() }\n";
    c.save("dream.toml", "[workspace]\nmembers = [\"packages\", \"apps\"]\n");
    c.save("packages/part/dream.toml", "[package]\nname = \"part\"\n\n]from_std]\n");
    c.save("packages/part/src/part.dream", "pub fn f() -> u32 { 1 }\n");
    c.save("apps/one/main.dream", main);
    c.open("apps/one/main.dream", main);
    let found = c.found("apps/one/main.dream", 1);
    assert!(found[0].get("message").text().unwrap().replace('\\', "/").contains("packages/part/dream.toml:4"), "{found:?}");
    c.save("packages/part/dream.toml", "[package]\nname = \"part\"\n");
    let changed = object(&[("uri", c.uri("packages/part/dream.toml").into()), ("type", 2u32.into())]);
    c.notify("workspace/didChangeWatchedFiles", object(&[("changes", Json::List(vec![changed]))]));
    let found = c.found("apps/one/main.dream", 1);
    assert!(found.is_empty(), "{found:?}");
    c.finish();
}

#[test]
fn generated_code_is_shown_where_the_macro_writes_it() {
    let text = "macro labelled(input: Tokens) -> Code {\n    quote {\n        let sum = $input + 1\n        sum + \"label\"\n    }\n}\n\nfn main() {\n    let a = labelled! { 2 }\n    let b = labelled! { missing }\n}\n";
    let mut c = Client::ready("generated", EVERYTHING);
    c.open("main.dream", text);
    let found = c.found("main.dream", 1);
    let of = |line: u32| found.iter().find(|d| d.at("range.start.line").index() == Some(line)).unwrap();
    let related = of(8).get("relatedInformation").list();
    assert_eq!(related.len(), 1, "{found:?}");
    assert_eq!(related[0].get("message").text(), Some("in the code made by `labelled!`:\nsum + \"label\""));
    assert_eq!(related[0].at("location.range.start.line").index(), Some(3));
    assert_eq!(of(9).at("range.start.character").index(), Some(24));
    assert!(of(9).get("relatedInformation").is_null());
    c.finish();
}

#[test]
fn the_body_of_a_macro_that_is_marked_is_laid_out() {
    let mut c = Client::ready("format-macros", "{}");
    let call = |inside: &str| format!("use pages.page\n\nfn main() {{\n    page! {{\n        {inside}\n    }}\n}}\n");
    c.open("pages.dream", "@format\npub macro page(input: Tokens) -> Code { input }\n");
    c.open("main.dream", &call("f(  1 )"));
    assert_eq!(c.format("main.dream", &call("f(  1 )")), call("f(1)"));
    c.change("pages.dream", 2, &[(None, "pub macro page(input: Tokens) -> Code { input }\n")]);
    assert_eq!(c.format("main.dream", &call("f(  1 )")), call("f(  1 )"));
    c.finish();
}

#[test]
fn the_function_that_a_macro_names_lays_out_its_calls() {
    let mut c = Client::ready("format-functions", "{}");
    let of = |body: &str| format!("@format(lines)\npub macro page(input: Tokens) -> Code {{ input }}\n\ncomptime fn lines(input: Tokens, width: usize) -> String {{ {body} }}\n");
    let call = |inside: &str| format!("use pages.page\n\nfn main() {{\n    page! {{{inside}}}\n}}\n");
    c.open("pages.dream", &of("input.laid_out(width)"));
    c.open("main.dream", &call(" f(  1 ) "));
    assert_eq!(c.format("main.dream", &call(" f(  1 ) ")), call(" f(1) "));
    c.change("pages.dream", 2, &[(None, &of("\"{input.raw()}\\n\".replace(\"f\", \"g\")"))]);
    assert_eq!(c.format("main.dream", &call(" f(  1 ) ")), call(" f(  1 ) "));
    let said = c.wait(|m| m.at("method").text() == Some("window/logMessage"));
    assert!(said.at("params.message").text().unwrap().contains("main.dream:4: what stands in `page!` was not laid out: it has other tokens"));
    c.finish();
}

#[test]
fn requests_can_be_cancelled() {
    let mut c = Client::ready("cancel", "{}");
    let large: String = (0..4000).map(|i| format!("fn f{i}(x:u32)->u32{{ x+{i} }}\n")).collect();
    c.open("a.dream", &(large + "fn main() {}\n"));
    let document = object(&[("textDocument", c.document("a.dream")), ("options", object(&[]))]);
    let colors = c.ask("textDocument/semanticTokens/full", document.clone());
    let format = c.ask("textDocument/formatting", document.clone());
    for id in [colors, format, 9999] {
        c.notify("$/cancelRequest", object(&[("id", id.into())]));
    }
    for id in [colors, format] {
        assert_eq!(c.answer(id).at("error.code").number(), Some(-32800.0));
    }
    let stale = c.ask("textDocument/formatting", document.clone());
    c.change("a.dream", 2, &[(None, "fn  main(){}\n")]);
    assert_eq!(c.answer(stale).at("error.code").number(), Some(-32801.0));
    assert_eq!(c.format("a.dream", "fn  main(){}\n"), "fn main() {}\n");
    c.notify("$/cancelRequest", object(&[("id", colors.into())]));
    c.finish();
}

#[test]
fn mistakes_of_the_client_are_answered() {
    let mut c = Client::started("mistakes");
    assert_eq!(c.request("textDocument/formatting", object(&[])).at("error.code").number(), Some(-32002.0));
    c.request("initialize", object(&[]));
    assert_eq!(c.request("initialize", object(&[])).at("error.code").number(), Some(-32600.0));
    assert_eq!(c.request("textDocument/teleport", object(&[])).at("error.code").number(), Some(-32601.0));
    let closed = object(&[("textDocument", c.document("never.dream"))]);
    for method in ["formatting", "rangeFormatting", "codeAction", "semanticTokens/full", "semanticTokens/range"] {
        assert_eq!(c.request(&format!("textDocument/{method}"), closed.clone()).at("error.code").number(), Some(-32602.0));
    }
    c.write(&frame("{\"jsonrpc\":"));
    assert_eq!(c.wait(|m| m.get("id").is_null() && !m.get("error").is_null()).at("error.code").number(), Some(-32700.0));
    c.notify("textDocument/didChange", closed.clone());
    c.notify("textDocument/didClose", closed.clone());
    c.notify("textDocument/didOpen", Json::Null);
    c.notify("$/unknown", Json::Null);
    c.finish();

    let mut c = Client::ready("vanishes", "{}");
    c.open("a.dream", "fn main() {}\n");
    drop(c.to.take());
    assert_eq!(patient::status(&mut c.child).code(), Some(1));
}

#[test]
fn columns_can_be_bytes() {
    let mut c = Client::started("bytes");
    let answer = c.request("initialize", json("{\"capabilities\":{\"general\":{\"positionEncodings\":[\"utf-8\",\"utf-16\"]}}}"));
    assert_eq!(answer.at("result.capabilities.positionEncoding").text(), Some("utf-8"));
    c.open("a.dream", "fn main() {\n    let s = \"é\" == x\n}\n");
    assert_eq!(c.found("a.dream", 1)[0].get("range"), &range((1, 20), (1, 21)));
    c.change("a.dream", 2, &[(Some(range((1, 20), (1, 21))), "\"\"")]);
    assert!(c.codes("a.dream", 2).is_empty());
    c.finish();
}

const SHAPES: &str = "use tools.{area}

struct Point { x: i32, y: i32 }
enum Shape { Circle { r: f64 }, Square(f64), Empty }

// Doubles a number.
fn twice(n: i32) -> i32
    requires n < 100
{
    n * 2
}
impl Point {
    pub fn new(x: i32) -> Point { Point { x, y: 0 } }
    fn sum(self) -> i32 { self.x + self.y }
}

fn main()
    needs Out, Alloc
{
    var names = Vec<String>.new()
    names.push(\"é\".to_string())
    let p = Point.new(twice(2))
    Out.println(\"{p.sum()} {area(3)}\")
}
";

fn nth(text: &str, word: &str, n: usize) -> usize {
    text.match_indices(word).nth(n).unwrap_or_else(|| panic!("no {word}")).0
}

#[test]
fn ghost_state_is_named_as_such() {
    let text = "struct Doc { n: i64, ghost seen: i64 }\n\nfn f(mut d: Doc) {\n    ghost let before = d.seen\n    ghost d.seen = before\n}\n\nfn main() {}\n";
    let mut c = Client::ready("ghosts", EVERYTHING);
    c.save("main.dream", text);
    c.open("main.dream", text);
    assert!(c.hover("main.dream", text, nth(text, "seen", 1)).starts_with("```dream\nghost seen: i64\n```"));
    assert!(c.hover("main.dream", text, nth(text, "before", 1)).starts_with("```dream\nghost let before: i64\n```"));
    c.finish();
}

#[test]
fn names_are_explained_and_followed() {
    let mut c = Client::ready("names", EVERYTHING);
    let tools = "pub fn area(side: i32) -> i32\n    requires side < 1000 && side > -1000\n{\n    side * side\n}\n";
    c.save("tools.dream", tools);
    c.save("main.dream", SHAPES);
    c.open("main.dream", SHAPES);
    c.open("tools.dream", tools);
    let hover = |c: &mut Client, word: &str, n: usize| c.hover("main.dream", SHAPES, nth(SHAPES, word, n));
    assert_eq!(hover(&mut c, "twice", 1), "```dream\nfn twice(n: i32) -> i32\n    requires n < 100\n```\n\nin `main`\n\nDoubles a number.");
    assert!(hover(&mut c, "names", 1).starts_with("```dream\nvar names: Vec<String>\n```"));
    assert!(hover(&mut c, "push", 0).contains("fn push(mut self, move value: T)"));
    assert!(hover(&mut c, "Point", 1).contains("struct Point { x: i32, y: i32 }"));
    assert!(hover(&mut c, "Square", 0).contains("Square(f64)\n```\n\na case of `Shape`"));
    assert!(hover(&mut c, "sum()", 0).contains("fn sum(self) -> i32\n```\n\nin `impl Point`"));
    assert!(hover(&mut c, "area(3)", 0).contains("in `tools`"));
    assert_eq!(hover(&mut c, "requires", 0), "");
    assert_eq!(hover(&mut c, "\n\n", 0), "");

    let go = |c: &mut Client, word: &str, n: usize| c.places("textDocument/definition", "main.dream", SHAPES, nth(SHAPES, word, n));
    assert_eq!(go(&mut c, "twice", 1), ["main.dream 6:3"]);
    assert_eq!(go(&mut c, "names", 1), ["main.dream 19:8"]);
    assert_eq!(go(&mut c, "sum()", 0), ["main.dream 13:7"]);
    assert_eq!(go(&mut c, "x + self", 0), ["main.dream 2:15"]);
    assert_eq!(go(&mut c, "area(3)", 0), ["tools.dream 0:7"]);
    assert_eq!(go(&mut c, "tools", 0), ["tools.dream 0:0"]);
    let answer = c.request("textDocument/definition", c.at("main.dream", SHAPES, nth(SHAPES, "push", 0)));
    let place = &answer.get("result").list()[0];
    let path = place.get("uri").text().unwrap().strip_prefix(if cfg!(windows) { "file:///" } else { "file://" }).unwrap().replace("%3A", ":");
    let file = std::fs::read_to_string(path).unwrap();
    assert!(file[offset(&file, place.at("range.start"))..].starts_with("push(mut self"));

    let uses = |c: &mut Client, word: &str, n: usize| c.places("textDocument/references", "main.dream", SHAPES, nth(SHAPES, word, n));
    assert_eq!(uses(&mut c, "twice", 0), ["main.dream 6:3", "main.dream 21:22"]);
    assert_eq!(uses(&mut c, "x: i32", 0), ["main.dream 2:15", "main.dream 12:42", "main.dream 13:31"]);
    let mut both = uses(&mut c, "area", 0);
    both.sort();
    assert_eq!(both, ["main.dream 0:11", "main.dream 22:28", "tools.dream 0:7"]);
    let marked = c.places("textDocument/documentHighlight", "main.dream", SHAPES, nth(SHAPES, "names", 0));
    assert_eq!(marked, [" 19:8", " 20:4"]);

    let answer = c.request("textDocument/documentSymbol", object(&[("textDocument", c.document("main.dream"))]));
    let within = |s: &Json| s.get("children").list().iter().map(|c| c.get("name").text().unwrap()).collect::<Vec<_>>().join(" ");
    let outline: Vec<String> = answer.get("result").list().iter().map(|s| format!("{}: {}", s.get("name").text().unwrap(), within(s))).collect();
    assert_eq!(outline, ["Point: x y", "Shape: Circle Square Empty", "twice: ", "impl Point: new sum", "main: "]);

    c.change("main.dream", 2, &[(Some(range((6, 3), (6, 8))), "thrice")]);
    let changed = SHAPES.replacen("twice", "thrice", 1);
    assert!(c.places("textDocument/definition", "main.dream", &changed, nth(&changed, "twice", 0)).is_empty());
    assert!(c.hover("main.dream", &changed, nth(&changed, "thrice", 0)).contains("fn thrice"));
    c.finish();
}

#[test]
fn completion_knows_types_and_places() {
    let snippets = "{\"textDocument\":{\"completion\":{\"completionItem\":{\"snippetSupport\":true}}}}";
    let mut c = Client::ready("completion", snippets);
    c.save("tools.dream", "pub fn area(side: i32) -> i32 { side }\nfn secret() {}\n");
    c.save("main.dream", SHAPES);
    c.open("main.dream", SHAPES);
    let mut version = 1;
    let mut choose = |body: &str| {
        let text = if body.contains("\n#") { body.replace("\n#", "") } else { SHAPES.replace("    let p =", &format!("    {}\n    let p =", body.replace("$", "$$"))).replace("$$", "$") };
        let at = text.find('$').unwrap();
        let text = text.replacen('$', "", 1);
        version += 1;
        c.change("main.dream", version, &[(None, &text)]);
        c.choices("main.dream", &text, at)
    };
    let labels = |found: &[Json]| found.iter().map(|i| i.get("label").text().unwrap().to_owned()).collect::<Vec<_>>();
    let all = |wanted: &[&str], found: Vec<Json>| {
        let found = labels(&found);
        wanted.iter().for_each(|w| assert!(found.iter().any(|f| f == w), "no {w} in {found:?}"));
        found
    };
    assert_eq!(labels(&choose("Point.new(1).$"))[..3], ["x", "y", "sum"]);
    assert_eq!(labels(&choose("if Point.new(1).$"))[..3], ["x", "y", "sum"]);
    assert_eq!(labels(&choose("Out.println(\"{Point.new(1).s$}\")"))[..3], ["x", "y", "sum"]);
    all(&["push", "len", "first", "iter"], choose("names.$"));
    assert_eq!(labels(&choose("use std.refs.Ref\nstruct P { x: i32, y: i32 }\nfn main()\n    needs Alloc\n{\n    let r = Ref.new(P { x: 1, y: 2 })\n    r.$\n}\n#\n"))[..3], ["x", "y", "get"]);
    all(&["push", "len"], choose("for name in names.$ {}"));
    assert_eq!(labels(&choose("Point.$")), ["new"]);
    assert_eq!(labels(&choose("Shape.$")), ["Circle", "Empty", "Square"]);
    assert_eq!(labels(&choose("match Shape.Empty { $ }")), ["Circle", "Empty", "Square"]);
    assert_eq!(labels(&choose("match Shape.Empty {\n        Empty => {}\n        C$\n    }"))[..1], ["Circle"]);
    assert_eq!(labels(&choose("let q = Point { x: 1, $ }")), ["y"]);
    let found = all(&["names", "twice", "area", "Point", "Shape", "Some", "let", "match"], choose("$"));
    assert!(!found.contains(&"secret".to_owned()) && !found.contains(&"fn".to_owned()));
    assert_eq!(found[0], "names");
    all(&["i32", "Vec", "Point"], choose("let q: $"));
    assert!(choose("// na$").is_empty());
    assert!(choose("let na$").is_empty());
    assert!(choose("let q = \"na$\"").is_empty());
    assert!(choose("let q = 12$").is_empty());
    all(&["fn", "struct", "use"], choose("fn main() {}\n#$\n"));
    assert_eq!(labels(&choose("fn f()\n#    $\n{}\n"))[..5], ["ensures", "fails", "needs", "requires", "where"]);
    let services = all(&["Out", "Alloc", "Fs"], choose("fn f()\n#    needs $\n{}\n"));
    assert!(!services.contains(&"Vec".to_owned()));
    all(&["std", "tools"], choose("use $\n#\nfn main() {}\n"));
    assert_eq!(labels(&choose("use tools.{$}\n#\nfn main() {}\n")), ["area"]);
    all(&["Eq", "Debug"], choose("@derive($)\n#struct A {}\n"));
    all(&["derive", "inline", "small"], choose("@$\n#struct A {}\n"));
    all(&["derive", "small"], choose("@trusted\n@$\n#struct A {}\n"));
    let attributes = all(&["derive", "route"], choose("macro route(args: Tokens, item: Item) -> Code { Code.empty() }\n#macro plain(input: Tokens) -> Code { Code.empty() }\n#@$\n#fn a() {}\n"));
    assert!(!attributes.contains(&"plain".to_owned()));

    let find = |found: Vec<Json>, name: &str| found.into_iter().find(|i| i.get("label").text() == Some(name)).unwrap();
    let push = find(choose("names.pu$"), "push");
    assert_eq!((push.get("insertText").text(), push.get("insertTextFormat").index(), push.get("kind").index()), (Some("push($0)"), Some(2), Some(2)));
    assert!(push.get("detail").text().unwrap().starts_with("fn push(mut self, move value: T)"));
    assert!(find(choose("names.pu$(1)"), "push").get("insertText").is_null());
    let twice = find(choose("tw$"), "twice");
    assert_eq!(twice.get("documentation").text(), Some("Doubles a number."));
    assert_eq!(find(choose("let q: Shape = $"), "Circle").get("insertText").text(), Some("Circle { $0 }"));

    let ids: Vec<u32> = (0..4).map(|_| c.ask("textDocument/completion", c.at("main.dream", SHAPES, 0))).collect();
    ids.iter().for_each(|id| c.notify("$/cancelRequest", object(&[("id", (*id).into())])));
    for id in ids {
        let answer = c.answer(id);
        assert!(answer.at("error.code").number() == Some(-32800.0) || !answer.get("result").is_null());
    }
    c.finish();
}

#[test]
fn what_a_macro_made_is_offered_and_explained() {
    let text = "use std.macros.{Code, Tokens}\n\ntrait Halved {\n    fn halved(self) -> Self\n}\n\nmacro halved(input: Tokens) -> Code { quote { impl Halved for u32 { fn halved(self) -> u32 { self / 2 } } } }\n\nhalved! { }\n\nfn main() needs Out {\n    let n = 8u32\n    Out.println(\"{n.halved()}\")\n}\n";
    let mut c = Client::ready("made", "{}");
    c.open("a.dream", text);
    let at = text.rfind("halved()").unwrap();
    let hover = c.request("textDocument/hover", c.at("a.dream", text, at));
    assert!(hover.at("result.contents.value").text().is_some_and(|t| t.contains("fn halved(self) -> u32")), "{hover:?}");
    let cut = text.replace("n.halved()", "n.()");
    c.change("a.dream", 2, &[(None, &cut)]);
    assert!(c.choices("a.dream", &cut, at).iter().any(|i| i.get("label").text() == Some("halved")));
    c.finish();
}

#[test]
fn completion_offers_what_was_written() {
    let mut c = Client::ready("written", "{}");
    let mut r = Random(0x2545_f491_4f6c_dd1d);
    let mut version = 0;
    for name in ["spreadsheet", "bytecode_vm", "text_buffer"] {
        let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../examples/{name}.dream"))).unwrap();
        let names: Vec<usize> = text.match_indices('.').map(|m| m.0 + 1).filter(|i| text[*i..].starts_with(|c: char| c.is_ascii_lowercase()) && text[..*i - 1].ends_with(|c: char| c.is_ascii_lowercase() || c == ')')).collect();
        for _ in 0..12 {
            let at = names[r.below(names.len())];
            let name = &text[at..at + text[at..].find(|c: char| !c.is_alphanumeric() && c != '_').unwrap()];
            let line = text[..at].rsplit('\n').next().unwrap();
            if line.contains("//") || line.starts_with("use") {
                continue;
            }
            let cut = format!("{}{}", &text[..at], &text[at + name.len()..]);
            version += 1;
            if version == 1 { c.open("a.dream", &cut) } else { c.change("a.dream", version, &[(None, &cut)]) }
            let found = c.choices("a.dream", &cut, at);
            assert!(found.iter().any(|i| i.get("label").text() == Some(name)), "`{name}` is not offered in {line}");
        }
    }
    c.finish();
}

struct Random(u64);
impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n.max(1) as u64) as usize
    }
}

#[test]
fn any_sequence_of_edits_ends_in_what_the_compiler_says() {
    const PIECES: [&str; 14] = ["(", ")", "{", "}", "\"", "\n", " ", "x", "fn ", "😀", "/*", ": u32", "", ""];
    let data = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/classes.dream");
    let whole = std::fs::read_to_string(data).unwrap();
    let mut c = Client::ready("random", EVERYTHING);
    let mut r = Random(0x9e37_79b9_7f4a_7c15);
    let mut text = whole.clone();
    c.open("a.dream", &text);
    let mut version = 1;
    for _ in 0..12 {
        for _ in 0..1 + r.below(12) {
            let units: Vec<usize> = text.char_indices().map(|c| c.0).chain([text.len()]).filter(|i| !text[..*i].ends_with('\r')).collect();
            let i = r.below(units.len());
            let (from, to) = (units[i], units[(i + r.below(5)).min(units.len() - 1)]);
            let place = |at: usize| (text[..at].matches('\n').count() as u32, text[..at].rsplit('\n').next().unwrap().encode_utf16().count() as u32);
            let new = PIECES[r.below(PIECES.len())];
            version += 1;
            c.change("a.dream", version, &[(Some(range(place(from), place(to))), new)]);
            text.replace_range(from..to, new);
            if r.below(4) == 0 {
                let params = object(&[("textDocument", c.document("a.dream"))]);
                let id = c.ask("textDocument/semanticTokens/full", params);
                if r.below(2) == 0 {
                    c.notify("$/cancelRequest", object(&[("id", id.into())]));
                }
                c.pending.retain(|m| m.get("method").is_null());
            }
        }
        let found = c.found("a.dream", version);
        c.save("same.dream", &text);
        let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--no-cache", "--diagnostics=json", "same.dream"]).current_dir(&c.root).output().unwrap();
        let place = |d: &Json, line: &str| (d.get("code").text().unwrap().to_owned(), d.at(line).index().unwrap());
        let mut wanted: Vec<_> = String::from_utf8(o.stderr).unwrap().lines().map(json).filter(|d| !d.get("location").is_null()).map(|d| (place(&d, "location.line").0, d.at("location.line").index().unwrap() - 1)).collect();
        let mut got: Vec<_> = found.iter().map(|d| place(d, "range.start.line")).collect();
        wanted.sort();
        got.sort();
        assert_eq!(got, wanted, "{text}");
        let colors = c.colors("a.dream", &text);
        assert!(colors.iter().all(|t| !t.0.is_empty()));
        if r.below(3) == 0 {
            version += 1;
            text = whole.clone();
            c.change("a.dream", version, &[(None, &whole)]);
        }
    }
    c.finish();
}

#[test]
fn tests_run_from_the_editor() {
    let mut c = Client::ready("tests_run_from_the_editor", "{\"textDocument\":{\"publishDiagnostics\":{\"versionSupport\":true}}}");
    let text = "fn half(n: u32) -> u32 {\n    if n == 7 {\n        return 3\n    }\n    n / 2\n}\n\ntest \"half\" { expect half(4) == 2 }\ntest \"never this one\" (n: u32) { expect n != 123456 }\ntest \"wrong\" {\n    expect half(4) == 3\n}\n";
    c.save("t.dream", text);
    c.open("t.dream", text);
    assert!(c.found("t.dream", 1).is_empty());
    let lenses = c.request("textDocument/codeLens", object(&[("textDocument", c.document("t.dream"))]));
    let shown: Vec<String> = lenses.get("result").list().iter().map(|l| format!("{} {}", l.at("range.start.line").index().unwrap(), l.at("command.title").text().unwrap())).collect();
    assert_eq!(shown, ["7 run all", "7 coverage", "7 run", "8 run", "8 fuzz", "9 run"]);
    let run = |c: &mut Client, i: usize| {
        let command = lenses.get("result").list()[i].get("command").clone();
        let id = c.ask("workspace/executeCommand", object(&[("command", command.get("command").clone()), ("arguments", command.get("arguments").clone())]));
        let answer = c.answer(id);
        let said = c.wait(|m| m.get("method").text() == Some("window/showMessage"));
        (answer, said.at("params.message").text().unwrap().to_owned())
    };
    let (answer, said) = run(&mut c, 0);
    assert_eq!(answer.at("result.passed"), &Json::Bool(false));
    assert!(said.starts_with("2 passed, 1 failed"), "{said}");
    let shown = c.wait(|m| m.at("params.diagnostics").list().iter().any(|d| d.get("code").text() == Some("test")));
    let found = shown.at("params.diagnostics").list();
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].at("range.start.line").index(), Some(10));
    assert!(found[0].get("message").text().unwrap().starts_with("the test \"wrong\" fails"));
    let (_, said) = run(&mut c, 1);
    if cfg!(unix) {
        assert!(said.contains("branches; conditions:"), "{said}");
        c.wait(|m| m.at("params.diagnostics").list().iter().any(|d| d.get("code").text() == Some("coverage") && d.get("message").text() == Some("`n == 7` is never true")));
    } else {
        told::skipped("the coverage of tests in an editor", "Windows has none yet");
    }
    c.change("t.dream", 2, &[(None, text)]);
    c.wait(|m| m.at("params.version").index() == Some(2) && m.at("params.diagnostics").list().is_empty());
    let (answer, said) = run(&mut c, 4);
    assert_eq!(answer.at("result.passed"), &Json::Bool(false), "{said}");
    let refused = c.request("workspace/executeCommand", json("{\"command\":\"dream.test\",\"arguments\":[\"x\"]}"));
    assert!(!refused.get("error").is_null());
}

#[test]
fn a_package_beside_the_program_is_the_file_that_is_open() {
    let mut c = Client::ready("beside", EVERYTHING);
    let (main, shapes) = ("use shapes.area\n\nfn main() {\n    let a = area(2)\n}\n", "pub fn area(s: u32) -> u32 { s }\n");
    c.save("app/dream.toml", "[dependencies]\nshapes = { path = \"../shapes\" }\n");
    c.save("app/src/main.dream", main);
    c.save("shapes/dream.toml", "[package]\nname = \"shapes\"\nversion = \"1.0.0\"\n");
    c.save("shapes/src/shapes.dream", shapes);
    c.open("app/src/main.dream", main);
    assert!(c.codes("app/src/main.dream", 1).iter().all(|c| c.starts_with('W')));
    let answer = c.request("textDocument/definition", c.at("app/src/main.dream", main, main.find("area(2)").unwrap()));
    let found = answer.get("result").list().first().unwrap_or(answer.get("result")).get("uri").text().unwrap().to_owned();
    assert_eq!(found, c.uri("shapes/src/shapes.dream"));
    c.open("shapes/src/shapes.dream", "pub fn area(s: u32, t: u32) -> u32 { s + t }\n");
    assert!(c.codes("app/src/main.dream", 1).iter().any(|c| c.starts_with('E')));
    c.change("shapes/src/shapes.dream", 2, &[(None, shapes)]);
    assert!(c.codes("app/src/main.dream", 1).iter().all(|c| c.starts_with('W')));
    c.finish();
}

#[test]
fn a_file_that_no_import_reaches_is_not_offered() {
    let mut c = Client::ready("unreached", EVERYTHING);
    let main = "fn main() needs Out {\n    Out.println(\"{square_of(3)}\")\n}\n";
    let tables = "pub fn square_of(n: u32) -> u32 { n * n }\n";
    c.save("app/main.dream", main);
    c.save("lib/tables.dream", tables);
    c.open("lib/tables.dream", tables);
    c.open("app/main.dream", main);
    let uri = c.uri("app/main.dream");
    let m = c.wait(|m| m.get("method").text() == Some("textDocument/publishDiagnostics") && m.at("params.uri").text() == Some(&uri) && !m.at("params.diagnostics").list().is_empty());
    let message = m.at("params.diagnostics").list()[0].get("message").text().unwrap().to_owned();
    assert!(message.contains("no `square_of` in scope") && !message.contains("bring it into scope"), "{message}");
    c.finish();
}

#[test]
fn every_member_of_a_workspace_is_seen_from_every_other() {
    let mut c = Client::ready("workspace", EVERYTHING);
    let core = "pub fn double(n: u32) -> u64 {\n    n as u64 * 2\n}\n";
    let main = "use core.double\nuse part.three\n\nfn main() needs Out {\n    Out.println(\"{double(three())}\")\n}\n";
    let extra = "use part.three\n\npub fn six() -> u32 {\n    three() + three() + \"a\"\n}\n";
    c.save("dream.toml", "[workspace]\n");
    c.save("packages/core/dream.toml", "[package]\nname = \"core\"\nversion = \"0.1.0\"\n");
    c.save("packages/core/src/core.dream", core);
    c.save("apps/one/src/main.dream", main);
    c.save("apps/one/src/part.dream", "pub fn three() -> u32 {\n    3\n}\n");
    c.save("apps/one/src/extra.dream", extra);
    c.save("apps/two/main.dream", "use core.double\n\nfn main() needs Out {\n    Out.println(\"{double(4)}\")\n}\n");
    c.open("packages/core/src/core.dream", core);
    assert_eq!(c.codes("packages/core/src/core.dream", 1), [""; 0]);
    let answer = c.request("textDocument/references", c.at("packages/core/src/core.dream", core, nth(core, "double", 0)));
    let mut files: Vec<String> = answer.get("result").list().iter().map(|l| l.get("uri").text().unwrap().to_owned()).collect();
    files.sort();
    files.dedup();
    assert_eq!(files, ["apps/one/src/main.dream", "apps/two/main.dream", "packages/core/src/core.dream"].map(|f| c.uri(f)));

    c.change("packages/core/src/core.dream", 2, &[(None, &core.replace("double", "twice"))]);
    let is_found = |c: &mut Client, name: &str| {
        let uri = c.uri(name);
        let m = c.wait(|m| m.get("method").text() == Some("textDocument/publishDiagnostics") && m.at("params.uri").text() == Some(&uri) && !m.at("params.diagnostics").list().is_empty());
        m.at("params.diagnostics").list()[0].get("code").text().unwrap().to_owned()
    };
    assert!(is_found(&mut c, "apps/one/src/main.dream").starts_with('E'));
    assert!(is_found(&mut c, "apps/two/main.dream").starts_with('E'));
    c.change("packages/core/src/core.dream", 3, &[(None, core)]);

    c.open("apps/one/src/extra.dream", extra);
    assert!(c.codes("apps/one/src/extra.dream", 1).iter().any(|c| c.starts_with('E') && c.ends_with(" 3")));
    c.open("apps/one/src/main.dream", main);
    assert!(c.codes("apps/one/src/main.dream", 1).is_empty());
    let answer = c.request("textDocument/definition", c.at("apps/one/src/main.dream", main, nth(main, "double(", 0)));
    assert_eq!(answer.get("result").list()[0].get("uri").text(), Some(&c.uri("packages/core/src/core.dream")[..]));
    let shown = c.hover("apps/one/src/main.dream", main, nth(main, "three())", 0));
    assert!(shown.contains("in `part`") && !shown.contains('@'), "{shown}");

    c.save("packages/new/dream.toml", "[package]\nname = \"new\"\nversion = \"0.1.0\"\n");
    c.save("packages/new/src/new.dream", "pub fn nine() -> u32 {\n    9\n}\n");
    let made = object(&[("uri", c.uri("packages/new/dream.toml").into()), ("type", 1u32.into())]);
    c.notify("workspace/didChangeWatchedFiles", object(&[("changes", vec![made].into())]));
    c.change("apps/one/src/main.dream", 2, &[(None, &main.replace("part.three", "new.nine as three"))]);
    assert!(c.codes("apps/one/src/main.dream", 2).is_empty());
    c.finish();
}

fn told(c: &mut Client, name: &str, wanted: impl Fn(&[Json]) -> bool) -> Vec<Json> {
    let uri = c.uri(name);
    let m = c.wait(|m| m.get("method").text() == Some("textDocument/publishDiagnostics") && m.at("params.uri").text() == Some(&uri) && wanted(m.at("params.diagnostics").list()));
    m.at("params.diagnostics").list().to_vec()
}

#[test]
fn a_program_sees_what_was_typed_while_it_was_looked_at_and_the_disk_once_a_file_is_closed() {
    let mut c = Client::ready("typed-meanwhile", EVERYTHING);
    let (uses, right, wrong) = ("use taken.count\n\npub fn twice() -> u32 { count() * 2 }\n", "pub fn count() -> u32 { 3 }\n", "pub fn count() -> str { \"3\" }\n");
    c.save("uses.dream", uses);
    c.save("taken.dream", wrong);
    c.open("uses.dream", uses);
    c.open("taken.dream", right);
    told(&mut c, "uses.dream", |all| all.is_empty());
    let closed = object(&[("textDocument", c.document("taken.dream"))]);
    c.pending.clear();
    c.notify("textDocument/didClose", closed);
    told(&mut c, "uses.dream", |all| !all.is_empty());
    c.finish();
}

#[test]
fn a_program_that_cannot_be_read_says_so_and_takes_back_its_old_errors() {
    let mut c = Client::ready("unreadable", EVERYTHING);
    let main = "use core.double\n\nfn main() {\n    let n: str = double(3)\n}\n";
    let core = "pub fn double(n: u32) -> u32 { n * 2 }\n";
    c.save("dream.toml", "[workspace]\n");
    c.save("packages/core/dream.toml", "[package]\nname = \"core\"\nversion = \"0.1.0\"\n");
    c.save("packages/core/src/core.dream", core);
    c.save("apps/one/main.dream", main);
    c.open("apps/one/main.dream", main);
    told(&mut c, "apps/one/main.dream", |all| !all.is_empty());
    c.pending.clear();
    let changed = |c: &mut Client| {
        let change = object(&[("uri", c.uri("packages/core/src/core.dream").into()), ("type", 2u32.into())]);
        c.notify("workspace/didChangeWatchedFiles", object(&[("changes", vec![change].into())]));
    };
    std::fs::remove_file(c.root.join("packages/core/src/core.dream")).unwrap();
    changed(&mut c);
    told(&mut c, "apps/one/main.dream", |all| all.is_empty());
    let why = told(&mut c, "dream.toml", |all| !all.is_empty());
    assert!(why[0].get("message").text().unwrap().contains("core.dream"), "{why:?}");
    c.save("packages/core/src/core.dream", core);
    changed(&mut c);
    told(&mut c, "dream.toml", |all| all.is_empty());
    told(&mut c, "apps/one/main.dream", |all| !all.is_empty());
    c.finish();
}

#[test]
fn completion_works_below_a_file_that_was_just_opened() {
    let mut c = Client::ready("brought-in", EVERYTHING);
    let main = "use zeta.sum\n\nfn main() needs Out {\n    Out.println(\"{sum(1)}\")\n}\n";
    let zeta = "pub fn sum(near: u32) -> u32 {\n    let nearest = near + 1\n    nearest\n}\n";
    c.save("main.dream", main);
    c.save("zeta.dream", zeta);
    let alpha = "pub const ONE: u32 = 1\n";
    c.save("alpha.dream", alpha);
    c.open("main.dream", main);
    c.open("zeta.dream", zeta);
    let names = |c: &mut Client| -> Vec<String> { c.choices("zeta.dream", zeta, zeta.rfind("nearest").unwrap() + 4).iter().map(|x| x.get("label").text().unwrap().to_owned()).collect() };
    let before = names(&mut c);
    assert!(before.iter().any(|n| n == "nearest"), "{before:?}");
    c.open("alpha.dream", alpha);
    assert_eq!(names(&mut c), before);
    c.finish();
}

fn chosen(c: &mut Client, name: &str, text: &str, place: usize) -> Vec<String> {
    c.choices(name, text, place).iter().map(|x| x.get("label").text().unwrap().to_owned()).collect()
}

fn wait_for_a_state(c: &mut Client, name: &str) {
    let states = c.root.join("cache/dream/states");
    let is_there = || std::fs::read_dir(&states).into_iter().flatten().flatten().flat_map(|e| std::fs::read_dir(e.path().join("editor"))).flatten().flatten().any(|e| e.file_name().to_string_lossy().starts_with("state-") && e.path().extension().is_none() && e.metadata().is_ok_and(|m| m.len() > 0));
    let began = std::time::Instant::now();
    while !is_there() {
        assert!(began.elapsed() < PATIENCE, "no state in {}: {:?}", states.display(), c.pending);
        c.notify("textDocument/didSave", object(&[("textDocument", c.document(name))]));
        std::thread::sleep(Duration::from_millis(500));
    }
    std::thread::sleep(Duration::from_millis(300));
    c.pending.clear();
}

#[test]
fn a_file_that_is_gone_is_named_by_nothing() {
    let mut c = Client::ready("vanished", EVERYTHING);
    let main = "use part.half\n\nfn main() {\n    let n = half(4)\n    assert n == 2\n}\n";
    c.save("main.dream", main);
    c.save("part.dream", "pub fn half(n: u32) -> u32 { n / 2 }\n");
    c.open("main.dream", main);
    assert_eq!(c.codes("main.dream", 1), Vec::<String>::new());
    wait_for_a_state(&mut c, "main.dream");
    assert_eq!(c.hover("main.dream", main, 5), "```dream\nmodule part\n```");
    std::fs::rename(c.root.join("part.dream"), c.root.join("other.dream")).unwrap();
    let gone = object(&[("uri", c.uri("part.dream").into()), ("type", 3u32.into())]);
    c.notify("workspace/didChangeWatchedFiles", object(&[("changes", vec![gone].into())]));
    assert_eq!(c.hover("main.dream", main, 5), "");
    assert_eq!(c.places("textDocument/references", "main.dream", main, 5), Vec::<String>::new());
    c.finish();
}

#[test]
fn an_impl_that_a_macro_wrote_anew_leaves_the_answers_of_its_type() {
    let mut c = Client::ready("anew", EVERYTHING);
    c.save("m.dream", "use std.macros.{Code, Item, MacroError, Tokens}\npub macro again(args: Tokens, item: Item) -> Item\n    fails MacroError\n{\n    let Some(ty) = item.ty else { return item }\n    let name = Code.ident(ty.name)\n    Item.of(quote { impl $name { fn two(self) -> u32 { 2 } } })?\n}\n");
    let main = "use m.again\nstruct Door { n: u32 = 0 }\n@again\nimpl Door { fn one(self) -> u32 { self.n } }\nfn opened(d: Door) -> u32 { d.two() }\nfn main() {}\n";
    c.save("main.dream", main);
    c.open("main.dream", main);
    assert_eq!(c.codes("main.dream", 1), Vec::<String>::new());
    wait_for_a_state(&mut c, "main.dream");
    let later = main.replace("{}\n", "{ let n = 1u32; _ = n }\n");
    for (version, text) in [(1, main), (2, &later)] {
        if version == 2 {
            c.change("main.dream", 2, &[(None, text)]);
            assert_eq!(c.codes("main.dream", 2), Vec::<String>::new());
        }
        for (place, is_known) in [("Door { n", true), ("Door { fn", false), ("Door) ->", true)] {
            let at = text.find(place).unwrap();
            let found = c.places("textDocument/references", "main.dream", text, at);
            assert!(!is_known || ["main.dream 1:7", "main.dream 4:13"].iter().all(|p| found.iter().any(|f| f == p)), "{version} {place} {found:?}");
            assert!(c.hover("main.dream", text, at).contains("struct Door") || !is_known, "{version} {place}");
        }
    }
    c.finish();
}

#[test]
fn completion_knows_names_while_another_file_has_changed_too() {
    let mut c = Client::ready("two-changed", EVERYTHING);
    let main = "use early.half\n\nfn main() {\n    let total = half(4)\n    assert total == 2\n}\n";
    let part = "pub fn half(n: u32) -> u32 {\n    let two = 2u32\n    n / two\n}\n";
    c.save("main.dream", main);
    c.save("early.dream", part);
    c.open("main.dream", main);
    c.found("main.dream", 1);
    wait_for_a_state(&mut c, "main.dream");
    let part = part.replace("let two", "let2 two");
    c.open("early.dream", &part);
    for (name, text, word, wanted) in [("main.dream", main, "assert tot", "total"), ("main.dream", main, "use early.ha", "half"), ("early.dream", &part, "n / tw", "n")] {
        let place = text.find(word).unwrap() + word.len();
        let found = chosen(&mut c, name, text, place);
        assert!(found.iter().any(|f| f == wanted), "{wanted} in {found:?}");
    }
    c.finish();
}

#[test]
fn fixes_are_not_offered_for_a_text_that_has_changed() {
    let mut c = Client::ready("late-fixes", EVERYTHING);
    let text = "fn main() {\n    let mut n = 1\n    n += 1\n}\n";
    c.open("a.dream", text);
    assert!(!c.codes("a.dream", 1).is_empty());
    let ask = |c: &mut Client| {
        let context = object(&[("diagnostics", Json::List(vec![]))]);
        c.request("textDocument/codeAction", object(&[("textDocument", c.document("a.dream")), ("range", range((0, 0), (9, 0))), ("context", context)])).get("result").list().len()
    };
    let before = ask(&mut c);
    c.change("a.dream", 2, &[(Some(range((0, 0), (0, 0))), "\n")]);
    let after = ask(&mut c);
    assert!(before > 0 && after == 0, "{before} {after}");
    c.codes("a.dream", 2);
    assert_eq!(ask(&mut c), before);
    c.finish();
}

#[test]
fn a_module_that_exists_only_in_the_editor_is_seen_when_it_is_opened_and_missed_when_it_is_closed() {
    let mut c = Client::ready("only-typed", EVERYTHING);
    let main = "use tools.later.count\n\nfn main() needs Out {\n    Out.println(\"{count()}\")\n}\n";
    c.save("main.dream", main);
    c.save("tools/main.dream", "fn main() {}\n");
    c.open("main.dream", main);
    told(&mut c, "main.dream", |all| !all.is_empty());
    c.pending.clear();
    c.open("tools/later.dream", "pub fn count() -> u32 { 3 }\n");
    told(&mut c, "main.dream", |all| all.is_empty());
    c.pending.clear();
    let closed = object(&[("textDocument", c.document("tools/later.dream"))]);
    c.notify("textDocument/didClose", closed);
    told(&mut c, "main.dream", |all| !all.is_empty());
    c.finish();
}

#[test]
fn a_type_is_converted_only_where_a_value_of_it_stands() {
    let mut c = Client::ready("parts", EVERYTHING);
    let twice = "fn twice(f: fn(f64) -> usize, x: f64) -> usize { f(x) }\nfn down(x: usize) -> usize { x }\nfn main() {\n    let n = twice(down, 1.0)\n    assert n == 1\n}\n";
    let either = "fn sum(p: (u8, i64)) -> bool {\n    match p {\n        (1, a) | (a, 2) => a > 6\n        _ => false\n    }\n}\nfn main() {\n    assert !sum((3, 3))\n}\n";
    let value = "fn half(n: usize) -> usize { n / 2 }\nfn main() {\n    let n = 4u32\n    assert half(n) == 2\n}\n";
    for (i, (text, wanted)) in [(twice, 0), (either, 0), (value, 1)].into_iter().enumerate() {
        let name = format!("{i}.dream");
        c.open(&name, text);
        assert!(c.found(&name, 1).iter().any(|d| d.get("code").text() == Some("E0200")), "{name}");
        let context = object(&[("diagnostics", Json::List(vec![]))]);
        let actions = c.request("textDocument/codeAction", object(&[("textDocument", c.document(&name)), ("range", range((0, 0), (99, 0))), ("context", context)]));
        let casts = actions.get("result").list().iter().filter(|a| a.get("title").text().unwrap().contains(" as ") || a.get("title").text().unwrap().contains("`as ")).count();
        assert_eq!(casts, wanted, "{name}: {actions}");
    }
    c.finish();
}

#[cfg(target_os = "linux")]
#[test]
fn the_server_does_not_grow_while_it_is_asked() {
    let mut c = Client::ready("growth", EVERYTHING);
    let text = "fn main() {\n    let n = 1\n    assert n == 1\n}\n".to_owned() + &"fn f() -> u32 { 1 }\n".repeat(200).lines().enumerate().map(|(i, l)| l.replace("f()", &format!("f{i}()")) + "\n").collect::<String>();
    c.open("a.dream", &text);
    let held = |c: &Client| -> usize {
        let status = std::fs::read_to_string(format!("/proc/{}/status", c.child.id())).unwrap();
        status.lines().find_map(|l| l.strip_prefix("VmRSS:")).unwrap().split_whitespace().next().unwrap().parse().unwrap()
    };
    let ask = |c: &mut Client, times: usize| {
        for _ in 0..times {
            c.request("textDocument/documentSymbol", object(&[("textDocument", c.document("a.dream"))]));
        }
    };
    ask(&mut c, 60);
    let mut seen = vec![held(&c)];
    while seen.len() < 6 && !seen.windows(2).any(|w| w[1] < w[0] + 4096) {
        ask(&mut c, 240);
        seen.push(held(&c));
    }
    assert!(seen.windows(2).any(|w| w[1] < w[0] + 4096), "KB after 240 more questions each: {seen:?}");
    c.finish();
}
