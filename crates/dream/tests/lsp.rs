use dream_base::json::Json;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, channel};
use std::time::Duration;

const PATIENCE: Duration = Duration::from_secs(60);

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
        let mut child = Command::new(env!("CARGO_BIN_EXE_dream")).arg("lsp").current_dir(&root).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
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
        format!("file://{}", self.root.join(name).display())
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
    fn finish(mut self) {
        let answer = self.request("shutdown", Json::Null);
        assert!(answer.get("error").is_null());
        let late = self.request("textDocument/formatting", object(&[]));
        assert_eq!(late.at("error.code").number(), Some(-32600.0));
        self.notify("exit", Json::Null);
        assert_eq!(self.child.wait().unwrap().code(), Some(0));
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

fn legend() -> (Vec<String>, Vec<String>) {
    let mut c = Client::started("legend");
    let answer = c.request("initialize", object(&[("capabilities", object(&[]))]));
    let list = |name: &str| answer.at("result.capabilities.semanticTokensProvider.legend").get(name).list().iter().map(|t| t.text().unwrap().to_owned()).collect();
    let found = (list("tokenTypes"), list("tokenModifiers"));
    c.finish();
    found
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
    assert_eq!(c.child.wait().unwrap().code(), Some(1));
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
