use super::Site;
use std::io::{ErrorKind, Read, Write};
use std::net::{Ipv4Addr, TcpListener, TcpStream};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

const FIRST_PORT: u16 = 8017;
const PORTS: u16 = 32;
const LARGEST_HEAD: usize = 16 * 1024;
const SAYS_NOTHING_FOR: Duration = Duration::from_secs(10);
const CHANGES: &str = "/.changes";
const PAGE: &str = include_str!("page.html");
const BROKEN: &str = include_str!("broken.html");
const LISTENER: &str = include_str!("listener.html");

pub fn start(site: Arc<Site>) -> Result<String, String> {
    let mut found = Err(std::io::Error::from(ErrorKind::AddrInUse));
    for port in FIRST_PORT..FIRST_PORT + PORTS {
        found = TcpListener::bind((Ipv4Addr::LOCALHOST, port));
        if !matches!(&found, Err(e) if e.kind() == ErrorKind::AddrInUse) {
            break;
        }
    }
    let listener = found.map_err(|e| format!("cannot serve on localhost: {e}"))?;
    let port = listener.local_addr().map_err(|e| e.to_string())?.port();
    let serve = move || {
        for stream in listener.incoming().flatten() {
            let site = site.clone();
            dream_base::stack::beside_or_here(move || _ = answer(&site, stream, port));
        }
    };
    dream_base::stack::start(std::thread::Builder::new(), serve).map_err(|e| format!("cannot start a thread that serves on localhost: {e}"))?;
    Ok(format!("http://localhost:{port}/"))
}

fn kind_of(path: &Path) -> &'static str {
    match path.extension().and_then(|e| e.to_str()).unwrap_or("") {
        "html" => "text/html; charset=utf-8",
        "js" | "mjs" => "text/javascript; charset=utf-8",
        "css" => "text/css; charset=utf-8",
        "json" | "map" => "application/json",
        "wasm" => "application/wasm",
        "svg" => "image/svg+xml",
        "png" => "image/png",
        "jpg" | "jpeg" => "image/jpeg",
        "webp" => "image/webp",
        "txt" | "wgsl" | "dream" | "ts" => "text/plain; charset=utf-8",
        _ => "application/octet-stream",
    }
}

fn decoded(path: &str) -> Option<String> {
    let mut out = vec![];
    let mut bytes = path.bytes();
    while let Some(b) = bytes.next() {
        let digit = |b: Option<u8>| (b? as char).to_digit(16);
        out.push(if b == b'%' { (digit(bytes.next())? * 16 + digit(bytes.next())?) as u8 } else { b });
    }
    String::from_utf8(out).ok()
}

fn file_for(site: &Site, path: &str) -> Option<PathBuf> {
    let path = PathBuf::from(decoded(path.trim_start_matches('/'))?);
    if !path.components().all(|c| matches!(c, Component::Normal(n) if !n.to_string_lossy().starts_with('.'))) {
        return None;
    }
    let is_made = path.components().count() == 1 && path.to_str().and_then(|p| p.strip_prefix(site.name.as_str())).is_some_and(|end| matches!(end, ".js" | ".wasm" | ".wasm.map" | ".d.ts"));
    Some(if is_made { site.built.join(path) } else { site.sources.join(path) })
}

fn head(stream: &mut TcpStream) -> Option<String> {
    let mut all = vec![];
    let mut part = [0; 2048];
    while !all.windows(4).any(|w| w == b"\r\n\r\n") {
        let n = stream.read(&mut part).ok()?;
        if n == 0 || all.len() > LARGEST_HEAD {
            return None;
        }
        all.extend_from_slice(&part[..n]);
    }
    String::from_utf8(all).ok()
}

fn answer(site: &Site, mut stream: TcpStream, port: u16) -> std::io::Result<()> {
    stream.set_read_timeout(Some(SAYS_NOTHING_FOR))?;
    stream.set_nodelay(true)?;
    let Some(head) = head(&mut stream) else { return Ok(()) };
    let mut words = head.split(' ');
    let (method, target) = (words.next().unwrap_or(""), words.next().unwrap_or(""));
    let host = head.lines().find_map(|l| l.split_once(':').filter(|(n, _)| n.eq_ignore_ascii_case("host"))).map_or("", |(_, v)| v.trim());
    let is_here = ["localhost", "127.0.0.1"].iter().any(|h| host == format!("{h}:{port}"));
    let path = target.split('?').next().unwrap_or("");
    if !is_here {
        return reply(&mut stream, "403 Forbidden", "text/plain", b"this server answers only to localhost", method);
    }
    if !matches!(method, "GET" | "HEAD") {
        return reply(&mut stream, "405 Method Not Allowed", "text/plain", b"only GET", method);
    }
    if path == CHANGES {
        return tell_changes(site, stream);
    }
    let is_broken = wait_until_built(site);
    let is_page = path == "/" || path.ends_with(".html");
    if is_page && is_broken {
        return reply(&mut stream, "200 OK", "text/html; charset=utf-8", format!("{BROKEN}{LISTENER}").as_bytes(), method);
    }
    let own = if path == "/" { [format!("/{}.html", site.name), "/index.html".into()].iter().find_map(|p| std::fs::read(file_for(site, p)?).ok()) } else { None };
    let (kind, body) = match (own, path) {
        (Some(body), _) => ("text/html; charset=utf-8", Some(body)),
        (None, "/") => ("text/html; charset=utf-8", Some(page(&site.name).into_bytes())),
        _ => {
            let file = file_for(site, path);
            (file.as_deref().map_or("", kind_of), file.and_then(|f| std::fs::read(f).ok()))
        }
    };
    let Some(mut body) = body else { return reply(&mut stream, "404 Not Found", "text/plain", b"there is no such file", method) };
    if is_page {
        body.extend_from_slice(LISTENER.as_bytes());
    }
    reply(&mut stream, "200 OK", kind, &body, method)
}

pub fn page(name: &str) -> String {
    let shown = name.replace('&', "&amp;").replace('<', "&lt;").replace('"', "&quot;");
    PAGE.replace("NAME", &shown)
}

fn reply(stream: &mut TcpStream, status: &str, kind: &str, body: &[u8], method: &str) -> std::io::Result<()> {
    let head = format!("HTTP/1.1 {status}\r\nContent-Type: {kind}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nCross-Origin-Opener-Policy: same-origin\r\nCross-Origin-Embedder-Policy: credentialless\r\nConnection: close\r\n\r\n", body.len());
    stream.write_all(head.as_bytes())?;
    if method != "HEAD" {
        stream.write_all(body)?;
    }
    stream.flush()
}

fn wait_until_built(site: &Site) -> bool {
    let state = site.changed.wait_while(site.state.lock().unwrap(), |s| s.version == 0).unwrap();
    state.is_broken
}

fn tell_changes(site: &Site, mut stream: TcpStream) -> std::io::Result<()> {
    stream.write_all(b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n: \n\n")?;
    let mut state = site.state.lock().unwrap();
    let known = state.version;
    loop {
        state = site.changed.wait_timeout(state, SAYS_NOTHING_FOR).unwrap().0;
        let text = if state.version != known { "data: built\n\n" } else { ": \n\n" };
        drop(state);
        stream.write_all(text.as_bytes())?;
        state = site.state.lock().unwrap();
    }
}

#[cfg(test)]
mod tests {
    use super::super::State;
    use super::*;

    fn asked(address: &str, request: &str) -> String {
        let mut stream = TcpStream::connect(address).unwrap();
        stream.write_all(request.as_bytes()).unwrap();
        let mut all = vec![];
        stream.read_to_end(&mut all).unwrap();
        String::from_utf8_lossy(&all).into_owned()
    }

    #[test]
    fn the_server_gives_the_program_its_page_and_nothing_else() {
        let folder = std::env::temp_dir().join(format!("dream-web-server-{}", std::process::id()));
        let built = folder.join(".dream/run");
        std::fs::create_dir_all(&built).unwrap();
        std::fs::write(built.join("shapes.wasm"), "module").unwrap();
        std::fs::write(built.join("shapes.wasm.map"), "{}").unwrap();
        std::fs::write(folder.join("a picture.svg"), "<svg/>").unwrap();
        std::fs::write(folder.join(".secret"), "secret").unwrap();
        let state = State { version: 1, is_broken: false }.into();
        let site = Arc::new(Site { sources: folder.clone(), built, name: "shapes".into(), state, changed: Default::default() });
        let address = start(site.clone()).unwrap();
        let address = address.trim_start_matches("http://").trim_end_matches('/').to_owned();
        let get = |path: &str| asked(&address, &format!("GET {path} HTTP/1.1\r\nHost: {address}\r\n\r\n"));
        let page = get("/");
        assert!(page.starts_with("HTTP/1.1 200 OK\r\n") && page.contains("./shapes.js") && page.contains("/.changes"), "{page}");
        let module = get("/shapes.wasm?1");
        assert!(module.contains("application/wasm") && module.ends_with("\r\n\r\nmodule"), "{module}");
        assert!(get("/shapes.wasm.map").contains("application/json"));
        assert!(get("/a%20picture.svg").contains("image/svg+xml"));
        for path in ["/.secret", "/../shapes.wasm", "/%2e%2e/x", "/.dream/run/shapes.wasm", "/nothing", "/%zz"] {
            assert!(get(path).starts_with("HTTP/1.1 404"), "{path}");
        }
        assert!(asked(&address, "GET / HTTP/1.1\r\nHost: elsewhere.example\r\n\r\n").starts_with("HTTP/1.1 403"));
        assert!(asked(&address, &format!("POST / HTTP/1.1\r\nHost: {address}\r\n\r\n")).starts_with("HTTP/1.1 405"));
        *site.state.lock().unwrap() = State { version: 2, is_broken: true };
        assert!(get("/").contains("The program has errors"));
        std::fs::remove_dir_all(&folder).unwrap();
    }
}
