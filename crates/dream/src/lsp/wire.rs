use dream_base::json::Json;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

pub const PARSE_ERROR: i32 = -32700;
pub const INVALID_REQUEST: i32 = -32600;
pub const METHOD_NOT_FOUND: i32 = -32601;
pub const INVALID_PARAMS: i32 = -32602;
pub const NOT_INITIALIZED: i32 = -32002;
pub const REQUEST_FAILED: i32 = -32803;
pub const REQUEST_CANCELLED: i32 = -32800;
pub const CONTENT_MODIFIED: i32 = -32801;

const LARGEST_MESSAGE: usize = 1 << 30;

pub fn read(input: &mut impl BufRead) -> io::Result<Option<String>> {
    let broken = |what: &str| io::Error::new(io::ErrorKind::InvalidData, what.to_owned());
    let mut length = None;
    loop {
        let mut line = String::new();
        if input.read_line(&mut line)? == 0 {
            return Ok(None);
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        let (name, value) = line.split_once(':').ok_or_else(|| broken("a header without `:`"))?;
        if name.eq_ignore_ascii_case("content-length") {
            length = value.trim().parse::<usize>().ok().filter(|n| *n <= LARGEST_MESSAGE);
        }
    }
    let mut body = vec![0; length.ok_or_else(|| broken("a message without a length"))?];
    input.read_exact(&mut body)?;
    Ok(Some(String::from_utf8_lossy(&body).into_owned()))
}

pub fn write(out: &mut impl Write, body: &str) -> io::Result<()> {
    write!(out, "Content-Length: {}\r\n\r\n{body}", body.len())?;
    out.flush()
}

pub fn path_of(uri: &str) -> PathBuf {
    let Some(rest) = uri.strip_prefix("file://") else { return PathBuf::from(uri) };
    let rest = &rest[rest.find('/').unwrap_or(0)..];
    let mut bytes = vec![];
    let mut left = rest.as_bytes();
    while let [first, tail @ ..] = left {
        let digits = tail.get(..2).and_then(|d| std::str::from_utf8(d).ok()).filter(|d| d.bytes().all(|b| b.is_ascii_hexdigit()));
        match digits.and_then(|d| u8::from_str_radix(d, 16).ok()).filter(|_| *first == b'%') {
            Some(b) => {
                bytes.push(b);
                left = &tail[2..];
            }
            None => {
                bytes.push(*first);
                left = tail;
            }
        }
    }
    let is_on_a_drive = cfg!(windows) && matches!(&bytes[..], [b'/', drive, b':', ..] if drive.is_ascii_alphabetic());
    if is_on_a_drive {
        bytes.remove(0);
    }
    crate::process::path_from_bytes(bytes)
}

pub fn uri_of(path: &Path) -> String {
    let path = dream_base::system::shown(path);
    let bytes = path.as_os_str().as_encoded_bytes();
    let mut out = String::from(match bytes {
        [b'/', b'/', ..] => "file:",
        [b'/', ..] => "file://",
        _ => "file:///",
    });
    for b in bytes {
        if b.is_ascii_alphanumeric() || b"/-._~".contains(b) { out.push(*b as char) } else { out += &format!("%{b:02X}") }
    }
    out
}

pub fn reply(id: &Json, result: &str) -> String {
    format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":{result}}}")
}
pub fn refuse(id: &Json, code: i32, message: &str) -> String {
    let error = Json::object([("code", Json::Number(code.into())), ("message", message.into())]);
    format!("{{\"jsonrpc\":\"2.0\",\"id\":{id},\"error\":{error}}}")
}
pub fn notify(method: &str, params: &Json) -> String {
    Json::object([("jsonrpc", "2.0".into()), ("method", method.into()), ("params", params.clone())]).to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_and_uris() {
        let path = Path::new("/a b/é%#.dream");
        assert_eq!(uri_of(path), "file:///a%20b/%C3%A9%25%23.dream");
        assert_eq!(path_of(&uri_of(path)), path);
        assert_eq!(path_of("file://host/x%2"), Path::new("/x%2"));
        assert_eq!(path_of("untitled:Untitled-1"), Path::new("untitled:Untitled-1"));
    }

    #[test]
    fn messages_are_framed() {
        let mut out = vec![];
        write(&mut out, "{\"é\":1}").unwrap();
        write(&mut out, "2").unwrap();
        let mut input = &out[..];
        assert_eq!(read(&mut input).unwrap().unwrap(), "{\"é\":1}");
        assert_eq!(read(&mut input).unwrap().unwrap(), "2");
        assert_eq!(read(&mut input).unwrap(), None);
        assert_eq!(read(&mut &b"content-length:1\r\nOther: x\r\n\r\n7"[..]).unwrap().unwrap(), "7");
        for wrong in [&b"X: 1\r\n\r\n1"[..], b"Content-Length: x\r\n\r\n", b"Content-Length: 9\r\n\r\n1", b"nonsense\r\n\r\n", b"Content-Length: 99999999999999\r\n\r\n"] {
            assert!(read(&mut &wrong[..]).is_err());
        }
    }
}
